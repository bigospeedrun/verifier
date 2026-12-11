import Submission.M38
import Submission.M4

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleRawFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open Light.Compiler

/-- Raw code can update the Light heap while leaving the compiler's negative
registers, constants, and local frame in place. -/
theorem oracleRawFrame_reenter {w : ℕ} {sizes : Sizes w} {state : State} {q : ℕ}
    {before after : ℤ → BitVec w} (h : Framed sizes state q before)
    (heap : ℕ → ℤ)
    (hnegative : ∀ z : ℤ, z < 0 → z ≠ cADDR → after z = before z)
    (hheap : ∀ i < sizes.lim.space, after (i : ℤ) = BitVec.ofInt w (heap i)) :
    Framed sizes { state with mem := heap } q after := by
  have hstack (x : ℕ) : cStack (q+x) < 0 := by
    have hq := h.low
    simp only [cStack]
    omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,hheap⟩,h.low,h.high⟩
  · exact (hnegative _ (by decide) (by decide)).trans h.rel.one
  · exact (hnegative _ (by decide) (by decide)).trans h.rel.zero
  · exact (hnegative _ (by decide) (by decide)).trans h.rel.neg
  · intro n hn
    have hp : cPool n < 0 := by unfold cPool; omega
    exact (hnegative _ hp (by unfold cPool cADDR; omega)).trans (h.rel.pool n hn)
  · exact (hnegative _ (by decide) (by decide)).trans h.rel.fp
  · intro x hx
    exact (hnegative _ (hstack x) (by unfold cStack cADDR; omega)).trans (h.rel.loc x hx)

/-- Copy the borrowed heap cells to a disjoint buffer. The compiler's
address register holds the buffer cursor, and its unit register stays live. -/
def oracleSaveHeapCells : List ℤ → List EndStatement.Instr
  | [] => []
  | r :: rs => [.store cADDR r, .add cADDR cADDR cONE] ++ oracleSaveHeapCells rs

def oracleSaveHeapState {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r :: rs => oracleSaveHeapState
      (Function.update (Function.update m ptr (m r)) cADDR (BitVec.ofInt w (ptr+1)))
      (ptr+1) rs

theorem oracleSaveHeapCells_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (ptr : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 0 ≤ ptr) (hend : ptr+regs.length < (2 : ℤ)^(w-1))
    (hptr : m cADDR = BitVec.ofInt w ptr) (hone : m cONE = 1) :
    let P := before ++ oracleSaveHeapCells regs ++ after
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) (oracleSaveHeapState m ptr regs) := by
  induction regs generalizing before m ptr with
  | nil => simp [oracleSaveHeapCells,oracleSaveHeapState]
  | cons r rs ih =>
    let pre := before ++ [EndStatement.Instr.store cADDR r, .add cADDR cADDR cONE]
    let mid := Function.update (Function.update m ptr (m r)) cADDR (BitVec.ofInt w (ptr+1))
    let P := before ++ oracleSaveHeapCells (r::rs) ++ after
    have hpLen : pre.length = before.length+2 := by simp [pre]
    have hcast : ((r::rs).length : ℤ) = (rs.length : ℤ)+1 := by simp
    rw [hcast] at hend
    have hzero : (0 : ℤ) ≤ 2^(w-1) := by positivity
    have hdecode : (BitVec.ofInt w ptr).toInt = ptr :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hnegAddr : cADDR ≠ ptr := by unfold cADDR; omega
    have hnegOne : cONE ≠ ptr := by unfold cONE; omega
    have hOneAddr : cONE ≠ cADDR := by decide
    have hnextPtr : mid cADDR = BitVec.ofInt w (ptr+1) := Function.update_self ..
    have hnextOne : mid cONE = 1 := by
      simp only [mid,Function.update_of_ne hOneAddr,Function.update_of_ne hnegOne,hone]
    have h0 : P.getD before.length .reject = .store cADDR r := by
      simp [P,oracleSaveHeapCells,List.append_assoc,List.getD,List.getElem?_append_right]
    have h1 : P.getD (before.length+1) .reject = .add cADDR cADDR cONE := by
      simp [P,oracleSaveHeapCells,List.append_assoc,List.getD,List.getElem?_append_right]
    have hstart : EndStatement.exec P ((t+2*rs.length)+2) before.length m =
        EndStatement.exec P (t+2*rs.length) pre.length mid := by
      rw [show t+2*rs.length+2 = ((t+2*rs.length)+1)+1 by omega,hpLen]
      simp only [EndStatement.exec,h0,h1,Nat.add_assoc,hdecode,
        if_neg hnegAddr,if_neg hnegOne,hptr,hone]
      rw [← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_add]
      congr 1
      funext x
      simp only [mid,Function.update_apply]
    have hrun := ih pre mid (ptr+1) (by omega) (by omega) hnextPtr hnextOne
    have he : pre ++ oracleSaveHeapCells rs ++ after = P := by
      simp [P,pre,oracleSaveHeapCells,List.append_assoc]
    rw [he,hpLen] at hrun
    change EndStatement.exec P (t+2*(r::rs).length) before.length m =
      EndStatement.exec P t (before.length+2*(r::rs).length) (oracleSaveHeapState mid (ptr+1) rs)
    rw [show t+2*(r::rs).length = t+2*rs.length+2 by simp; omega,
      show before.length+2*(r::rs).length = before.length+2+2*rs.length by simp; omega]
    exact hstart.trans (by simpa only [hpLen] using hrun)

theorem oracleSaveHeapState_frame {w : ℕ} (m : ℤ → BitVec w) (ptr z : ℤ)
    (regs : List ℤ) (hz : z ≠ cADDR) (hspan : z < ptr ∨ ptr+regs.length ≤ z) :
    oracleSaveHeapState m ptr regs z = m z := by
  induction regs generalizing m ptr with
  | nil => rfl
  | cons r rs ih =>
    simp only [oracleSaveHeapState]
    rw [ih _ _ (by simp at hspan; omega),Function.update_of_ne hz,
      Function.update_of_ne (by simp at hspan; omega)]

/-- Each saved word is read from the original heap; later saves cannot
overwrite it or any source cell. -/
theorem oracleSaveHeapState_data {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hp : 0 ≤ ptr)
    (hregs : ∀ r ∈ regs, 0 ≤ r ∧ r < ptr) :
    oracleSaveHeapState m ptr regs (ptr+j.val) = m (regs.get j) := by
  induction regs generalizing m ptr with
  | nil => exact j.elim0
  | cons r rs ih =>
    let mid := Function.update (Function.update m ptr (m r)) cADDR (BitVec.ofInt w (ptr+1))
    have hne : ptr ≠ cADDR := by unfold cADDR; omega
    refine Fin.cases ?_ (fun k => ?_) j
    · change oracleSaveHeapState mid (ptr+1) (rs : List ℤ) (ptr+0) = m r
      rw [add_zero,oracleSaveHeapState_frame mid (ptr+1) ptr rs hne (Or.inl (by omega))]
      simp [mid,hne]
    · have hh (z : ℤ) (hz : z ∈ rs) : 0 ≤ z ∧ z < ptr := hregs z (List.mem_cons_of_mem _ hz)
      have htail (z : ℤ) (hz : z ∈ rs) : 0 ≤ z ∧ z < ptr+1 := by
        have h := hh z hz
        omega
      have hk := ih mid (ptr+1) k (by omega) htail
      have hsource := hh (rs.get k) (List.get_mem rs k)
      have haddr : ptr+((k.val+1 : ℕ) : ℤ) = ptr+1+k.val := by omega
      change oracleSaveHeapState mid (ptr+1) rs (ptr+((k.val+1 : ℕ) : ℤ)) = m (rs.get k)
      rw [haddr,hk,show mid (rs.get k) = m (rs.get k) by
        simp only [mid,Function.update_of_ne (by unfold cADDR; omega : rs.get k ≠ cADDR),
          Function.update_of_ne (by omega : rs.get k ≠ ptr)]]

/-- Restore the borrowed cells using the same buffer order as the save. -/
def oracleRestoreHeapCells : List ℤ → List EndStatement.Instr
  | [] => []
  | r :: rs => [.load r cADDR, .add cADDR cADDR cONE] ++ oracleRestoreHeapCells rs

def oracleRestoreHeapState {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r :: rs => oracleRestoreHeapState
      (Function.update (Function.update m r (m ptr)) cADDR (BitVec.ofInt w (ptr+1)))
      (ptr+1) rs

theorem oracleRestoreHeapCells_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (ptr : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 0 ≤ ptr) (hend : ptr+regs.length < (2 : ℤ)^(w-1))
    (hptr : m cADDR = BitVec.ofInt w ptr) (hone : m cONE = 1)
    (hregs : ∀ z ∈ regs, 0 ≤ z) :
    let P := before ++ oracleRestoreHeapCells regs ++ after
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) (oracleRestoreHeapState m ptr regs) := by
  induction regs generalizing before m ptr with
  | nil => simp [oracleRestoreHeapCells,oracleRestoreHeapState]
  | cons r rs ih =>
    let pre := before ++ [EndStatement.Instr.load r cADDR, .add cADDR cADDR cONE]
    let mid := Function.update (Function.update m r (m ptr)) cADDR (BitVec.ofInt w (ptr+1))
    let P := before ++ oracleRestoreHeapCells (r::rs) ++ after
    have hpLen : pre.length = before.length+2 := by simp [pre]
    have hcast : ((r::rs).length : ℤ) = (rs.length : ℤ)+1 := by simp
    rw [hcast] at hend
    have hzero : (0 : ℤ) ≤ 2^(w-1) := by positivity
    have hdecode : (BitVec.ofInt w ptr).toInt = ptr :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hr : 0 ≤ r := hregs r List.mem_cons_self
    have hnegAddr : cADDR ≠ r := by unfold cADDR; omega
    have hnegOne : cONE ≠ r := by unfold cONE; omega
    have hOneAddr : cONE ≠ cADDR := by decide
    have hnextPtr : mid cADDR = BitVec.ofInt w (ptr+1) := Function.update_self ..
    have hnextOne : mid cONE = 1 := by
      simp only [mid,Function.update_of_ne hOneAddr,Function.update_of_ne hnegOne,hone]
    have h0 : P.getD before.length .reject = .load r cADDR := by
      simp [P,oracleRestoreHeapCells,List.append_assoc,List.getD,List.getElem?_append_right]
    have h1 : P.getD (before.length+1) .reject = .add cADDR cADDR cONE := by
      simp [P,oracleRestoreHeapCells,List.append_assoc,List.getD,List.getElem?_append_right]
    have hstart : EndStatement.exec P ((t+2*rs.length)+2) before.length m =
        EndStatement.exec P (t+2*rs.length) pre.length mid := by
      rw [show t+2*rs.length+2 = ((t+2*rs.length)+1)+1 by omega,hpLen]
      simp only [EndStatement.exec,h0,h1,Nat.add_assoc,hdecode,
        if_neg hnegAddr,if_neg hnegOne,hptr,hone]
      rw [← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_add]
      congr 1
      funext x
      simp only [mid,Function.update_apply]
    have hrun := ih pre mid (ptr+1) (by omega) (by omega) hnextPtr hnextOne
      (fun z hz => hregs z (List.mem_cons_of_mem _ hz))
    have he : pre ++ oracleRestoreHeapCells rs ++ after = P := by
      simp [P,pre,oracleRestoreHeapCells,List.append_assoc]
    rw [he,hpLen] at hrun
    change EndStatement.exec P (t+2*(r::rs).length) before.length m =
      EndStatement.exec P t (before.length+2*(r::rs).length) (oracleRestoreHeapState mid (ptr+1) rs)
    rw [show t+2*(r::rs).length = t+2*rs.length+2 by simp; omega,
      show before.length+2*(r::rs).length = before.length+2+2*rs.length by simp; omega]
    exact hstart.trans (by simpa only [hpLen] using hrun)

theorem oracleRestoreHeapState_frame {w : ℕ} (m : ℤ → BitVec w) (ptr z : ℤ)
    (regs : List ℤ) (hz : z ≠ cADDR) (hregs : z ∉ regs) :
    oracleRestoreHeapState m ptr regs z = m z := by
  induction regs generalizing m ptr with
  | nil => rfl
  | cons r rs ih =>
    have ⟨hhead,htail⟩ : z ≠ r ∧ z ∉ rs := by simpa using hregs
    simp only [oracleRestoreHeapState]
    rw [ih _ _ htail,Function.update_of_ne hz,Function.update_of_ne hhead]

theorem oracleRestoreHeapState_data {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hp : 0 ≤ ptr) (hn : regs.Nodup)
    (hregs : ∀ r ∈ regs, 0 ≤ r ∧ r < ptr) :
    oracleRestoreHeapState m ptr regs (regs.get j) = m (ptr+j.val) := by
  induction regs generalizing m ptr with
  | nil => exact j.elim0
  | cons r rs ih =>
    let mid := Function.update (Function.update m r (m ptr)) cADDR (BitVec.ofInt w (ptr+1))
    obtain ⟨hrNot,hrs⟩ := List.nodup_cons.mp hn
    have hr := hregs r List.mem_cons_self
    have hne : r ≠ cADDR := by unfold cADDR; omega
    refine Fin.cases ?_ (fun k => ?_) j
    · change oracleRestoreHeapState mid (ptr+1) rs r = m (ptr+0)
      rw [add_zero,oracleRestoreHeapState_frame mid (ptr+1) r rs hne hrNot]
      simp [mid,hne]
    · have htail (z : ℤ) (hz : z ∈ rs) : 0 ≤ z ∧ z < ptr+1 := by
        have h := hregs z (List.mem_cons_of_mem _ hz)
        omega
      have hk := ih mid (ptr+1) k (by omega) hrs htail
      have haddr : ptr+((k.val+1 : ℕ) : ℤ) = ptr+1+k.val := by omega
      change oracleRestoreHeapState mid (ptr+1) rs (rs.get k) = m (ptr+((k.val+1 : ℕ) : ℤ))
      rw [haddr,hk]
      simp only [mid,Function.update_of_ne (by unfold cADDR; omega : ptr+1+↑k.val ≠ cADDR),
        Function.update_of_ne (by omega : ptr+1+↑k.val ≠ r)]

/-- The compiler's temporary cell stores the backup base across the call. -/
def oracleBackupCursor : EndStatement.Instr := .add cADDR (cT 0) cZERO

theorem oracleBackupCursor_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (ptr : ℤ) (t : ℕ)
    (hptr : m (cT 0) = BitVec.ofInt w ptr) (hzero : m cZERO = 0) :
    let P := before ++ [oracleBackupCursor] ++ after
    EndStatement.exec P (t+1) before.length m =
      EndStatement.exec P t (before.length+1) (Function.update m cADDR (BitVec.ofInt w ptr)) := by
  dsimp only
  have hc : (before ++ [oracleBackupCursor] ++ after).getD before.length .reject =
      oracleBackupCursor := by simp [List.getD,List.append_assoc,List.getElem?_append_right]
  rw [EndStatement.exec,hc]
  dsimp only [oracleBackupCursor]
  simp only [oracleBackupCursor,hptr,hzero]
  congr 1
  funext z
  simp [Function.update_apply]

def oracleProtectHeap (regs : List ℤ) (body : ℕ → List EndStatement.Instr) (entry : ℕ) :
    List EndStatement.Instr :=
  [oracleBackupCursor] ++ oracleSaveHeapCells regs ++ body (entry+1+2*regs.length) ++
    [oracleBackupCursor] ++ oracleRestoreHeapCells regs

/-- The wrapper charges both copies and preserves the caller's borrowed
cells. The core supplies the continuation and preservation of its backup. -/
theorem oracleProtectHeap_continue {w : ℕ}
    (regs : List ℤ) (body : ℕ → List EndStatement.Instr) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (ptr : ℤ) (fuel t : ℕ)
    (hw : 0 < w) (hp : 0 ≤ ptr) (hend : ptr+regs.length < (2 : ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, 0 ≤ r ∧ r < ptr) (hn : regs.Nodup)
    (hptr : m (cT 0) = BitVec.ofInt w ptr) (hzero : m cZERO = 0) (hone : m cONE = 1)
    (Q : (ℤ → BitVec w) → Prop)
    (hbody :
      let pc := before.length+1+2*regs.length
      let code := body pc
      let P := before ++ oracleProtectHeap regs body before.length ++ after
      let saved := oracleSaveHeapState (Function.update m cADDR (BitVec.ofInt w ptr)) ptr regs
      ∃ mid, EndStatement.exec P (t+2*regs.length+1+fuel) pc saved =
        EndStatement.exec P (t+2*regs.length+1) (pc+code.length) mid ∧
        Q mid ∧ (∀ z, ptr ≤ z → z < ptr+regs.length → mid z = saved z) ∧
        (∀ z, z < 0 → z ≠ cADDR → mid z = m z)) :
    let pc := before.length+1+2*regs.length
    let P := before ++ oracleProtectHeap regs body before.length ++ after
    ∃ next mid, EndStatement.exec P (t+2*regs.length+1+fuel+2*regs.length+1) before.length m =
      EndStatement.exec P t (pc+(body pc).length+1+2*regs.length) next ∧
      Q mid ∧ (∀ r ∈ regs, next r = m r) ∧
      (∀ z, z < 0 → z ≠ cADDR → next z = m z) ∧
      (∀ z, z ≠ cADDR → z ∉ regs → next z = mid z) := by
  let pc := before.length+1+2*regs.length
  let code := body pc
  let pre := before ++ [oracleBackupCursor]
  let pre' := pre ++ oracleSaveHeapCells regs ++ code
  let rest := [oracleBackupCursor] ++ oracleRestoreHeapCells regs ++ after
  let start := Function.update m cADDR (BitVec.ofInt w ptr)
  have hlen : ∀ rs, (oracleSaveHeapCells rs).length = 2*rs.length := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [oracleSaveHeapCells,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have hpLen : pre.length = before.length+1 := by simp [pre]
  have hp'Len : pre'.length = pc+code.length := by
    simp only [pre',List.length_append,hpLen,hlen,pc]
  have hLoad := oracleBackupCursor_continue before
    (oracleSaveHeapCells regs ++ code ++ rest) m ptr (t+2*regs.length+1+fuel+2*regs.length)
    hptr hzero
  have hSave := oracleSaveHeapCells_continue pre (code ++ rest) start regs ptr
    (t+2*regs.length+1+fuel) hw hp hend (Function.update_self ..)
    ((Function.update_of_ne (by decide : cONE ≠ cADDR) _ _).trans hone)
  rw [hpLen] at hSave
  obtain ⟨mid,hExec,hQ,hBackup,hNeg⟩ := hbody
  have hReload := oracleBackupCursor_continue pre' (oracleRestoreHeapCells regs ++ after)
    mid ptr (t+2*regs.length) ((hNeg _ (by decide) (by decide)).trans hptr)
    ((hNeg _ (by decide) (by decide)).trans hzero)
  rw [hp'Len] at hReload
  let mid' := Function.update mid cADDR (BitVec.ofInt w ptr)
  let next := oracleRestoreHeapState mid' ptr regs
  have hRestore := oracleRestoreHeapCells_continue (pre' ++ [oracleBackupCursor]) after
    mid' regs ptr t hw hp hend (Function.update_self ..)
    ((Function.update_of_ne (by decide : cONE ≠ cADDR) _ _).trans
      ((hNeg _ (by decide) (by decide)).trans hone)) (fun r hr => (hregs r hr).1)
  have hPreRestore : (pre' ++ [oracleBackupCursor]).length = pc+code.length+1 := by
    simp [hp'Len]
  rw [hPreRestore] at hRestore
  refine ⟨next,mid,?_,hQ,?_,?_,?_⟩
  · dsimp only at hLoad hSave hExec hReload hRestore ⊢
    simp only [pre,pre',rest,pc,code,start,mid',next,oracleProtectHeap,List.append_assoc] at hLoad hSave hExec hReload hRestore ⊢
    exact hLoad.trans (hSave.trans (hExec.trans (hReload.trans hRestore)))
  · intro r hr
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hr
    subst r
    have hLow := (hregs (regs.get k) (List.get_mem regs k)).1
    have hk' := k.isLt
    have hidx : (k.val : ℤ) < regs.length := by exact_mod_cast hk'
    rw [show next (regs.get k) = mid' (ptr+k.val) from
      oracleRestoreHeapState_data mid' ptr regs k hp hn hregs]
    rw [show mid' (ptr+k.val) = mid (ptr+k.val) from Function.update_of_ne (by unfold cADDR; omega) _ _,
      hBackup _ (by omega) (by omega),oracleSaveHeapState_data start ptr regs k hp hregs]
    exact Function.update_of_ne (by unfold cADDR; omega) _ _
  · intro z hz ha
    have hr : z ∉ regs := fun hmem => (not_le.mpr hz) (hregs z hmem).1
    exact (oracleRestoreHeapState_frame mid' ptr z regs ha hr).trans
      ((Function.update_of_ne ha _ _).trans (hNeg z hz ha))
  · intro z ha hnot
    exact (oracleRestoreHeapState_frame mid' ptr z regs ha hnot).trans (Function.update_of_ne ha _ _)

/-- The fixed tile and batch-dispatch ABI borrows cells 0 through 80. -/
def oracleBorrowedCells : List ℤ :=
  (List.range 81).map (fun i : ℕ => (i : ℤ))

@[simp] theorem oracleBorrowedCells_length : oracleBorrowedCells.length = 81 := by
  simp [oracleBorrowedCells]

theorem oracleBorrowedCells_mem (z : ℤ) : z ∈ oracleBorrowedCells ↔ 0 ≤ z ∧ z < 81 := by
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    omega
  · intro hz
    exact List.mem_map.mpr ⟨z.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg hz.1⟩

theorem oracleBorrowedCells_nodup : oracleBorrowedCells.Nodup := by decide

/-- Reenter the same caller frame, reading the raw result words as signed
integers. The borrowed cells retain their original machine words. -/
theorem oracleProtectTileHeap_continue {w : ℕ} {sizes : Sizes w} {state : State} {q : ℕ}
    (body : ℕ → List EndStatement.Instr) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (ptr : ℤ) (fuel t : ℕ)
    (hFrame : Framed sizes state q m) (hw : 0 < w) (hp : 81 ≤ ptr)
    (hend : ptr+81 < (2 : ℤ)^(w-1))
    (hptr : m (cT 0) = BitVec.ofInt w ptr) (hzero : m cZERO = 0) (hone : m cONE = 1)
    (Q : (ℤ → BitVec w) → Prop)
    (hbody :
      let pc := before.length+163
      let code := body pc
      let P := before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after
      let saved := oracleSaveHeapState (Function.update m cADDR (BitVec.ofInt w ptr)) ptr oracleBorrowedCells
      ∃ mid, EndStatement.exec P (t+163+fuel) pc saved =
        EndStatement.exec P (t+163) (pc+code.length) mid ∧
        Q mid ∧ (∀ z, ptr ≤ z → z < ptr+81 → mid z = saved z) ∧
        (∀ z, z < 0 → z ≠ cADDR → mid z = m z)) :
    let pc := before.length+163
    let P := before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after
    ∃ next mid, EndStatement.exec P (t+163+fuel+163) before.length m =
      EndStatement.exec P t (pc+(body pc).length+163) next ∧ Q mid ∧
      Framed sizes { state with mem := fun i => (next i).toInt } q next ∧
      (∀ i : ℕ, i < 81 → next i = m i) ∧
      (∀ i : ℕ, 81 ≤ i → next i = mid i) := by
  have hregs (r : ℤ) (hr : r ∈ oracleBorrowedCells) : 0 ≤ r ∧ r < ptr := by
    have hh := (oracleBorrowedCells_mem r).mp hr
    omega
  have hbody' : _ := hbody
  have hstep := oracleProtectHeap_continue oracleBorrowedCells body before after m ptr fuel t
    hw (by omega) (by simpa only [oracleBorrowedCells_length,Nat.cast_ofNat] using hend)
    hregs oracleBorrowedCells_nodup hptr hzero hone Q
  simp only [oracleBorrowedCells_length,Nat.cast_ofNat] at hstep
  obtain ⟨next,mid,he,hQ,hlo,hneg,hhi⟩ := hstep (by
    simpa only [Nat.reduceMul] using hbody')
  have hReturn := oracleRawFrame_reenter hFrame (fun i => (next i).toInt) hneg
    (fun i _ => BitVec.ofInt_toInt.symm)
  refine ⟨next,mid,?_,hQ,hReturn,?_,?_⟩
  · simpa only [Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using he
  · intro i hi
    exact hlo i ((oracleBorrowedCells_mem i).mpr (by omega))
  · intro i hi
    exact hhi i (by unfold cADDR; omega) (fun hm => by
      have hh := (oracleBorrowedCells_mem i).mp hm
      omega)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerProtectSome` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light.Compiler ThreeSumApsp.WordRam

/-- Save and restore the borrowed words for a raw block specified by
successful continuation rather than equality on all outcomes. -/
theorem oracleProtectHeap_continue_some {w : ℕ}
    (regs : List ℤ) (body : ℕ → List EndStatement.Instr) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (ptr : ℤ) (fuel t : ℕ)
    (hw : 0 < w) (hp : 0 ≤ ptr) (hend : ptr+regs.length < (2 : ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, 0 ≤ r ∧ r < ptr) (hn : regs.Nodup)
    (hptr : m (cT 0) = BitVec.ofInt w ptr) (hzero : m cZERO = 0) (hone : m cONE = 1)
    (Q : (ℤ → BitVec w) → Prop)
    (hbody :
      let pc := before.length+1+2*regs.length
      let code := body pc
      let P := before ++ oracleProtectHeap regs body before.length ++ after
      let saved := oracleSaveHeapState (Function.update m cADDR (BitVec.ofInt w ptr)) ptr regs
      ∃ mid, (∀ output, EndStatement.exec P (t+2*regs.length+1) (pc+code.length) mid = some output →
        EndStatement.exec P (t+2*regs.length+1+fuel) pc saved = some output) ∧
        Q mid ∧ (∀ z, ptr ≤ z → z < ptr+regs.length → mid z = saved z) ∧
        (∀ z, z < 0 → z ≠ cADDR → mid z = m z)) :
    let pc := before.length+1+2*regs.length
    let P := before ++ oracleProtectHeap regs body before.length ++ after
    ∃ next mid, (∀ output, EndStatement.exec P t (pc+(body pc).length+1+2*regs.length) next = some output →
      EndStatement.exec P (t+2*regs.length+1+fuel+2*regs.length+1) before.length m = some output) ∧
      Q mid ∧ (∀ r ∈ regs, next r = m r) ∧
      (∀ z, z < 0 → z ≠ cADDR → next z = m z) ∧
      (∀ z, z ≠ cADDR → z ∉ regs → next z = mid z) := by
  let pc := before.length+1+2*regs.length
  let code := body pc
  let pre := before ++ [oracleBackupCursor]
  let pre' := pre ++ oracleSaveHeapCells regs ++ code
  let rest := [oracleBackupCursor] ++ oracleRestoreHeapCells regs ++ after
  let start := Function.update m cADDR (BitVec.ofInt w ptr)
  have hlen : ∀ rs, (oracleSaveHeapCells rs).length = 2*rs.length := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [oracleSaveHeapCells,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have hpLen : pre.length = before.length+1 := by simp [pre]
  have hp'Len : pre'.length = pc+code.length := by
    simp only [pre',List.length_append,hpLen,hlen,pc]
  have hLoad := oracleBackupCursor_continue before
    (oracleSaveHeapCells regs ++ code ++ rest) m ptr (t+2*regs.length+1+fuel+2*regs.length)
    hptr hzero
  have hSave := oracleSaveHeapCells_continue pre (code ++ rest) start regs ptr
    (t+2*regs.length+1+fuel) hw hp hend (Function.update_self ..)
    ((Function.update_of_ne (by decide : cONE ≠ cADDR) _ _).trans hone)
  rw [hpLen] at hSave
  obtain ⟨mid,hExec,hQ,hBackup,hNeg⟩ := hbody
  have hReload := oracleBackupCursor_continue pre' (oracleRestoreHeapCells regs ++ after)
    mid ptr (t+2*regs.length) ((hNeg _ (by decide) (by decide)).trans hptr)
    ((hNeg _ (by decide) (by decide)).trans hzero)
  rw [hp'Len] at hReload
  let mid' := Function.update mid cADDR (BitVec.ofInt w ptr)
  let next := oracleRestoreHeapState mid' ptr regs
  have hRestore := oracleRestoreHeapCells_continue (pre' ++ [oracleBackupCursor]) after
    mid' regs ptr t hw hp hend (Function.update_self ..)
    ((Function.update_of_ne (by decide : cONE ≠ cADDR) _ _).trans
      ((hNeg _ (by decide) (by decide)).trans hone)) (fun r hr => (hregs r hr).1)
  have hPreRestore : (pre' ++ [oracleBackupCursor]).length = pc+code.length+1 := by
    simp [hp'Len]
  rw [hPreRestore] at hRestore
  refine ⟨next,mid,?_,hQ,?_,?_,?_⟩
  · intro output hOut
    dsimp only at hLoad hSave hExec hReload hRestore hOut ⊢
    simp only [pre,pre',rest,pc,code,start,mid',next,oracleProtectHeap,List.append_assoc] at hLoad hSave hExec hReload hRestore hOut ⊢
    exact hLoad.trans (hSave.trans (hExec output (hReload.trans (hRestore.trans hOut))))
  · intro r hr
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hr
    subst r
    have hLow := (hregs (regs.get k) (List.get_mem regs k)).1
    have hk' := k.isLt
    have hidx : (k.val : ℤ) < regs.length := by exact_mod_cast hk'
    rw [show next (regs.get k) = mid' (ptr+k.val) from
      oracleRestoreHeapState_data mid' ptr regs k hp hn hregs]
    rw [show mid' (ptr+k.val) = mid (ptr+k.val) from Function.update_of_ne (by unfold cADDR; omega) _ _,
      hBackup _ (by omega) (by omega),oracleSaveHeapState_data start ptr regs k hp hregs]
    exact Function.update_of_ne (by unfold cADDR; omega) _ _
  · intro z hz ha
    have hr : z ∉ regs := fun hmem => (not_le.mpr hz) (hregs z hmem).1
    exact (oracleRestoreHeapState_frame mid' ptr z regs ha hr).trans
      ((Function.update_of_ne ha _ _).trans (hNeg z hz ha))
  · intro z ha hnot
    exact (oracleRestoreHeapState_frame mid' ptr z regs ha hnot).trans (Function.update_of_ne ha _ _)

end APSPResearch

end

-- ported by pkg/scripts/port.py

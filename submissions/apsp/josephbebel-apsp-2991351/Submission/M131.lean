import Submission.M100
import Submission.M128
import Submission.M129
import Submission.M137
import Submission.M145
import Submission.M4
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M96
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_C2L_Transform` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2L glue: one transform phase (`frontierH2_C2L_transform`)

Replays `SelectorTilePhase.run`: the 31-instruction descriptor loader (pointer setup, `one 1`,
fourteen stack pops through cell 20) reads only the 14-word descriptor; then the evaluator is
covered by `H2C2LEval`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

private theorem codeAt_mid' (A l B : List EndStatement.Instr) : CodeAt (A ++ l ++ B) A.length l := by
  show l <+: List.drop A.length (A ++ l ++ B)
  rw [List.append_assoc,List.drop_left]
  exact List.prefix_append _ _

/-- Stack pops through the cursor in cell 20 read exactly the popped cells. -/
private theorem popWords_loads {w : ℕ} (hw : 0 < w) (regs : List ℤ)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1) (P : List EndStatement.Instr) (pc : ℕ)
    (m : ℤ → BitVec w) (p : ℤ) (hcode : CodeAt P pc (selectorStackPopWords regs))
    (hp : 21+(regs.length : ℤ) ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    OracleWordLoadsIn P (Set.Ico (p-regs.length) p) (selectorStackPopWords regs).length ⟨pc,m⟩ := by
  induction regs generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr20,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hregs
    have hcode' : CodeAt P pc ([.sub 20 20 1, .load r 20] ++ selectorStackPopWords rs) := by
      simpa [selectorStackPopWords,selectorStackPop] using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hp
    have hdec : m 20 - m 1 = BitVec.ofInt w (p-1) := by
      rw [hptr,hone,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
      rfl
    have hget : (m 20 - m 1).toInt = p-1 := by
      rw [hdec,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico (p-((r::rs).length : ℕ)) p) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico (p-((r::rs).length : ℕ)) p)
        [.sub 20 20 1, .load r 20] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take,effects,List.foldl,effect,Function.update_self,hget]
            simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one]
            omega)
      simpa using this
    set m' := effects [EndStatement.Instr.sub 20 20 1, .load r 20] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.sub 20 20 1, .load r 20] pc m hcode'.left (by simp [Straight])
    have h20 : m' 20 = BitVec.ofInt w (p-1) := by
      simp [hm',effects,effect,Function.update_apply,hr20.symm,hdec]
    have h1 : m' 1 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr1.symm,hone]
    have hRest := ih hrs (pc+2) m' (p-1) (by simpa using hcode'.right) (by omega) (by omega) h20 h1
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (selectorStackPopWords (r::rs)).length = 2+(selectorStackPopWords rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

/-- The descriptor-loader prefix of `selectorTransformFromDescriptor`. -/
private def loaderPrefix (cell : ℤ) : List EndStatement.Instr :=
  [.sub 20 20 20, .add 20 cell 20] ++ selectorLoadDescriptor

private theorem loaderPrefix_length (cell : ℤ) : (loaderPrefix cell).length = 31 := by
  simp [loaderPrefix,selectorLoadDescriptor_length]

private theorem fromDescriptor_eq (e : ℕ) (cell : ℤ) :
    selectorTransformFromDescriptor e cell = loaderPrefix cell ++ selectorTransformEvaluator (e+31) :=
  rfl

/-- Loads of the 31-instruction prefix lie in the descriptor. -/
private theorem loaderPrefix_loads {w : ℕ} (hw : 0 < w) (P : List EndStatement.Instr) (pc : ℕ)
    (m : ℤ → BitVec w) (cell p : ℤ) (hcode : CodeAt P pc (loaderPrefix cell))
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14)) :
    OracleWordLoadsIn P (Set.Ico p (p+14)) 31 ⟨pc,m⟩ := by
  have hcode' : CodeAt P pc ([.sub 20 20 20, .add 20 cell 20, .one 1] ++
      selectorStackPopWords selectorDescriptorRegisters) := by
    simpa [loaderPrefix,selectorLoadDescriptor] using hcode
  have hHead : OracleWordLoadsIn P (Set.Ico p (p+14)) 3 ⟨pc,m⟩ := by
    have := OracleWordLoadsIn.straight (S := Set.Ico p (p+14))
      [.sub 20 20 20, .add 20 cell 20, .one 1] pc m hcode'.left (by simp [Straight])
      (fun k hk i j hij => by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
        rcases hk' with rfl | rfl | rfl <;> simp at hij)
    simpa using this
  set m' := effects [EndStatement.Instr.sub 20 20 20, .add 20 cell 20, .one 1] m with hm'
  have hSteps : Steps P 3 ⟨pc,m⟩ ⟨pc+3,m'⟩ :=
    steps_straight [.sub 20 20 20, .add 20 cell 20, .one 1] pc m hcode'.left (by simp [Straight])
  have hc20 : cell ≠ 20 := by omega
  have hc1 : cell ≠ 1 := by omega
  have h20 : m' 20 = BitVec.ofInt w (p+14) := by
    simp [hm',effects,effect,hc20,hptr]
  have h1 : m' 1 = 1 := by
    simp [hm',effects,effect,Function.update_apply,wd]
  have hregs : ∀ r ∈ selectorDescriptorRegisters, r ≠ 20 ∧ r ≠ 1 := by
    simp [selectorDescriptorRegisters]
  have hRest := popWords_loads hw selectorDescriptorRegisters hregs P (pc+3) m' (p+14)
    (by simpa using hcode'.right) (by simp [selectorDescriptorRegisters]; omega) hend h20 h1
  have hLen : (selectorStackPopWords selectorDescriptorRegisters).length = 28 := by
    simp [selectorDescriptorRegisters]
  rw [hLen] at hRest
  have hAll := hHead.trans hSteps (hRest.mono (by
    intro z hz
    simp only [Set.mem_Ico,selectorDescriptorRegisters,List.length_cons,List.length_nil] at hz ⊢
    push_cast at hz
    omega))
  simpa using hAll

/-- Copy of the (private) `selectorLoadDescriptorAt_continue` of `SelectorTileRAM`. -/
private theorem loaderPrefix_continue {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val]) :
    ∃ next, EndStatement.exec (before ++ loaderPrefix cell ++ after) (t+31) before.length m =
        EndStatement.exec (before ++ loaderPrefix cell ++ after) t
          (before.length+(loaderPrefix cell).length) next ∧
      (SelectorInitArguments c next base ib stride ∧ ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → next x = m x) := by
  let setup : List SelectorRegisterOp := [.sub 20 20 20, .add 20 cell 20]
  let middle := setup.foldl SelectorRegisterOp.apply m
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let P := pre ++ selectorLoadDescriptor ++ after
  have hp' : pre.length = before.length+2 := by simp [pre,setup]
  have hM (x : ℤ) (hx : x < 0 ∨ 46 ≤ x) : middle x = m x := by
    have hne : x ≠ 20 := by omega
    simp [middle,setup,SelectorRegisterOp.apply,hne]
  have hMptr : middle 20 = BitVec.ofInt w (p+14) := by
    have hne : cell ≠ 20 := by omega
    simp [middle,setup,SelectorRegisterOp.apply,hne,hptr]
  have hMdesc (i : Fin 14) :
      middle (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val] := by
    have hn : 0 ≤ (i.val : ℤ) := Nat.cast_nonneg _
    exact (hM _ (by omega)).trans (hdesc i)
  obtain ⟨next,he,hargs,_,hframe⟩ := selectorLoadDescriptor_continue
    c pre after middle p base ib stride t hp hend hMptr hMdesc
  have hsetup := SelectorRegisterOp.run_continue before (selectorLoadDescriptor ++ after) setup m (t+29)
  have hcode : before ++ setup.map SelectorRegisterOp.instr ++ (selectorLoadDescriptor ++ after) = P := by
    simp [P,pre,List.append_assoc]
  rw [hcode] at hsetup
  have hP : before ++ loaderPrefix cell ++ after = P := by
    simp [P,pre,setup,loaderPrefix,SelectorRegisterOp.instr,List.append_assoc]
  rw [hP,loaderPrefix_length]
  refine ⟨next,?_,hargs,?_⟩
  · have htime : t+29+setup.length = t+31 := by simp [setup]
    rw [htime] at hsetup
    change EndStatement.exec P (t+29) pre.length middle = EndStatement.exec P t (pre.length+29) next at he
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [hlen] at hsetup
    have h := hsetup.trans he
    rw [hp'] at h
    simpa [Nat.add_assoc] using h
  · intro x hx
    have hn : x ∉ selectorDescriptorRegisters := by
      simp only [selectorDescriptorRegisters,List.mem_cons,List.mem_nil_iff,or_false]
      omega
    exact (hframe _ (by omega) (by omega) hn).trans (hM x hx)

theorem frontierH2_C2L_transform_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_transform := by
  intro hE w a b c p weight input before after m hstatic hin
  have hw : 0 < w := by have := c.wordWidth; omega
  have hcell : (46 : ℤ) ≤ p.pointer := by exact_mod_cast p.pointerLower
  have hdlo : (46 : ℤ) ≤ p.descriptor := by exact_mod_cast p.descriptorLower
  obtain ⟨mid,hRun,hargs,hframe⟩ := steps_of_segment (before := before) (seg := loaderPrefix p.pointer)
    (F := 31) (m := m) (fun after' t => loaderPrefix_continue c before after' m p.pointer p.descriptor
      p.base p.inputBase p.stride t hcell hdlo p.descriptorUpper hstatic.pointer hstatic.descriptor)
  set pre := before ++ loaderPrefix p.pointer with hpre
  have hpreLen : pre.length = before.length+31 := by simp [pre,loaderPrefix_length]
  have hP : before ++ selectorTransformFromDescriptor before.length p.pointer ++ after =
      pre ++ selectorTransformEvaluator pre.length ++ after := by
    rw [fromDescriptor_eq,hpreLen]
    simp [pre,List.append_assoc]
  rw [hP]
  have hRun' : Steps (pre ++ selectorTransformEvaluator pre.length ++ after) 31 ⟨before.length,m⟩
      ⟨pre.length,mid⟩ := by
    have := steps_append (selectorTransformEvaluator pre.length ++ after) hRun
    rw [loaderPrefix_length] at this
    rw [hpreLen,← List.append_assoc] at *
    exact this
  have hFirst : OracleWordLoadsIn (pre ++ selectorTransformEvaluator pre.length ++ after)
      (h2Low ∪ h2PhaseRegion p) 31 ⟨before.length,m⟩ := by
    have hcode : CodeAt (pre ++ selectorTransformEvaluator pre.length ++ after) before.length
        (loaderPrefix p.pointer) := by
      have := codeAt_mid' before (loaderPrefix p.pointer) (selectorTransformEvaluator pre.length ++ after)
      simpa [pre,List.append_assoc] using this
    refine (loaderPrefix_loads hw _ _ m p.pointer p.descriptor hcode hcell hdlo p.descriptorUpper
      hstatic.pointer).mono ?_
    intro z hz
    exact Or.inr (Or.inl hz)
  have hinput (i : ℕ) (hi : p.footprint.readable i) : mid i = BitVec.ofInt w (input i) :=
    (hframe i (Or.inr (p.footprint.inputCells i hi).1)).trans (hin i hi)
  have hcoef (i : Fin a) (j : Fin b) :
      mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) :=
    (hframe _ (Or.inr (p.footprint.coefficientCells i j).1)).trans (hstatic.coefficients i j)
  have hEval := hE c p.table p.footprint weight pre after mid p.base p.inputBase p.stride input hargs
    p.reserve p.zero p.work p.input hinput hcoef
  have hAll := hFirst.trans hRun' (hEval.mono (by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inr hz)))
  exact hAll

#print axioms frontierH2_C2L_transform_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b (`unitRun`): the program and the invariants

Registers: `0 u, 1 o, 2 n, 3 L, 4 NP = |cat j|, 5 W = 5^n, 6 W2 = W·W, 7 wi, 8 s`,
`9 cur` (the end of the outputs so far), `10 p, 11 accP, 12 len, 13 i, 15` (results).
Layout in `[o, o+CellsU)`: the base table `[o, o+2NP)`, the outputs from `o+2NP` (each at most
`W+W2` words), the word table at `wi = o+2NP+NP·(W+W2)`, the workspace at `s = wi+W·(L+3)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section Code

variable (A : H2Q3SAddr)

/-- One copied word: `out[cur+i] := acc[len-1-i]`. -/
def h2q3s7Copy : Stmt := .store (v 9 +' v 13) (M (v 11 +' ((v 12 -' v 13) -' k 1)))

/-- One prefix `p`. -/
def h2q3s7Prefix : Stmt :=
  .call A.sets [v 0, v 7, v 10, v 8] 15 ;;
  .call A.greedy [v 0, v 7, v 10, v 8] 15 ;;
  .call A.complete [v 0, v 7, v 10, v 8] 15 ;;
  .set 11 (M (v 8 +' k 12)) ;; .set 12 (M (v 8 +' k 13)) ;;
  Stmt.for 13 (v 12) h2q3s7Copy ;;
  .store (v 1 +' (k 2 *' v 10)) (v 9) ;; .store ((v 1 +' (k 2 *' v 10)) +' k 1) (v 12) ;;
  .set 9 (v 9 +' v 12)

/-- The procedure `unitRun(u, o)`. -/
def h2q3s7Body : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 5)) ;;
  .set 5 (k 1) ;; Stmt.for 29 (v 2) (.set 5 (v 5 *' k 5)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 ((v 1 +' (k 2 *' v 4)) +' (v 4 *' (v 5 +' v 6))) ;;
  .set 8 (v 7 +' (v 5 *' (v 3 +' k 3))) ;;
  .call A.wiTab [v 0, v 7] 15 ;;
  .set 9 (v 1 +' (k 2 *' v 4)) ;;
  Stmt.for 10 (v 4) (h2q3s7Prefix A) ;;
  .set 0 (v 9)

end Code

/-- The unit, its context and the output base. -/
structure H2q3s7E where
  U : UnitSpec
  Ac : UnitAct U
  ρ : Fin (U.L+1) → ℕ
  u : ℕ
  top : ℕ
  o : ℕ

namespace H2q3s7E

variable (E : H2q3s7E)

abbrev NP : ℕ := (E.U.catalog E.Ac.j).length
def W : ℕ := 5^E.U.n
def W2 : ℕ := E.W*E.W
def wi : ℕ := E.o+2*E.NP+E.NP*(E.W+E.W2)
def s : ℕ := E.wi+E.W*(E.U.L+3)

/-- The constant registers `0 … 8`. -/
def vals : List ℕ := [E.u, E.o, E.U.n, E.U.L, E.NP, E.W, E.W2, E.wi, E.s]

def Regs (loc : ℕ → ℤ) : Prop := ∀ y, y < 9 → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Regs.get {E : H2q3s7E} {loc : ℕ → ℤ} (h : E.Regs loc) (y : ℕ) (hy : y < 9) {w : ℕ}
    (hw : E.vals.getD y 0 = w) : loc y = (w : ℤ) := by rw [h y hy, hw]

theorem Regs.frame {E : H2q3s7E} {loc loc' : ℕ → ℤ} (h : E.Regs loc)
    (ho : ∀ y, y < 9 → loc' y = loc y) : E.Regs loc' := fun y hy => by rw [ho y hy]; exact h y hy

abbrev smp (p : E.Ac.Pre) : List (Word E.U.n) := E.Ac.smpFix E.ρ p

def sl (q : ℕ) : ℕ := if h : q < E.NP then (E.smp ⟨q, h⟩).length else 0

def off (p : ℕ) : ℕ := ∑ q ∈ Finset.range p, E.sl q

abbrev cur (p : ℕ) : ℕ := E.o+2*E.NP+E.off p

theorem sl_eq (q : ℕ) (hq : q < E.NP) : E.sl q = (E.smp ⟨q, hq⟩).length := by
  unfold sl; rw [dif_pos hq]

theorem sl_le (q : ℕ) : E.sl q ≤ E.W+E.W2 := by
  unfold sl; split_ifs
  · exact h2q3s7_smpFix_length _ _ _
  · omega

theorem off_succ (p : ℕ) : E.off (p+1) = E.off p+E.sl p := Finset.sum_range_succ _ _

theorem off_le (p : ℕ) : E.off p ≤ p*(E.W+E.W2) := by
  induction p with
  | zero => simp [off]
  | succ p ih => rw [off_succ, Nat.succ_mul]; have := E.sl_le p; omega

theorem NP_le : E.NP ≤ h2Q3SCatS E.U :=
  Finset.single_le_sum (f := fun t => (E.U.catalog t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le E.Ac.hj))

theorem W_pos : 1 ≤ E.W := Nat.one_le_pow _ _ (by norm_num)

theorem Ws_eq : h2Q3SWsCells E.U.n = 16+16*E.W2 := by
  unfold h2Q3SWsCells; show 16+16*25^E.U.n = 16+16*(5^E.U.n*5^E.U.n); rw [← mul_pow]; norm_num

/-- The workspace ends inside the unit-run cells. -/
theorem layout : E.s+h2Q3SWsCells E.U.n ≤ E.o+h2Q3SCellsU E.U := by
  rw [Ws_eq]
  show E.o+2*E.NP+E.NP*(E.W+E.W2)+E.W*(E.U.L+3)+(16+16*E.W2) ≤ E.o+h2Q3SCellsU E.U
  unfold h2Q3SCellsU
  have hN := E.NP_le
  have hW := E.W_pos
  have hWW : E.W ≤ E.W2 := Nat.le_mul_of_pos_left _ hW
  have e : 25^E.U.n = E.W2 := by
    show 25^E.U.n = 5^E.U.n*5^E.U.n; rw [← mul_pow]; norm_num
  rw [e]
  set C := h2Q3SCatS E.U
  have hX : E.W+E.W2 ≤ (E.U.L+4)*(16*E.W2) := by nlinarith
  have hA : E.NP*(E.W+E.W2) ≤ C*(E.U.L+4)*(16*E.W2) :=
    (Nat.mul_le_mul hN hX).trans (le_of_eq (by ring))
  have hB : 2*E.NP ≤ C*(E.U.L+4)*64 := by nlinarith
  have hW3 := Nat.mul_le_mul_right (E.U.L+3) hWW
  have hD : E.W*(E.U.L+3)+16*E.W2 ≤ 2*(E.U.L+4)*(16*E.W2) := by nlinarith
  have h3 : (C+2)*(E.U.L+4)*(64+16*E.W2) =
      C*(E.U.L+4)*64+C*(E.U.L+4)*(16*E.W2)+2*(E.U.L+4)*64+2*(E.U.L+4)*(16*E.W2) := by ring
  rw [h3]
  omega

/-- The outputs of the prefixes below `p`. -/
def Outs (μ : ℕ → ℤ) (r : Set ℤ) (p : ℕ) : Prop :=
  ∀ q (hq : q < E.NP), q < p →
    Seg μ (E.o+2*q) [((E.cur q : ℕ) : ℤ), ((E.smp ⟨q, hq⟩).length : ℤ)] ∧
    Seg μ (E.cur q) ((E.smp ⟨q, hq⟩).map h2Q3SC) ∧
    oracleLightDenseSpan r (E.cur q) (E.smp ⟨q, hq⟩).length ∧ oracleLightDenseSpan r (E.o+2*q) 2

/-- Below `o` and above the unit-run cells the memory is `μ0`. -/
def Fix (μ0 μ : ℕ → ℤ) : Prop := ∀ z, (z < E.o ∨ E.o+h2Q3SCellsU E.U ≤ z) → μ z = μ0 z

/-- The invariant before prefix `p`. -/
def PInv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (p : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  E.Regs σ.loc ∧ σ.loc 9 = (E.cur p : ℤ) ∧ E.Fix μ0 σ.mem ∧ r0 ⊆ r ∧
    H2Q3SWiAt E.U E.Ac σ.mem r E.wi ∧ E.Outs σ.mem r p

/-- The static facts and the callees. -/
structure Env (c4 c5 c6 : ℕ) (lim : Limits) (P : Program) (A : H2Q3SAddr) (d : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  dep : d+4 ≤ lim.depth
  word : ((h2Q3SUnitWord E.U.n E.U.L : ℕ) : ℤ) ≤ lim.word
  ctx : H2Q3SCtxAt E.U E.Ac E.ρ μ0 r0 E.u E.top
  bnd : H2Q3SBnd E.U E.Ac E.ρ
  top : E.top ≤ E.o
  space : E.o+h2Q3SCellsU E.U ≤ lim.space
  sets : H2Q3SSetsSpec c4 A P
  greedy : H2Q3SGreedySpec c5 A P
  complete : H2Q3SCompleteSpec c6 A P

end H2q3s7E

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the reversed copy of the accepted array
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `out[cur+i] := acc[len-1-i]` for `i < len`: the reversed array lands in order. -/
theorem h2q3s7_copy_loop {σ : State} {r : Set ℤ} {cur accP : ℕ} {l : List ℤ} (hS : Std lim)
    (h9 : σ.loc 9 = (cur : ℤ)) (h11 : σ.loc 11 = (accP : ℤ)) (h12 : σ.loc 12 = (l.length : ℤ))
    (hseg : Seg σ.mem accP l.reverse) (hspan : oracleLightDenseSpan r accP l.length)
    (hdis : cur+l.length ≤ accP) (hsp : accP+l.length ≤ lim.space) :
    IEnds lim P d (Stmt.for 13 (v 12) h2q3s7Copy) σ r (20*l.length+6) fun σ' r' =>
      (∀ y, y ≠ 13 → σ'.loc y = σ.loc y) ∧
      (∀ z, (z < cur ∨ cur+l.length ≤ z) → σ'.mem z = σ.mem z) ∧ Seg σ'.mem cur l ∧
      r ⊆ r' ∧ oracleLightDenseSpan r' cur l.length := by
  have hw := hS.space_le
  refine IEnds.for (fun i σ' r' => (∀ y, y ≠ 13 → σ'.loc y = σ.loc y) ∧
      (∀ z, (z < cur ∨ cur+i ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ t (ht : t < i) (htl : t < l.length), σ'.mem (cur+t) = l[t]) ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' cur i) l.length 12
    ⟨fun y hy => by simp [Function.update_apply, hy], fun z _ => rfl, fun t ht => absurd ht (by omega),
      le_rfl, fun i h1 h2 => absurd h2 (by push_cast; omega)⟩ ?_ ?_ ?_ (by push_cast; omega)
    (by simp only [Expr.cost]; omega)
  · rintro i σ' r' hi h13 ⟨yo, mo, mi, hr, hsp'⟩
    have hmem : σ'.mem (accP+(l.length-i-1)) = l[i] := by
      rw [mo _ (Or.inr (by omega)), hseg (l.length-i-1) (by simp; omega), List.getElem_reverse]
      congr 1; omega
    unfold h2q3s7Copy
    refine IEnds.storeL (b := cur+i) (IPR.addN (IPR.var (by rw [yo 9 (by decide)]; exact h9))
      (IPR.var h13) (by push_cast; omega))
      (IPR.load (z := accP+(l.length-i-1)) (w := l[i]) (IPR.addN
        (IPR.var (by rw [yo 11 (by decide)]; exact h11))
        (IPR.subN (IPR.subN (IPR.var (by rw [yo 12 (by decide)]; exact h12)) (IPR.var h13)
          (by omega) (by push_cast; omega)) (IPR.const (n := 1) (by push_cast; omega)) (by omega)
          (by push_cast; omega)) (by push_cast; omega)) (by omega) hmem
        (hr (H2q3s5E.span_get hspan (by omega) (by omega))))
      (by omega) (by simp only [Expr.cost]; omega) fun σ'' s1 s2 s3 =>
        ⟨by rw [s1]; exact h13, fun y hy => ?_, fun z hz => ?_, fun t ht htl => ?_,
          hr.trans (Set.subset_insert _ _), fun t h1 h2 => ?_⟩
    · simp only [Function.update_apply, hy, if_false]; rw [s1, yo y hy]
    · rw [s3 z (by omega)]; exact mo z (by omega)
    · by_cases hti : t = i
      · subst hti; exact s2
      · rw [s3 _ (by omega)]; exact mi t (by omega) htl
    · by_cases hti : t = (i : ℤ)
      · subst hti; push_cast; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsp' t h1 (by push_cast at h2 ⊢; omega))
  · rintro σ' r' - ⟨yo, mo, mi, hr, hsp'⟩
    exact ⟨yo, mo, fun t ht => mi t ht ht, hr, hsp'⟩
  · rintro j σ' r' - - ⟨yo, -⟩
    exact IPR.var (by rw [yo 12 (by decide)]; exact h12)

end

end H2q3s5
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: one prefix (`sets`, `greedy`, `complete`, the reversed copy)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3s7_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z, wi ≤ z → z < wi+5^U.n*(U.L+3) → μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s5_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s5_seg_trans h1 fun i hi => hμ _ (by omega) ?_, h2q3s5_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

namespace H2q3s7E

variable (E : H2q3s7E)

/-- The clock of one prefix. -/
def tP (c4 c5 c6 : ℕ) : ℕ :=
  c4*((E.U.n+1)*(E.U.L+2)*125^E.U.n)+c5*((E.U.n+1)^2*(E.U.L+2)*625^E.U.n)+
    c6*((E.U.n+1)*(E.U.L+2)*125^E.U.n)+20*(E.W+E.W2)+100

theorem off_mono {q p : ℕ} (h : q ≤ p) : E.off q ≤ E.off p :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem cur_succ_le (p : ℕ) (hp : p < E.NP) : E.cur p+E.sl p ≤ E.wi := by
  have h1 := E.off_le p
  have h2 := E.sl_le p
  have h3 : (p+1)*(E.W+E.W2) ≤ E.NP*(E.W+E.W2) := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at h3
  show E.o+2*E.NP+E.off p+E.sl p ≤ E.o+2*E.NP+E.NP*(E.W+E.W2)
  omega

end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

/-- One prefix. -/
theorem h2q3s7_prefix_round {c4 c5 c6 : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env c4 c5 c6 lim P A d μ0 r0) {p : ℕ} (hp : p < E.NP) {σ : State} {r : Set ℤ}
    (h10 : σ.loc 10 = p) (hI : E.PInv μ0 r0 p σ r) :
    IEnds lim P d (h2q3s7Prefix A) σ r (E.tP c4 c5 c6) fun σ' r' =>
      σ'.loc 10 = p ∧ E.PInv μ0 r0 (p+1) σ' r' := by
  obtain ⟨hR, h9, hF, hr0, hWi, hO⟩ := hI
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have htop := hE.top
  have hWd := hE.word
  have hcs := E.cur_succ_le p hp
  have hWs := E.Ws_eq
  have hU : H2Q3SUnitLim E.U lim (d+1) 3 := ⟨hS, by have := hE.dep; omega, hWd⟩
  have hdep : d < lim.depth := by have := hE.dep; omega
  set pp : E.Ac.Pre := ⟨p, hp⟩ with hpp
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.o : ℤ) := hR.get 1 (by decide) rfl
  have r7' : σ.loc 7 = (E.wi : ℤ) := hR.get 7 (by decide) rfl
  have r8' : σ.loc 8 = (E.s : ℤ) := hR.get 8 (by decide) rfl
  have hC : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top :=
    h2q3s5_ctx_trans hE.ctx (fun z hz => hF z (Or.inl (by omega))) hr0
  have hwiS : E.wi+5^E.U.n*(E.U.L+3) ≤ E.s := le_rfl
  have hsS : E.s+h2Q3SWsCells E.U.n ≤ lim.space := by omega
  have hwi_def : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
  have hs_def : E.s = E.wi+E.W*(E.U.L+3) := rfl
  have htop' : E.top ≤ E.wi := by omega
  have hsl := E.sl_le p
  have hsle := E.sl_eq p hp
  unfold h2q3s7Prefix H2q3s7E.tP
  -- sets
  refine IEnds.callI (hE.sets lim (d+1) E.U E.Ac E.ρ σ.mem r E.u E.top E.wi E.s pp hU hC hE.bnd hWi
      htop' hwiS hsS)
    (.cons (IPR.var r0') (.cons (IPR.var r7') (.cons (IPR.var h10) (.cons (IPR.var r8') .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret1 μ1 r1 ⟨so1, hr1, hws1⟩ σ1 a1 o1 m1
  have hC1 := h2q3s5_ctx_trans hC (fun z hz => so1 z (Or.inl (by omega))) hr1
  have hWi1 := h2q3s5_wi_trans hWi (fun z hz => so1 z (Or.inl hz)) hr1
  -- greedy
  refine IEnds.callI (by rw [m1]; exact (hE.greedy lim (d+1) E.U E.Ac E.ρ μ1 r1 E.u E.top E.wi E.s pp hU
      hC1 hE.bnd hWi1 htop' hwiS hsS hws1))
    (.cons (IPR.var (by rw [o1 0 (by decide)]; exact r0'))
      (.cons (IPR.var (by rw [o1 7 (by decide)]; exact r7'))
      (.cons (IPR.var (by rw [o1 10 (by decide)]; exact h10))
      (.cons (IPR.var (by rw [o1 8 (by decide)]; exact r8')) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨so2, hr2, hws2⟩ σ2 a2 o2 m2
  have hC2 := h2q3s5_ctx_trans hC1 (fun z hz => so2 z (Or.inl (by omega))) hr2
  have hWi2 := h2q3s5_wi_trans hWi1 (fun z hz => so2 z (Or.inl hz)) hr2
  have hRl := h2q3s7_runFix_length (E.Ac.rateK E.ρ) (fixBits E.U) (E.Ac.coverList E.ρ pp)
    (E.Ac.capList E.ρ pp) [] (E.Ac.cands E.ρ pp)
  simp only [List.length_nil, zero_add] at hRl
  -- complete
  refine IEnds.callI (by rw [m2]; exact (hE.complete lim (d+1) E.U E.Ac E.ρ μ2 r2 E.u E.top E.wi E.s pp
      _ hU hC2 hE.bnd hWi2 htop' hwiS hsS hRl hws2))
    (.cons (IPR.var (by rw [o2 0 (by decide), o1 0 (by decide)]; exact r0'))
      (.cons (IPR.var (by rw [o2 7 (by decide), o1 7 (by decide)]; exact r7'))
      (.cons (IPR.var (by rw [o2 10 (by decide), o1 10 (by decide)]; exact h10))
      (.cons (IPR.var (by rw [o2 8 (by decide), o1 8 (by decide)]; exact r8')) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret3 μ3 r3 ⟨so3, hr3, accP, ha12, ha13, hsp14, hseg, hin⟩ σ3 a3 o3 m3
  have o13 : ∀ y, y ≠ 15 → σ3.loc y = σ.loc y := fun y hy => by
    rw [o3 y hy, o2 y hy, o1 y hy]
  have hμ3 : ∀ z, (z < E.s ∨ E.s+h2Q3SWsCells E.U.n ≤ z) → σ3.mem z = σ.mem z := fun z hz => by
    rw [m3, so3 z hz, so2 z hz, so1 z hz]
  have hr03 : r ⊆ r3 := (hr1.trans hr2).trans hr3
  -- accP, len
  have hlacc : (Greedy.complete (E.Ac.coverList E.ρ pp) (E.Ac.cands E.ρ pp)
      (Greedy.runFix (E.Ac.rateK E.ρ) (fixBits E.U) (E.Ac.coverList E.ρ pp) (E.Ac.capList E.ρ pp) []
        (E.Ac.cands E.ρ pp))).reverse.length = E.sl p := by
    rw [List.length_reverse, hsle]; rfl
  refine IEnds.setI (IPR.load (z := E.s+12) (w := (accP : ℤ)) (IPR.addN
      (IPR.var (by rw [o13 8 (by decide)]; exact r8')) (IPR.const (n := 12) (by push_cast; omega))
      (by push_cast; omega)) (by omega) (by rw [m3]; exact ha12)
      (H2q3s5E.span_get (l := 14) hsp14 (by omega) (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.setI (IPR.load (z := E.s+13) (w := ((E.sl p : ℕ) : ℤ)) (IPR.addN
      (IPR.var (by rw [o4 8 (by decide), o13 8 (by decide)]; exact r8'))
      (IPR.const (n := 13) (by push_cast; omega)) (by push_cast; omega)) (by omega)
      (by rw [m4, m3, ha13, hlacc]) (H2q3s5E.span_get (l := 14) hsp14 (by omega) (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 a5 o5 m5 => ?_
  -- the copy
  have hin2 := hin.2.1
  have hin1 := hin.1
  have hlenl : ((E.smp pp).map h2Q3SC).length = E.sl p := by rw [List.length_map, hsle]
  rw [hlacc] at hin2
  refine IEnds.thenI (20*((E.smp pp).map h2Q3SC).length+6) (h2q3s7_copy_loop hS
      (by rw [o5 9 (by decide), o4 9 (by decide), o13 9 (by decide)]; exact h9)
      (by rw [o5 11 (by decide)]; exact a4) (by rw [a5, hlenl])
      (by rw [m5, m4, m3, ← List.map_reverse]; exact hseg)
      (by have := hin.2.2; rw [hlacc] at this; rw [hlenl]; exact h2q3s5_span_mono this le_rfl)
      (by rw [hlenl]; omega) (by rw [hlenl]; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; rw [hlenl]; omega) ?_
  rintro σ6 r6 ⟨y6, mo6, seg6, hr6, sp6⟩
  rw [hlenl] at mo6 sp6
  have l6 : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 15 → σ6.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
    rw [y6 y h3, o5 y h2, o4 y h1, o13 y h4]
  have q1 : σ6.loc 1 = (E.o : ℤ) := by
    rw [l6 1 (by decide) (by decide) (by decide) (by decide)]; exact r1'
  have q10 : σ6.loc 10 = (p : ℤ) := by
    rw [l6 10 (by decide) (by decide) (by decide) (by decide)]; exact h10
  have q9 : σ6.loc 9 = (E.cur p : ℤ) := by
    rw [l6 9 (by decide) (by decide) (by decide) (by decide)]; exact h9
  have q12 : σ6.loc 12 = (E.sl p : ℤ) := by rw [y6 12 (by decide), a5]
  -- the base entry
  refine IEnds.storeI (b := E.o+2*p) (IPR.addN (IPR.var q1)
      (IPR.mulN (IPR.const (n := 2) (by push_cast; omega)) (IPR.var q10) (by push_cast; omega))
      (by push_cast; omega))
      (IPR.var q9) (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ7 s71 s72 s73 => ?_
  have q1' : σ7.loc 1 = (E.o : ℤ) := by rw [s71]; exact q1
  have q10' : σ7.loc 10 = (p : ℤ) := by rw [s71]; exact q10
  have q12' : σ7.loc 12 = (E.sl p : ℤ) := by rw [s71]; exact q12
  refine IEnds.storeI (b := E.o+2*p+1) (IPR.addN (IPR.addN (IPR.var q1')
      (IPR.mulN (IPR.const (n := 2) (by push_cast; omega)) (IPR.var q10')
        (by push_cast; omega)) (by push_cast; omega)) (IPR.const (n := 1) (by push_cast; omega))
        (by push_cast; omega))
      (IPR.var q12') (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      fun σ8 s81 s82 s83 => ?_
  have q9'' : σ8.loc 9 = (E.cur p : ℤ) := by rw [s81, s71]; exact q9
  have q12'' : σ8.loc 12 = (E.sl p : ℤ) := by rw [s81]; exact q12'
  have hcw : E.cur p + E.sl p ≤ lim.space := by
    have : E.wi ≤ E.s := Nat.le_add_right _ _
    omega
  refine IEnds.setL (IPR.addN (IPR.var q9'') (IPR.var q12'')
      (by have h' : ((E.cur p + E.sl p : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hcw
          push_cast at h' ⊢; omega))
      (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σf f1 f2 f3 => ?_
  have lf : ∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 15 → σf.loc y = σ.loc y :=
    fun y h0 h1 h2 h3 h4 => by rw [f2 y h0, s81, s71, l6 y h1 h2 h3 h4]
  have hμf : ∀ z, z ≠ E.o+2*p → z ≠ E.o+2*p+1 → σf.mem z = σ6.mem z := fun z h1 h2 => by
    rw [f3, s83 z h2, s73 z h1]
  have hμ6 : ∀ z, (z < E.cur p ∨ E.cur p+E.sl p ≤ z) → σ6.mem z = σ3.mem z := fun z hz => by
    rw [mo6 z hz, m5, m4]
  have hcur : E.o+2*E.NP ≤ E.cur p := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off p; omega
  refine ⟨by rw [lf 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10,
    fun y hy => by rw [lf y (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hR y hy,
    by rw [f1]; push_cast [E.off_succ]; omega, fun z hz => ?_,
    hr0.trans (hr03.trans (hr6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))),
    h2q3s7_wi_trans hWi (fun z h1 h2 => ?_) (hr03.trans (hr6.trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))), fun q hq hqp => ?_⟩
  · rw [hμf z (by omega) (by omega), hμ6 z (by omega), hμ3 z (by omega)]; exact hF z hz
  · rw [hμf z (by omega) (by omega), hμ6 z (by omega), hμ3 z (Or.inl (by omega))]
  · have hrf : r ⊆ insert ((E.o+2*p+1 : ℕ) : ℤ) (insert ((E.o+2*p : ℕ) : ℤ) r6) := hr03.trans (hr6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    have hslq := E.sl_eq q hq
    have hcq : E.o+2*E.NP ≤ E.cur q := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off q; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with hlt | heq
    · obtain ⟨b1, b2, b3, b4⟩ := hO q hq hlt
      have hoff : E.cur q + E.sl q ≤ E.cur p := by
        have := E.off_mono (show q+1 ≤ p by omega)
        rw [E.off_succ] at this
        show E.o+2*E.NP+E.off q+E.sl q ≤ E.o+2*E.NP+E.off p; omega
      have hfr : ∀ z, z < E.cur p → z ≠ E.o+2*p → z ≠ E.o+2*p+1 → σf.mem z = σ.mem z :=
        fun z h1 h2 h3 => by rw [hμf z h2 h3, hμ6 z (Or.inl h1), hμ3 z (Or.inl (by omega))]
      refine ⟨fun i hi => ?_, fun i hi => ?_, h2q3s5_span_mono b3 hrf, h2q3s5_span_mono b4 hrf⟩
      · simp only [List.length_cons, List.length_nil] at hi
        rw [hfr _ (by omega) (by omega) (by omega)]; exact b1 i (by simpa using hi)
      · rw [List.length_map] at hi
        rw [hfr _ (by omega) (by omega) (by omega)]; exact b2 i (by simpa using hi)
    · subst heq
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getElem_cons_zero, add_zero]; rw [f3, s83 _ (by omega)]; exact s72
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [f3, s82, hslq]
      · rw [hμf _ (by omega) (by omega)]; exact seg6 i hi
      · rw [← hslq]; exact h2q3s5_span_mono sp6 ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
      · intro t h1 h2
        rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h <;> simp

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the loop over the prefixes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

theorem PInv_upd {E : H2q3s7E} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {p : ℕ} {σ : State} {r : Set ℤ}
    (h : E.PInv μ0 r0 p σ r) (z : ℤ) :
    E.PInv μ0 r0 p { σ with loc := Function.update σ.loc 10 z } r := by
  obtain ⟨hR, h9, hF, hr0, hWi, hO⟩ := h
  exact ⟨fun y hy => by rw [H2q3s5.upd_lt y (by omega)]; exact hR y hy,
    by rw [H2q3s5.upd_lt 9 (by decide)]; exact h9, hF, hr0, hWi, hO⟩

end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

/-- All prefixes. -/
theorem h2q3s7_prefix_loop {c4 c5 c6 : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env c4 c5 c6 lim P A d μ0 r0) {σ : State} {r : Set ℤ} (hI : E.PInv μ0 r0 0 σ r) :
    IEnds lim P d (Stmt.for 10 (v 4) (h2q3s7Prefix A)) σ r (E.NP*(E.tP c4 c5 c6+8)+6)
      fun σ' r' => E.PInv μ0 r0 E.NP σ' r' := by
  have hS := hE.std
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have hNP : E.NP ≤ E.wi := by
    have : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
    omega
  have hws : E.wi ≤ E.s := Nat.le_add_right _ _
  refine IEnds.for (fun j σ' r' => E.PInv μ0 r0 j σ' r') E.NP (E.tP c4 c5 c6)
    (H2q3s7E.PInv_upd hI 0) ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · intro j σ' r' hj h10 hI'
    exact (h2q3s7_prefix_round hE hj h10 hI').mono le_rfl
      fun σ'' r'' ⟨a, b⟩ => ⟨a, H2q3s7E.PInv_upd b _⟩
  · rintro σ' r' - h
    exact h
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var (hR'.get 4 (by decide) rfl)
  · have : E.NP ≤ lim.space := by
      have h1 : E.s+h2Q3SWsCells E.U.n ≤ lim.space := le_trans hlay hspace
      omega
    exact le_trans (Nat.cast_le.mpr this) hsp

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the procedure body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

variable (E : H2q3s7E)

/-- The clock of the body. -/
def tB (c2 c4 c5 c6 : ℕ) : ℕ :=
  12*E.U.n+c2*(5^E.U.n*((E.U.catalog E.U.L).length+(E.U.catalog E.Ac.j).length+1)*(E.U.n+1)*(E.U.L+2))+
    E.NP*(E.tP c4 c5 c6+8)+200

theorem off_zero : E.off 0 = 0 := by simp [off]

end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

theorem h2q3s7_body {c2 c4 c5 c6 : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hWiS : H2Q3SWiSpec c2 A P) (hE : E.Env c4 c5 c6 lim P A d μ r) :
    IEnds lim P d (h2q3s7Body A) ⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ r (E.tB c2 c4 c5 c6)
      fun σ' r' => σ'.loc 0 = (E.cur E.NP : ℤ) ∧ E.Fix μ σ'.mem ∧ r ⊆ r' ∧
        E.Outs σ'.mem r' E.NP := by
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have htop := hE.top
  have hWd := hE.word
  have hWs := E.Ws_eq
  have hW1 := E.W_pos
  have hwi_def : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
  have hs_def : E.s = E.wi+E.W*(E.U.L+3) := rfl
  have hW2 : E.W2 = E.W*E.W := rfl
  have hWW : E.W ≤ E.W*(E.U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
  have hLW : E.U.L+3 ≤ E.W*(E.U.L+3) := Nat.le_mul_of_pos_left _ hW1
  have hnW : E.U.n < E.W := Nat.lt_pow_self (by norm_num)
  have hsS : E.s+16+16*E.W2 ≤ lim.space := by omega
  have cw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hsp
  have hdep : d < lim.depth := by have := hE.dep; omega
  -- the context words
  obtain ⟨catJ, catL, sU, iU, -⟩ := id hE.ctx
  have hcw : 11 ≤ h2Q3SCtxW E.U.L := by unfold h2Q3SCtxW; omega
  have hlen := h2q3s5_ctxWords_length E.U E.Ac E.ρ catJ catL (E.Ac.rateK E.ρ) (E.Ac.tK E.ρ)
    (E.Ac.tR E.ρ)
  have g0 := sU 0 (by rw [hlen]; omega)
  have g2 := sU 2 (by rw [hlen]; omega)
  have g5 := sU 5 (by rw [hlen]; omega)
  simp only [h2Q3SCtxWords, List.append_assoc, List.cons_append, List.getElem_cons_succ,
    List.getElem_cons_zero, add_zero] at g0 g2 g5
  have huT : E.u+h2Q3SCtxW E.U.L ≤ E.top := iU.2.1
  have hul : ∀ i, i < 11 → ((E.u+i : ℕ) : ℤ) ∈ r := fun i hi =>
    H2q3s5E.span_get iU.2.2 (by omega) (by omega)
  have l0 : (⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ : State).loc 0 = (E.u : ℤ) := rfl
  have l1 : (⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ : State).loc 1 = (E.o : ℤ) := rfl
  unfold h2q3s7Body H2q3s7E.tB
  -- n, L, NP
  refine IEnds.setI (IPR.load (z := E.u) (IPR.var l0) (by omega) g0 (by simpa using hul 0 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  have b0 : σ1.loc 0 = (E.u : ℤ) := by rw [o1 0 (by decide)]; rfl
  have b1 : σ1.loc 1 = (E.o : ℤ) := by rw [o1 1 (by decide)]; rfl
  refine IEnds.setI (IPR.load (z := E.u+2) (w := (E.U.L : ℤ)) (IPR.addN (IPR.var b0) (IPR.const (n := 2)
      (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m1]; exact g2) (hul 2 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  refine IEnds.setI (IPR.load (z := E.u+5) (w := (E.NP : ℤ)) (IPR.addN (IPR.var (by rw [o2 0 (by decide)]; exact b0))
      (IPR.const (n := 5) (by push_cast; omega)) (by push_cast; omega)) (by omega)
      (by rw [m2, m1]; exact g5) (hul 5 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 a3 o3 m3 => ?_
  have c0 : σ3.loc 0 = (E.u : ℤ) := by rw [o3 0 (by decide), o2 0 (by decide)]; exact b0
  have c1 : σ3.loc 1 = (E.o : ℤ) := by rw [o3 1 (by decide), o2 1 (by decide)]; exact b1
  have c2' : σ3.loc 2 = (E.U.n : ℤ) := by rw [o3 2 (by decide), o2 2 (by decide)]; exact a1
  have c3 : σ3.loc 3 = (E.U.L : ℤ) := by rw [o3 3 (by decide)]; exact a2
  have c4' : σ3.loc 4 = (E.NP : ℤ) := a3
  have cm : σ3.mem = μ := by rw [m3, m2, m1]
  -- W = 5^n
  have hnS : E.U.n ≤ lim.space := by omega
  refine IEnds.setI (z := ((1 : ℕ) : ℤ)) (IPR.const (by push_cast; omega))
    (by simp only [Expr.cost]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.thenI (12*E.U.n+6) (mul_loop (x := 5) (h := 2) (by decide) (by decide) (by decide)
      (by rw [o4 2 (by decide)]; exact c2') a4 (by norm_num)
      (by rw [one_mul]; exact le_trans (Nat.cast_le.mpr (show E.W ≤ lim.space by omega)) hsp)
      (by push_cast; omega) (le_trans (Nat.cast_le.mpr hnS) hsp))
    (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨a5, o5, m5, hr5⟩
  subst r5
  have e5 : σ5.loc 5 = (E.W : ℤ) := by rw [a5, one_mul]; rfl
  have o45 : ∀ y, y ≠ 5 → y ≠ 29 → σ5.loc y = σ3.loc y := fun y h1 h2 => by
    rw [o5 y h1 h2, o4 y h1]
  have d0 : σ5.loc 0 = (E.u : ℤ) := by rw [o45 0 (by decide) (by decide)]; exact c0
  have d1 : σ5.loc 1 = (E.o : ℤ) := by rw [o45 1 (by decide) (by decide)]; exact c1
  have d3 : σ5.loc 3 = (E.U.L : ℤ) := by rw [o45 3 (by decide) (by decide)]; exact c3
  have d4 : σ5.loc 4 = (E.NP : ℤ) := by rw [o45 4 (by decide) (by decide)]; exact c4'
  have dm : σ5.mem = μ := by rw [m5, m4, cm]
  -- W2, wi, s
  refine IEnds.setI (IPR.mulN (IPR.var e5) (IPR.var e5)
      (cw _ (by rw [← hW2]; omega)))
    (by simp only [Expr.cost]; omega) fun σ6 a6 o6 m6 => ?_
  have e6 : σ6.loc 6 = (E.W2 : ℤ) := a6
  have e65 : σ6.loc 5 = (E.W : ℤ) := by rw [o6 5 (by decide)]; exact e5
  have hNPW : E.NP*(E.W+E.W2) ≤ E.wi := by omega
  have hWW2 : E.W ≤ E.W2 := by rw [hW2]; exact Nat.le_mul_of_pos_left _ hW1
  refine IEnds.setI (IPR.addN (IPR.addN (IPR.var (by rw [o6 1 (by decide)]; exact d1))
      (IPR.mulN (IPR.const (n := 2) (cw _ (by omega))) (IPR.var (by rw [o6 4 (by decide)]; exact d4))
        (cw _ (by omega))) (cw _ (by omega)))
      (IPR.mulN (IPR.var (by rw [o6 4 (by decide)]; exact d4)) (IPR.addN (IPR.var e65) (IPR.var e6)
        (cw _ (by omega))) (cw _ (by omega))) (cw _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 a7 o7 m7 => ?_
  have e7 : σ7.loc 7 = (E.wi : ℤ) := a7
  refine IEnds.setI (IPR.addN (IPR.var e7) (IPR.mulN (IPR.var (by rw [o7 5 (by decide)]; exact e65))
      (IPR.addN (IPR.var (by rw [o7 3 (by decide), o6 3 (by decide)]; exact d3))
        (IPR.const (n := 3) (cw _ (by omega))) (cw _ (by omega))) (cw _ (by omega)))
      (cw _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ8 a8 o8 m8 => ?_
  have e8 : σ8.loc 8 = (E.s : ℤ) := a8
  have o58 : ∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → σ8.loc y = σ5.loc y := fun y h6 h7 h8 => by
    rw [o8 y h8, o7 y h7, o6 y h6]
  have f0 : σ8.loc 0 = (E.u : ℤ) := by rw [o58 0 (by decide) (by decide) (by decide)]; exact d0
  have f7 : σ8.loc 7 = (E.wi : ℤ) := by rw [o8 7 (by decide)]; exact e7
  have fm : σ8.mem = μ := by rw [m8, m7, m6, dm]
  -- the word table
  have hU : H2Q3SUnitLim E.U lim (d+1) 3 := ⟨hS, by have := hE.dep; omega, hWd⟩
  refine IEnds.callI (by rw [fm]; exact (hWiS lim (d+1) E.U E.Ac E.ρ μ r E.u E.top E.wi hU hE.ctx hE.bnd
      (by omega) (by show E.wi+E.W*(E.U.L+3) ≤ lim.space; omega)))
    (.cons (IPR.var f0) (.cons (IPR.var f7) .nil)) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret9 μ9 r9 ⟨so9, hr9, hWi9⟩ σ9 a9 o9 m9
  have o89 : ∀ y, y ≠ 15 → σ9.loc y = σ8.loc y := o9
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o89 1 (by decide), o58 1 (by decide) (by decide) (by decide)]; exact d1))
      (IPR.mulN (IPR.const (n := 2) (cw _ (by omega)))
        (IPR.var (by rw [o89 4 (by decide), o58 4 (by decide) (by decide) (by decide)]; exact d4))
        (cw _ (by omega))) (cw _ (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ10 a10 o10 m10 => ?_
  have hI : E.PInv μ r 0 σ10 r9 := by
    refine ⟨fun y hy => ?_, by rw [a10]; congr 1, fun z hz => ?_, hr9, by rw [m10, m9]; exact hWi9,
      fun q _ hq => absurd hq (Nat.not_lt_zero _)⟩
    · have ne9 : y ≠ 9 := by omega
      rw [o10 y ne9]
      interval_cases y
      · rw [o89 0 (by decide)]; exact f0
      · rw [o89 1 (by decide), o58 1 (by decide) (by decide) (by decide)]; exact d1
      · rw [o89 2 (by decide), o58 2 (by decide) (by decide) (by decide),
          o45 2 (by decide) (by decide)]; exact c2'
      · rw [o89 3 (by decide), o58 3 (by decide) (by decide) (by decide)]; exact d3
      · rw [o89 4 (by decide), o58 4 (by decide) (by decide) (by decide)]; exact d4
      · rw [o89 5 (by decide), o8 5 (by decide), o7 5 (by decide)]; exact e65
      · rw [o89 6 (by decide), o8 6 (by decide), o7 6 (by decide)]; exact e6
      · rw [o89 7 (by decide)]; exact f7
      · rw [o89 8 (by decide)]; exact e8
    · have hzo : Outside E.wi (5^E.U.n*(E.U.L+3)) z := by
        have e : 5^E.U.n*(E.U.L+3) = E.W*(E.U.L+3) := rfl
        unfold Outside; rw [e]; omega
      rw [m10, m9, so9 z hzo]
  -- the prefixes
  refine IEnds.thenI (E.NP*(E.tP c4 c5 c6+8)+6) (h2q3s7_prefix_loop hE hI)
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ11 r11 ⟨hR11, h911, hF11, hr11, -, hO11⟩
  refine IEnds.setL (IPR.var h911) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ12 a12 o12 m12 => ?_
  exact ⟨a12, by rw [m12]; exact hF11, hr11, by rw [m12]; exact hO11⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the clock bound (pure arithmetic)
-/

namespace APSPResearch
namespace Frontier

theorem h2q3s7_b_total (c2 c4 c5 c6 n L C NPj NPl a : ℕ) (ha : 1 ≤ a) (hj : NPj ≤ C)
    (hl : NPl ≤ C) :
    12*n+c2*(a*(NPl+NPj+1)*(n+1)*(L+2))+
      NPj*(c4*((n+1)*(L+2)*a^3)+c5*((n+1)^2*(L+2)*a^4)+c6*((n+1)*(L+2)*a^3)+20*(a+a*a)+100+8)+
      200 ≤ (2*c2+c4+c5+c6+400)*((C+1)*(n+1)^2*(L+2)*a^4) := by
  set N := n+1 with hN
  set M := L+2 with hM
  set Z := (C+1)*N^2*M*a^4 with hZ
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have ha3 : a ≤ a^3 := by
    calc a = a^1 := (pow_one a).symm
      _ ≤ a^3 := Nat.pow_le_pow_right ha (by norm_num)
  have ha34 : a^3 ≤ a^4 := Nat.pow_le_pow_right ha (by norm_num)
  have haa : a*a ≤ a^4 := by
    calc a*a = a^2 := (sq a).symm
      _ ≤ a^4 := Nat.pow_le_pow_right ha (by norm_num)
  have hNN : N ≤ N^2 := by nlinarith
  have hN2 : 1 ≤ N^2 := le_trans hN1 hNN
  have ha4 : 1 ≤ a^4 := Nat.one_le_pow _ _ (by omega)
  have hZ1 : N^2*M*a^4 ≤ Z := by
    rw [hZ, mul_assoc, mul_assoc, mul_assoc]; nlinarith
  have hNMa : 1 ≤ N^2*M*a^4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hN2 hM1) ha4
    simpa using this
  have h1 : 12*n+200 ≤ 212*Z := by
    have : n+1 ≤ Z := by
      calc n+1 = N := rfl
        _ ≤ N^2 := hNN
        _ ≤ N^2*M*a^4 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left (N^2) hM1) ha4
          simpa using this
        _ ≤ Z := hZ1
    omega
  have h2 : a*(NPl+NPj+1)*N*M ≤ 2*Z := by
    have e1 : NPl+NPj+1 ≤ 2*(C+1) := by omega
    calc a*(NPl+NPj+1)*N*M ≤ a^4*(2*(C+1))*N^2*M := by gcongr; exact le_trans ha3 ha34
      _ = 2*Z := by rw [hZ]; ring
  have h3 : NPj*(N*M*a^3) ≤ Z := by
    calc NPj*(N*M*a^3) ≤ (C+1)*(N^2*M*a^4) := by gcongr; omega
      _ = Z := by rw [hZ]; ring
  have h4 : NPj*(N^2*M*a^4) ≤ Z := by
    calc NPj*(N^2*M*a^4) ≤ (C+1)*(N^2*M*a^4) := by gcongr; omega
      _ = Z := by rw [hZ]; ring
  have h5 : NPj*(20*(a+a*a)+108) ≤ 148*Z := by
    have e : 20*(a+a*a)+108 ≤ 148*a^4 := by nlinarith
    calc NPj*(20*(a+a*a)+108) ≤ (C+1)*(148*a^4) := by gcongr; omega
      _ ≤ (C+1)*(148*(N^2*M*a^4)) := by
          gcongr
          have := Nat.mul_le_mul_right (a^4) (Nat.mul_le_mul hN2 hM1)
          simpa using this
      _ = 148*((C+1)*N^2*M*a^4) := by ring
  have e : 12*n+c2*(a*(NPl+NPj+1)*N*M)+
      NPj*(c4*(N*M*a^3)+c5*(N^2*M*a^4)+c6*(N*M*a^3)+20*(a+a*a)+100+8)+200 =
      (12*n+200)+c2*(a*(NPl+NPj+1)*N*M)+c4*(NPj*(N*M*a^3))+c5*(NPj*(N^2*M*a^4))+
        c6*(NPj*(N*M*a^3))+NPj*(20*(a+a*a)+108) := by ring
  rw [e]
  have k2 := Nat.mul_le_mul_left c2 h2
  have k3 := Nat.mul_le_mul_left c4 h3
  have k4 := Nat.mul_le_mul_left c5 h4
  have k6 := Nat.mul_le_mul_left c6 h3
  have e2 : (2*c2+c4+c5+c6+400)*Z = c2*(2*Z)+c4*Z+c5*Z+c6*Z+400*Z := by ring
  rw [e2]
  omega

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7bPart` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b (`unitRun`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

variable (E : H2q3s7E)

theorem catL_le : (E.U.catalog E.U.L).length ≤ h2Q3SCatS E.U :=
  Finset.single_le_sum (f := fun t => (E.U.catalog t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem tB_le (c2 c4 c5 c6 : ℕ) :
    E.tB c2 c4 c5 c6 ≤ (2*c2+c4+c5+c6+400)*h2Q3SUW E.U := by
  have h := h2q3s7_b_total c2 c4 c5 c6 E.U.n E.U.L (h2Q3SCatS E.U) E.NP
    (E.U.catalog E.U.L).length (5^E.U.n) (Nat.one_le_pow _ _ (by norm_num)) E.NP_le E.catL_le
  have e3 : (125:ℕ)^E.U.n = (5^E.U.n)^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e4 : (625:ℕ)^E.U.n = (5^E.U.n)^4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  unfold tB tP h2Q3SUW
  rw [e3, e4]
  exact h

theorem cur_mono {q p : ℕ} (h : q ≤ p) : E.cur q ≤ E.cur p := by
  have := E.off_mono h
  show E.o+2*E.NP+E.off q ≤ E.o+2*E.NP+E.off p; omega

theorem cur_NP_le : E.cur E.NP ≤ E.wi := by
  have := E.off_le E.NP
  show E.o+2*E.NP+E.off E.NP ≤ E.o+2*E.NP+E.NP*(E.W+E.W2); omega

end H2q3s7E

namespace H2q3s5

/-- The output facts from the body's postcondition. -/
theorem h2q3s7_out {E : H2q3s7E} {μ : ℕ → ℤ} {r : Set ℤ} {σ' : State} {r' : Set ℤ}
    (h0 : σ'.loc 0 = (E.cur E.NP : ℤ)) (hF : E.Fix μ σ'.mem) (hr : r ⊆ r')
    (hO : E.Outs σ'.mem r' E.NP) :
    ∃ o' : ℕ, σ'.loc 0 = (o' : ℤ) ∧ o' ≤ E.o+h2Q3SCellsU E.U ∧
      SameOutside μ σ'.mem E.o (h2Q3SCellsU E.U) ∧ r ⊆ r' ∧
      H2Q3SOutAt E.Ac (E.Ac.smpFix E.ρ) σ'.mem r' E.o o' := by
  have hlay := E.layout
  have hcN := E.cur_NP_le
  have hws : E.wi ≤ E.s := Nat.le_add_right _ _
  have hWs := E.Ws_eq
  have hc0 : E.o+2*E.NP ≤ E.cur 0 := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off 0; omega
  have hcm := E.cur_mono (Nat.zero_le E.NP)
  have hNPe : (E.U.catalog E.Ac.j).length = E.NP := rfl
  refine ⟨E.cur E.NP, h0, by omega, fun z hz => hF z hz, hr, ⟨by omega, ?_, fun p => ?_⟩⟩
  · intro t h1 h2
    have hq : t.toNat/2 < E.NP := by omega
    have := (hO (t.toNat/2) hq hq).2.2.2 (t - 2*((t.toNat/2 : ℕ) : ℤ)) (by omega) (by omega)
    convert this using 1
    push_cast; ring
  · obtain ⟨b1, b2, b3, b4⟩ := hO p.val p.isLt p.isLt
    have hsl := E.sl_eq p.val p.isLt
    have hsucc : E.cur p.val+E.sl p.val ≤ E.cur E.NP := by
      have := E.cur_mono (show p.val+1 ≤ E.NP from p.isLt)
      have e := E.off_succ p.val
      show E.o+2*E.NP+E.off p.val+E.sl p.val ≤ E.o+2*E.NP+E.off E.NP
      change E.o+2*E.NP+E.off (p.val+1) ≤ E.o+2*E.NP+E.off E.NP at this
      omega
    have hcp := E.cur_mono (Nat.zero_le p.val)
    exact ⟨E.cur p.val, b1, b2, by omega, by rw [← hsl]; omega, b3⟩

/-- The specification from the callee specifications. -/
theorem h2q3s7_spec {c2 c4 c5 c6 : ℕ} {A : H2Q3SAddr} {P : Program}
    (hP0 : P[A.unitRun]? = some (h2q3s7Body A)) (hWiS : H2Q3SWiSpec c2 A P)
    (hSets : H2Q3SSetsSpec c4 A P) (hGr : H2Q3SGreedySpec c5 A P)
    (hCo : H2Q3SCompleteSpec c6 A P) :
    H2Q3SUnitRunSpec (2*c2+c4+c5+c6+400) A P := by
  intro lim d U Ac ρ μ r u top o hU hC hBnd htop hsp
  have hE : H2q3s7E.Env ⟨U, Ac, ρ, u, top, o⟩ c4 c5 c6 lim P A d μ r :=
    { std := hU.1, dep := hU.2.1, word := hU.2.2, ctx := hC, bnd := hBnd, top := htop,
      space := hsp, sets := hSets, greedy := hGr, complete := hCo }
  exact ⟨_, hP0, ((h2q3s7_body hWiS hE).mono (H2q3s7E.tB_le _ c2 c4 c5 c6)
    fun σ' r' ⟨h0, hF, hr, hO⟩ => h2q3s7_out h0 hF hr hO)⟩

end H2q3s5

/-- The part: the unit-run body. -/
def h2q3s7Part (c2 c4 c5 c6 : ℕ) : H2Q3SPart 1 (fun A _ => A.unitRun)
    (fun A P => H2Q3SWiSpec c2 A P ∧ H2Q3SSetsSpec c4 A P ∧ H2Q3SGreedySpec c5 A P ∧
      H2Q3SCompleteSpec c6 A P) (H2Q3SUnitRunSpec (2*c2+c4+c5+c6+400)) where
  lib := fun A => [h2q3s7Body A]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst ⟨hWiS, hSets, hGr, hCo⟩
    have hA : A.unitRun = base := by simpa using hown 0
    have hP0 : P[A.unitRun]? = some (h2q3s7Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact H2q3s5.h2q3s7_spec hP0 hWiS hSets hGr hCo

/-- (P7b, M) One unit: word table, prefixes, outputs. -/
theorem h2Q3S_p7b_unitRun_done : type_of% @h2Q3S_p7b_unitRun :=
  fun c2 c4 c5 c6 => ⟨2*c2+c4+c5+c6+400, ⟨h2q3s7Part c2 c4 c5 c6⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p7b_unitRun_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aMenu` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the menu table compiled from the certificate

`menu(a, i, mode, t, L)` returns, for the menu action `(a, i)`: `min depth L` (`mode = 0`), or
the clipped numerator `num.toNat` (`mode = 1`) / denominator (`mode = 2`) of owner rate `t`
(rate `0 = 0/1` past the end). The table is a chain of zero tests with decrements, and the depth is
unrolled in unary, so the only constants are `0`, `1` and the owner numerators and denominators
(below `h2Q3SOwnW`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- `if x = 0 then body l[0] else x -= 1; if x = 0 then body l[1] … else dflt`. -/
def h2q3s7aChain {α : Type} (x : ℕ) (body : α → Stmt) (dflt : Stmt) : List α → Stmt
  | [] => dflt
  | a :: l => .ite (.eq (v x) (k 0)) (body a) (.set x (v x -' k 1) ;; h2q3s7aChain x body dflt l)

/-- `D` unary steps of `if 0 < r4 then (r0 += 1; r4 -= 1)`. -/
def h2q3s7aMinU : ℕ → Stmt
  | 0 => .skip
  | D+1 => .ite ((k 0) <' (v 4)) (.set 0 (v 0 +' k 1) ;; .set 4 (v 4 -' k 1)) .skip ;; h2q3s7aMinU D

/-- One action. -/
def h2q3s7aAct (act : PriceTreeReplay.Action) : Stmt :=
  .ite (.eq (v 2) (k 0)) (.set 0 (k 0) ;; h2q3s7aMinU act.depth)
    (.ite (.eq (v 2) (k 1))
      (h2q3s7aChain 3 (fun u : ℚ => .set 0 (k u.num.toNat)) (.set 0 (k 0)) act.owners)
      (h2q3s7aChain 3 (fun u : ℚ => .set 0 (k u.den)) (.set 0 (k 1)) act.owners))

/-- The menu procedure. -/
def h2q3s7aMenuBody (menu : List (List PriceTreeReplay.Action)) : Stmt :=
  h2q3s7aChain 0 (fun acts => h2q3s7aChain 1 h2q3s7aAct .skip acts) .skip menu

/-- The value of a query. -/
def h2q3s7aMenuVal (act : PriceTreeReplay.Action) (mode t L : ℕ) : ℕ :=
  if mode = 0 then min act.depth L
  else if mode = 1 then (act.owners.getD t 0).num.toNat else (act.owners.getD t 0).den

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_chain_ends {α : Type} {x : ℕ} {body : α → Stmt} {dflt : Stmt} (hS : Std lim)
    (l : List α) : ∀ {σ : State} {r : Set ℤ} {j : ℕ} {T : ℕ} {Q : State → Set ℤ → Prop},
    σ.loc x = (j : ℤ) → (j : ℤ) ≤ lim.word →
    (∀ h : j < l.length, ∀ σ' : State, (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d (body l[j]) σ' r T Q) →
    (l.length ≤ j → ∀ σ' : State, (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d dflt σ' r T Q) →
    IEnds lim P d (h2q3s7aChain x body dflt l) σ r (T+l.length*20) Q := by
  have hw := hS.const_le
  induction l with
  | nil =>
    intro σ r j T Q _ _ _ hout
    simpa [h2q3s7aChain] using hout (by simp) σ (fun _ _ => rfl) rfl
  | cons a l ih =>
    intro σ r j T Q hx hjw hin hout
    simp only [h2q3s7aChain]
    refine IEnds.iteL (ICR.eq (IPR.var hx) (IPR.const (n := 0) (by push_cast; omega)))
      (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega)
    · have hj : j = 0 := by exact_mod_cast h
      subst hj
      exact (hin (by simp) σ (fun _ _ => rfl) rfl).mono
        (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ _ h => h)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by
        have : j ≠ 0 := fun e => h (by rw [e])
        omega⟩
      refine IEnds.setI (IPR.subN (IPR.var hx) (IPR.const (n := 1) (by push_cast; omega))
        (by omega) hjw) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ1 a1 o1 m1 => ?_
      have a1' : σ1.loc x = (j' : ℤ) := by rw [a1]; simp
      refine (ih (T := T) (Q := Q) a1' (le_trans (by push_cast; omega) hjw) (fun h' σ' o' m' => ?_)
        (fun h' σ' o' m' => ?_)).mono
        (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ _ h => h)
      · have := hin (by simp; omega) σ' (fun y hy => by rw [o' y hy, o1 y hy]) (by rw [m', m1])
        simpa using this
      · exact hout (by simp; omega) σ' (fun y hy => by rw [o' y hy, o1 y hy]) (by rw [m', m1])

theorem h2q3s7a_minU_ends (hS : Std lim) : ∀ (D : ℕ) {σ : State} {r : Set ℤ} {a b : ℕ},
    σ.loc 0 = (a : ℤ) → σ.loc 4 = (b : ℤ) → ((a+b : ℕ) : ℤ) ≤ lim.word →
    IEnds lim P d (h2q3s7aMinU D) σ r (D*14+1) fun σ' r' =>
      σ'.loc 0 = ((a+min D b : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r
  | 0, σ, r, a, b, h0, _, _ => IEnds.skip ⟨by simp [h0], rfl, rfl⟩
  | D+1, σ, r, a, b, h0, h4, hw => by
    have hc := hS.const_le
    simp only [h2q3s7aMinU]
    refine IEnds.iteI 9 (ICR.lt (IPR.const (n := 0) (by push_cast; omega)) (IPR.var h4))
      (Q₁ := fun σ' r' => ∃ a' b' : ℕ, σ'.loc 0 = (a' : ℤ) ∧ σ'.loc 4 = (b' : ℤ) ∧
        a'+min D b' = a+min (D+1) b ∧ a'+b' = a+b ∧ σ'.mem = σ.mem ∧ r' = r)
      (fun h => ?_) (fun h => IEnds.skip ⟨a, b, h0, h4, ?_, rfl, rfl, rfl⟩)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · have hb : 1 ≤ b := by exact_mod_cast h
      refine IEnds.setI (IPR.addN (IPR.var h0) (IPR.const (n := 1) (by push_cast; omega))
        (le_trans (by push_cast; omega) hw)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ1 a1 o1 m1 => ?_
      refine IEnds.setL (IPR.subN (IPR.var (by rw [o1 4 (by decide)]; exact h4))
        (IPR.const (n := 1) (by push_cast; omega)) hb (le_trans (by push_cast; omega) hw))
        (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ2 a2 o2 m2 => ?_
      have q0 : σ2.loc 0 = ((a+1 : ℕ) : ℤ) := by rw [o2 0 (by decide), a1]
      exact ⟨a+1, b-1, q0, a2, by omega, by omega, by rw [m2, m1], rfl⟩
    · have hb : b = 0 := by
        have : ¬ (0 : ℤ) < b := h
        omega
      subst hb; simp
    · rintro σ1 r1 ⟨a', b', h0', h4', e1, e2, m1, hr⟩
      subst hr
      refine (h2q3s7a_minU_ends hS D h0' h4' (by rw [e2]; exact hw)).mono
        (by simp only [Cond.cost, Expr.cost]; omega) ?_
      rintro σ2 r2 ⟨a2, m2, hr2⟩
      exact ⟨by rw [a2, e1], by rw [m2, m1], hr2⟩

theorem h2q3s7a_act_ends {act : PriceTreeReplay.Action} {B : ℕ} {σ : State} {r : Set ℤ}
    {mode t L : ℕ} (hS : Std lim) (hB : (B : ℤ) ≤ lim.word) (hL : (L : ℤ) ≤ lim.word)
    (htw : (t : ℤ) ≤ lim.word) (hnd : ∀ u ∈ act.owners, u.num.toNat ≤ B ∧ u.den ≤ B)
    (h2 : σ.loc 2 = (mode : ℤ)) (h3 : σ.loc 3 = (t : ℤ)) (h4 : σ.loc 4 = (L : ℤ)) (hm : mode ≤ 2) :
    IEnds lim P d (h2q3s7aAct act) σ r (20*act.owners.length+14*act.depth+60) fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal act mode t L : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have cB : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hB
  have c100 : ∀ x : ℕ, x ≤ 100 → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hw
  unfold h2q3s7aAct
  refine IEnds.iteL (ICR.eq (IPR.var h2) (IPR.const (c100 0 (by norm_num)))) (fun h => ?_) (fun h => ?_)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hm0 : mode = 0 := by exact_mod_cast h
    refine IEnds.setI (IPR.const (c100 0 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
      fun σ1 a1 o1 m1 => ?_
    refine (h2q3s7a_minU_ends hS act.depth (a := 0) (b := L) a1 (by rw [o1 4 (by decide)]; exact h4)
      (by simpa using hL)).mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ2 r2 ⟨a2, m2, hr2⟩
    exact ⟨by rw [a2]; simp [h2q3s7aMenuVal, hm0], by rw [m2, m1], hr2⟩
  have hm0 : mode ≠ 0 := fun e => h (by rw [e])
  refine IEnds.iteL (ICR.eq (IPR.var h2) (IPR.const (c100 1 (by norm_num)))) (fun h' => ?_) (fun h' => ?_)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hm1 : mode = 1 := by exact_mod_cast h'
    refine (h2q3s7a_chain_ends (T := 30) hS act.owners h3 htw (fun hl σ' _ m' => ?_)
      (fun hl σ' _ m' => ?_)).mono
      (by simp only [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
    · refine IEnds.setL (IPR.const (cB _ (hnd _ (List.getElem_mem _)).1)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm1, hl]
    · refine IEnds.setL (IPR.const (c100 0 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm1, List.getElem?_eq_none hl]
  · have hm2 : mode = 2 := by
      have : mode ≠ 1 := fun e => h' (by rw [e])
      omega
    refine (h2q3s7a_chain_ends (T := 30) hS act.owners h3 htw (fun hl σ' _ m' => ?_)
      (fun hl σ' _ m' => ?_)).mono
      (by simp only [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
    · refine IEnds.setL (IPR.const (cB _ (hnd _ (List.getElem_mem _)).2)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm2, hl]
    · refine IEnds.setL (IPR.const (c100 1 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm2, List.getElem?_eq_none hl]

/-- The menu procedure on its frame. `B` bounds the numerators and denominators (a word), `S` the
table sizes and depths (a constant of the certificate). -/
theorem h2q3s7a_menu_ends {menu : List (List PriceTreeReplay.Action)} {B S : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {a i mode t L : ℕ} (hS : Std lim) (hB : (B : ℤ) ≤ lim.word)
    (hM : menu.length ≤ S) (hA : ∀ acts ∈ menu, acts.length ≤ S)
    (hact : ∀ acts ∈ menu, ∀ act ∈ acts, act.depth ≤ S ∧ act.owners.length ≤ S)
    (hnd : ∀ acts ∈ menu, ∀ act ∈ acts, ∀ u ∈ act.owners, u.num.toNat ≤ B ∧ u.den ≤ B)
    (ha : a < menu.length) (hi : i < menu[a].length) (hm : mode ≤ 2)
    (haw : (a : ℤ) ≤ lim.word) (hiw : (i : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word)
    (hL : (L : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3s7aMenuBody menu)
      ⟨frame [(a : ℤ),(i : ℤ),(mode : ℤ),(t : ℤ),(L : ℤ)], μ⟩ r (80*S+80) fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal menu[a][i] mode t L : ℤ) ∧ σ'.mem = μ ∧ r' = r := by
  have hmem : menu[a] ∈ menu := List.getElem_mem _
  have hA' := hA _ hmem
  have hact' := hact _ hmem _ (List.getElem_mem hi)
  have hnd' := hnd _ hmem _ (List.getElem_mem hi)
  unfold h2q3s7aMenuBody
  refine (h2q3s7a_chain_ends (T := 20*S+34*S+80) hS menu (j := a) rfl haw (fun h σ1 o1 m1 => ?_)
    (fun h => absurd ha (by omega))).mono (by omega) (fun _ _ h => h)
  refine (h2q3s7a_chain_ends (T := 34*S+80) (Q := fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal menu[a][i] mode t L : ℤ) ∧ σ'.mem = σ1.mem ∧ r' = r) hS menu[a] (j := i)
    (by rw [o1 1 (by decide)]; rfl) hiw (fun h σ2 o2 m2 => ?_)
    (fun h => absurd hi (by omega))).mono (by omega) ?_
  · refine (h2q3s7a_act_ends hS hB hL htw hnd' (by rw [o2 2 (by decide), o1 2 (by decide)]; rfl)
      (by rw [o2 3 (by decide), o1 3 (by decide)]; rfl) (by rw [o2 4 (by decide), o1 4 (by decide)]; rfl)
      hm).mono (by have := hact'.2; have := hact'.1; omega) ?_
    rintro σ3 r3 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, m2], h3⟩
  · rintro σ3 r3 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, m1], h3⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the owner count `w = min(⌊num·m/den⌋, m)` by counting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- One step: `w += [(k+1)·den ≤ N]`. -/
def h2q3s7aWStep (i rN rden rw : ℕ) : Stmt :=
  .ite ((v rN) <' ((v i +' k 1) *' v rden)) .skip (.set rw (v rw +' k 1))

theorem h2q3s7a_floor_eq (u : ℚ) (m : ℕ) :
    ⌊u*(m : ℚ)⌋₊ = u.num.toNat*m/u.den := by
  rcases le_or_gt 0 u with hu | hu
  · have hn : (u.num.toNat : ℚ) = u.num := by
      have : 0 ≤ u.num := Rat.num_nonneg.mpr hu
      exact_mod_cast Int.toNat_of_nonneg this
    have hu' : u*(m : ℚ) = ((u.num.toNat*m : ℕ) : ℚ)/(u.den : ℚ) := by
      push_cast; rw [hn]
      conv_lhs => rw [← Rat.num_div_den u]
      ring
    rw [hu', Nat.floor_div_eq_div]
  · have h1 : u.num.toNat = 0 := Int.toNat_eq_zero.mpr (Rat.num_neg.mpr hu).le
    rw [h1, zero_mul, Nat.zero_div]
    exact Nat.floor_eq_zero.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hu.le
      (Nat.cast_nonneg m)) one_pos)

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_wloop {i rm rN rden rw : ℕ} {σ : State} {r : Set ℤ} {m N den : ℕ}
    (hrw : rw ≠ i) (hm' : rm ≠ i) (hm'' : rm ≠ rw) (hN' : rN ≠ i) (hN'' : rN ≠ rw)
    (hd' : rden ≠ i) (hd'' : rden ≠ rw)
    (hm : σ.loc rm = (m : ℤ)) (hN : σ.loc rN = (N : ℤ)) (hden : σ.loc rden = (den : ℤ))
    (hw0 : σ.loc rw = 0) (hpos : 1 ≤ den) (hW : ((m*den+m : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i (v rm) (h2q3s7aWStep i rN rden rw)) σ r (24*m+6) fun σ' r' =>
      σ'.loc rw = ((min (N/den) m : ℕ) : ℤ) ∧ (∀ y, y ≠ rw → y ≠ i → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (fun j σ' r' => σ'.loc rw = ((min (N/den) j : ℕ) : ℤ) ∧
      (∀ y, y ≠ rw → y ≠ i → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) m 16
    ⟨by simp [Function.update_apply, hrw, hw0], fun y h1 h2 => by simp [Function.update_apply, h2],
      rfl, rfl⟩ ?_ ?_ ?_ (le_trans (by push_cast; nlinarith) hW)
    (by simp only [Expr.cost]; omega)
  · rintro j σ' r' hj hi ⟨a1, a2, a3, a4⟩
    have hden' : σ'.loc rden = (den : ℤ) := by rw [a2 _ hd'' hd']; exact hden
    have hN2 : σ'.loc rN = (N : ℤ) := by rw [a2 _ hN'' hN']; exact hN
    have hjd : (j+1)*den ≤ m*den+m := by nlinarith
    unfold h2q3s7aWStep
    refine IEnds.iteL (ICR.lt (IPR.var hN2) (IPR.mulN (IPR.addN (IPR.var hi)
      (IPR.const (n := 1) (le_trans (by push_cast; omega) hW)) (le_trans (by push_cast; omega) hW))
      (IPR.var hden') (le_trans (by exact_mod_cast hjd) hW))) (fun h => ?_) (fun h => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hlt : N < (j+1)*den := by exact_mod_cast h
      have hq : N/den < j+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      refine IEnds.skip ⟨hi, ?_, ?_, a3, a4⟩
      · simp only [Function.update_apply, hrw, ite_false]
        rw [a1]; congr 1; omega
      · intro y h1 h2
        simp only [Function.update_apply, h2, ite_false]; exact a2 y h1 h2
    · have hge : (j+1)*den ≤ N := by
        have : ¬ ((N : ℤ) < ((j+1)*den : ℕ)) := by exact_mod_cast h
        omega
      have hq : j+1 ≤ N/den := (Nat.le_div_iff_mul_le (by omega)).mpr hge
      have hb : min (N/den) j+1 ≤ m*den+m := by
        have : 1 ≤ m := by omega
        have : min (N/den) j ≤ j := min_le_right _ _
        nlinarith
      refine IEnds.setL (IPR.addN (IPR.var a1) (IPR.const (n := 1) (le_trans (by push_cast; omega) hW))
        (le_trans (by exact_mod_cast hb) hW)) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ'' b1 b2 b3 => ⟨by rw [b2 i hrw.symm]; exact hi, ?_, ?_, by rw [b3]; exact a3, a4⟩
      · simp only [Function.update_apply, hrw, ite_false, b1]; push_cast; congr 1
        omega
      · intro y h1 h2
        simp only [Function.update_apply, h2, ite_false]; rw [b2 y h1]; exact a2 y h1 h2
  · rintro σ' r' - ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro j σ' r' - - ⟨-, a2, -⟩
    exact IPR.var (by rw [a2 _ hm'' hm']; exact hm)

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: unit facts (shell sizes, bounds, the owner count)
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

theorem h2q3s7a_shell_le_h (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold UnitSpec.shellSize
  have hm := U.hmono
  have hs := U.hsize
  split_ifs with h
  · have h1 : U.sizes (d.val+1) ≤ U.sizes U.L := hm (by omega)
    omega
  · omega

theorem h2q3s7a_shell_le_n (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.n :=
  (h2q3s7a_shell_le_h U d).trans U.hh

/-- The shells add up to `h`. -/
theorem h2q3s7a_shell_sum (U : UnitSpec) : ∑ d : Fin (U.L+1), U.shellSize d = U.h := by
  have e0 : ∑ d : Fin (U.L+1), U.shellSize d = ∑ i ∈ Finset.range (U.L+1),
      (if i < U.L then U.sizes (i+1)-U.sizes i else U.h-U.sizes U.L) :=
    Fin.sum_univ_eq_sum_range (fun i => if i < U.L then U.sizes (i+1)-U.sizes i
      else U.h-U.sizes U.L) (U.L+1)
  rw [e0]
  · rw [Finset.sum_range_succ, if_neg (lt_irrefl _)]
    have e : ∀ i ∈ Finset.range U.L, (if i < U.L then U.sizes (i+1)-U.sizes i
        else U.h-U.sizes U.L) = U.sizes (i+1)-U.sizes i := fun i hi => by
      rw [if_pos (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl e, Finset.sum_range_tsub U.hmono, U.hzero, Nat.sub_zero]
    have := U.hsize
    omega

/-- The owner count of a unit action of a replay action with rates in `[0,1]`. -/
theorem h2q3s7a_w_eq (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (d : Fin (U.L+1)) :
    (unitActOf U ρ act).w d = if min act.depth U.L ≤ d.val then
      min ((act.owners.getD (d.val-min act.depth U.L) 0).num.toNat*(U.shellSize d-ρ d)/
        (act.owners.getD (d.val-min act.depth U.L) 0).den) (U.shellSize d-ρ d) else 0 := by
  show (if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0) = _
  split_ifs
  · rw [h2q3s7a_floor_eq]
  · rfl

theorem h2q3s7a_w_le (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (d : Fin (U.L+1)) : (unitActOf U ρ act).w d ≤ U.shellSize d-ρ d := by
  show (if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0) ≤ _
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aValid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid(g, τ, code, dg)`

Registers: `0 g, 1 τ, 2 code, 3 dg, 4 F, 5 L, 6 anchor, 7 unitTab, 8 L+1, 9 ok, 10 S, 11 f,`
`12 row, 13 d, 14 ρ, 15 shell, 16 dg+f(L+1)`. `S` adds `ρ` only when `ρ ≤ shell`, so it stays
below `Σ h_f`; the anchor is only compared.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

def h2q3s7aVInner : Stmt :=
  .set 14 (M (v 16 +' v 13)) ;;
  .ite (v 13 <' v 5) (.set 15 (M ((v 12 +' v 13) +' k 2) -' M ((v 12 +' v 13) +' k 1)))
    (.set 15 (M (v 12) -' M ((v 12 +' v 5) +' k 1))) ;;
  .ite (v 15 <' v 14) (.set 9 (k 0)) (.set 10 (v 10 +' v 14))

def h2q3s7aVOuter : Stmt :=
  .set 12 (v 7 +' (((v 1 *' v 4) +' v 11) *' (v 5 +' k 2))) ;;
  .set 16 (v 3 +' (v 11 *' v 8)) ;;
  Stmt.for 13 (v 8) h2q3s7aVInner

def h2q3s7aValidBody : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 0 +' k 2)) ;; .set 6 (M (v 0 +' k 9)) ;;
  .set 7 (M (v 0 +' k 5)) ;; .set 8 (v 5 +' k 1) ;; .set 9 (k 1) ;; .set 10 (k 0) ;;
  Stmt.for 11 (v 4) h2q3s7aVOuter ;;
  .ite (v 10 =' v 6) .skip (.set 9 (k 0)) ;;
  .set 0 (v 9)

/-- The data `valid` reads, as functions on `ℕ`. -/
structure H2q3s7aV where
  F : ℕ
  L : ℕ
  rho : ℕ → ℕ → ℕ
  sz : ℕ → ℕ → ℕ
  hh : ℕ → ℕ
  g : ℕ
  tau : ℕ
  code : ℕ
  dg : ℕ
  anchor : ℕ
  unitTab : ℕ

namespace H2q3s7aV

variable (V : H2q3s7aV)

def sh (f d : ℕ) : ℕ := if d < V.L then V.sz f (d+1)-V.sz f d else V.hh f-V.sz f V.L

abbrev good (f d : ℕ) : Prop := V.rho f d ≤ V.sh f d

def grho (f d : ℕ) : ℕ := if V.good f d then V.rho f d else 0

def row (f : ℕ) : ℕ := V.unitTab+(V.tau*V.F+f)*(V.L+2)

/-- The constant registers. -/
def Regs (loc : ℕ → ℤ) : Prop :=
  loc 0 = V.g ∧ loc 1 = V.tau ∧ loc 2 = V.code ∧ loc 3 = V.dg ∧ loc 4 = V.F ∧ loc 5 = V.L ∧
    loc 6 = V.anchor ∧ loc 7 = V.unitTab ∧ loc 8 = ((V.L+1 : ℕ) : ℤ)

theorem Regs.frame {V : H2q3s7aV} {loc loc' : ℕ → ℤ} (h : V.Regs loc)
    (ho : ∀ y, y < 9 → loc' y = loc y) : V.Regs loc' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨by rw [ho 0 (by decide)]; exact a0, by rw [ho 1 (by decide)]; exact a1,
    by rw [ho 2 (by decide)]; exact a2, by rw [ho 3 (by decide)]; exact a3,
    by rw [ho 4 (by decide)]; exact a4, by rw [ho 5 (by decide)]; exact a5,
    by rw [ho 6 (by decide)]; exact a6, by rw [ho 7 (by decide)]; exact a7,
    by rw [ho 8 (by decide)]; exact a8⟩

/-- The memory the procedure reads. -/
structure Mem (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) : Prop where
  rho : ∀ f d, f < V.F → d < V.L+1 → μ (V.dg+f*(V.L+1)+d) = V.rho f d
  rhoL : ∀ f d, f < V.F → d < V.L+1 → ((V.dg+f*(V.L+1)+d : ℕ) : ℤ) ∈ r
  rhoS : V.dg+V.F*(V.L+1) ≤ lim.space
  hh : ∀ f, f < V.F → μ (V.row f) = V.hh f
  sz : ∀ f t, f < V.F → t ≤ V.L → μ (V.row f+1+t) = V.sz f t
  rowL : ∀ f t, f < V.F → t < V.L+2 → ((V.row f+t : ℕ) : ℤ) ∈ r
  rowS : ∀ f, f < V.F → V.row f+(V.L+2) ≤ lim.space
  mono : ∀ f t, f < V.F → t < V.L → V.sz f t ≤ V.sz f (t+1)
  hsz : ∀ f, f < V.F → V.sz f V.L ≤ V.hh f

end H2q3s7aV

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_vinner {V : H2q3s7aV} {f : ℕ} (hf : f < V.F) {σ : State} {r : Set ℤ}
    (hS : Std lim) (hR : V.Regs σ.loc) (hM : V.Mem σ.mem r lim)
    (h11 : σ.loc 11 = (f : ℤ)) (h12 : σ.loc 12 = (V.row f : ℤ))
    (h16 : σ.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ))
    {P0 : Prop} [Decidable P0] {S0 : ℕ} (h9 : σ.loc 9 = if P0 then 1 else 0)
    (h10 : σ.loc 10 = (S0 : ℤ)) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hSB : S0+∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ B) (hhB : V.hh f ≤ B) :
    IEnds lim P d (Stmt.for 13 (v 8) h2q3s7aVInner) σ r (58*(V.L+1)+6) fun σ' r' =>
      V.Regs σ'.loc ∧ σ'.loc 11 = (f : ℤ) ∧ σ'.loc 12 = (V.row f : ℤ) ∧
      σ'.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ) ∧
      σ'.loc 9 = (if P0 ∧ ∀ e < V.L+1, V.good f e then 1 else 0) ∧
      σ'.loc 10 = ((S0+∑ e ∈ Finset.range (V.L+1), V.grho f e : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cB : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hB
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hdgS := hM.rhoS
  have hrowS := hM.rowS f hf
  have hfL : (f+1)*(V.L+1) ≤ V.F*(V.L+1) := Nat.mul_le_mul_right _ hf
  have hchain : ∀ t m, t+m ≤ V.L → V.sz f t ≤ V.sz f (t+m) := by
    intro t m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro h; exact (ih (by omega)).trans (hM.mono f (t+m) hf (by omega))
  have hszB : ∀ t, t ≤ V.L → V.sz f t ≤ B := fun t ht => by
    have h1 := hM.hsz f hf
    have h2 := hchain t (V.L-t) (by omega)
    rw [show t+(V.L-t) = V.L by omega] at h2
    omega
  refine IEnds.for (fun j σ' r' => V.Regs σ'.loc ∧ σ'.loc 11 = (f : ℤ) ∧
      σ'.loc 12 = (V.row f : ℤ) ∧ σ'.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ) ∧
      σ'.loc 9 = (if P0 ∧ ∀ e < j, V.good f e then 1 else 0) ∧
      σ'.loc 10 = ((S0+∑ e ∈ Finset.range j, V.grho f e : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r)
    (V.L+1) 50 ⟨hR.frame (fun y hy => H2q3s5.upd_lt y (by omega)), by
      rw [H2q3s5.upd_lt 11 (by decide)]; exact h11, by rw [H2q3s5.upd_lt 12 (by decide)]; exact h12,
      by simp [Function.update_apply, h16], by simp [Function.update_apply, h9],
      by simp [Function.update_apply, h10], rfl, rfl⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp only [Expr.cost]; omega)
  · rintro j σ1 r1 hj h13 ⟨hR1, a11, a12, a16, a9, a10, m1, rfl⟩
    obtain ⟨-, -, -, -, -, r5, -, -, r8⟩ := id hR1
    have hsum : S0+∑ e ∈ Finset.range (j+1), V.grho f e ≤ B := by
      have := Finset.sum_le_sum_of_subset (f := V.grho f) (Finset.range_mono (show j+1 ≤ V.L+1 by omega))
      omega
    unfold h2q3s7aVInner
    -- ρ
    have hz1 : V.dg+f*(V.L+1)+j < lim.space := by nlinarith
    refine IEnds.setI (IPR.load (z := V.dg+f*(V.L+1)+j) (w := (V.rho f j : ℤ))
      (IPR.addN (IPR.var a16) (IPR.var h13) (cS _ (by omega))) hz1
      (by rw [m1]; exact hM.rho f j hf hj) (hM.rhoL f j hf hj))
      (by simp only [Expr.cost]; omega) fun σ2 b14 o2 m2 => ?_
    have c12 : σ2.loc 12 = (V.row f : ℤ) := by rw [o2 12 (by decide)]; exact a12
    have c13 : σ2.loc 13 = (j : ℤ) := by rw [o2 13 (by decide)]; exact h13
    have c5 : σ2.loc 5 = (V.L : ℤ) := by rw [o2 5 (by decide)]; exact r5
    have cm : σ2.mem = σ.mem := by rw [m2, m1]
    -- the shell
    refine IEnds.iteI 14 (ICR.lt (IPR.var c13) (IPR.var c5)) (Q₁ := fun σ' r' =>
        σ'.loc 15 = (V.sh f j : ℤ) ∧ (∀ y, y ≠ 15 → σ'.loc y = σ2.loc y) ∧ σ'.mem = σ2.mem ∧
          r' = r1) (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · have hjL : j < V.L := by exact_mod_cast h
      have hmono := hM.mono f j hf hjL
      refine IEnds.setL (IPR.subN
        (IPR.load (z := V.row f+j+2) (w := (V.sz f (j+1) : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c13) (cS _ (by omega))) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+j+2 = V.row f+1+(j+1) by ring]; exact hM.sz f (j+1) hf hjL)
          (hM.rowL f (j+2) hf (by omega)))
        (IPR.load (z := V.row f+j+1) (w := (V.sz f j : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c13) (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+j+1 = V.row f+1+j by ring]; exact hM.sz f j hf (by omega))
          (hM.rowL f (j+1) hf (by omega)))
        hmono (cB _ (hszB _ hjL))) (by simp only [Expr.cost]; omega)
        fun σ' e1 e2 e3 => ⟨by rw [e1]; unfold H2q3s7aV.sh; rw [ite_eq_left_iff.mpr (fun h => absurd hjL h)], e2, e3, rfl⟩
    · have hjL : j = V.L := by
        have : ¬ j < V.L := fun h' => h (by exact_mod_cast h')
        omega
      subst hjL
      have hsz := hM.hsz f hf
      refine IEnds.setL (IPR.subN
        (IPR.load (z := V.row f) (w := (V.hh f : ℤ)) (IPR.var c12) (by omega)
          (by rw [cm]; exact hM.hh f hf) (by simpa using hM.rowL f 0 hf (by omega)))
        (IPR.load (z := V.row f+V.L+1) (w := (V.sz f V.L : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c5) (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+V.L+1 = V.row f+1+V.L by ring]; exact hM.sz f V.L hf le_rfl)
          (hM.rowL f (V.L+1) hf (by omega)))
        hsz (cB _ hhB)) (by simp only [Expr.cost]; omega)
        fun σ' e1 e2 e3 => ⟨by rw [e1]; unfold H2q3s7aV.sh; simp, e2, e3, rfl⟩
    -- the test
    rintro σ3 r3 ⟨b15, o3, m3, rfl⟩
    have d14 : σ3.loc 14 = (V.rho f j : ℤ) := by rw [o3 14 (by decide)]; exact b14
    have d10 : σ3.loc 10 = ((S0+∑ e ∈ Finset.range j, V.grho f e : ℕ) : ℤ) := by
      rw [o3 10 (by decide), o2 10 (by decide)]; exact a10
    have o13 : ∀ y, y ≠ 14 → y ≠ 15 → σ3.loc y = σ1.loc y := fun y h1 h2 => by
      rw [o3 y h2, o2 y h1]
    have dm : σ3.mem = σ.mem := by rw [m3, cm]
    refine IEnds.iteL (ICR.lt (IPR.var b15) (IPR.var d14)) (fun h => ?_) (fun h => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hbad : ¬ V.good f j := by
        have : V.sh f j < V.rho f j := by exact_mod_cast h
        unfold H2q3s7aV.good; omega
      refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ4 e1 e2 e3 => ?_
      have o4 : ∀ y, y ≠ 9 → y ≠ 14 → y ≠ 15 → σ4.loc y = σ1.loc y := fun y h1 h2 h3 => by
        rw [e2 y h1, o13 y h2 h3]
      have hup : ∀ y, y ≠ 13 → ({σ4 with loc := Function.update σ4.loc 13 ((j : ℤ)+1)} : State).loc y
          = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
      refine ⟨by rw [e2 13 (by decide), o13 13 (by decide) (by decide)]; exact h13, ?_⟩
      refine ⟨hR1.frame fun y hy => by rw [hup y (by omega), o4 y (by omega) (by omega) (by omega)],
        by rw [hup 11 (by decide), o4 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [hup 12 (by decide), o4 12 (by decide) (by decide) (by decide)]; exact a12,
        by rw [hup 16 (by decide), o4 16 (by decide) (by decide) (by decide)]; exact a16,
        ?_, ?_, by rw [e3, dm], rfl⟩
      · rw [hup 9 (by decide), e1]
        rw [if_neg (fun h' => hbad (h'.2 j (by omega)))]; rfl
      · rw [hup 10 (by decide), o4 10 (by decide) (by decide) (by decide), a10]
        rw [Finset.sum_range_succ]
        unfold H2q3s7aV.grho; rw [if_neg hbad]; rfl
    · have hgood : V.good f j := by
        have : ¬ (V.sh f j : ℤ) < V.rho f j := h
        unfold H2q3s7aV.good; omega
      have hgr : V.grho f j = V.rho f j := by unfold H2q3s7aV.grho; rw [if_pos hgood]
      refine IEnds.setL (IPR.addN (IPR.var d10) (IPR.var d14) (cB _ (by
          have := Finset.sum_range_succ (V.grho f) j
          rw [hgr] at this; omega))) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ4 e1 e2 e3 => ?_
      have o4 : ∀ y, y ≠ 10 → y ≠ 14 → y ≠ 15 → σ4.loc y = σ1.loc y := fun y h1 h2 h3 => by
        rw [e2 y h1, o13 y h2 h3]
      have hup : ∀ y, y ≠ 13 → ({σ4 with loc := Function.update σ4.loc 13 ((j : ℤ)+1)} : State).loc y
          = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
      refine ⟨by rw [e2 13 (by decide), o13 13 (by decide) (by decide)]; exact h13, ?_⟩
      refine ⟨hR1.frame fun y hy => by rw [hup y (by omega), o4 y (by omega) (by omega) (by omega)],
        by rw [hup 11 (by decide), o4 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [hup 12 (by decide), o4 12 (by decide) (by decide) (by decide)]; exact a12,
        by rw [hup 16 (by decide), o4 16 (by decide) (by decide) (by decide)]; exact a16,
        ?_, ?_, by rw [e3, dm], rfl⟩
      · rw [hup 9 (by decide), o4 9 (by decide) (by decide) (by decide), a9]
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun e he => if hej : e < j then h2 e hej else by
            rw [show e = j by omega]; exact hgood⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun e he => h2 e (by omega)⟩
      · rw [hup 10 (by decide), e1, Finset.sum_range_succ, hgr]; push_cast; ring
  · rintro σ' r' - ⟨a, b, c, e, f', g', h', i'⟩
    exact ⟨a, b, c, e, f', g', h', i'⟩
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var hR'.2.2.2.2.2.2.2.2

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aValidBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid`, the outer loop and the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

attribute [local instance] Classical.propDecidable

namespace H2q3s7aV

variable (V : H2q3s7aV)

def allGood (f : ℕ) : Prop := ∀ f' < f, ∀ e < V.L+1, V.good f' e

def tot (f : ℕ) : ℕ := ∑ f' ∈ Finset.range f, ∑ e ∈ Finset.range (V.L+1), V.grho f' e

theorem grho_le (f e : ℕ) : V.grho f e ≤ V.sh f e := by
  unfold grho; split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sh_sum_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f < V.F) : ∑ e ∈ Finset.range (V.L+1), V.sh f e ≤ V.hh f := by
  have h1 : ∀ m, m ≤ V.L → ∑ e ∈ Finset.range m, V.sh f e+V.sz f 0 = V.sz f m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have hmo := hM.mono f m hf (by omega)
      have e : V.sh f m = V.sz f (m+1)-V.sz f m := by unfold sh; rw [if_pos (by omega)]
      rw [e]
      omega
  rw [Finset.sum_range_succ]
  have := h1 V.L le_rfl
  have hs := hM.hsz f hf
  have e : V.sh f V.L = V.hh f-V.sz f V.L := by unfold sh; simp
  rw [e]
  omega

theorem grho_sum_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f < V.F) : ∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ V.hh f :=
  (Finset.sum_le_sum fun e _ => V.grho_le f e).trans (V.sh_sum_le hM f hf)

theorem tot_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f ≤ V.F) : V.tot f ≤ ∑ f' ∈ Finset.range f, V.hh f' :=
  Finset.sum_le_sum fun f' hf' => V.grho_sum_le hM f' (by simp at hf'; omega)

end H2q3s7aV

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_vouter {V : H2q3s7aV} {σ : State} {r : Set ℤ}
    (hS : Std lim) (hR : V.Regs σ.loc) (hM : V.Mem σ.mem r lim)
    (h9 : σ.loc 9 = 1) (h10 : σ.loc 10 = 0) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ B) (hFS : V.F ≤ lim.space)
    (hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space) :
    IEnds lim P d (Stmt.for 11 (v 4) h2q3s7aVOuter) σ r (V.F*(58*(V.L+1)+40)+6) fun σ' r' =>
      V.Regs σ'.loc ∧ σ'.loc 9 = (if V.allGood V.F then 1 else 0) ∧
      σ'.loc 10 = (V.tot V.F : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hdgS := hM.rhoS
  refine IEnds.for (fun f σ' r' => V.Regs σ'.loc ∧
      σ'.loc 9 = (if V.allGood f then 1 else 0) ∧ σ'.loc 10 = (V.tot f : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r)
    V.F (58*(V.L+1)+32) ⟨hR.frame (fun y hy => H2q3s5.upd_lt y (by omega)), ?_, ?_, rfl, rfl⟩
    ?_ ?_ ?_ (cS _ hFS) (le_of_eq (by simp only [Expr.cost]; ring))
  · rw [H2q3s5.upd_lt 9 (by decide), h9, if_pos]; intro f' hf'; omega
  · rw [H2q3s5.upd_lt 10 (by decide), h10]; simp [H2q3s7aV.tot]
  · rintro f σ1 r1 hf h11 ⟨hR1, a9, a10, m1, rfl⟩
    obtain ⟨r0, r1', r2, r3, r4, r5, r6, r7, r8⟩ := id hR1
    have hrow : V.unitTab+(V.tau*V.F+f)*(V.L+2)+(V.L+2) ≤ lim.space := hM.rowS f hf
    have hA1 : V.tau*V.F+f ≤ (V.tau*V.F+f)*(V.L+2) := Nat.le_mul_of_pos_right _ (by omega)
    have hfL : (f+1)*(V.L+1) ≤ V.F*(V.L+1) := Nat.mul_le_mul_right _ hf
    unfold h2q3s7aVOuter
    refine IEnds.setI (z := ((V.row f : ℕ) : ℤ)) (IPR.addN (IPR.var r7) (IPR.mulN (IPR.addN
      (IPR.mulN (IPR.var r1') (IPR.var r4) (cS _ (by omega)))
      (IPR.var h11) (cS _ (by omega)))
      (IPR.addN (IPR.var r5) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
      (cS _ (by omega))) (cS _ (by omega)))
      (by simp only [Expr.cost]; omega) fun σ2 b12 o2 m2 => ?_
    refine IEnds.setI (z := ((V.dg+f*(V.L+1) : ℕ) : ℤ)) (IPR.addN
      (IPR.var (by rw [o2 3 (by decide)]; exact r3))
      (IPR.mulN (IPR.var (by rw [o2 11 (by decide)]; exact h11))
        (IPR.var (by rw [o2 8 (by decide)]; exact r8)) (cS _ (by nlinarith))) (cS _ (by nlinarith)))
      (by simp only [Expr.cost]; omega) fun σ3 b16 o3 m3 => ?_
    have hR3 : V.Regs σ3.loc := hR1.frame fun y hy => by rw [o3 y (by omega), o2 y (by omega)]
    have hB' : V.tot f+∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ B := by
      have := V.tot_le hM (f+1) (by omega)
      have e : V.tot (f+1) = V.tot f+∑ e ∈ Finset.range (V.L+1), V.grho f e := Finset.sum_range_succ _ _
      have h2 : ∑ f' ∈ Finset.range (f+1), V.hh f' ≤ ∑ f' ∈ Finset.range V.F, V.hh f' :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    have hhB : V.hh f ≤ B := by
      have := Finset.single_le_sum (f := V.hh) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hf)
      omega
    refine (h2q3s7a_vinner (P0 := V.allGood f) hf hS hR3 (by rw [m3, m2, m1]; exact hM)
      (by rw [o3 11 (by decide), o2 11 (by decide)]; exact h11)
      (by rw [o3 12 (by decide)]; exact b12) b16
      (by rw [o3 9 (by decide), o2 9 (by decide)]; exact a9)
      (by rw [o3 10 (by decide), o2 10 (by decide)]; exact a10) hB hB' hhB).mono
      (by simp only [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨hR4, c11, -, -, c9, c10, m4, rfl⟩
    have hup : ∀ y, y ≠ 11 → ({σ4 with loc := Function.update σ4.loc 11 ((f : ℤ)+1)} : State).loc y
        = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
    refine ⟨c11, hR4.frame fun y hy => hup y (by omega), ?_, ?_, by rw [m4, m3, m2, m1], rfl⟩
    · rw [hup 9 (by decide), c9]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩ f' hf' e he
        rcases Nat.lt_succ_iff_lt_or_eq.mp hf' with h | h
        · exact h1 f' h e he
        · subst h; exact h2 e he
      · intro h; exact ⟨fun f' hf' => h f' (by omega), h f (by omega)⟩
    · rw [hup 10 (by decide), c10]
      unfold H2q3s7aV.tot
      rw [Finset.sum_range_succ (fun f' => ∑ e ∈ Finset.range (V.L+1), V.grho f' e) f]
  · rintro σ' r' - h
    exact h
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var hR'.2.2.2.2.1

/-- The body of `valid`. -/
theorem h2q3s7a_valid_ends {V : H2q3s7aV} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hM : V.Mem μ r lim) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ B) (hFS : V.F ≤ lim.space)
    (hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space)
    (hg1 : μ (V.g+1) = V.F) (hg2 : μ (V.g+2) = V.L) (hg5 : μ (V.g+5) = V.unitTab)
    (hg9 : μ (V.g+9) = V.anchor) (hgl : ∀ i, i < 10 → ((V.g+i : ℕ) : ℤ) ∈ r)
    (hgS : V.g+10 ≤ lim.space) (hLw : ((V.L+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3s7aValidBody
      ⟨frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)], μ⟩ r (V.F*(58*(V.L+1)+40)+100)
      fun σ' r' => σ'.loc 0 = (if V.allGood V.F ∧ V.tot V.F = V.anchor then 1 else 0) ∧
        σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have l0 : (⟨frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)], μ⟩ : State).loc 0 = V.g := rfl
  unfold h2q3s7aValidBody
  refine IEnds.setI (IPR.load (z := V.g+1) (w := (V.F : ℤ)) (IPR.addN (IPR.var l0)
    (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega) hg1 (hgl 1 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.load (z := V.g+2) (w := (V.L : ℤ)) (IPR.addN
    (IPR.var (by rw [o1 0 (by decide)]; exact l0))
    (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega) (by rw [m1]; exact hg2)
    (hgl 2 (by omega))) (by simp only [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  have q0 : σ2.loc 0 = V.g := by rw [o2 0 (by decide), o1 0 (by decide)]; exact l0
  refine IEnds.setI (IPR.load (z := V.g+9) (w := (V.anchor : ℤ)) (IPR.addN (IPR.var q0)
    (IPR.const (n := 9) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m2, m1]; exact hg9) (hgl 9 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ3 a3 o3 m3 => ?_
  refine IEnds.setI (IPR.load (z := V.g+5) (w := (V.unitTab : ℤ)) (IPR.addN
    (IPR.var (by rw [o3 0 (by decide)]; exact q0))
    (IPR.const (n := 5) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m3, m2, m1]; exact hg5) (hgl 5 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ4 a4 o4 m4 => ?_
  have q5 : σ4.loc 5 = V.L := by rw [o4 5 (by decide), o3 5 (by decide)]; exact a2
  refine IEnds.setI (IPR.addN (IPR.var q5) (IPR.const (n := 1) (by push_cast; omega))
    hLw) (by simp only [Expr.cost]; omega) fun σ5 a5 o5 m5 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ6 a6 o6 m6 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ7 a7 o7 m7 => ?_
  have hm7 : σ7.mem = μ := by rw [m7, m6, m5, m4, m3, m2, m1]
  have hR7 : V.Regs σ7.loc := by
    have t : ∀ y, y < 4 → σ7.loc y = (frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)]) y :=
      fun y hy => by
        rw [o7 y (by omega), o6 y (by omega), o5 y (by omega), o4 y (by omega), o3 y (by omega),
          o2 y (by omega), o1 y (by omega)]
    refine ⟨by rw [t 0 (by decide)]; rfl, by rw [t 1 (by decide)]; rfl, by rw [t 2 (by decide)]; rfl,
      by rw [t 3 (by decide)]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [o7 4 (by decide), o6 4 (by decide), o5 4 (by decide), o4 4 (by decide), o3 4 (by decide),
        o2 4 (by decide)]; exact a1
    · rw [o7 5 (by decide), o6 5 (by decide), o5 5 (by decide)]; exact q5
    · rw [o7 6 (by decide), o6 6 (by decide), o5 6 (by decide), o4 6 (by decide)]; exact a3
    · rw [o7 7 (by decide), o6 7 (by decide), o5 7 (by decide)]; exact a4
    · rw [o7 8 (by decide), o6 8 (by decide)]; exact a5
  refine IEnds.thenI (V.F*(58*(V.L+1)+40)+6) (h2q3s7a_vouter hS hR7 (by rw [hm7]; exact hM)
    (by rw [o7 9 (by decide)]; exact a6) a7 hB hTot hFS hrowS)
    (by simp only [Expr.cost]; omega) ?_
  rintro σ8 r8 ⟨hR8, b9, b10, m8, hr8⟩
  subst r8
  refine IEnds.iteI 4 (ICR.eq (IPR.var b10) (IPR.var hR8.2.2.2.2.2.2.1)) (fun h => IEnds.skip
    (Q := fun σ' r' => σ'.loc 9 = (if V.allGood V.F ∧ V.tot V.F = V.anchor then 1 else 0) ∧
      σ'.mem = μ ∧ r' = r) ⟨?_, by rw [m8, hm7], rfl⟩) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · rw [b9]
    have h' : V.tot V.F = V.anchor := by exact_mod_cast h
    by_cases hg : V.allGood V.F <;> simp [hg, h']
  · refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
      fun σ' e1 _ e3 => ⟨?_, by rw [e3, m8, hm7], rfl⟩
    rw [e1]
    have h' : V.tot V.F ≠ V.anchor := fun e => h (by rw [e])
    simp [h']
  · rintro σ9 r9 ⟨c9, m9, hr9⟩
    subst r9
    refine IEnds.setL (IPR.var c9) (by simp only [Expr.cost, Cond.cost]; omega)
      fun σ' e1 _ e3 => ⟨e1, by rw [e3, m9], rfl⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCls` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: class codes round-trip, and `ValidCls` from the scan
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

theorem h2q3s7a_digits_sum (B x : ℕ) : ∀ K : ℕ,
    ∑ e ∈ Finset.range K, (x/B^e % B)*B^e = x % B^K
  | 0 => by simp [Nat.mod_one]
  | K+1 => by
    rw [Finset.sum_range_succ, h2q3s7a_digits_sum B x K, Nat.mod_pow_succ]; ring

theorem h2q3s7a_sum_split (F L1 : ℕ) (g : ℕ → ℕ) :
    ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range L1, g (f*L1+e) = ∑ e ∈ Finset.range (F*L1), g e := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem h2q3s7a_clsCode_clsOf {F : ℕ} (fam : UnitFam F) (code : ℕ)
    (h : code < (fam.nmax+1)^(F*(fam.L+1))) :
    h2Q3ClsCode fam (h2Q3ClsOf fam code) = code := by
  unfold h2Q3ClsCode h2Q3ClsOf
  simp only
  have e1 : ∀ f : Fin F, ∑ d : Fin (fam.L+1),
      (code/(fam.nmax+1)^(f.val*(fam.L+1)+d.val) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+d.val)
      = ∑ e ∈ Finset.range (fam.L+1),
        (code/(fam.nmax+1)^(f.val*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+e) :=
    fun f => Fin.sum_univ_eq_sum_range (fun e =>
      (code/(fam.nmax+1)^(f.val*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+e)) _
  simp only [e1]
  rw [Fin.sum_univ_eq_sum_range (fun f => ∑ e ∈ Finset.range (fam.L+1),
      (code/(fam.nmax+1)^(f*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f*(fam.L+1)+e)) F,
    h2q3s7a_sum_split F (fam.L+1) (fun e => (code/(fam.nmax+1)^e % (fam.nmax+1))*(fam.nmax+1)^e),
    h2q3s7a_digits_sum, Nat.mod_eq_of_lt h]

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The `valid` data of a family, a class code and the table addresses. -/
def h2q3s7aVOf {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) : H2q3s7aV where
  F := F
  L := fam.L
  rho f d := code/(fam.nmax+1)^(f*(fam.L+1)+d) % (fam.nmax+1)
  sz f t := if h : f < F then (fam.U ⟨f, h⟩).sizes t else 0
  hh f := if h : f < F then (fam.U ⟨f, h⟩).h else 0
  g := g
  tau := tau
  code := code
  dg := dg
  anchor := anchor
  unitTab := unitTab

theorem h2q3s7a_sh_eq {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) (f : Fin F)
    (d : Fin ((fam.U f).L+1)) :
    (h2q3s7aVOf fam g tau code dg anchor unitTab).sh f.val d.val = (fam.U f).shellSize d := by
  have hL := fam.hL f
  unfold H2q3s7aV.sh UnitSpec.shellSize h2q3s7aVOf
  simp only [dif_pos f.isLt, hL]

theorem h2q3s7a_valid_iff {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) :
    fam.ValidCls anchor (h2Q3ClsOf fam code) ↔
      (h2q3s7aVOf fam g tau code dg anchor unitTab).allGood F ∧
      (h2q3s7aVOf fam g tau code dg anchor unitTab).tot F = anchor := by
  set V := h2q3s7aVOf fam g tau code dg anchor unitTab with hV
  have hVL : V.L = fam.L := rfl
  have hVF : V.F = F := rfl
  have hrho : ∀ (f : Fin F) (d : Fin ((fam.U f).L+1)),
      fam.clsρ (h2Q3ClsOf fam code) f d = V.rho f.val d.val := fun f d => rfl
  -- goodness
  have hgood : (∀ f d, fam.clsρ (h2Q3ClsOf fam code) f d ≤ (fam.U f).shellSize d) ↔ V.allGood F := by
    constructor
    · intro h f hf e he
      have hL := fam.hL ⟨f, hf⟩
      have := h ⟨f, hf⟩ ⟨e, by rw [hL]; exact he⟩
      rw [hrho, ← h2q3s7a_sh_eq fam g tau code dg anchor unitTab] at this
      exact this
    · intro h f d
      have hL := fam.hL f
      rw [hrho, ← h2q3s7a_sh_eq fam g tau code dg anchor unitTab]
      exact h f.val f.isLt d.val (by rw [hVL, ← hL]; exact d.isLt)
  -- the sums
  have hsum : (∑ f, ∑ d, fam.clsρ (h2Q3ClsOf fam code) f d) =
      ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range (fam.L+1), V.rho f e := by
    rw [← Fin.sum_univ_eq_sum_range (fun f => ∑ e ∈ Finset.range (fam.L+1), V.rho f e) F]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hL := fam.hL f
    rw [← Fin.sum_univ_eq_sum_range (fun e => V.rho f.val e) (fam.L+1)]
    exact Fintype.sum_equiv (finCongr (by rw [hL])) _ _ (fun d => rfl)
  have htot : V.allGood F → V.tot F = ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range (fam.L+1), V.rho f e := by
    intro h
    unfold H2q3s7aV.tot
    refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun e he => ?_
    unfold H2q3s7aV.grho
    rw [if_pos (h f (Finset.mem_range.mp hf) e (Finset.mem_range.mp he))]
  unfold UnitFam.ValidCls
  rw [hsum]
  constructor
  · rintro ⟨h1, h2⟩
    have hg := hgood.mp h2
    exact ⟨hg, by rw [htot hg]; exact h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← htot h1]; exact h2, hgood.mpr h1⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCtxCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx(g, τ, code, f, u, sc, dg)`, the program and its data

Registers: frame `0 g, 1 τ, 2 code, 3 f, 4 u, 5 sc, 6 dg`; then `7 F, 8 L, 9 NC, 10 unitTab,`
`11 nTab, 12 cat, 13 polTab, 14 row, 15 n, 16 h, 17 a, 18 i, 19 j, 20 catJ, 21 lenJ, 22 catL,`
`23 lenL, 24 dg+f(L+1), 25 d, 26 ρ, 27 shell, 28 m, 29 num, 30 den, 31 num·m, 32 w, 33 k,`
`34 (call results), 35 polTab index, 36 catalog index`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section Code

variable (menu consts : ℕ)

/-- The globals, the unit row, the menu action, `j` and the catalogs. -/
def h2q3s7aCLoad : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 0 +' k 2)) ;; .set 9 (M (v 0 +' k 4)) ;;
  .set 10 (M (v 0 +' k 5)) ;; .set 11 (M (v 0 +' k 6)) ;; .set 12 (M (v 0 +' k 7)) ;;
  .set 13 (M (v 0 +' k 8)) ;;
  .set 14 (v 10 +' (((v 1 *' v 7) +' v 3) *' (v 8 +' k 2))) ;;
  .set 15 (M ((v 11 +' (v 1 *' v 7)) +' v 3)) ;;
  .set 16 (M (v 14)) ;;
  .set 35 (v 13 +' (((((v 1 *' v 9) +' v 2) *' v 7) +' v 3) *' k 2)) ;;
  .set 17 (M (v 35)) ;; .set 18 (M (v 35 +' k 1)) ;;
  .call menu [v 17, v 18, k 0, k 0, v 8] 19 ;;
  .set 36 (v 12 +' (((((v 1 *' v 7) +' v 3) *' (v 8 +' k 1)) +' v 19) *' k 2)) ;;
  .set 20 (M (v 36)) ;; .set 21 (M (v 36 +' k 1)) ;;
  .set 36 (v 12 +' (((((v 1 *' v 7) +' v 3) *' (v 8 +' k 1)) +' v 8) *' k 2)) ;;
  .set 22 (M (v 36)) ;; .set 23 (M (v 36 +' k 1))

/-- The header words `[n, h, L, j, catJ, |cat j|, catL, |cat L|, 0, 0, 0]`. -/
def h2q3s7aCHead : Stmt :=
  .store (v 4) (v 15) ;; .store (v 4 +' k 1) (v 16) ;; .store (v 4 +' k 2) (v 8) ;;
  .store (v 4 +' k 3) (v 19) ;; .store (v 4 +' k 4) (v 20) ;; .store (v 4 +' k 5) (v 21) ;;
  .store (v 4 +' k 6) (v 22) ;; .store (v 4 +' k 7) (v 23) ;; .store (v 4 +' k 8) (k 0) ;;
  .store (v 4 +' k 9) (k 0) ;; .store (v 4 +' k 10) (k 0) ;;
  .set 24 (v 6 +' (v 3 *' (v 8 +' k 1)))

/-- `w_d` for `d ≥ j`. -/
def h2q3s7aCW : Stmt :=
  .set 28 (v 27 -' v 26) ;;
  .call menu [v 17, v 18, k 1, v 25 -' v 19, v 8] 29 ;;
  .call menu [v 17, v 18, k 2, v 25 -' v 19, v 8] 30 ;;
  .set 31 (v 29 *' v 28) ;;
  .set 32 (k 0) ;;
  Stmt.for 33 (v 28) (h2q3s7aWStep 33 31 30 32)

/-- Shell `d`: `ρ_d`, `sizes d`, `w_d`. -/
def h2q3s7aCCell : Stmt :=
  .set 26 (M (v 24 +' v 25)) ;;
  .store ((v 4 +' k 11) +' v 25) (v 26) ;;
  .store ((((v 4 +' k 11) +' (v 8 +' k 1)) +' (v 8 +' k 1)) +' v 25) (M ((v 14 +' k 1) +' v 25)) ;;
  .ite (v 25 <' v 8) (.set 27 (M ((v 14 +' v 25) +' k 2) -' M ((v 14 +' v 25) +' k 1)))
    (.set 27 (M (v 14) -' M ((v 14 +' v 8) +' k 1))) ;;
  .ite (v 25 <' v 19) (.set 32 (k 0)) (h2q3s7aCW menu) ;;
  .store (((v 4 +' k 11) +' (v 8 +' k 1)) +' v 25) (v 32)

def h2q3s7aCtxBody : Stmt :=
  h2q3s7aCLoad menu ;; h2q3s7aCHead ;;
  Stmt.for 25 (v 8 +' k 1) (h2q3s7aCCell menu) ;;
  .call consts [v 4, v 5] 34 ;;
  .set 0 (k 0)

end Code

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The values `ctx` reads and computes. -/
structure H2q3s7aC where
  g : ℕ
  tau : ℕ
  code : ℕ
  f : ℕ
  u : ℕ
  sc : ℕ
  dg : ℕ
  F : ℕ
  L : ℕ
  NC : ℕ
  unitTab : ℕ
  nTab : ℕ
  cat : ℕ
  polTab : ℕ
  n : ℕ
  h : ℕ
  a : ℕ
  i : ℕ
  j : ℕ
  catJ : ℕ
  lenJ : ℕ
  catL : ℕ
  lenL : ℕ
  sz : ℕ → ℕ
  rho : ℕ → ℕ
  num : ℕ → ℕ
  den : ℕ → ℕ
  top : ℕ

namespace H2q3s7aC

variable (E : H2q3s7aC)

def row : ℕ := E.unitTab+(E.tau*E.F+E.f)*(E.L+2)
def pidx : ℕ := E.polTab+(((E.tau*E.NC+E.code)*E.F)+E.f)*2
def cJ : ℕ := E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.j)*2
def cL : ℕ := E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.L)*2
def sh (d : ℕ) : ℕ := if d < E.L then E.sz (d+1)-E.sz d else E.h-E.sz E.L
def w (d : ℕ) : ℕ :=
  if E.j ≤ d then min (E.num (d-E.j)*(E.sh d-E.rho d)/E.den (d-E.j)) (E.sh d-E.rho d) else 0

/-- Registers `0 … 23` after the loads. -/
def vals : List ℕ := [E.g, E.tau, E.code, E.f, E.u, E.sc, E.dg, E.F, E.L, E.NC, E.unitTab, E.nTab,
  E.cat, E.polTab, E.row, E.n, E.h, E.a, E.i, E.j, E.catJ, E.lenJ, E.catL, E.lenL]

def LRegs (loc : ℕ → ℤ) : Prop := ∀ y, y < 24 → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem LRegs.get {E : H2q3s7aC} {loc : ℕ → ℤ} (h : E.LRegs loc) (y : ℕ) (hy : y < 24) {z : ℕ}
    (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem LRegs.frame {E : H2q3s7aC} {loc loc' : ℕ → ℤ} (h : E.LRegs loc)
    (ho : ∀ y, y < 24 → loc' y = loc y) : E.LRegs loc' := fun y hy => by rw [ho y hy]; exact h y hy

/-- What the loads read (all below `top ≤ u`), and the menu answers. -/
structure LMem (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  g1 : μ (E.g+1) = E.F
  g2 : μ (E.g+2) = E.L
  g4 : μ (E.g+4) = E.NC
  g5 : μ (E.g+5) = E.unitTab
  g6 : μ (E.g+6) = E.nTab
  g7 : μ (E.g+7) = E.cat
  g8 : μ (E.g+8) = E.polTab
  gl : ∀ t, t < 10 → ((E.g+t : ℕ) : ℤ) ∈ r
  gS : E.g+10 ≤ E.top
  nv : μ (E.nTab+E.tau*E.F+E.f) = E.n
  nl : ((E.nTab+E.tau*E.F+E.f : ℕ) : ℤ) ∈ r
  nS : E.nTab+E.tau*E.F+E.f < E.top
  hv : μ E.row = E.h
  szv : ∀ t, t ≤ E.L → μ (E.row+1+t) = E.sz t
  rowl : ∀ t, t < E.L+2 → ((E.row+t : ℕ) : ℤ) ∈ r
  rowS : E.row+(E.L+2) ≤ E.top
  pa : μ E.pidx = E.a
  pi : μ (E.pidx+1) = E.i
  pl : ∀ t, t < 2 → ((E.pidx+t : ℕ) : ℤ) ∈ r
  pS : E.pidx+2 ≤ E.top
  cJv : μ E.cJ = E.catJ
  cJl : μ (E.cJ+1) = E.lenJ
  cJL : ∀ t, t < 2 → ((E.cJ+t : ℕ) : ℤ) ∈ r
  cJS : E.cJ+2 ≤ E.top
  cLv : μ E.cL = E.catL
  cLl : μ (E.cL+1) = E.lenL
  cLL : ∀ t, t < 2 → ((E.cL+t : ℕ) : ℤ) ∈ r
  cLS : E.cL+2 ≤ E.top
  rv : ∀ t, t ≤ E.L → μ (E.dg+E.f*(E.L+1)+t) = E.rho t
  rl : ∀ t, t ≤ E.L → ((E.dg+E.f*(E.L+1)+t : ℕ) : ℤ) ∈ r
  rS : E.dg+E.f*(E.L+1)+(E.L+1) ≤ E.top

end H2q3s7aC

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCtxLoad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7aC

/-- Registers below `k` hold their final values. -/
def Pref (E : H2q3s7aC) (k : ℕ) (loc : ℕ → ℤ) : Prop :=
  ∀ y, y < k → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Pref.get {E : H2q3s7aC} {k : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (y : ℕ) (hy : y < k)
    {z : ℕ} (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem Pref.set {E : H2q3s7aC} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (hk : loc' k = ((E.vals.getD k 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ k → loc' y = loc y) :
    E.Pref (k+1) loc' := fun y hy => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | h'
  · rw [ho y (by omega)]; exact h y h'
  · subst h'; exact hk

theorem Pref.keep {E : H2q3s7aC} {k x : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc) (hx : k ≤ x)
    (ho : ∀ y, y ≠ x → loc' y = loc y) : E.Pref k loc' := fun y hy => by
  rw [ho y (by omega)]; exact h y hy

end H2q3s7aC

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_cload {E : H2q3s7aC} {menu Tm : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hM : E.LMem lim μ r) (hTop : E.top ≤ lim.space) (hdep : d < lim.depth) (hf : E.f < E.F)
    (hjL : E.j ≤ E.L)
    (hmenu : IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r Tm
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r))
    {σ : State} (h0 : σ.loc 0 = E.g) (h1 : σ.loc 1 = E.tau) (h2 : σ.loc 2 = E.code)
    (h3 : σ.loc 3 = E.f) (h4 : σ.loc 4 = E.u) (h5 : σ.loc 5 = E.sc) (h6 : σ.loc 6 = E.dg)
    (hm : σ.mem = μ) :
    IEnds lim P d (h2q3s7aCLoad menu) σ r (Tm+800) fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hrow : E.row = E.unitTab+(E.tau*E.F+E.f)*(E.L+2) := rfl
  have hpidx : E.pidx = E.polTab+(((E.tau*E.NC+E.code)*E.F)+E.f)*2 := rfl
  have hcJ : E.cJ = E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.j)*2 := rfl
  have hcL : E.cL = E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.L)*2 := rfl
  have rS := hM.rowS
  have pS := hM.pS
  have cJS := hM.cJS
  have cLS := hM.cLS
  have gS := hM.gS
  have nS := hM.nS
  have k1 : E.tau*E.F+E.f ≤ (E.tau*E.F+E.f)*(E.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have k2 : E.tau*E.NC+E.code ≤ (E.tau*E.NC+E.code)*E.F := Nat.le_mul_of_pos_right _ (by omega)
  have k3 : E.tau*E.F+E.f ≤ (E.tau*E.F+E.f)*(E.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3s7aCLoad
  -- the globals
  refine IEnds.setI (IPR.load (z := E.g+1) (w := (E.F : ℤ)) (IPR.addN (IPR.var h0)
    (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega) (by rw [hm]; exact hM.g1)
    (hM.gl 1 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ7 a7 o7 m7 => ?_
  have h0' : σ7.loc 0 = E.g := by rw [o7 0 (by decide)]; exact h0
  refine IEnds.setI (IPR.load (z := E.g+2) (w := (E.L : ℤ)) (IPR.addN (IPR.var h0')
    (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m7, hm]; exact hM.g2) (hM.gl 2 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ8 a8 o8 m8 => ?_
  have h0'' : σ8.loc 0 = E.g := by rw [o8 0 (by decide)]; exact h0'
  refine IEnds.setI (IPR.load (z := E.g+4) (w := (E.NC : ℤ)) (IPR.addN (IPR.var h0'')
    (IPR.const (n := 4) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m8, m7, hm]; exact hM.g4) (hM.gl 4 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ9 a9 o9 m9 => ?_
  have q0 : σ9.loc 0 = E.g := by rw [o9 0 (by decide)]; exact h0''
  refine IEnds.setI (IPR.load (z := E.g+5) (w := (E.unitTab : ℤ)) (IPR.addN (IPR.var q0)
    (IPR.const (n := 5) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m9, m8, m7, hm]; exact hM.g5) (hM.gl 5 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ10 a10 o10 m10 => ?_
  have q0' : σ10.loc 0 = E.g := by rw [o10 0 (by decide)]; exact q0
  refine IEnds.setI (IPR.load (z := E.g+6) (w := (E.nTab : ℤ)) (IPR.addN (IPR.var q0')
    (IPR.const (n := 6) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m10, m9, m8, m7, hm]; exact hM.g6) (hM.gl 6 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ11 a11 o11 m11 => ?_
  have q0'' : σ11.loc 0 = E.g := by rw [o11 0 (by decide)]; exact q0'
  refine IEnds.setI (IPR.load (z := E.g+7) (w := (E.cat : ℤ)) (IPR.addN (IPR.var q0'')
    (IPR.const (n := 7) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m11, m10, m9, m8, m7, hm]; exact hM.g7) (hM.gl 7 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ12 a12 o12 m12 => ?_
  have q0''' : σ12.loc 0 = E.g := by rw [o12 0 (by decide)]; exact q0''
  refine IEnds.setI (IPR.load (z := E.g+8) (w := (E.polTab : ℤ)) (IPR.addN (IPR.var q0''')
    (IPR.const (n := 8) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m12, m11, m10, m9, m8, m7, hm]; exact hM.g8) (hM.gl 8 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ13 a13 o13 m13 => ?_
  have hm13 : σ13.mem = μ := by rw [m13, m12, m11, m10, m9, m8, m7, hm]
  -- the frame registers and the globals at σ13
  have f13 : ∀ y, y < 7 → σ13.loc y = σ.loc y := fun y hy => by
    rw [o13 y (by omega), o12 y (by omega), o11 y (by omega), o10 y (by omega), o9 y (by omega),
      o8 y (by omega), o7 y (by omega)]
  have e1 : σ13.loc 1 = E.tau := by rw [f13 1 (by decide)]; exact h1
  have e2 : σ13.loc 2 = E.code := by rw [f13 2 (by decide)]; exact h2
  have e3 : σ13.loc 3 = E.f := by rw [f13 3 (by decide)]; exact h3
  have e7 : σ13.loc 7 = E.F := by
    rw [o13 7 (by decide), o12 7 (by decide), o11 7 (by decide), o10 7 (by decide), o9 7 (by decide),
      o8 7 (by decide)]; exact a7
  have e8 : σ13.loc 8 = E.L := by
    rw [o13 8 (by decide), o12 8 (by decide), o11 8 (by decide), o10 8 (by decide), o9 8 (by decide)]
    exact a8
  have e9 : σ13.loc 9 = E.NC := by
    rw [o13 9 (by decide), o12 9 (by decide), o11 9 (by decide), o10 9 (by decide)]; exact a9
  have e10 : σ13.loc 10 = E.unitTab := by
    rw [o13 10 (by decide), o12 10 (by decide), o11 10 (by decide)]; exact a10
  have e11 : σ13.loc 11 = E.nTab := by rw [o13 11 (by decide), o12 11 (by decide)]; exact a11
  have e12 : σ13.loc 12 = E.cat := by rw [o13 12 (by decide)]; exact a12
  have e13 : σ13.loc 13 = E.polTab := a13
  have p14 : E.Pref 14 σ13.loc := by
    intro y hy
    interval_cases y
    · rw [f13 0 (by decide)]; exact h0
    · exact e1
    · exact e2
    · exact e3
    · rw [f13 4 (by decide)]; exact h4
    · rw [f13 5 (by decide)]; exact h5
    · rw [f13 6 (by decide)]; exact h6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
  -- row, n, h
  refine IEnds.setI (z := ((E.row : ℕ) : ℤ)) (IPR.addN (IPR.var e10) (IPR.mulN (IPR.addN
    (IPR.mulN (IPR.var e1) (IPR.var e7) (cS _ (by omega))) (IPR.var e3) (cS _ (by omega)))
    (IPR.addN (IPR.var e8) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
    (cS _ (by omega))) (cS _ (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ14 a14 o14 m14 => ?_
  have p15 := p14.set a14 o14
  refine IEnds.setI (IPR.load (z := E.nTab+E.tau*E.F+E.f) (w := (E.n : ℤ)) (IPR.addN (IPR.addN
    (IPR.var (p15.get 11 (by decide) rfl)) (IPR.mulN (IPR.var (p15.get 1 (by decide) rfl))
      (IPR.var (p15.get 7 (by decide) rfl)) (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (p15.get 3 (by decide) rfl)) (cS _ (by omega))) (by omega)
    (by rw [m14, hm13]; exact hM.nv) hM.nl) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ15 a15 o15 m15 => ?_
  have p16 := p15.set a15 o15
  refine IEnds.setI (IPR.load (z := E.row) (w := (E.h : ℤ)) (IPR.var (p16.get 14 (by decide) rfl))
    (by omega) (by rw [m15, m14, hm13]; exact hM.hv) (by simpa using hM.rowl 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ16 a16 o16 m16 => ?_
  have p17 := p16.set a16 o16
  have hm16 : σ16.mem = μ := by rw [m16, m15, m14, hm13]
  -- the policy entry
  have k4 : E.tau*E.NC ≤ E.tau*E.NC+E.code := Nat.le_add_right _ _
  refine IEnds.setI (z := ((E.pidx : ℕ) : ℤ)) (IPR.addN (IPR.var (p17.get 13 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p17.get 1 (by decide) rfl))
      (IPR.var (p17.get 9 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p17.get 2 (by decide) rfl))
      (cS _ (by omega))) (IPR.var (p17.get 7 (by decide) rfl)) (cS _ (by omega)))
      (IPR.var (p17.get 3 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ35 a35 o35 m35 => ?_
  have p17' := p17.keep (by omega : 17 ≤ 35) o35
  refine IEnds.setI (IPR.load (z := E.pidx) (w := (E.a : ℤ)) (IPR.var a35) (by omega)
    (by rw [m35, hm16]; exact hM.pa) (by simpa using hM.pl 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ17 a17 o17 m17 => ?_
  have p18 := p17'.set a17 o17
  refine IEnds.setI (IPR.load (z := E.pidx+1) (w := (E.i : ℤ)) (IPR.addN
    (IPR.var (by rw [o17 35 (by decide)]; exact a35)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m17, m35, hm16]; exact hM.pi) (hM.pl 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ18 a18 o18 m18 => ?_
  have p19 := p18.set a18 o18
  have hm18 : σ18.mem = μ := by rw [m18, m17, m35, hm16]
  -- `j`
  refine IEnds.callI (by rw [hm18]; exact hmenu)
    (.cons (IPR.var (p19.get 17 (by decide) rfl)) (.cons (IPR.var (p19.get 18 (by decide) rfl))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.const (by push_cast; omega))
      (.cons (IPR.var (p19.get 8 (by decide) rfl)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ19 r19 ⟨hret, hμ19, hr19⟩ σ19' b19 ob mb
  subst hr19
  have p20 := p19.set (by rw [b19, hret]; rfl) ob
  have hm19 : σ19'.mem = μ := by rw [mb, hμ19]
  -- the catalogs
  refine IEnds.setI (z := ((E.cJ : ℕ) : ℤ)) (IPR.addN (IPR.var (p20.get 12 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p20.get 1 (by decide) rfl))
      (IPR.var (p20.get 7 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p20.get 3 (by decide) rfl))
      (cS _ (by omega))) (IPR.addN (IPR.var (p20.get 8 (by decide) rfl))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
      (IPR.var (p20.get 19 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ36 a36 o36 m36 => ?_
  have p20' := p20.keep (by omega : 20 ≤ 36) o36
  refine IEnds.setI (IPR.load (z := E.cJ) (w := (E.catJ : ℤ)) (IPR.var a36) (by omega)
    (by rw [m36, hm19]; exact hM.cJv) (by simpa using hM.cJL 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ20 a20 o20 m20 => ?_
  have p21 := p20'.set a20 o20
  refine IEnds.setI (IPR.load (z := E.cJ+1) (w := (E.lenJ : ℤ)) (IPR.addN
    (IPR.var (by rw [o20 36 (by decide)]; exact a36)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m20, m36, hm19]; exact hM.cJl) (hM.cJL 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ21 a21 o21 m21 => ?_
  have p22 := p21.set a21 o21
  have hm21 : σ21.mem = μ := by rw [m21, m20, m36, hm19]
  refine IEnds.setI (z := ((E.cL : ℕ) : ℤ)) (IPR.addN (IPR.var (p22.get 12 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p22.get 1 (by decide) rfl))
      (IPR.var (p22.get 7 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p22.get 3 (by decide) rfl))
      (cS _ (by omega))) (IPR.addN (IPR.var (p22.get 8 (by decide) rfl))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
      (IPR.var (p22.get 8 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ36' b36 q36 n36 => ?_
  have p22' := p22.keep (by omega : 22 ≤ 36) q36
  refine IEnds.setI (IPR.load (z := E.cL) (w := (E.catL : ℤ)) (IPR.var b36) (by omega)
    (by rw [n36, hm21]; exact hM.cLv) (by simpa using hM.cLL 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ22 a22 o22 m22 => ?_
  have p23 := p22'.set a22 o22
  refine IEnds.setL (IPR.load (z := E.cL+1) (w := (E.lenL : ℤ)) (IPR.addN
    (IPR.var (by rw [o22 36 (by decide)]; exact b36)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m22, n36, hm21]; exact hM.cLl) (hM.cLL 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ23 a23 o23 m23 => ⟨p23.set a23 o23, ?_, rfl⟩
  rw [m23, m22, n36, hm21]

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCtxHead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, the header words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7aC

variable (E : H2q3s7aC)

/-- The header words. -/
def hdr : List ℕ := [E.n, E.h, E.L, E.j, E.catJ, E.lenJ, E.catL, E.lenL, 0, 0, 0]

/-- The context word at offset `o` (with `K = tK = tR = 0`). -/
def tv (o : ℕ) : ℕ :=
  if o < 11 then E.hdr.getD o 0
  else if o < 11+(E.L+1) then E.rho (o-11)
  else if o < 11+2*(E.L+1) then E.w (o-11-(E.L+1))
  else E.sz (o-11-2*(E.L+1))

/-- The offsets in `D` are written and live; everything else is as in `μ0`. -/
def Done (μ0 : ℕ → ℤ) (r0 : Set ℤ) (D : ℕ → Prop) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  r0 ⊆ r ∧ (∀ o, D o → ((E.u+o : ℕ) : ℤ) ∈ r ∧ mem (E.u+o) = (E.tv o : ℤ)) ∧
    ∀ y, (∀ o, D o → y ≠ E.u+o) → mem y = μ0 y

theorem Done.step {E : H2q3s7aC} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {D D' : ℕ → Prop} {mem mem' : ℕ → ℤ}
    {r : Set ℤ} {o b : ℕ} (h : E.Done μ0 r0 D mem r) (hb : b = E.u+o)
    (hD : ∀ o', D' o' ↔ D o' ∨ o' = o)
    (hv : mem' b = (E.tv o : ℤ)) (ho : ∀ y, y ≠ b → mem' y = mem y) :
    E.Done μ0 r0 D' mem' (insert (b : ℤ) r) := by
  subst hb
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz => Set.mem_insert_of_mem _ (h1 hz), fun o' ho' => ?_, fun y hy => ?_⟩
  · rcases (hD o').mp ho' with h' | h'
    · by_cases e : E.u+o' = E.u+o
      · have : o' = o := by omega
        subst this
        exact ⟨Set.mem_insert _ _, hv⟩
      · exact ⟨Set.mem_insert_of_mem _ (h2 o' h').1, by rw [ho _ e]; exact (h2 o' h').2⟩
    · subst h'; exact ⟨Set.mem_insert _ _, hv⟩
  · rw [ho y (hy o ((hD o).mpr (Or.inr rfl))), h3 y fun o' h' => hy o' ((hD o').mpr (Or.inl h'))]

theorem Done.congr {E : H2q3s7aC} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {D D' : ℕ → Prop} {mem : ℕ → ℤ}
    {r : Set ℤ} (h : E.Done μ0 r0 D mem r) (hD : ∀ o, D' o ↔ D o) : E.Done μ0 r0 D' mem r :=
  ⟨h.1, fun o ho => h.2.1 o ((hD o).mp ho), fun y hy => h.2.2 y fun o ho => hy o ((hD o).mpr ho)⟩

theorem Done.init (E : H2q3s7aC) (μ0 : ℕ → ℤ) (r0 : Set ℤ) :
    E.Done μ0 r0 (fun _ => False) μ0 r0 :=
  ⟨fun _ h => h, fun _ h => h.elim, fun _ _ => rfl⟩

end H2q3s7aC

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_chead {E : H2q3s7aC} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hR : E.LRegs σ.loc) (hU : E.u+11 ≤ lim.space) (hw24 : E.dg+E.f*(E.L+1) ≤ lim.space) (hL1 : E.L+1 ≤ lim.space) :
    IEnds lim P d h2q3s7aCHead σ r 200 fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧
      E.Done σ.mem r (fun o => o < 11) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have l4 : σ.loc 4 = (E.u : ℤ) := hR.get 4 (by decide) rfl
  have tvk : ∀ t, t < 11 → E.tv t = E.hdr.getD t 0 := fun t ht => if_pos ht
  have hD0 := H2q3s7aC.Done.init E σ.mem r
  -- one header store
  have st : ∀ (t : ℕ) (σ' : State) (r' : Set ℤ) (e : Expr) (rest : Stmt) (T : ℕ)
      (Q : State → Set ℤ → Prop), σ'.loc = σ.loc → t < 11 → IPR lim σ' r' e (E.tv t : ℤ) →
      e.cost ≤ 1 →
      E.Done σ.mem r (fun o => o < t) σ'.mem r' →
      (∀ σ'' : State, σ''.loc = σ.loc → E.Done σ.mem r (fun o => o < t+1) σ''.mem
        (insert ((E.u+t : ℕ) : ℤ) r') → IEnds lim P d rest σ'' (insert ((E.u+t : ℕ) : ℤ) r') (T-10) Q) →
      10 ≤ T → IEnds lim P d (.store (v 4 +' k t) e ;; rest) σ' r' T Q := by
    intro t σ' r' e rest T Q hl ht he hc hD h hT
    refine IEnds.storeI (b := E.u+t) (IPR.addN (IPR.var (by rw [hl]; exact l4))
      (IPR.const (n := t) (by push_cast; omega)) (cS _ (by omega))) he (by omega)
      (by simp only [Expr.cost]; omega) fun σ'' e1 e2 e3 => ?_
    exact (h σ'' (by rw [e1, hl]) (hD.step rfl (fun o' => by beta_reduce; omega) e2 e3)).mono
      (by simp only [Expr.cost]; omega) (fun _ _ h => h)
  have vr : ∀ (σ' : State) (r' : Set ℤ) (y t : ℕ), σ'.loc = σ.loc → y < 24 → t < 11 →
      E.vals.getD y 0 = E.hdr.getD t 0 → IPR lim σ' r' (v y) (E.tv t : ℤ) :=
    fun σ' r' y t hl hy ht e => IPR.var (by rw [hl, hR.get y hy rfl, tvk t ht, e])
  have z0 : ∀ (σ' : State) (r' : Set ℤ) (t : ℕ), 8 ≤ t → t < 11 →
      IPR lim σ' r' (k 0) (E.tv t : ℤ) := fun σ' r' t h1 h2 => by
    have : E.tv t = 0 := by
      rw [tvk t h2]; interval_cases t <;> rfl
    rw [this]; exact IPR.const (by push_cast; omega)
  unfold h2q3s7aCHead
  refine IEnds.storeI (b := E.u+0) (IPR.var l4) (vr σ r 15 0 rfl (by decide) (by decide) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 e1 e2 e3 => ?_
  have d1 := hD0.step (D' := fun o => o < 0+1) (o := 0) rfl (fun o' => by beta_reduce; simp) e2 e3
  refine st 1 σ1 _ _ _ _ _ e1 (by decide) (vr σ1 _ 16 1 e1 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d1 (fun σ2 l2 d2 => ?_) (by simp only [Expr.cost]; omega)
  refine st 2 σ2 _ _ _ _ _ l2 (by decide) (vr σ2 _ 8 2 l2 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d2 (fun σ3 l3 d3 => ?_) (by simp only [Expr.cost]; omega)
  refine st 3 σ3 _ _ _ _ _ l3 (by decide) (vr σ3 _ 19 3 l3 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d3 (fun σ4 l4' d4 => ?_) (by simp only [Expr.cost]; omega)
  refine st 4 σ4 _ _ _ _ _ l4' (by decide) (vr σ4 _ 20 4 l4' (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d4 (fun σ5 l5 d5 => ?_) (by simp only [Expr.cost]; omega)
  refine st 5 σ5 _ _ _ _ _ l5 (by decide) (vr σ5 _ 21 5 l5 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d5 (fun σ6 l6 d6 => ?_) (by simp only [Expr.cost]; omega)
  refine st 6 σ6 _ _ _ _ _ l6 (by decide) (vr σ6 _ 22 6 l6 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d6 (fun σ7 l7 d7 => ?_) (by simp only [Expr.cost]; omega)
  refine st 7 σ7 _ _ _ _ _ l7 (by decide) (vr σ7 _ 23 7 l7 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d7 (fun σ8 l8 d8 => ?_) (by simp only [Expr.cost]; omega)
  refine st 8 σ8 _ _ _ _ _ l8 (by decide) (z0 σ8 _ 8 (by decide) (by decide))
    (by simp [Expr.cost]) d8 (fun σ9 l9 d9 => ?_) (by simp only [Expr.cost]; omega)
  refine st 9 σ9 _ _ _ _ _ l9 (by decide) (z0 σ9 _ 9 (by decide) (by decide))
    (by simp [Expr.cost]) d9 (fun σ10 l10 d10 => ?_) (by simp only [Expr.cost]; omega)
  refine st 10 σ10 _ _ _ _ _ l10 (by decide) (z0 σ10 _ 10 (by decide) (by decide))
    (by simp [Expr.cost]) d10 (fun σ11 l11 d11 => ?_) (by simp only [Expr.cost]; omega)
  have g : ∀ y, y < 24 → σ11.loc y = ((E.vals.getD y 0 : ℕ) : ℤ) := fun y hy => by
    rw [l11]; exact hR y hy
  have q6 : σ11.loc 6 = (E.dg : ℤ) := by rw [l11]; exact hR.get 6 (by decide) rfl
  have q3 : σ11.loc 3 = (E.f : ℤ) := by rw [l11]; exact hR.get 3 (by decide) rfl
  have q8 : σ11.loc 8 = (E.L : ℤ) := by rw [l11]; exact hR.get 8 (by decide) rfl
  refine IEnds.setL (IPR.addN (IPR.var q6) (IPR.mulN (IPR.var q3)
    (IPR.addN (IPR.var q8) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ hL1)) (cS _ (by omega))) (cS _ hw24)) (by simp only [Expr.cost]; omega)
    fun σ' a1 o1 m1 => ⟨fun y hy => by rw [o1 y (by omega)]; exact g y hy, a1, ?_⟩
  rw [m1]; exact d11

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCtxCell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, one shell (`ρ_d`, `sizes d`, `w_d`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section


/-- The offsets written after `e` shells. -/
def h2q3s7aCellD (L e o : ℕ) : Prop :=
  o < 11 ∨ (11 ≤ o ∧ o < 11+e) ∨ (11+(L+1) ≤ o ∧ o < 11+(L+1)+e) ∨
    (11+2*(L+1) ≤ o ∧ o < 11+2*(L+1)+e)

theorem h2q3s7a_tv_rho (E : H2q3s7aC) (e : ℕ) (he : e ≤ E.L) : E.tv (11+e) = E.rho e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem h2q3s7a_tv_w (E : H2q3s7aC) (e : ℕ) (he : e ≤ E.L) :
    E.tv (11+(E.L+1)+e) = E.w e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem h2q3s7a_tv_sz (E : H2q3s7aC) (e : ℕ) : E.tv (11+2*(E.L+1)+e) = E.sz e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega

/-- The facts one shell needs. -/
structure H2q3s7aCPure (E : H2q3s7aC) (lim : Limits) : Prop where
  mono : ∀ t, t < E.L → E.sz t ≤ E.sz (t+1)
  hsz : E.sz E.L ≤ E.h
  good : ∀ t, t ≤ E.L → E.rho t ≤ E.sh t
  den : ∀ t, 1 ≤ E.den t
  wd : ∀ t, (((E.num t+E.den t+1)*E.h : ℕ) : ℤ) ≤ lim.word

theorem h2q3s7a_sz_le_h {E : H2q3s7aC} {lim : Limits} (hp : H2q3s7aCPure E lim) (t : ℕ)
    (ht : t ≤ E.L) : E.sz t ≤ E.h := by
  have : ∀ m, m ≤ E.L → E.sz (E.L-m) ≤ E.sz E.L := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := hp.mono (E.L-(m+1)) (by omega)
      rw [show E.L-(m+1)+1 = E.L-m by omega] at this
      exact this.trans (ih (by omega))
  have h1 := this (E.L-t) (by omega)
  rw [show E.L-(E.L-t) = t by omega] at h1
  exact h1.trans hp.hsz

theorem h2q3s7a_sh_le_h {E : H2q3s7aC} {lim : Limits} (hp : H2q3s7aCPure E lim) (e : ℕ)
    (he : e ≤ E.L) : E.sh e ≤ E.h := by
  unfold H2q3s7aC.sh
  split_ifs with h
  · have := h2q3s7a_sz_le_h hp (e+1) (by omega)
    omega
  · omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `w_d` for `j ≤ d`. -/
theorem h2q3s7a_cw {E : H2q3s7aC} {menu Tm e : ℕ} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hdep : d < lim.depth) (hR : E.LRegs σ.loc) (h25 : σ.loc 25 = (e : ℤ))
    (h26 : σ.loc 26 = (E.rho e : ℤ)) (h27 : σ.loc 27 = (E.sh e : ℤ)) (hje : E.j ≤ e)
    (hgood : E.rho e ≤ E.sh e) (hsh : E.sh e ≤ E.h) (hew : (e : ℤ) ≤ lim.word) (heL : e ≤ E.L) (hden : 1 ≤ E.den (e-E.j))
    (hW : (((E.num (e-E.j)+E.den (e-E.j)+1)*E.h : ℕ) : ℤ) ≤ lim.word)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (h2q3s7aCW menu) σ r (2*Tm+24*E.h+60) fun σ' r' =>
      σ'.loc 32 = (E.w e : ℤ) ∧ (∀ y, y < 28 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hm : E.sh e-E.rho e ≤ E.h := by omega
  have cW : ∀ x : ℕ, x ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h → (x : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hW
  have hh1 : E.h ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h := Nat.le_mul_of_pos_left _ (by omega)
  have l17 : σ.loc 17 = (E.a : ℤ) := hR.get 17 (by decide) rfl
  have l18 : σ.loc 18 = (E.i : ℤ) := hR.get 18 (by decide) rfl
  have l19 : σ.loc 19 = (E.j : ℤ) := hR.get 19 (by decide) rfl
  have l8 : σ.loc 8 = (E.L : ℤ) := hR.get 8 (by decide) rfl
  unfold h2q3s7aCW
  refine IEnds.setI (IPR.subN (IPR.var h27) (IPR.var h26) hgood (cW _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ1 a1 o1 m1 => ?_
  have q : ∀ y, y < 28 → σ1.loc y = σ.loc y := fun y hy => o1 y (by omega)
  have hje' : E.j ≤ e := hje
  refine IEnds.callI (by rw [m1]; exact hmenu 1 (e-E.j) σ.mem r (Or.inl rfl) (by omega))
    (.cons (IPR.var (by rw [q 17 (by decide)]; exact l17)) (.cons (IPR.var (by rw [q 18 (by decide)]; exact l18))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.subN (IPR.var (by rw [q 25 (by decide)]; exact h25))
        (IPR.var (by rw [q 19 (by decide)]; exact l19)) hje hew)
      (.cons (IPR.var (by rw [q 8 (by decide)]; exact l8)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ2 r2 ⟨hret, hμ2, hr2⟩ σ2 a2 o2 m2
  subst r2
  have q2 : ∀ y, y < 28 → σ2.loc y = σ.loc y := fun y hy => by rw [o2 y (by omega)]; exact q y hy
  refine IEnds.callI (by rw [m2, hμ2]; exact hmenu 2 (e-E.j) σ.mem r (Or.inr rfl) (by omega))
    (.cons (IPR.var (by rw [q2 17 (by decide)]; exact l17)) (.cons (IPR.var (by rw [q2 18 (by decide)]; exact l18))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.subN (IPR.var (by rw [q2 25 (by decide)]; exact h25))
        (IPR.var (by rw [q2 19 (by decide)]; exact l19)) hje hew)
      (.cons (IPR.var (by rw [q2 8 (by decide)]; exact l8)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret' μ3 r3 ⟨hret', hμ3, hr3⟩ σ3 a3 o3 m3
  subst r3
  have q3 : ∀ y, y < 28 → σ3.loc y = σ.loc y := fun y hy => by rw [o3 y (by omega)]; exact q2 y hy
  have b28 : σ3.loc 28 = ((E.sh e-E.rho e : ℕ) : ℤ) := by
    rw [o3 28 (by decide), o2 28 (by decide)]; exact a1
  have b29 : σ3.loc 29 = (E.num (e-E.j) : ℤ) := by
    rw [o3 29 (by decide), a2, hret]; simp
  have b30 : σ3.loc 30 = (E.den (e-E.j) : ℤ) := by rw [a3, hret']; simp
  have hNm : E.num (e-E.j)*(E.sh e-E.rho e) ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h :=
    Nat.mul_le_mul (by omega) hm
  refine IEnds.setI (IPR.mulN (IPR.var b29) (IPR.var b28) (cW _ hNm))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ5 a5 o5 m5 => ?_
  have hmd : (E.sh e-E.rho e)*E.den (e-E.j)+(E.sh e-E.rho e) ≤
      (E.num (e-E.j)+E.den (e-E.j)+1)*E.h := by
    have := Nat.mul_le_mul (le_refl (E.den (e-E.j)+1)) hm
    nlinarith
  refine (h2q3s7a_wloop (i := 33) (rm := 28) (rN := 31) (rden := 30) (rw := 32) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [o5 28 (by decide), o4 28 (by decide)]; exact b28)
    (by rw [o5 31 (by decide)]; exact a4)
    (by rw [o5 30 (by decide), o4 30 (by decide)]; exact b30) a5 hden (cW _ hmd)).mono
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ6 r6 ⟨a6, o6, m6, hr6⟩
  refine ⟨?_, fun y hy => ?_, by rw [m6, m5, m4, m3, hμ3], hr6⟩
  · rw [a6]
    unfold H2q3s7aC.w
    rw [if_pos hje]
  · rw [o6 y (by omega) (by omega), o5 y (by omega), o4 y (by omega)]; exact q3 y hy

/-- One shell `e`. -/
theorem h2q3s7a_ccell {E : H2q3s7aC} {menu Tm e : ℕ} {σ : State} {r r0 : Set ℤ} {μ0 : ℕ → ℤ}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ0 r0) (hp : H2q3s7aCPure E lim)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hR : E.LRegs σ.loc) (h24 : σ.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ))
    (h25 : σ.loc 25 = (e : ℤ)) (he : e < E.L+1)
    (hD : E.Done μ0 r0 (h2q3s7aCellD E.L e) σ.mem r)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (h2q3s7aCCell menu) σ r (2*Tm+24*E.h+200) fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧ σ'.loc 25 = (e : ℤ) ∧
      E.Done μ0 r0 (h2q3s7aCellD E.L (e+1)) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hh : E.h ≤ (E.num 0+E.den 0+1)*E.h := Nat.le_mul_of_pos_left _ (by omega)
  have cH : ∀ x : ℕ, x ≤ E.h → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.trans hh) (hp.wd 0)
  have rS := hM.rS
  have rowS := hM.rowS
  have hrow : E.row = E.unitTab+(E.tau*E.F+E.f)*(E.L+2) := rfl
  have l4 : σ.loc 4 = (E.u : ℤ) := hR.get 4 (by decide) rfl
  have l8 : σ.loc 8 = (E.L : ℤ) := hR.get 8 (by decide) rfl
  have l14 : σ.loc 14 = (E.row : ℤ) := hR.get 14 (by decide) rfl
  have l19 : σ.loc 19 = (E.j : ℤ) := hR.get 19 (by decide) rfl
  -- reads below `top` see `μ0`
  have rd : ∀ {D : ℕ → Prop} {mem : ℕ → ℤ} {r' : Set ℤ} (y : ℕ), y < E.top →
      E.Done μ0 r0 D mem r' → mem y = μ0 y ∧ ((y : ℕ) : ℤ) ∈ r0 → mem y = μ0 y ∧ ((y : ℕ) : ℤ) ∈ r' :=
    fun y hy hD' h => ⟨h.1, hD'.1 h.2⟩
  have rd' : ∀ {D : ℕ → Prop} {mem : ℕ → ℤ} {r' : Set ℤ} (y : ℕ), y < E.top →
      E.Done μ0 r0 D mem r' → mem y = μ0 y :=
    fun y hy hD' => hD'.2.2 y fun o _ => by omega
  unfold h2q3s7aCCell
  -- ρ_e
  refine IEnds.setI (IPR.load (z := E.dg+E.f*(E.L+1)+e) (w := (E.rho e : ℤ))
    (IPR.addN (IPR.var h24) (IPR.var h25) (cS _ (by omega))) (by omega)
    (by rw [rd' _ (by omega) hD]; exact hM.rv e (by omega)) (hD.1 (hM.rl e (by omega))))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  have hD1 : E.Done μ0 r0 (h2q3s7aCellD E.L e) σ1.mem r := by rw [m1]; exact hD
  have g1 : ∀ y, y < 26 → σ1.loc y = σ.loc y := fun y hy => o1 y (by omega)
  refine IEnds.storeI (b := E.u+11+e) (IPR.addN (IPR.addN (IPR.var (by rw [g1 4 (by decide)]; exact l4))
    (IPR.const (n := 11) (by push_cast; omega)) (cS _ (by omega)))
    (IPR.var (by rw [g1 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.var (z := ((E.tv (11+e) : ℕ) : ℤ)) (by rw [a1, h2q3s7a_tv_rho E e (by omega)]))
    (by omega) (by simp only [Expr.cost]; omega) fun σ2 l2 v2 o2 => ?_
  have hD2 := hD1.step (D' := fun o => h2q3s7aCellD E.L e o ∨ o = 11+e) (by omega) (fun _ => Iff.rfl) v2 o2
  -- sizes e
  have g2 : ∀ y, y < 26 → σ2.loc y = σ.loc y := fun y hy => by rw [l2]; exact g1 y hy
  refine IEnds.storeI (b := E.u+11+(E.L+1)+(E.L+1)+e) (IPR.addN (IPR.addN (IPR.addN (IPR.addN
    (IPR.var (by rw [g2 4 (by decide)]; exact l4)) (IPR.const (n := 11) (by push_cast; omega))
      (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g2 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g2 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (by rw [g2 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.load (z := E.row+1+e) (w := ((E.tv (11+2*(E.L+1)+e) : ℕ) : ℤ))
      (IPR.addN (IPR.addN (IPR.var (by rw [g2 14 (by decide)]; exact l14))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
        (IPR.var (by rw [g2 25 (by decide)]; exact h25)) (cS _ (by omega))) (by omega)
      (by rw [rd' _ (by omega) hD2, h2q3s7a_tv_sz]; exact hM.szv e (by omega))
      (hD2.1 (by have := hM.rowl (1+e) (by omega); rwa [Nat.add_assoc])))
    (by omega) (by simp only [Expr.cost]; omega) fun σ3 l3 v3 o3 => ?_
  have hD3 := hD2.step (D' := fun o => (h2q3s7aCellD E.L e o ∨ o = 11+e) ∨ o = 11+2*(E.L+1)+e)
    (by omega) (fun _ => Iff.rfl) v3 o3
  have g3 : ∀ y, y < 26 → σ3.loc y = σ.loc y := fun y hy => by rw [l3]; exact g2 y hy
  -- the shell size
  refine IEnds.iteI 20 (ICR.lt (IPR.var (z := (e : ℤ)) (by rw [g3 25 (by decide)]; exact h25))
    (IPR.var (z := (E.L : ℤ)) (by rw [g3 8 (by decide)]; exact l8)))
    (Q₁ := fun σ' r' => σ'.loc 27 = (E.sh e : ℤ) ∧ (∀ y, y ≠ 27 → σ'.loc y = σ3.loc y) ∧
      σ'.mem = σ3.mem ∧ r' = insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ)
        (insert ((E.u+11+e : ℕ) : ℤ) r)) (fun h => ?_) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · have heL : e < E.L := by exact_mod_cast h
    have hmo := hp.mono e heL
    have hsh : E.sh e = E.sz (e+1)-E.sz e := by unfold H2q3s7aC.sh; rw [if_pos heL]
    have hsL := h2q3s7a_sz_le_h hp (e+1) (by omega)
    refine IEnds.setL (IPR.subN
      (IPR.load (z := E.row+e+2) (w := (E.sz (e+1) : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 25 (by decide)]; exact h25))
        (cS _ (by omega))) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv (e+1) (by omega)
            rwa [show E.row+1+(e+1) = E.row+e+2 by omega] at this)
        (hD3.1 (by have := hM.rowl (e+2) (by omega); rwa [← Nat.add_assoc] at this)))
      (IPR.load (z := E.row+e+1) (w := (E.sz e : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 25 (by decide)]; exact h25))
        (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv e (by omega)
            rwa [show E.row+1+e = E.row+e+1 by omega] at this)
        (hD3.1 (by have := hM.rowl (e+1) (by omega); rwa [← Nat.add_assoc] at this)))
      hmo (cH _ hsL)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨by rw [a', hsh], o', m', rfl⟩
  · have heL : e = E.L := by
      have : ¬ (e : ℤ) < E.L := h
      omega
    have hsh : E.sh e = E.h-E.sz E.L := by unfold H2q3s7aC.sh; rw [if_neg (by omega)]
    refine IEnds.setL (IPR.subN
      (IPR.load (z := E.row) (w := (E.h : ℤ)) (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (by omega)
        (by rw [rd' _ (by omega) hD3]; exact hM.hv)
        (hD3.1 (by simpa using hM.rowl 0 (by omega))))
      (IPR.load (z := E.row+E.L+1) (w := (E.sz E.L : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 8 (by decide)]; exact l8))
        (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv E.L le_rfl
            rwa [show E.row+1+E.L = E.row+E.L+1 by omega] at this)
        (hD3.1 (by have := hM.rowl (E.L+1) (by omega); rwa [← Nat.add_assoc] at this)))
      hp.hsz (cH _ le_rfl)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨by rw [a', hsh], o', m', rfl⟩
  rintro σ4 r4 ⟨a4, o4, m4, hr4⟩
  subst hr4
  have g4 : ∀ y, y < 26 → σ4.loc y = σ.loc y := fun y hy => by rw [o4 y (by omega)]; exact g3 y hy
  have hR4 : E.LRegs σ4.loc := hR.frame fun y hy => g4 y (by omega)
  have b26 : σ4.loc 26 = (E.rho e : ℤ) := by rw [o4 26 (by decide), l3, l2]; exact a1
  -- `w_e`
  refine IEnds.iteI (2*Tm+24*E.h+60) (ICR.lt (IPR.var (z := (e : ℤ)) (by rw [g4 25 (by decide)]; exact h25))
    (IPR.var (z := (E.j : ℤ)) (by rw [g4 19 (by decide)]; exact l19)))
    (Q₁ := fun σ' r' => σ'.loc 32 = (E.w e : ℤ) ∧ (∀ y, y < 28 → σ'.loc y = σ4.loc y) ∧
      σ'.mem = σ4.mem ∧ r' = insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ)
        (insert ((E.u+11+e : ℕ) : ℤ) r)) (fun h => ?_) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · have hej : e < E.j := by exact_mod_cast h
    refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨?_, fun y hy => o' y (by omega), m', rfl⟩
    rw [a']; unfold H2q3s7aC.w; rw [if_neg (by omega)]
  · have hje : E.j ≤ e := by
      have : ¬ (e : ℤ) < E.j := h
      omega
    exact h2q3s7a_cw hS hdep hR4 (by rw [g4 25 (by decide)]; exact h25) b26 a4 hje
      (hp.good e (by omega)) (h2q3s7a_sh_le_h hp e (by omega)) (cS _ (by omega)) (by omega) (hp.den _) (hp.wd _) hmenu
  rintro σ5 r5 ⟨a5, o5, m5, hr5⟩
  subst hr5
  have g5 : ∀ y, y < 26 → σ5.loc y = σ.loc y := fun y hy => by rw [o5 y (by omega)]; exact g4 y hy
  refine IEnds.storeL (b := E.u+11+(E.L+1)+e) (IPR.addN (IPR.addN (IPR.addN
    (IPR.var (by rw [g5 4 (by decide)]; exact l4)) (IPR.const (n := 11) (by push_cast; omega))
      (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g5 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (by rw [g5 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.var (z := ((E.tv (11+(E.L+1)+e) : ℕ) : ℤ)) (by rw [a5, h2q3s7a_tv_w E e (by omega)]))
    (by omega) (by simp only [Expr.cost, Cond.cost]; omega) fun σ6 l6 v6 o6 => ?_
  refine ⟨hR.frame fun y hy => by rw [l6]; exact g5 y (by omega), by rw [l6, g5 24 (by decide)]; exact h24,
    by rw [l6, g5 25 (by decide)]; exact h25, ?_⟩
  have hD4 : E.Done μ0 r0 (fun o => (h2q3s7aCellD E.L e o ∨ o = 11+e) ∨ o = 11+2*(E.L+1)+e) σ5.mem
      (insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ) (insert ((E.u+11+e : ℕ) : ℤ) r)) := by
    rw [m5, m4]; exact hD3
  refine (hD4.step (o := 11+(E.L+1)+e) (by omega) (fun _ => Iff.rfl) v6 o6).congr fun o => ?_
  unfold h2q3s7aCellD
  omega

/-- All shells. -/
theorem h2q3s7a_cloop {E : H2q3s7aC} {menu Tm : ℕ} {σ : State} {r r0 : Set ℤ} {μ0 : ℕ → ℤ}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ0 r0) (hp : H2q3s7aCPure E lim)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hR : E.LRegs σ.loc) (h24 : σ.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ))
    (hD : E.Done μ0 r0 (fun o => o < 11) σ.mem r)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (Stmt.for 25 (v 8 +' k 1) (h2q3s7aCCell menu)) σ r
      ((E.L+1)*(2*Tm+24*E.h+220)+10) fun σ' r' =>
      E.LRegs σ'.loc ∧ E.Done μ0 r0 (h2q3s7aCellD E.L (E.L+1)) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have upd : ∀ (σ' : State) (x : ℕ) (z : ℤ), 25 ≤ x → x ≠ 24 →
      E.LRegs σ'.loc → σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) →
      E.LRegs (Function.update σ'.loc x z) ∧
        Function.update σ'.loc x z 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) := fun σ' x z h1 h2 hR' h24' =>
    ⟨hR'.frame fun y hy => by simp [Function.update_apply, show y ≠ x by omega],
      by simp [Function.update_apply, show (24 : ℕ) ≠ x by omega, h24']⟩
  refine IEnds.for (fun e σ' r' => E.LRegs σ'.loc ∧
      σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧ E.Done μ0 r0 (h2q3s7aCellD E.L e) σ'.mem r')
    (E.L+1) (2*Tm+24*E.h+200) ⟨(upd σ 25 0 le_rfl (by decide) hR h24).1,
      (upd σ 25 0 le_rfl (by decide) hR h24).2,
      hD.congr fun o => by unfold h2q3s7aCellD; omega⟩ ?_ ?_ ?_
    (cS _ (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro e σ1 r1 he h25 ⟨hR1, a24, hD1⟩
    refine (h2q3s7a_ccell hS hdep hM hp hTu hU hR1 a24 h25 he hD1 hmenu).mono le_rfl ?_
    rintro σ2 r2 ⟨hR2, b24, b25, hD2⟩
    exact ⟨b25, (upd σ2 25 ((e : ℤ)+1) le_rfl (by decide) hR2 b24).1,
      (upd σ2 25 ((e : ℤ)+1) le_rfl (by decide) hR2 b24).2, hD2⟩
  · rintro σ' r' - ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.addN (IPR.var (hR'.get 8 (by decide) rfl)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aCtxBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the body of `ctx`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_ctx_ends {E : H2q3s7aC} {menu consts Tm Tc : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {Rc : (ℕ → ℤ) → Set ℤ → ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ r) (hp : H2q3s7aCPure E lim)
    (hTop : E.top ≤ lim.space) (hf : E.f < E.F) (hjL : E.j ≤ E.L)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hmenu0 : IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r Tm
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r))
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r))
    (hcons : ∀ (μ1 : ℕ → ℤ) (r1 : Set ℤ), E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 →
      IMeets lim P consts (d+1) [(E.u : ℤ),(E.sc : ℤ)] μ1 r1 Tc (Rc μ1 r1)) :
    IEnds lim P d (h2q3s7aCtxBody menu consts)
      ⟨frame [(E.g : ℤ),(E.tau : ℤ),(E.code : ℤ),(E.f : ℤ),(E.u : ℤ),(E.sc : ℤ),(E.dg : ℤ)], μ⟩ r
      (Tm+(E.L+1)*(2*Tm+24*E.h+220)+Tc+1100) fun σ' r' =>
      ∃ μ1 r1 ret, E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 ∧ Rc μ1 r1 ret σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hloop := fun {σ : State} {r1 : Set ℤ} => @h2q3s7a_cloop lim P d E menu Tm σ r1 r μ hS hdep hM hp hTu hU
  generalize hX : (E.L+1)*(2*Tm+24*E.h+220) = X at hloop ⊢
  unfold h2q3s7aCtxBody
  refine IEnds.thenI (Tm+800) (h2q3s7a_cload hS hM hTop hdep hf hjL hmenu0 rfl rfl rfl rfl rfl rfl rfl rfl)
    (by omega) ?_
  rintro σ1 r1 ⟨hR1, m1, hr1⟩
  subst hr1
  refine IEnds.thenI 200 (h2q3s7a_chead hS hR1 (by omega) (by have := hM.rS; omega) (by omega)) (by omega) ?_
  rintro σ2 r2 ⟨hR2, a24, hD2⟩
  rw [m1] at hD2
  refine IEnds.thenI (X+10) (hloop hR2 a24 hD2 hmenu) (by simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) ?_
  rintro σ3 r3 ⟨hR3, hD3⟩
  refine IEnds.callI (hcons σ3.mem r3 hD3)
    (.cons (IPR.var (hR3.get 4 (by decide) rfl)) (.cons (IPR.var (hR3.get 5 (by decide) rfl)) .nil)) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Nat.sub_sub]
        exact Nat.le_sub_of_add_le (by omega)) ?_
  rintro ret μ4 r4 hRc σ4 - - m4
  exact IEnds.setL (IPR.const (n := 0) (by push_cast; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Nat.sub_sub]
        exact Nat.le_sub_of_add_le (by omega))
    fun σ' _ _ m' => ⟨σ3.mem, r3, ret, hD3, by rw [m', m4]; exact hRc⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aSpecA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the menu as a procedure, and word facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The size of the compiled menu: mixtures, actions, depths and owner lists. -/
def h2q3s7aMS (C : MixCert) : ℕ :=
  (PriceTreeReplay.decodedMenu C.g C.tree).length +
    ((PriceTreeReplay.decodedMenu C.g C.tree).map fun acts =>
      acts.length+(acts.map fun a => a.depth+a.owners.length).sum).sum

theorem h2q3s7a_MS_menu (C : MixCert) :
    (PriceTreeReplay.decodedMenu C.g C.tree).length ≤ h2q3s7aMS C := Nat.le_add_right _ _

theorem h2q3s7a_MS_acts (C : MixCert) :
    ∀ acts ∈ PriceTreeReplay.decodedMenu C.g C.tree,
      acts.length+(acts.map fun a => a.depth+a.owners.length).sum ≤ h2q3s7aMS C := by
  intro acts h
  have := List.le_sum_of_mem (List.mem_map.2 ⟨acts, h, rfl⟩) (xs := (PriceTreeReplay.decodedMenu C.g C.tree).map
    fun acts => acts.length+(acts.map fun a => a.depth+a.owners.length).sum)
  unfold h2q3s7aMS
  omega

theorem h2q3s7a_MS_act (C : MixCert) :
    ∀ acts ∈ PriceTreeReplay.decodedMenu C.g C.tree, ∀ act ∈ acts,
      act.depth ≤ h2q3s7aMS C ∧ act.owners.length ≤ h2q3s7aMS C := by
  intro acts h act ha
  have h1 := h2q3s7a_MS_acts C acts h
  have := List.le_sum_of_mem (List.mem_map.2 ⟨act, ha, rfl⟩) (xs := acts.map fun a => a.depth+a.owners.length)
  omega

theorem h2q3s7a_unitWord_mono {n n' : ℕ} (L : ℕ) (h : n ≤ n') :
    h2Q3SUnitWord n L ≤ h2Q3SUnitWord n' L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem h2q3s7a_unitWord_ge (n L : ℕ) : 2*(n+1) ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : n+2 ≤ (n+2)^(L+8) := Nat.le_self_pow (by omega) _
  have h2 : 2 ≤ 2^(14*n+10) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

theorem h2q3s7a_unitWord_L (n L : ℕ) : L+1 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : L+1 < 2^(L+8) := by
    have := Nat.lt_two_pow_self (n := L+8)
    omega
  have h2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ 2^(14*n+10) := Nat.one_le_two_pow
  nlinarith

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The menu procedure, called. -/
theorem h2q3s7a_menu_meets (C : MixCert) {pm : ℕ}
    (hP : P[pm]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)))
    (hS : Std lim) (hO : ((h2Q3SOwnW C : ℕ) : ℤ) ≤ lim.word) (b : PriceTreeReplay.MenuAction C.g C.tree)
    {mode t L : ℕ} (hm : mode ≤ 2) (htw : (t : ℤ) ≤ lim.word) (hL : (L : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r : Set ℤ) :
    IMeets lim P pm d [(b.1.val : ℤ),(b.2.val : ℤ),(mode : ℤ),(t : ℤ),(L : ℤ)] μ r
      (80*h2q3s7aMS C+80) fun ret μ' r' =>
        ret = (h2q3s7aMenuVal b.action mode t L : ℤ) ∧ μ' = μ ∧ r' = r := by
  have cO : ∀ x, x < h2Q3SOwnW C → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.le) hO
  refine ⟨_, hP, ?_⟩
  have := h2q3s7a_menu_ends (P := P) (d := d) (μ := μ) (r := r) (t := t) (L := L) (B := h2Q3SOwnW C)
    (S := h2q3s7aMS C) hS hO (h2q3s7a_MS_menu C)
    (fun acts h => le_trans (Nat.le_add_right _ _) (h2q3s7a_MS_acts C acts h)) (h2q3s7a_MS_act C)
    ?_ b.1.isLt b.2.isLt hm (cO _ (lt_of_lt_of_le b.1.isLt (h2Q3SOwnW_menu C).le))
    (cO _ (lt_of_lt_of_le b.2.isLt (h2Q3SOwnW_idx C b).le)) htw hL
  · exact this.mono le_rfl fun σ' r' h => h
  · intro acts ha act hact u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hact
    have hb := h2Q3SOwnW_bound C ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ u hu
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aSpecV` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_in_mem {r : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (i : ℕ) (hi' : i < l) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h.2.2 (i : ℤ) (by positivity) (by exact_mod_cast hi')
  push_cast; exact this

theorem h2q3s7a_idx_lt {T F M τ f t : ℕ} (hτ : τ < T) (hf : f < F) (ht : t < M) :
    (τ*F+f)*M+t < T*F*M := by
  have h1 : τ*F+f+1 ≤ T*F := by
    have : (τ+1)*F ≤ T*F := Nat.mul_le_mul_right _ hτ
    rw [Nat.succ_mul] at this
    omega
  have h2 : (τ*F+f+1)*M ≤ T*F*M := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_valid_meets (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    {NC : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {g top : ℕ} (τ : Fin T) {code dg pv : ℕ}
    (hP : P[pv]? = some h2q3s7aValidBody)
    (hG : H2Q3SGlobAt C G sel NC μ r g top) (htop : top ≤ lim.space)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 top dg (F*((G.fam τ).L+1))) (hS : Std lim)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P pv d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r (100*((F+1)*((G.fam τ).L+2)))
      (fun ret μ' r' => (ret = 1 ↔ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) ∧
        (ret = 0 ∨ ret = 1) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := hG
  obtain ⟨hL, -⟩ := hfam τ
  subst hL
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hτ := τ.isLt
  have hdgS := hdgIn.2.1
  have huS := hunitIn.2.1
  have hgS := hgIn.2.1
  obtain ⟨V, hV⟩ : ∃ V, V = h2q3s7aVOf (G.fam τ) g τ.val code dg D.anchor unitTab := ⟨_, rfl⟩
  have eF : V.F = F := by rw [hV]; rfl
  have eL : V.L = (G.fam τ).L := by rw [hV]; rfl
  have eg : V.g = g := by rw [hV]; rfl
  have et : V.tau = τ.val := by rw [hV]; rfl
  have eu : V.unitTab = unitTab := by rw [hV]; rfl
  have ea : V.anchor = D.anchor := by rw [hV]; rfl
  have edg : V.dg = dg := by rw [hV]; rfl
  have ecode : V.code = code := by rw [hV]; rfl
  have erho : ∀ f e, V.rho f e = code/((G.fam τ).nmax+1)^(f*((G.fam τ).L+1)+e) % ((G.fam τ).nmax+1) := by
    intro f e; rw [hV]; rfl
  have ehh : ∀ f (hf : f < F), V.hh f = ((G.fam τ).U ⟨f, hf⟩).h := by
    intro f hf; rw [hV]; simp only [h2q3s7aVOf]; rw [dif_pos hf]
  have esz : ∀ f t (hf : f < F), V.sz f t = ((G.fam τ).U ⟨f, hf⟩).sizes t := by
    intro f t hf; rw [hV]; simp only [h2q3s7aVOf]; rw [dif_pos hf]
  have hrow : ∀ f, V.row f = unitTab+(τ.val*F+f)*((G.fam τ).L+2) := fun f => by
    unfold H2q3s7aV.row; rw [eu, et, eF, eL]
  have hM : V.Mem μ r lim := by
    refine ⟨fun f e hf he => ?_, fun f e hf he => ?_, ?_, fun f hf => ?_,
      fun f t hf ht => ?_, fun f t hf ht => ?_, fun f hf => ?_, fun f t hf ht => ?_, fun f hf => ?_⟩
    · rw [edg, erho]; rw [eL] at he ⊢; rw [eF] at hf
      exact hdg ⟨f, hf⟩ ⟨e, he⟩
    · rw [edg]; rw [eL] at he ⊢; rw [eF] at hf
      have hi : f*((G.fam τ).L+1)+e < F*((G.fam τ).L+1) := by
        have : (f+1)*((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := Nat.mul_le_mul_right _ hf
        rw [Nat.succ_mul] at this; omega
      have := h2q3s7a_in_mem hdgIn _ hi
      rwa [← Nat.add_assoc] at this
    · rw [edg, eF, eL]; omega
    · rw [eF] at hf
      rw [hrow, ehh f hf]
      have := hunit τ ⟨f, hf⟩ 0 (by simp)
      simpa using this
    · rw [eF] at hf; rw [eL] at ht
      rw [esz f t hf]
      have := hunit τ ⟨f, hf⟩ (t+1) (by simp; omega)
      rw [show unitTab+(τ.val*F+f)*((G.fam τ).L+2)+(t+1) = V.row f+1+t by rw [hrow]; omega] at this
      rw [this]
      simp
    · rw [eF] at hf; rw [eL] at ht
      have := h2q3s7a_in_mem hunitIn _ (h2q3s7a_idx_lt hτ hf ht)
      rwa [← Nat.add_assoc, ← hrow] at this
    · rw [eF] at hf; rw [eL, hrow]
      have := h2q3s7a_idx_lt hτ hf (show (G.fam τ).L+1 < (G.fam τ).L+2 by omega)
      omega
    · rw [eF] at hf; rw [eL] at ht
      rw [esz f t hf, esz f (t+1) hf]
      exact ((G.fam τ).U ⟨f, hf⟩).hmono (Nat.le_succ t)
    · rw [eF] at hf
      rw [eL, esz f _ hf, ehh f hf]
      have := ((G.fam τ).U ⟨f, hf⟩).hsize
      rwa [(G.fam τ).hL ⟨f, hf⟩] at this
  have hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ ∑ f : Fin F, (((G.fam τ).U f).n+1) := by
    rw [eF, Finset.sum_range]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [ehh f.val f.isLt, Fin.eta]
    have := ((G.fam τ).U f).hh
    omega
  have hg1 : μ (V.g+1) = V.F := by rw [eg, eF]; exact hSeg 1 (by simp)
  have hg2 : μ (V.g+2) = V.L := by rw [eg, eL]; exact hSeg 2 (by simp)
  have hg5 : μ (V.g+5) = V.unitTab := by rw [eg, eu]; exact hSeg 5 (by simp)
  have hg9 : μ (V.g+9) = V.anchor := by rw [eg, ea]; exact hSeg 9 (by simp)
  have hgl : ∀ i, i < 10 → ((V.g+i : ℕ) : ℤ) ∈ r := fun i hi => by
    rw [eg]; exact h2q3s7a_in_mem hgIn i hi
  have hFS : V.F ≤ lim.space := by
    rw [eF]
    rcases Nat.eq_zero_or_pos F with h | h
    · omega
    · have : F ≤ F*((G.fam τ).L+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space := by
    rw [eu, et, eF, eL]
    have : (τ.val+1)*F*((G.fam τ).L+2) ≤ T*F*((G.fam τ).L+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
    rw [Nat.succ_mul, Nat.add_mul] at this
    omega
  have hgS' : V.g+10 ≤ lim.space := by rw [eg]; omega
  have hLw : ((V.L+1 : ℕ) : ℤ) ≤ lim.word := by
    rw [eL]; exact le_trans (by exact_mod_cast h2q3s7a_unitWord_L _ _) hUW
  have hfr : (frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)]) =
      frame [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] := by rw [eg, et, ecode, edg]
  have hv := h2q3s7a_valid_iff (G.fam τ) g τ.val code dg D.anchor unitTab
  rw [← hV] at hv
  refine ⟨_, hP, ?_⟩
  have hE := h2q3s7a_valid_ends (P := P) (d := d) hS hM hsum hTot hFS hrowS hg1 hg2 hg5 hg9 hgl hgS' hLw
  rw [hfr] at hE
  refine hE.mono ?_ ?_
  · rw [eF, eL]
    nlinarith
  · rintro σ' r' ⟨h0, hm, hr⟩
    rw [eF, ea] at h0
    refine ⟨?_, ?_, hm, by rw [hr]⟩
    · rw [h0, hv]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun e => absurd e (by norm_num), fun h' => absurd h' h⟩
    · rw [h0]; split_ifs <;> simp

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aSpecC1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the written context is a `H2Q3SCtxRaw`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_ctxRaw {E : H2q3s7aC} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
    {μ0 mem : ℕ → ℤ} {r0 r : Set ℤ}
    (hD : E.Done μ0 r0 (h2q3s7aCellD E.L (E.L+1)) mem r)
    (hL : U.L = E.L) (hn : U.n = E.n) (hh : U.h = E.h) (hj : Ac.j = E.j)
    (hlenJ : (U.catalog Ac.j).length = E.lenJ) (hlenL : (U.catalog U.L).length = E.lenL)
    (hρ : ∀ d : Fin (U.L+1), ρ d = E.rho d.val) (hw : ∀ d : Fin (U.L+1), Ac.w d = E.w d.val)
    (hsz : ∀ t, U.sizes t = E.sz t) (hTu : E.top ≤ E.u)
    (hJ : Seg μ0 E.catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hJr : oracleLightDenseSpan r0 E.catJ ((U.L+2)*(U.catalog Ac.j).length))
    (hJS : E.catJ+(U.L+2)*(U.catalog Ac.j).length ≤ E.top)
    (hLs : Seg μ0 E.catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)))
    (hLr : oracleLightDenseSpan r0 E.catL ((U.L+2)*(U.catalog U.L).length))
    (hLS : E.catL+(U.L+2)*(U.catalog U.L).length ≤ E.top) :
    H2Q3SCtxRaw U Ac ρ 0 0 0 mem r E.u (E.u+h2Q3SCtxW U.L) := by
  have hall : ∀ o, o < 11+3*(E.L+1) → ((E.u+o : ℕ) : ℤ) ∈ r ∧ mem (E.u+o) = (E.tv o : ℤ) :=
    fun o ho => hD.2.1 o (by unfold h2q3s7aCellD; omega)
  have hout : ∀ y, y < E.u → mem y = μ0 y := fun y hy => hD.2.2 y fun o _ => by omega
  have hseg : ∀ {a l : ℕ} {xs : List ℤ}, Seg μ0 a xs → a+xs.length ≤ E.top → Seg mem a xs :=
    fun {a l xs} h hl i hi => by rw [hout _ (by omega)]; exact h i hi
  have hk : ∀ l : List (Hist U.n), (l.flatMap (h2Q3HistWords U.L)).length = (U.L+2)*l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih, h2Q3HistWords]; ring
  have hJlen := hk (U.catalog Ac.j)
  have hLlen := hk (U.catalog U.L)
  refine ⟨E.catJ, E.catL, ?_, ⟨Nat.zero_le _, le_rfl, fun i h0 hi => ?_⟩, hseg (l := 0) hJ (by omega),
    ⟨Nat.zero_le _, by unfold h2Q3SCtxW; omega, fun i h0 hi => hD.1 (hJr i h0 hi)⟩, Or.inl (by omega),
    hseg (l := 0) hLs (by omega),
    ⟨Nat.zero_le _, by unfold h2Q3SCtxW; omega, fun i h0 hi => hD.1 (hLr i h0 hi)⟩, Or.inl (by omega)⟩
  · unfold h2Q3SCtxWords
    refine seg_append.mpr ⟨seg_append.mpr ⟨seg_append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rw [(hall i (by omega)).2]
      have tvk : E.tv i = E.hdr.getD i 0 := if_pos (by omega)
      rw [tvk]
      have hlenJ' : (U.catalog E.j).length = E.lenJ := by rw [← hj]; exact hlenJ
      have hlenL' : (U.catalog E.L).length = E.lenL := by rw [← hL]; exact hlenL
      interval_cases i <;> simp [H2q3s7aC.hdr, hn, hh, hj, hlenJ', hlenL', hL]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_cons, List.length_nil, List.getElem_ofFn]
      rw [show E.u+11+i = E.u+(11+i) by omega, (hall (11+i) (by omega)).2,
        h2q3s7a_tv_rho E i (by omega), hρ]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
        List.getElem_ofFn]
      rw [show E.u+(11+(U.L+1))+i = E.u+(11+(E.L+1)+i) by omega, (hall _ (by omega)).2,
        h2q3s7a_tv_w E i (by omega), hw]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
        List.getElem_ofFn]
      rw [show E.u+(11+(U.L+1)+(U.L+1))+i = E.u+(11+2*(E.L+1)+i) by omega, (hall _ (by omega)).2,
        h2q3s7a_tv_sz, hsz]
  · have hi' : i.toNat < 11+3*(E.L+1) := by unfold h2Q3SCtxW at hi; omega
    have := (hall i.toNat hi').1
    rw [show ((E.u+i.toNat : ℕ) : ℤ) = (E.u : ℤ)+i by push_cast; omega] at this
    exact this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aSpecC2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_span_mem {r : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan r a l) (i : ℕ) (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

/-- The constant of the class part. -/
def h2q3s7aCc (C : MixCert) (c3 : ℕ) : ℕ := c3+300*h2q3s7aMS C+3000

theorem h2q3s7a_ctx_time (MS c3 n L h : ℕ) (hh : h ≤ n) :
    (80*MS+80)+(L+1)*(2*(80*MS+80)+24*h+220)+c3*(n+L+2)^3+1100 ≤
      (c3+300*MS+3000)*((n+L+2)^3) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n+L+2 := ⟨_, rfl⟩
  rw [← hN]
  have h2 : 2 ≤ N := by omega
  have hL : L+1 ≤ N := by omega
  have hh' : h ≤ N := by omega
  have hN2 : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have hN3 : N*N ≤ N^3 := by
    rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h8 : 8 ≤ N^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ N^3 := Nat.pow_le_pow_left h2 _
  have e1 : (L+1)*(2*(80*MS+80)+24*h+220) ≤ N*(160*MS+160)+N*N*24+N*220 := by
    have := Nat.mul_le_mul hL (le_refl (2*(80*MS+80)+24*h+220))
    have h24 : N*(24*h) ≤ N*N*24 := by
      have := Nat.mul_le_mul_left N hh'; nlinarith
    nlinarith
  have e2 : N*(160*MS+160) ≤ N^3*(160*MS+160) := Nat.mul_le_mul_right _ (hN2.trans hN3)
  have e3 : N*220 ≤ N^3*220 := Nat.mul_le_mul_right _ (hN2.trans hN3)
  have e4 : N*N*24 ≤ N^3*24 := Nat.mul_le_mul_right _ hN3
  have e5 : 80*MS+80 ≤ N^3*(80*MS+80) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_IMeets_mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ a b c, R a b c → R' a b c) : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, hE⟩ := h
  exact ⟨body, hb, hE.mono hT fun σ r h => hR _ _ _ h⟩

end H2q3s5

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_ctx_meets (C : MixCert) (c3 : ℕ) (A : H2Q3SAddr)
    (hPc : P[A.ctx]? = some (h2q3s7aCtxBody (A.valid+2) A.consts))
    (hPm : P[A.valid+2]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)))
    (hcons : H2Q3SConstSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
    {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) {NC : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g top : ℕ} (τ : Fin T) {code dg : ℕ}
    (hG : H2Q3SGlobAt C G sel NC μ r g top) (htop : top ≤ lim.space) (hcode : code < NC)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 top dg (F*((G.fam τ).L+1))) (hS : Std lim) (hdep : d+4 ≤ lim.depth)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code))
    (f : Fin F) (u sc : ℕ) (hu : top ≤ u) (husc : u+h2Q3SCtxW (G.fam τ).L ≤ sc)
    (hsc : sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ lim.space) :
    IMeets lim P A.ctx d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] μ r
      (h2q3s7aCc C c3*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3))
      (fun _ μ' r' =>
        SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (G.fam τ).L ≤ z) ∧
          (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L) ∧
        H2Q3SBnd ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f)) := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := hG
  obtain ⟨hL, hnm⟩ := hfam τ
  subst hL
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hτ := τ.isLt
  have hfF := f.isLt
  have hUL : ((G.fam τ).U f).L = (G.fam τ).L := (G.fam τ).hL f
  have hUW : h2Q3SUnitWord ((G.fam τ).U f).n (G.fam τ).L ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L :=
    h2q3s7a_unitWord_mono _ (hnS f)
  have hO1 : 1 ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L := by
    have := h2q3s7a_unitWord_ge (h2QSites x hp) (G.fam τ).L; omega
  have hOWw : ((h2Q3SOwnW C : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ hO1) hOW
  have hUWw : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)) hOW
  have hLw : ((G.fam τ).L : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show (G.fam τ).L ≤ _ from
      (Nat.le_succ _).trans (h2q3s7a_unitWord_L (h2QSites x hp) (G.fam τ).L))) hUWw
  -- the policy entry
  have hcode' : h2Q3ClsCode (G.fam τ) (h2Q3ClsOf (G.fam τ) code) = code :=
    h2q3s7a_clsCode_clsOf (G.fam τ) code (by rw [hnm, ← hNC]; exact hcode)
  have hpolE := hpol τ _ hval f
  rw [hcode'] at hpolE
  set b := sel τ (h2Q3ClsOf (G.fam τ) code) f with hb
  -- the catalogs
  obtain ⟨hcS, hcSpan, hcF⟩ := hcat
  have hjL : min b.action.depth (G.fam τ).L ≤ (G.fam τ).L := min_le_right _ _
  obtain ⟨pJ, hJ1, hJ2, hJ3, hJ4⟩ := hcF τ f ⟨min b.action.depth (G.fam τ).L, by omega⟩
  obtain ⟨pL, hL1, hL2, hL3, hL4⟩ := hcF τ f ⟨(G.fam τ).L, by omega⟩
  -- the data
  obtain ⟨E, hE⟩ : ∃ E : H2q3s7aC, E = ⟨g, τ.val, code, f.val, u, sc, dg, F, (G.fam τ).L, NC, unitTab,
      nTab, cat, polTab, ((G.fam τ).U f).n, ((G.fam τ).U f).h, b.1.val, b.2.val,
      min b.action.depth (G.fam τ).L, pJ, (((G.fam τ).U f).catalog (min b.action.depth (G.fam τ).L)).length,
      pL, (((G.fam τ).U f).catalog (G.fam τ).L).length, ((G.fam τ).U f).sizes,
      fun t => code/((G.fam τ).nmax+1)^(f.val*((G.fam τ).L+1)+t) % ((G.fam τ).nmax+1),
      fun t => (b.action.owners.getD t 0).num.toNat, fun t => (b.action.owners.getD t 0).den, top⟩ :=
    ⟨_, rfl⟩
  have hidx1 := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hcode (by norm_num)
  have hkF : ∀ t, t < 2 → ((τ.val*NC+code)*F+f.val)*2+t < T*NC*F*2 := fun t ht =>
    h2q3s7a_idx_lt (T := T*NC) (by omega) hfF ht
  have hcJ : ∀ (j t : ℕ), j < (G.fam τ).L+1 → t < 2 →
      ((τ.val*F+f.val)*((G.fam τ).L+1)+j)*2+t < T*F*((G.fam τ).L+1)*2 := fun j t hj ht => by
    have := h2q3s7a_idx_lt hτ hfF hj
    omega
  have hrowlt : ∀ t, t < (G.fam τ).L+2 →
      (τ.val*F+f.val)*((G.fam τ).L+2)+t < T*F*((G.fam τ).L+2) := fun t ht => h2q3s7a_idx_lt hτ hfF ht
  have hdgf : f.val*((G.fam τ).L+1)+((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := by
    have : (f.val+1)*((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := Nat.mul_le_mul_right _ hfF
    rw [Nat.succ_mul] at this; exact this
  have hM : E.LMem lim μ r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [H2q3s7aC.row, H2q3s7aC.pidx, H2q3s7aC.cJ, H2q3s7aC.cL, hE]
    · exact hSeg 1 (by simp)
    · exact hSeg 2 (by simp)
    · exact hSeg 4 (by simp)
    · exact hSeg 5 (by simp)
    · exact hSeg 6 (by simp)
    · exact hSeg 7 (by simp)
    · exact hSeg 8 (by simp)
    · exact fun t ht => h2q3s7a_in_mem hgIn t ht
    · exact hgIn.2.1
    · exact hn τ f
    · have := h2q3s7a_in_mem hnIn (τ.val*F+f.val) (by have := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hfF (by norm_num); omega)
      rwa [← Nat.add_assoc] at this
    · have := hnIn.2.1
      have := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hfF (by norm_num)
      omega
    · have := hunit τ f 0 (by simp)
      simpa using this
    · intro t ht
      have := hunit τ f (t+1) (by simp; omega)
      rw [show unitTab+(τ.val*F+f.val)*((G.fam τ).L+2)+(t+1) =
        unitTab+(τ.val*F+f.val)*((G.fam τ).L+2)+1+t by omega] at this
      rw [this]; simp
    · intro t ht
      have := h2q3s7a_in_mem hunitIn _ (hrowlt t ht)
      rwa [← Nat.add_assoc] at this
    · have := hrowlt ((G.fam τ).L+1) (by omega)
      have := hunitIn.2.1
      omega
    · exact hpolE 0 (by simp)
    · exact hpolE 1 (by simp)
    · intro t ht
      have := h2q3s7a_in_mem hpolIn _ (hkF t ht)
      rwa [← Nat.add_assoc] at this
    · have := hkF 1 (by norm_num)
      have := hpolIn.2.1
      omega
    · exact hJ1 0 (by simp)
    · exact hJ1 1 (by simp)
    · intro t ht
      have := h2q3s7a_span_mem hcSpan _ (hcJ (min b.action.depth (G.fam τ).L) t (by omega) ht)
      rwa [← Nat.add_assoc] at this
    · have := hcJ (min b.action.depth (G.fam τ).L) 1 (by omega) (by norm_num)
      omega
    · exact hL1 0 (by simp)
    · exact hL1 1 (by simp)
    · intro t ht
      have := h2q3s7a_span_mem hcSpan _ (hcJ (G.fam τ).L t (by omega) ht)
      rwa [← Nat.add_assoc] at this
    · have := hcJ (G.fam τ).L 1 (by omega) (by norm_num)
      omega
    · intro t ht
      exact hdg f ⟨t, by omega⟩
    · intro t ht
      have := h2q3s7a_in_mem hdgIn (f.val*((G.fam τ).L+1)+t) (by omega)
      rwa [← Nat.add_assoc] at this
    · have := hdgIn.2.1
      omega
  -- the pure facts
  have hshE : ∀ t (ht : t ≤ (G.fam τ).L),
      E.sh t = ((G.fam τ).U f).shellSize ⟨t, by omega⟩ := by
    intro t ht
    simp only [H2q3s7aC.sh, hE]
    unfold UnitSpec.shellSize
    simp only [hUL]
  have hrhoE : ∀ t (ht : t ≤ (G.fam τ).L),
      E.rho t = (G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f ⟨t, by omega⟩ := by
    intro t ht; rw [hE]; rfl
  have hp : H2q3s7aCPure E lim := by
    refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [hE]; exact ((G.fam τ).U f).hmono (Nat.le_succ t)
    · simp only [hE]; have := ((G.fam τ).U f).hsize; rwa [hUL] at this
    · rw [hE] at ht
      rw [hrhoE t ht, hshE t ht]; exact hval.2 f _
    · simp only [hE]; exact Rat.den_pos _
    · simp only [hE]
      have hq : (b.action.owners.getD t 0).num.toNat+(b.action.owners.getD t 0).den+1 ≤
          h2Q3SOwnW C := by
        rcases lt_or_ge t b.action.owners.length with ht | ht
        · have hm : b.action.owners.getD t 0 ∈ b.action.owners := by
            rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
          have := h2Q3SOwnW_bound C b _ hm
          omega
        · rw [List.getD_eq_default _ _ ht]
          have h1 := h2Q3SOwnW_menu C
          have h2 := b.1.isLt
          simp
          omega
      have hh : ((G.fam τ).U f).h ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L := by
        have := ((G.fam τ).U f).hh
        have := hnS f
        have := h2q3s7a_unitWord_ge (h2QSites x hp) (G.fam τ).L
        omega
      exact le_trans (by exact_mod_cast Nat.mul_le_mul hq hh) hOW
  -- the menu
  have hmenu0 : IMeets lim P (A.valid+2) (d+1)
      [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r (80*h2q3s7aMS C+80)
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r) := by
    simp only [hE]
    refine h2q3s7a_IMeets_mono (h2q3s7a_menu_meets C hPm hS hOWw b (mode := 0) (t := 0)
      (by norm_num) (by push_cast; omega) hLw μ r) le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; simp [h2q3s7aMenuVal], h2, h3⟩
  have hmenu : ∀ (mode t : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P (A.valid+2) (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ' r'
        (80*h2q3s7aMS C+80)
        (fun ret μ'' r'' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ'' = μ' ∧
          r'' = r') := by
    intro mode t μ' r' hm ht
    simp only [hE] at ht ⊢
    refine h2q3s7a_IMeets_mono (h2q3s7a_menu_meets C hPm hS hOWw b (mode := mode) (t := t)
      (by omega) (le_trans (by exact_mod_cast ht) hLw) hLw μ' r') le_rfl ?_
    rintro ret μ'' r'' ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [h1]
    rcases hm with rfl | rfl <;> simp [h2q3s7aMenuVal]
  -- `consts`
  have hAcj : ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f).j =
      min b.action.depth (G.fam τ).L := by
    show min _ ((G.fam τ).U f).L = _; rw [hUL]; rfl
  have hcons' : ∀ (μ1 : ℕ → ℤ) (r1 : Set ℤ), E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 →
      IMeets lim P A.consts (d+1) [(E.u : ℤ),(E.sc : ℤ)] μ1 r1
        (c3*(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3)
        (fun _ μ' r' => SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧
            (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ1 μ' ∧ r1 ⊆ r' ∧
          H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
            ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L)) := by
    intro μ1 r1 hD
    have hraw := h2q3s7a_ctxRaw (U := (G.fam τ).U f)
      (Ac := (G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
      (ρ := (G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) hD
      (by rw [hE]; exact hUL) (by rw [hE]) (by rw [hE]) (by rw [hAcj, hE])
      (by rw [hAcj, hE]) (by rw [hE, hUL])
      (fun e => by rw [hrhoE e.val (by have := e.isLt; omega)])
      (fun e => ?_) (fun t => by rw [hE]) (by rw [hE]; exact hu)
      (by rw [hAcj, hUL]; simpa [hE] using hJ2) (by rw [hAcj, hUL]; simpa [hE] using hJ4)
      (by rw [hAcj, hUL]; simpa [hE] using hJ3)
      (by rw [hUL]; simpa [hE] using hL2) (by rw [hUL]; simpa [hE] using hL4)
      (by rw [hUL]; simpa [hE] using hL3)
    · have hBnd : H2Q3SBnd ((G.fam τ).U f)
          ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) := fun e =>
        ⟨(hval.2 f e).trans (h2q3s7a_shell_le_n _ e),
          (h2q3s7a_w_le _ _ _ e).trans ((Nat.sub_le _ _).trans (h2q3s7a_shell_le_n _ e))⟩
      have hlim : H2Q3SUnitLim ((G.fam τ).U f) lim (d+1) 3 :=
        ⟨hS, by omega, le_trans (by rw [hUL]; exact_mod_cast hUW) hUWw⟩
      have := hcons lim (d+1) _ _ _ μ1 r1 u (u+h2Q3SCtxW ((G.fam τ).U f).L) sc 0 0 0 hlim
        (by simpa [hE] using hraw) hBnd (by rw [hUL]; exact husc) hsc
      simp only [hE]
      rw [hUL] at this ⊢
      exact this
    · have he : e.val ≤ (G.fam τ).L := by have := e.isLt; omega
      refine (h2q3s7a_w_eq _ _ b.action e).trans ?_
      unfold H2q3s7aC.w
      rw [hshE e.val he, hrhoE e.val he]
      have ej : E.j = min b.action.depth (G.fam τ).L := by rw [hE]
      have en : ∀ t, E.num t = (b.action.owners.getD t 0).num.toNat := by intro t; rw [hE]
      have ed : ∀ t, E.den t = (b.action.owners.getD t 0).den := by intro t; rw [hE]
      have em : min b.action.depth ((G.fam τ).U f).L = min b.action.depth (G.fam τ).L := by rw [hUL]
      rw [ej, en, ed, em]
  -- the body
  refine ⟨_, hPc, ?_⟩
  have hEnds := h2q3s7a_ctx_ends (E := E) (P := P) (d := d) (menu := A.valid+2) (consts := A.consts)
    hS (by omega) hM hp (by simp only [hE]; exact htop) (by simp only [hE]; exact hfF)
    (by simp only [hE]; exact hjL) (by simp only [hE]; exact hu)
    (by simp only [hE]; unfold h2Q3SCtxW at husc; omega) hmenu0 hmenu hcons'
  have hfr : frame [(E.g : ℤ),(E.tau : ℤ),(E.code : ℤ),(E.f : ℤ),(E.u : ℤ),(E.sc : ℤ),(E.dg : ℤ)] =
      frame [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] := by rw [hE]
  rw [hfr] at hEnds
  have eL : E.L = (G.fam τ).L := by rw [hE]
  have eh : E.h = ((G.fam τ).U f).h := by rw [hE]
  refine hEnds.mono ?_ ?_
  · rw [eL, eh]
    have := h2q3s7a_ctx_time (h2q3s7aMS C) c3 ((G.fam τ).U f).n (G.fam τ).L ((G.fam τ).U f).h
      ((G.fam τ).U f).hh
    rw [hUL]
    unfold h2q3s7aCc
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · rintro σ' r' ⟨μ1, r1, ret, hD, hSame, hsub, hAt⟩
    rw [eL] at hD
    refine ⟨fun z hz => ?_, fun z hz => hsub (hD.1 hz), hAt, fun e =>
      ⟨(hval.2 f e).trans (h2q3s7a_shell_le_n _ e),
        (h2q3s7a_w_le _ _ _ e).trans ((Nat.sub_le _ _).trans (h2q3s7a_shell_le_n _ e))⟩⟩
    obtain ⟨hz1, hz2⟩ := hz
    unfold h2Q3SCtxW at hz1
    rw [hSame z ⟨by omega, hz2⟩]
    refine hD.2.2 z fun o ho => ?_
    have eu : E.u = u := by rw [hE]
    unfold h2q3s7aCellD at ho
    rw [eu]
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7aPart` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the class part (`valid`, `ctx` and the compiled menu)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The library: `valid`, `ctx`, then the menu table (called by `ctx` at `A.valid+2`). -/
def h2q3s7aLib (C : MixCert) (A : H2Q3SAddr) : Program :=
  [h2q3s7aValidBody, h2q3s7aCtxBody (A.valid+2) A.consts,
    h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)]

def h2q3s7aPart (C : MixCert) (c3 : ℕ) : H2Q3SPart 2 (fun A => ![A.valid, A.ctx])
    (fun A P => H2Q3SConstSpec c3 A P) (H2Q3SClassSpec C (h2q3s7aCc C c3)) where
  lib := h2q3s7aLib C
  len := 3
  hlen := fun _ => rfl
  ent := ![0, 1]
  spec := by
    intro A P base hown hinst hcons
    have hA0 : A.valid = base := by simpa using hown 0
    have hA1 : A.ctx = base+1 := by simpa using hown 1
    have hPv : P[A.valid]? = some h2q3s7aValidBody := by
      rw [hA0]; simpa [h2q3s7aLib] using hinst 0 (by simp [h2q3s7aLib])
    have hPc : P[A.ctx]? = some (h2q3s7aCtxBody (A.valid+2) A.consts) := by
      rw [hA1]; simpa [h2q3s7aLib] using hinst 1 (by simp [h2q3s7aLib])
    have hPm : P[A.valid+2]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)) := by
      rw [hA0]; simpa [h2q3s7aLib] using hinst 2 (by simp [h2q3s7aLib])
    intro lim d x _ hp D hc F T G sel NC μ r g top τ code dg hG htop hcode hdg hdgIn hS hdep hUW hOW hnS
      hsum
    refine ⟨H2q3s5.h2q3s7a_IMeets_mono (H2q3s5.h2q3s7a_valid_meets C G sel τ hPv hG htop hdg hdgIn hS
      hsum hUW) (Nat.mul_le_mul_right _ (by unfold h2q3s7aCc; omega)) fun _ _ _ h => h, ?_⟩
    intro hval f u sc hu husc hsc
    exact H2q3s5.h2q3s7a_ctx_meets C c3 A hPc hPm hcons G sel τ hG htop hcode hdg hdgIn hS hdep hOW
      hnS hval f u sc hu husc hsc

/-- (P7a, M/L) Class validity and the unit context. -/
theorem h2Q3S_p7a_class_done : type_of% @h2Q3S_p7a_class :=
  fun C c3 => ⟨h2q3s7aCc C c3, ⟨h2q3s7aPart C c3⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p7a_class_done

end

/-! ### merged from `FrontierH2_Q3_SamplesMathCls` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: class codes decode back (`h2Q3S_clsOf_code`)
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2Q3S_radix_digit (B : ℕ) (g : ℕ → ℕ) :
    ∀ (m : ℕ), (∀ j < m, g j < B) → ∀ i < m,
      (∑ j ∈ Finset.range m, g j * B^j) / B^i % B = g i := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hg i hi
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hg 0 (by omega))
    have hsm : (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
      have : ∀ m, (∀ j < m, g j < B) → (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih2 =>
          intro h
          rw [Finset.sum_range_succ, pow_succ]
          have := ih2 (fun j hj => h j (by omega))
          have h2 := h m (by omega)
          nlinarith [Nat.zero_le (g m), pow_pos hB m]
      exact this m (fun j hj => hg j (by omega))
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hm : B^m = B^i * B^(m-i) := by rw [← pow_add]; congr 1; omega
      have hm2 : B^(m-i) = B * B^(m-i-1) := by rw [← pow_succ']; congr 1; omega
      have e1 : g m * B^m = B^i * (B * (g m * B^(m-i-1))) := by
        rw [hm, hm2]; ring
      rw [e1, Nat.add_mul_div_left _ _ (pow_pos hB i)]
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      exact ih (fun j hj => hg j (by omega)) i hi
    · rw [Nat.add_mul_div_right _ _ (pow_pos hB i)]
      rw [Nat.div_eq_of_lt hsm, zero_add]
      exact Nat.mod_eq_of_lt (hg _ (by omega))

theorem h2Q3S_clsOf_code_done : type_of% @h2Q3S_clsOf_code := by
  intro F fam c
  funext f d
  apply Fin.ext
  let g : ℕ → ℕ := fun j => if h : j < F*(fam.L+1) then
    (c ⟨j/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val
    else 0
  have hsum : h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)), g j * (fam.nmax+1)^j := by
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => g j * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [g, dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  have hdig := h2Q3S_radix_digit (fam.nmax+1) g (F*(fam.L+1)) (fun j hj => by
    simp only [g, dif_pos hj]; exact (c _ _).isLt) (f.val*(fam.L+1)+d.val)
    (by have := f.isLt; have := d.isLt; nlinarith)
  show (h2Q3ClsCode fam c / (fam.nmax+1)^(f.val*(fam.L+1)+d.val)) % (fam.nmax+1) = _
  rw [hsum, hdig]
  have hf : f.val*(fam.L+1)+d.val < F*(fam.L+1) := by have := f.isLt; have := d.isLt; nlinarith
  simp only [g, hf, dite_true]
  have e1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.isLt, zero_add]
  have e2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  congr 2 <;> apply Fin.ext <;> simp [e1, e2]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_clsOf_code_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the stage body, the program and its data

Registers: frame `0 b, 1 r, 2 fr`; loaded `3 rd, 4 cat, 5 sh, 6 pre, 7 pol, 8 dsc, 9 geo,`
`10 anchor, 11 nI, 12 F, 13 T, 14 L, 15 nmax, 16 partTab, 17 unitTab, 18 NC, 19 polTab`;
computed `20 nTab = fr+10, 21 dg = nTab+TF, 22 smpTab = dg+TFL+TF, 23 top = smpTab+TNC·F`;
working `24 bump, 25 τ, 26 code, 27 f, 28 i, 29 tmp, 30 carry, 31 valid?, 32 u, 33 sc,`
`34 o', 35 F(L+1), 36 τF, 37 (ctx result)`.

Layout from `fr`: the globals (10 cells), `nTab` (`T·F`), the odometer `dg` (`T·F·(L+1)` cells
allocated, the first `F(L+1)` used and reset per `τ`), `smpTab` (`T·NC·F`), then per valid unit
the context at `u`, and the unit run at `sc = u+ctxW` (the `consts` scratch is dead by then),
and finally the record `[fr',rd,cat,sh,pre,pol,smpTab]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- Stores of registers `ys` at `v x + t, v x + t+1, …`. -/
def h2q3s7cStores (x : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | t, y :: ys => .store (v x +' k t) (v y) ;; h2q3s7cStores x (t+1) ys

/-- The loads and the computed addresses. -/
def h2q3s7cLoad : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 1 +' k 5)) ;;
  .set 8 (M (v 3 +' k 2)) ;; .set 9 (M (v 3 +' k 3)) ;;
  .set 10 (M (v 8 +' k 4)) ;; .set 11 (M (v 8 +' k 0)) ;;
  .set 12 (M (v 9 +' k 0)) ;; .set 13 (M (v 9 +' k 1)) ;; .set 14 (M (v 9 +' k 2)) ;;
  .set 15 (M (v 9 +' k 3)) ;; .set 16 (M (v 9 +' k 4)) ;; .set 17 (M (v 9 +' k 6)) ;;
  .set 18 (M (v 7 +' k 0)) ;; .set 19 (M (v 7 +' k 1)) ;;
  .set 20 (v 2 +' k 10) ;;
  .set 21 (v 20 +' (v 13 *' v 12)) ;;
  .set 22 ((v 21 +' ((v 13 *' v 12) *' v 14)) +' (v 13 *' v 12)) ;;
  .set 23 (v 22 +' ((v 13 *' v 12) *' v 18))

/-- The globals `[T,F,L,nmax,NC,unitTab,nTab,cat,polTab,anchor]` at `fr`. -/
def h2q3s7cGlob : Stmt := h2q3s7cStores 2 0 [13, 12, 14, 15, 18, 17, 20, 4, 19, 10]

/-- One partition row: the unit sizes `n` of `τ`. -/
def h2q3s7cCountRow : Stmt :=
  .set 36 (v 25 *' v 12) ;;
  Stmt.for 27 (v 12) (.store ((v 20 +' v 36) +' v 27) (k 0)) ;;
  Stmt.for 28 (v 11) (.set 29 (M ((v 16 +' (v 25 *' v 11)) +' v 28)) ;;
    .store ((v 20 +' v 36) +' v 29) (M ((v 20 +' v 36) +' v 29) +' k 1))

/-- The unit-size table and the zeroed `smpTab`. -/
def h2q3s7cCount : Stmt :=
  Stmt.for 25 (v 13) h2q3s7cCountRow ;;
  .set 29 ((v 13 *' v 12) *' v 18) ;;
  Stmt.for 28 (v 29) (.store (v 22 +' v 28) (k 0))

/-- One odometer digit. -/
def h2q3s7cOdoStep : Stmt :=
  .ite (v 30 =' k 1)
    (.ite (M (v 21 +' v 28) =' v 15) (.store (v 21 +' v 28) (k 0))
      (.store (v 21 +' v 28) (M (v 21 +' v 28) +' k 1) ;; .set 30 (k 0)))
    .skip

/-- One unit of a valid class: context, unit run, `smpTab` entry, bump. -/
def h2q3s7cUnit (ctx unitRun : ℕ) : Stmt :=
  .set 32 (v 24) ;;
  .set 33 (v 32 +' ((v 14 *' k 3) +' k 14)) ;;
  .call ctx [v 2, v 25, v 26, v 27, v 32, v 33, v 21] 37 ;;
  .call unitRun [v 32, v 33] 34 ;;
  .store (v 22 +' ((((v 25 *' v 18) +' v 26) *' v 12) +' v 27)) (v 33) ;;
  .set 24 (v 34)

/-- One class code. -/
def h2q3s7cCode (valid ctx unitRun : ℕ) : Stmt :=
  .call valid [v 2, v 25, v 26, v 21] 31 ;;
  .ite (v 31 =' k 1) (Stmt.for 27 (v 12) (h2q3s7cUnit ctx unitRun)) .skip ;;
  .set 30 (k 1) ;;
  Stmt.for 28 (v 35) h2q3s7cOdoStep

/-- One partition. -/
def h2q3s7cTau (valid ctx unitRun : ℕ) : Stmt :=
  .set 35 ((v 12 *' v 14) +' v 12) ;;
  Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0)) ;;
  Stmt.for 26 (v 18) (h2q3s7cCode valid ctx unitRun)

/-- The record `[fr',rd,cat,sh,pre,pol,smpTab]` at `bump`. -/
def h2q3s7cRec : Stmt :=
  .set 0 (v 24) ;; .set 29 (v 0 +' k 7) ;; h2q3s7cStores 0 0 [29, 3, 4, 5, 6, 7, 22]

def h2q3s7cBody (valid ctx unitRun : ℕ) : Stmt :=
  h2q3s7cLoad ;; h2q3s7cGlob ;; h2q3s7cCount ;;
  .set 24 (v 23) ;;
  Stmt.for 25 (v 13) (h2q3s7cTau valid ctx unitRun) ;;
  h2q3s7cRec

/-- The values of the fixed registers. -/
structure H2q3s7cD where
  b : ℕ
  r : ℕ
  fr : ℕ
  rd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  pol : ℕ
  dsc : ℕ
  geo : ℕ
  anchor : ℕ
  nI : ℕ
  F : ℕ
  T : ℕ
  L : ℕ
  nmax : ℕ
  partTab : ℕ
  unitTab : ℕ
  NC : ℕ
  polTab : ℕ

namespace H2q3s7cD

variable (E : H2q3s7cD)

def nTab : ℕ := E.fr+10
def dg : ℕ := E.nTab+E.T*E.F
def smpTab : ℕ := E.dg+E.T*E.F*E.L+E.T*E.F
def top : ℕ := E.smpTab+E.T*E.F*E.NC

def vals : List ℕ := [E.b, E.r, E.fr, E.rd, E.cat, E.sh, E.pre, E.pol, E.dsc, E.geo, E.anchor, E.nI,
  E.F, E.T, E.L, E.nmax, E.partTab, E.unitTab, E.NC, E.polTab, E.nTab, E.dg, E.smpTab, E.top]

/-- Registers below `k` hold their values. -/
def Pref (k : ℕ) (loc : ℕ → ℤ) : Prop := ∀ y, y < k → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

abbrev Regs (loc : ℕ → ℤ) : Prop := E.Pref 24 loc

theorem Pref.get {E : H2q3s7cD} {k : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (y : ℕ) (hy : y < k)
    {z : ℕ} (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem Pref.frame {E : H2q3s7cD} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (ho : ∀ y, y < k → loc' y = loc y) : E.Pref k loc' := fun y hy => by rw [ho y hy]; exact h y hy

theorem Pref.upd {E : H2q3s7cD} {k x : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (hx : k ≤ x) (z : ℤ) :
    E.Pref k (Function.update loc x z) :=
  h.frame fun y hy => by simp [Function.update_apply, show y ≠ x by omega]

theorem Pref.set {E : H2q3s7cD} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (hk : loc' k = ((E.vals.getD k 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ k → loc' y = loc y) :
    E.Pref (k+1) loc' := fun y hy => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | h'
  · rw [ho y (by omega)]; exact h y h'
  · subst h'; exact hk

end H2q3s7cD

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cLoad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the loads, the computed addresses and the stores of registers
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7cD

variable (E : H2q3s7cD)

/-- What the loads read. -/
structure LMem (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  sp : E.top ≤ lim.space
  hr : E.r+6 ≤ E.fr
  r1 : μ (E.r+1) = E.rd
  r2 : μ (E.r+2) = E.cat
  r3 : μ (E.r+3) = E.sh
  r4 : μ (E.r+4) = E.pre
  r5 : μ (E.r+5) = E.pol
  rl : ∀ i, i < 6 → ((E.r+i : ℕ) : ℤ) ∈ r
  hrd : E.rd+4 ≤ E.fr
  d2 : μ (E.rd+2) = E.dsc
  d3 : μ (E.rd+3) = E.geo
  dl : ∀ i, i < 4 → ((E.rd+i : ℕ) : ℤ) ∈ r
  hdsc : E.dsc+9 ≤ E.fr
  s0 : μ (E.dsc+0) = E.nI
  s4 : μ (E.dsc+4) = E.anchor
  sl : ∀ i, i < 9 → ((E.dsc+i : ℕ) : ℤ) ∈ r
  hgeo : E.geo+7 ≤ E.fr
  g0 : μ (E.geo+0) = E.F
  g1 : μ (E.geo+1) = E.T
  g2 : μ (E.geo+2) = E.L
  g3 : μ (E.geo+3) = E.nmax
  g4 : μ (E.geo+4) = E.partTab
  g6 : μ (E.geo+6) = E.unitTab
  gl : ∀ i, i < 7 → ((E.geo+i : ℕ) : ℤ) ∈ r
  hpol : E.pol+3 ≤ E.fr
  p0 : μ (E.pol+0) = E.NC
  p1 : μ (E.pol+1) = E.polTab
  pl : ∀ i, i < 3 → ((E.pol+i : ℕ) : ℤ) ∈ r

theorem top_eq : E.top = E.fr+10+E.T*E.F+E.T*E.F*E.L+E.T*E.F+E.T*E.F*E.NC := by
  unfold top smpTab dg nTab; ring

end H2q3s7cD

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `k := M[v y + c] ; s`. -/
theorem h2q3s7c_ld {E : H2q3s7cD} {kk y c : ℕ} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hP : E.Pref kk σ.loc) (hy : y < kk)
    (hz : E.vals.getD y 0+c < lim.space)
    (hm : σ.mem (E.vals.getD y 0+c) = ((E.vals.getD kk 0 : ℕ) : ℤ))
    (hl : ((E.vals.getD y 0+c : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : ∀ σ' : State, E.Pref (kk+1) σ'.loc → σ'.mem = σ.mem → (∀ z, kk < z → σ'.loc z = σ.loc z) →
      IEnds lim P d s σ' r (T-5) Q) :
    IEnds lim P d (.set kk (M (v y +' k c)) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  refine IEnds.setI (IPR.load (z := E.vals.getD y 0+c) (IPR.addN (IPR.var (hP y hy))
    (IPR.const (n := c) (cS _ (by omega))) (cS _ (by omega))) hz hm hl) (by simp [Expr.cost]; omega)
    fun σ' a o m => ?_
  refine (h σ' (hP.set a o) m fun z hz => o z (by omega)).mono (by simp [Expr.cost]) fun _ _ h => h

/-- `k := e ; s` with `e` of the right value. -/
theorem h2q3s7c_st {E : H2q3s7cD} {kk : ℕ} {e : Expr} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hP : E.Pref kk σ.loc)
    (he : IPR lim σ r e ((E.vals.getD kk 0 : ℕ) : ℤ)) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, E.Pref (kk+1) σ'.loc → σ'.mem = σ.mem → (∀ z, kk < z → σ'.loc z = σ.loc z) →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set kk e ;; s) σ r T Q :=
  IEnds.setI he hT fun σ' a o m => h σ' (hP.set a o) m fun z hz => o z (by omega)

/-- Stores of registers. -/
theorem h2q3s7c_stores (hS : Std lim) (x : ℕ) : ∀ (ys : List ℕ) (t : ℕ) (σ : State) (r : Set ℤ)
    (B : ℕ), σ.loc x = B → B+t+ys.length ≤ lim.space →
    IEnds lim P d (h2q3s7cStores x t ys) σ r (6*ys.length+1) (fun σ' r' => σ'.loc = σ.loc ∧
      r ⊆ r' ∧ (∀ i (hi : i < ys.length), σ'.mem (B+t+i) = σ.loc ys[i] ∧ ((B+t+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < B+t ∨ B+t+ys.length ≤ z) → σ'.mem z = σ.mem z)
  | [], t, σ, r, B, hx, hB => by
    exact IEnds.skip ⟨rfl, subset_rfl, fun i hi => by simp at hi, fun z _ => rfl⟩
  | y :: ys, t, σ, r, B, hx, hB => by
    have hw := hS.const_le
    have hsp := hS.space_le
    have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
      le_trans (by exact_mod_cast hx) hsp
    simp only [List.length_cons] at hB
    unfold h2q3s7cStores
    refine IEnds.storeI (b := B+t) (IPR.addN (IPR.var hx) (IPR.const (n := t) (cS _ (by omega)))
      (cS _ (by omega))) (IPR.var rfl) (by omega) (by simp [Expr.cost]; omega) fun σ1 l1 m1 o1 => ?_
    have ih := h2q3s7c_stores hS x ys (t+1) σ1 (insert ((B+t : ℕ) : ℤ) r) B (by rw [l1]; exact hx)
      (by omega)
    refine ih.mono (by simp [Expr.cost]; omega) ?_
    rintro σ2 r2 ⟨l2, s2, h2, o2⟩
    refine ⟨l2.trans l1, fun z hz => s2 (Set.mem_insert_of_mem _ hz), fun i hi => ?_, fun z hz => ?_⟩
    · rcases i with _ | i
      · refine ⟨?_, s2 (by simp)⟩
        rw [Nat.add_zero, o2 _ (Or.inl (by omega)), m1]; rfl
      · have := h2 i (by simp at hi; omega)
        rw [show B+t+(i+1) = B+(t+1)+i by omega, this.1, l1]
        exact ⟨rfl, this.2⟩
    · simp only [List.length_cons] at hz
      rw [o2 z (by omega), o1 z (by omega)]

theorem h2q3s7c_load {E : H2q3s7cD} {σ : State} {r : Set ℤ} {μ : ℕ → ℤ} (hS : Std lim)
    (hM : E.LMem lim μ r) (h0 : σ.loc 0 = E.b) (h1 : σ.loc 1 = E.r) (h2 : σ.loc 2 = E.fr)
    (hm : σ.mem = μ) :
    IEnds lim P d h2q3s7cLoad σ r 200 fun σ' r' => E.Regs σ'.loc ∧ σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have htop := hM.sp
  rw [E.top_eq] at htop
  have hr := hM.hr
  have hrd := hM.hrd
  have hdsc := hM.hdsc
  have hgeo := hM.hgeo
  have hpol := hM.hpol
  have p3 : E.Pref 3 σ.loc := by
    intro y hy
    interval_cases y
    · exact h0
    · exact h1
    · exact h2
  have m3 := hm
  unfold h2q3s7cLoad
  refine h2q3s7c_ld (y := 1) (c := 1) hS p3 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m3]; simpa [H2q3s7cD.vals] using hM.r1) (by simpa [H2q3s7cD.vals] using hM.rl 1 (by decide))
    (by omega) fun σ3 p4 n3 _ => ?_
  have m4 : σ3.mem = μ := n3.trans m3
  refine h2q3s7c_ld (y := 1) (c := 2) hS p4 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m4]; simpa [H2q3s7cD.vals] using hM.r2) (by simpa [H2q3s7cD.vals] using hM.rl 2 (by decide))
    (by omega) fun σ4 p5 n4 _ => ?_
  have m5 : σ4.mem = μ := n4.trans m4
  refine h2q3s7c_ld (y := 1) (c := 3) hS p5 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m5]; simpa [H2q3s7cD.vals] using hM.r3) (by simpa [H2q3s7cD.vals] using hM.rl 3 (by decide))
    (by omega) fun σ5 p6 n5 _ => ?_
  have m6 : σ5.mem = μ := n5.trans m5
  refine h2q3s7c_ld (y := 1) (c := 4) hS p6 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m6]; simpa [H2q3s7cD.vals] using hM.r4) (by simpa [H2q3s7cD.vals] using hM.rl 4 (by decide))
    (by omega) fun σ6 p7 n6 _ => ?_
  have m7 : σ6.mem = μ := n6.trans m6
  refine h2q3s7c_ld (y := 1) (c := 5) hS p7 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m7]; simpa [H2q3s7cD.vals] using hM.r5) (by simpa [H2q3s7cD.vals] using hM.rl 5 (by decide))
    (by omega) fun σ7 p8 n7 _ => ?_
  have m8 : σ7.mem = μ := n7.trans m7
  refine h2q3s7c_ld (y := 3) (c := 2) hS p8 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m8]; simpa [H2q3s7cD.vals] using hM.d2) (by simpa [H2q3s7cD.vals] using hM.dl 2 (by decide))
    (by omega) fun σ8 p9 n8 _ => ?_
  have m9 : σ8.mem = μ := n8.trans m8
  refine h2q3s7c_ld (y := 3) (c := 3) hS p9 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m9]; simpa [H2q3s7cD.vals] using hM.d3) (by simpa [H2q3s7cD.vals] using hM.dl 3 (by decide))
    (by omega) fun σ9 p10 n9 _ => ?_
  have m10 : σ9.mem = μ := n9.trans m9
  refine h2q3s7c_ld (y := 8) (c := 4) hS p10 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m10]; simpa [H2q3s7cD.vals] using hM.s4) (by simpa [H2q3s7cD.vals] using hM.sl 4 (by decide))
    (by omega) fun σ10 p11 n10 _ => ?_
  have m11 : σ10.mem = μ := n10.trans m10
  refine h2q3s7c_ld (y := 8) (c := 0) hS p11 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m11]; simpa [H2q3s7cD.vals] using hM.s0) (by simpa [H2q3s7cD.vals] using hM.sl 0 (by decide))
    (by omega) fun σ11 p12 n11 _ => ?_
  have m12 : σ11.mem = μ := n11.trans m11
  refine h2q3s7c_ld (y := 9) (c := 0) hS p12 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m12]; simpa [H2q3s7cD.vals] using hM.g0) (by simpa [H2q3s7cD.vals] using hM.gl 0 (by decide))
    (by omega) fun σ12 p13 n12 _ => ?_
  have m13 : σ12.mem = μ := n12.trans m12
  refine h2q3s7c_ld (y := 9) (c := 1) hS p13 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m13]; simpa [H2q3s7cD.vals] using hM.g1) (by simpa [H2q3s7cD.vals] using hM.gl 1 (by decide))
    (by omega) fun σ13 p14 n13 _ => ?_
  have m14 : σ13.mem = μ := n13.trans m13
  refine h2q3s7c_ld (y := 9) (c := 2) hS p14 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m14]; simpa [H2q3s7cD.vals] using hM.g2) (by simpa [H2q3s7cD.vals] using hM.gl 2 (by decide))
    (by omega) fun σ14 p15 n14 _ => ?_
  have m15 : σ14.mem = μ := n14.trans m14
  refine h2q3s7c_ld (y := 9) (c := 3) hS p15 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m15]; simpa [H2q3s7cD.vals] using hM.g3) (by simpa [H2q3s7cD.vals] using hM.gl 3 (by decide))
    (by omega) fun σ15 p16 n15 _ => ?_
  have m16 : σ15.mem = μ := n15.trans m15
  refine h2q3s7c_ld (y := 9) (c := 4) hS p16 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m16]; simpa [H2q3s7cD.vals] using hM.g4) (by simpa [H2q3s7cD.vals] using hM.gl 4 (by decide))
    (by omega) fun σ16 p17 n16 _ => ?_
  have m17 : σ16.mem = μ := n16.trans m16
  refine h2q3s7c_ld (y := 9) (c := 6) hS p17 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m17]; simpa [H2q3s7cD.vals] using hM.g6) (by simpa [H2q3s7cD.vals] using hM.gl 6 (by decide))
    (by omega) fun σ17 p18 n17 _ => ?_
  have m18 : σ17.mem = μ := n17.trans m17
  refine h2q3s7c_ld (y := 7) (c := 0) hS p18 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m18]; simpa [H2q3s7cD.vals] using hM.p0) (by simpa [H2q3s7cD.vals] using hM.pl 0 (by decide))
    (by omega) fun σ18 p19 n18 _ => ?_
  have m19 : σ18.mem = μ := n18.trans m18
  refine h2q3s7c_ld (y := 7) (c := 1) hS p19 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m19]; simpa [H2q3s7cD.vals] using hM.p1) (by simpa [H2q3s7cD.vals] using hM.pl 1 (by decide))
    (by omega) fun σ19 p20 n19 _ => ?_
  have m20 : σ19.mem = μ := n19.trans m19
  have hTF : E.T*E.F ≤ lim.space := by omega
  refine h2q3s7c_st p20 (IPR.addN (IPR.var (p20.get 2 (by decide) rfl))
    (IPR.const (n := 10) (by push_cast; omega)) (cS _ (by omega))) (by simp [Expr.cost])
    fun σ20 p21 n20 _ => ?_
  have m21 : σ20.mem = μ := n20.trans m20
  refine h2q3s7c_st p21 ((IPR.addN (IPR.var (p21.get 20 (by decide) rfl))
    (IPR.mulN (IPR.var (p21.get 13 (by decide) rfl)) (IPR.var (p21.get 12 (by decide) rfl))
      (cS _ hTF)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))).eq (by simp [H2q3s7cD.vals, H2q3s7cD.dg]))
    (by simp [Expr.cost]) fun σ21 p22 n21 _ => ?_
  have m22 : σ21.mem = μ := n21.trans m21
  refine h2q3s7c_st p22 ((IPR.addN (IPR.addN (IPR.var (p22.get 21 (by decide) rfl))
    (IPR.mulN (IPR.mulN (IPR.var (p22.get 13 (by decide) rfl)) (IPR.var (p22.get 12 (by decide) rfl))
      (cS _ hTF)) (IPR.var (p22.get 14 (by decide) rfl)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
      (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
    (IPR.mulN (IPR.var (p22.get 13 (by decide) rfl)) (IPR.var (p22.get 12 (by decide) rfl))
      (cS _ hTF)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))).eq
      (by simp [H2q3s7cD.vals, H2q3s7cD.smpTab]))
    (by simp [Expr.cost]) fun σ22 p23 n22 _ => ?_
  have m23 : σ22.mem = μ := n22.trans m22
  refine IEnds.setL (IPR.addN (IPR.var (p23.get 22 (by decide) rfl))
    (IPR.mulN (IPR.mulN (IPR.var (p23.get 13 (by decide) rfl)) (IPR.var (p23.get 12 (by decide) rfl))
      (cS _ hTF)) (IPR.var (p23.get 18 (by decide) rfl)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
    (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))) (by simp [Expr.cost]) fun σ23 a23' o23 n23 => ?_
  have a23 : σ23.loc 23 = ((E.vals.getD 23 0 : ℕ) : ℤ) := by
    rw [a23']; simp [H2q3s7cD.vals, H2q3s7cD.top]
  exact ⟨p23.set a23 o23, n23.trans m23, rfl⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cFrames` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: frame lemmas of the inherited formats and of the globals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_catAt_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {L : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {cat fr fr' : ℕ} (h : H2Q3OCatAt G L mem live cat fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OCatAt G L mem' live' cat fr' := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive c2, fun τ f t => ?_⟩
  obtain ⟨ptr, s1, s2, s3, s4⟩ := c3 τ f t
  have hidx : ((τ.val*F+f.val)*(L+1)+t.val)*2+2 ≤ T*F*(L+1)*2 := by
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) t.isLt
    nlinarith
  refine ⟨ptr, s1.congr fun i hi => hSame _ (by simp at hi; omega),
    s2.congr fun i hi => hSame _ ?_, by omega, h2q3_dense_mono hLive s4⟩
  simp only [List.length_flatMap] at hi
  have hw : (fun hh : Hist ((G.fam τ).U f).n => (h2Q3HistWords L hh).length) = fun _ => L+2 := by
    funext hh; simp [h2Q3HistWords]
  rw [hw, List.map_const', List.sum_replicate, smul_eq_mul] at hi
  nlinarith

theorem h2q3s7c_radix_lt (B : ℕ) (g : ℕ → ℕ) : ∀ m, (∀ j < m, g j < B) →
    (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    have := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    nlinarith [Nat.zero_le (g m), pow_pos hB m]

theorem h2q3s7c_clsCode_lt {F : ℕ} (fam : UnitFam F) (c : fam.Cls) :
    h2Q3ClsCode fam c < (fam.nmax+1)^(F*(fam.L+1)) := by
  let g : ℕ → ℕ := fun j => if h : j < F*(fam.L+1) then
    (c ⟨j/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val
    else 0
  have hsum : h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)), g j * (fam.nmax+1)^j := by
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => g j * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [g, dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  rw [hsum]
  exact h2q3s7c_radix_lt _ g _ fun j hj => by simp only [g, dif_pos hj]; exact (c _ _).isLt

theorem h2q3s7c_in_mono {live live' : Set ℤ} {lo hi hi' a l : ℕ} (h : H2Q3SIn live lo hi a l)
    (hl : live ⊆ live') (hh : hi ≤ hi') : H2Q3SIn live' lo hi' a l :=
  ⟨h.1, by have := h.2.1; omega, h2q3_dense_mono hl h.2.2⟩

theorem h2q3s7c_globAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {g top top' : ℕ}
    (h : H2Q3SGlobAt C G sel NC mem live g top)
    (hSame : ∀ z < top, mem' z = mem z) (hLive : live ⊆ live') (htop : top ≤ top') :
    H2Q3SGlobAt C G sel NC mem' live' g top' := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := h
  refine ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg.congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono hgIn hLive htop, hfam, hNC, fun τ f => (hunit τ f).congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono hunitIn hLive htop, fun τ f => by
      rw [hSame _ (by have := hnIn.2.1; have := h2q3_idx_lt τ.isLt f.isLt; omega)]; exact hn τ f,
    h2q3s7c_in_mono hnIn hLive htop, h2q3s7c_catAt_frame hcat hSame hLive htop,
    fun τ c hv f => (hpol τ c hv f).congr fun i hi => hSame _ ?_, h2q3s7c_in_mono hpolIn hLive htop⟩
  · have := hgIn.2.1; simp at hi; omega
  · have := hunitIn.2.1
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*F+f.val)*(L+2)+(L+2) ≤ T*F*(L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := hpolIn.2.1
    simp at hi
    have hk : h2Q3ClsCode (G.fam τ) c < NC := by
      have := h2q3s7c_clsCode_lt (G.fam τ) c
      rw [(hfam τ).1, (hfam τ).2, ← hNC] at this; exact this
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt hk) f.isLt
    have : ((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2+2 ≤ T*NC*F*2 := by omega
    omega

theorem h2q3s7c_polAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {entC : ∀ τ, (G.fam τ).Cls → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {NC pol fr fr' : ℕ}
    (h : H2Q3OPolAt C G sel entC mem live NC pol fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OPolAt C G sel entC mem' live' NC pol fr' := by
  obtain ⟨polTab, entTab, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := h
  refine ⟨polTab, entTab, p1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive p2, by omega, p4, by omega, h2q3_dense_mono hLive p6, by omega,
    h2q3_dense_mono hLive p8, fun τ c hv => ?_⟩
  have hk : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (p4 τ)
  have i1 := h2q3_idx_lt τ.isLt hk
  obtain ⟨e1, e2⟩ := p9 τ c hv
  refine ⟨by rw [hSame _ (by omega)]; exact e1, fun f => (e2 f).congr fun i hi => hSame _ ?_⟩
  have := h2q3_idx_lt i1 f.isLt
  simp at hi
  have : ((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2+2 ≤ T*NC*F*2 := by omega
  omega

theorem h2q3s7c_shellAt_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {L nmax : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {sh pre fr fr' : ℕ} (hfam : ∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax)
    (h : H2Q3OShellAt G L nmax mem live sh pre fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OShellAt G L nmax mem' live' sh pre fr' := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive s2, by omega, h2q3_dense_mono hLive s4, fun z f => ?_⟩
  obtain ⟨a1, a2⟩ := s5 z f
  have i1 := h2q3_idx_lt z.isLt f.isLt
  refine ⟨fun j dd => ?_, fun t => ?_⟩
  · have hj : j.val < nmax := by
      have := j.isLt; have := ((G.fam (G.pick (D.query z))).hn f); rw [(hfam _).2] at this; omega
    have := h2q3_idx_lt i1 hj
    rw [hSame _ (by omega)]; exact a1 j dd
  · have := h2q3_idx_lt i1 t.isLt
    rw [hSame _ (by omega)]; exact a2 t

theorem h2q3s7c_dicted_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem' live' r fr := by
  obtain ⟨hF, hNat, hCap, hCell, hReg⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  refine ⟨hF, ?_, hCap, hCell.frame fun z hz => hSame z (by omega), hReg⟩
  exact ⟨ra, fra, dsc, geo, e, n1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive n2, n3, n4, H2ADictAt.frame n5 (fun z hz => hSame z (by omega)) hLive,
    H2ADictNat.frame n6 (fun z hz => hSame z (by omega)) hLive,
    H2MGeomAt.frame n7 (fun z hz => hSame z (by omega)) hLive⟩

theorem h2q3s7c_base_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {L nmax rd frd cat sh pre r r' : ℕ}
    (h : H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r)
    (hSame : ∀ z < r, mem' z = mem z) (hLive : live ⊆ live') (hr : r ≤ r') :
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem' live' L nmax rd frd cat sh pre r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by omega, h2q3s7c_dicted_frame h2 (fun z hz => hSame z (by omega)) hLive, h3,
    h2q3s7c_catAt_frame h4 hSame hLive hr, h2q3s7c_shellAt_frame h3 h5 hSame hLive hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRecFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the samples record persists above `fr₀`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_smpAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {NC smpTab fr : ℕ}
    (hNC : ∀ τ, h2Q3NC (G.fam τ) ≤ NC)
    (h : H2Q3OSmpAt C G sel smp mem live NC smpTab fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3OSmpAt C G sel smp mem' live' NC smpTab fr := by
  obtain ⟨s1, s2, s3⟩ := h
  refine ⟨s1, h2q3_dense_mono hLive s2, fun τ c hv f => ?_⟩
  have hk : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (hNC τ)
  have i1 := h2q3_idx_lt τ.isLt hk
  have i2 := h2q3_idx_lt i1 f.isLt
  obtain ⟨base, e1, e2⟩ := s3 τ c hv f
  obtain ⟨e3, e4, e5⟩ := e2
  refine ⟨base, by rw [hSame _ (by omega)]; exact e1, ?_⟩
  refine ⟨e3, h2q3_dense_mono hLive e4, fun p => ?_⟩
  obtain ⟨ptr, t1, t2, t3, t4⟩ := e5 p
  have hp := p.isLt
  refine ⟨ptr, t1.congr fun i hi => hSame _ (by simp at hi; omega),
    t2.congr fun i hi => hSame _ (by simp at hi; omega), t3, h2q3_dense_mono hLive t4⟩

theorem h2q3ngk_rec_frame {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q Nb M ε ps lim hn source plan b hb mem' live' := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := h
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  exact ⟨r1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hSame z (by omega)) hLive le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hSame z (by omega)) hLive le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hSame z (by omega)) hLive, r8, r9⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the partial Kronecker products

STATUS (M8 kron): this file is the pure math: `m8_dims_insert`, `m8_Kr_empty`, `m8_Kr_step`
(one unit more), `m8_wordbd` (the word bound `kpass` asks for, from `∑|x| ≤ word` and 0/1 counts).
Design (coordinator): no sort. Pass 1 processes, in index order, the units with `dout ≤ din`
(volume only decreases from `∏din ≤ V`); pass 2 the units with `din < dout` (volume only grows, up
to `∏dout ≤ V`). The only comparison is `din < dout`: no products, so no word overflow.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ} (din dout : Fin F → ℕ)

theorem m8_dims_insert {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) :
    h2Q3MDims din dout (insert f S) = Function.update (h2Q3MDims din dout S) f (dout f) := by
  funext g
  by_cases h : g = f
  · subst h; simp [h2Q3MDims]
  · simp [h2Q3MDims, h, Function.update_of_ne h]

theorem m8_Kr_empty (A : Fin F → ℕ → ℕ → ℕ) (x : (Fin F → ℕ) → ℤ) {k : Fin F → ℕ}
    (hk : k ∈ h2Q3MBox din) : h2Q3MKr din A ∅ x k = x k := by
  unfold h2Q3MKr
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    rw [if_neg]; intro h; apply hne; funext g; exact h g (by simp)
  · intro h; exact absurd hk h

theorem m8_Kr_step (A : Fin F → ℕ → ℕ → ℕ) (x : (Fin F → ℕ) → ℤ) {S : Finset (Fin F)}
    {f : Fin F} (hf : f ∉ S) (k : Fin F → ℕ) :
    h2Q3MKr din A (insert f S) x k =
      ∑ i ∈ range (din f), (A f (k f) i : ℤ) * h2Q3MKr din A S x (Function.update k f i) := by
  unfold h2Q3MKr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  have hlt : i' f < din f := by
    have := Fintype.mem_piFinset.mp hi' f; simpa using this
  rw [Finset.sum_eq_single (i' f)]
  · by_cases hc : ∀ g ∉ insert f S, i' g = k g
    · have h2 : ∀ g ∉ S, i' g = Function.update k f (i' f) g := by
        intro g hg
        by_cases h : g = f
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hc g (by simp [h, hg])
      rw [if_pos hc, if_pos h2, Finset.prod_insert hf]
      have : ∀ g ∈ S, A g (Function.update k f (i' f) g) (i' g) = A g (k g) (i' g) := by
        intro g hg
        rw [Function.update_of_ne (by rintro rfl; exact hf hg)]
      have e : ∏ g ∈ S, ((A g (Function.update k f (i' f) g) (i' g) : ℕ) : ℤ) =
          ∏ g ∈ S, ((A g (k g) (i' g) : ℕ) : ℤ) :=
        Finset.prod_congr rfl (fun g hg => by rw [this g hg])
      push_cast; rw [e]; ring
    · rw [if_neg hc, if_neg]; · simp
      intro h2; apply hc; intro g hg
      have hgf : g ≠ f := fun h => hg (by simp [h])
      have := h2 g (fun h => hg (by simp [h]))
      rwa [Function.update_of_ne hgf] at this
  · intro i _ hne
    rw [if_neg]; · simp
    intro h2; apply hne
    have := h2 f hf; simpa using this.symm
  · intro h; exact absurd (Finset.mem_range.mpr hlt) h

theorem m8_Kr_abs_le (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1) (x : (Fin F → ℕ) → ℤ)
    (S : Finset (Fin F)) (k : Fin F → ℕ) :
    |h2Q3MKr din A S x k| ≤
      ∑ i ∈ h2Q3MBox din, if ∀ f ∉ S, i f = k f then |x i| else 0 := by
  unfold h2Q3MKr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hlt : ∀ g, i g < din g := fun g => by
    have := Fintype.mem_piFinset.mp hi g; simpa using this
  by_cases h : ∀ f ∉ S, i f = k f
  · simp only [if_pos h, abs_mul]
    have h1 : |∏ f ∈ S, (A f (k f) (i f) : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
      exact Finset.prod_le_one (fun _ _ => by positivity) fun g _ => by exact_mod_cast hA _ _ _ (hlt g)
    calc _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  · simp [h]

/-- The word bound `kpass` asks for. -/
theorem m8_wordbd (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1) (x : (Fin F → ℕ) → ℤ)
    {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) (k : Fin F → ℕ) :
    ∑ i ∈ range (din f), (A f (k f) i : ℤ) * |h2Q3MKr din A S x (Function.update k f i)| ≤
      ∑ i ∈ h2Q3MBox din, |x i| := by
  have h1 : ∀ i ∈ range (din f), (A f (k f) i : ℤ) * |h2Q3MKr din A S x (Function.update k f i)| ≤
      ∑ i' ∈ h2Q3MBox din, if i' f = i then |x i'| else 0 := by
    intro i hi
    have hA1 : (A f (k f) i : ℤ) ≤ 1 := by exact_mod_cast hA _ _ _ (Finset.mem_range.mp hi)
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hA1) ?_
    refine (m8_Kr_abs_le din A hA x S _).trans (Finset.sum_le_sum fun i' _ => ?_)
    by_cases h : ∀ g ∉ S, i' g = Function.update k f i g
    · rw [if_pos h, if_pos]; have := h f hf; simpa using this
    · rw [if_neg h]; split_ifs <;> simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i' hi' => ?_
  have hlt : i' f < din f := by
    have := Fintype.mem_piFinset.mp hi' f; simpa using this
  rw [Finset.sum_ite_eq]; simp [hlt]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the context and the invariant of a pass

STATUS (M8 kron): `M8Ctx` (the spec's hypotheses on the initial memory), `M8I` (after processing
the units of `S`: buffer `cur` holds `Kr S x` with dims `dims_S`), and `m8_step_sem` (one `kpass`
call keeps `M8I`; needs `∏ dims_{S ∪ {f}} ≤ V`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam

noncomputable section

structure M8Ctx (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (din dout um cat : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (dp tp a₁ a₂ V top : ℕ) : Prop where
  std : Std lim
  seg : Seg mem dp (List.ofFn fun f => (din f : ℤ))
  dsp : oracleLightDenseSpan live dp F
  desc : ∀ f : Fin F, Seg mem (tp+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]
  tpin : H2Q3SIn live 0 top tp (3*F)
  umin : ∀ f, H2Q3SIn live 0 top (um f) (din f*cat f)
  map : ∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f
  cnt : ∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1
  dis1 : tp+3*F ≤ dp ∨ dp+F ≤ tp
  dis2 : ∀ f, um f+din f*cat f ≤ dp ∨ dp+F ≤ um f
  arr : H2Q3MArr din x mem a₁
  vin : ∏ f, din f ≤ V
  vout : ∏ f, dout f ≤ V
  ain : H2Q3SIn live 0 (a₁+V) a₁ V
  top1 : top ≤ a₁
  sep : a₁+V ≤ a₂
  sp : a₂+V ≤ lim.space
  dpt : dp+F ≤ top
  wd : ∑ i ∈ h2Q3MBox din, |x i| ≤ lim.word

/-- After processing the units of `S`. -/
def M8I {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (S : Finset (Fin F))
    (cur oth : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ((cur = a₁ ∧ oth = a₂) ∨ (cur = a₂ ∧ oth = a₁)) ∧
  SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ ∧ live ⊆ r ∧
  Seg μ dp (List.ofFn fun f => (h2Q3MDims din dout S f : ℤ)) ∧
  oracleLightDenseSpan r cur ((∏ f, h2Q3MDims din dout S f : ℕ) : ℤ) ∧
  H2Q3MArr (h2Q3MDims din dout S) (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) S x) μ cur ∧
  ∏ f, h2Q3MDims din dout S f ≤ V

theorem m8_span_mono {live r : Set ℤ} {a l l' : ℕ} (h : oracleLightDenseSpan live a l) (hr : live ⊆ r)
    (hl : l' ≤ l) : oracleLightDenseSpan r a l' :=
  fun i h1 h2 => hr (h i h1 (lt_of_lt_of_le h2 (by exact_mod_cast hl)))

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_init (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) :
    M8I K ∅ a₁ a₂ mem live := by
  have hd : h2Q3MDims din dout ∅ = din := by funext f; simp [h2Q3MDims]
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, subset_rfl, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact K.seg
  · rw [hd]; exact m8_span_mono K.ain.2.2 subset_rfl K.vin
  · rw [hd]; intro k hk
    rw [m8_Kr_empty din _ x hk]; exact K.arr k hk
  · rw [hd]; exact K.vin

theorem m8_um_addr (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (f : Fin F)
    {i p : ℕ} (hi : i < din f) (hp : p < cat f) :
    (um f+i*cat f+p < a₁ ∨ a₂+V ≤ um f+i*cat f+p) ∧
      (um f+i*cat f+p < dp ∨ dp+F ≤ um f+i*cat f+p) := by
  have h1 : i*cat f+p < din f*cat f := by
    have := Nat.mul_le_mul_right (cat f) (show i+1 ≤ din f from hi)
    nlinarith
  have h2 := (K.umin f).2.1
  have h3 := K.dis2 f
  have h4 := K.top1
  refine ⟨Or.inl (by omega), ?_⟩
  rcases h3 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem m8_cnt_eq (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {μ : ℕ → ℤ}
    (hs : SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ) (f : Fin F)
    {i : ℕ} (hi : i < din f) (j : ℕ) :
    h2Q3MCnt μ (um f) (cat f) j i = h2Q3MCnt mem (um f) (cat f) j i := by
  unfold h2Q3MCnt
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hp' := List.mem_range.mp hp
  rw [hs _ (m8_um_addr K f hi hp')]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one `kpass` call keeps the invariant

STATUS (M8 kron): `m8_step_sem` (semantic, no code).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_step_sem {c7 : ℕ} {A : H2Q3MAddr} {P : Program} {d : ℕ} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) {cur oth : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hI : M8I K S cur oth μ r)
    (hv : ∏ g, Function.update (h2Q3MDims din dout S) f (dout f) g ≤ V) :
    IMeets lim P A.kpass (d+1) [(F : ℤ),(dp : ℤ),(f.val : ℤ),(dout f : ℤ),(um f : ℤ),(cat f : ℤ),
        (cur : ℤ),(oth : ℤ)] μ r
      (c7*((∏ g, h2Q3MDims din dout S g)*(cat f+1)+
        (∏ g, Function.update (h2Q3MDims din dout S) f (dout f) g)+F+1))
      (fun _ μ' r' => M8I K (insert f S) oth cur μ' r') := by
  obtain ⟨hco, hsame, hlr, hseg, hspan, harr, hvol⟩ := hI
  have hw := K.std.space_le
  have hdf : h2Q3MDims din dout S f = din f := by simp [h2Q3MDims, hf]
  have hsep := K.sep
  have hsp := K.sp
  have htop := K.top1
  have hvo := K.vout
  have hm : ((dout f : ℕ) : ℤ) ≤ lim.word := by
    have h1 : dout f ≤ ∏ g, dout g :=
      Finset.single_le_prod' (fun g _ => hpos g) (Finset.mem_univ f)
    exact le_trans (by exact_mod_cast (by omega : dout f ≤ lim.space)) hw
  have hb : top ≤ oth ∧ cur+V ≤ lim.space ∧ oth+V ≤ lim.space ∧ (oth+V ≤ cur ∨ cur+V ≤ oth) ∧
      a₁ ≤ oth ∧ oth ≤ a₂ := by
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have key := hK lim (d+1) F μ r (h2Q3MDims din dout S)
    (h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x) f (dout f) dp (um f) (cat f) cur oth top
    K.std (by omega) hm hseg (m8_span_mono K.dsp hlr le_rfl)
    (by rw [hdf]; unfold H2Q3SIn; exact ⟨(K.umin f).1, (K.umin f).2.1,
      m8_span_mono (K.umin f).2.2 hlr le_rfl⟩)
    (by
      intro i hi p hp
      rw [hdf] at hi
      rw [hsame _ (m8_um_addr K f hi hp)]; exact K.map f i hi p hp)
    harr ⟨by push_cast at hspan; exact hspan, by omega⟩ hb.1 (by omega)
    (by
      rcases hb.2.2.2.1 with h | h
      · left; omega
      · right; omega)
    (by have := K.dpt; omega)
    (by
      intro k hk
      rw [hdf]
      calc ∑ i ∈ range (din f), (h2Q3MCnt μ (um f) (cat f) (k f) i : ℤ) *
            |h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i)|
          = ∑ i ∈ range (din f), (h2Q3MCnt mem (um f) (cat f) (k f) i : ℤ) *
            |h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i)| :=
            Finset.sum_congr rfl fun i hi => by
              rw [m8_cnt_eq K hsame f (Finset.mem_range.mp hi)]
        _ ≤ ∑ i ∈ h2Q3MBox din, |x i| :=
            m8_wordbd din (fun g => h2Q3MCnt mem (um g) (cat g)) K.cnt x hf k
        _ ≤ lim.word := K.wd)
  refine key.mono le_rfl ?_
  rintro _ μ' r' ⟨hsm, hrr, hsg, hsp', harr'⟩
  have hdi := m8_dims_insert din dout hf
  refine ⟨?_, fun y hy => ?_, hlr.trans hrr, ?_, ?_, ?_, ?_⟩
  · rcases hco with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rw [hsm y ⟨?_, hy.2⟩]; exact hsame y hy
    rcases hy.1 with h | h
    · left; omega
    · right; omega
  · rw [hdi]; exact hsg
  · rw [hdi]; exact hsp'.2.2
  · rw [hdi]
    have e : h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) (insert f S) x =
        fun k => ∑ i ∈ range (din f), (h2Q3MCnt μ (um f) (cat f) (k f) i : ℤ) *
          h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i) := by
      funext k
      rw [m8_Kr_step din _ x hf k]
      exact Finset.sum_congr rfl fun i hi => by
        rw [m8_cnt_eq K hsame f (Finset.mem_range.mp hi)]
    rw [e]; rw [hdf] at harr'; exact harr'
  · rw [hdi]; exact hv

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the code and the cell reads

STATUS (M8 kron): code `h2q3m8Body pk` (`pk = A.kpass`). Frame `[F, dp, tp, a₁, a₂, V, cur, oth,
g, tmp, ret, z]`. Zero scan (`z := 1` if some `dout = 0`, then return `a₁`); else pass 1 (units
with `dout ≤ din`) and pass 2 (units with `din < dout`), each unit by `kpass`, swapping buffers.
The test of both passes is `dims[g] < dout[g]` read from `dp+g` and `tp+3g+2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The descriptor address `tp + 3g`. -/
def m8Tpg : Expr := v 2 +' (k 3 *' v 8)

/-- One unit by `kpass`, then swap the buffers. -/
def m8Step (pk : ℕ) : Stmt :=
  .call pk [v 0, v 1, v 8, M (m8Tpg +' k 2), M (m8Tpg +' k 0), M (m8Tpg +' k 1), v 6, v 7] 10 ;;
  .set 9 (v 6) ;; .set 6 (v 7) ;; .set 7 (v 9)

/-- The test `dims[g] < dout[g]`. -/
def m8Cond : Cond := M (v 1 +' v 8) <' M (m8Tpg +' k 2)

/-- One round of a pass: with `flip`, process the units that pass the test. -/
def m8Round (pk : ℕ) (flip : Bool) : Stmt :=
  .ite m8Cond (if flip then m8Step pk else .skip) (if flip then .skip else m8Step pk)

def m8Zero : Stmt :=
  .set 11 (k 0) ;; Stmt.for 8 (v 0) (.ite (M (m8Tpg +' k 2) =' k 0) (.set 11 (k 1)) .skip)

def h2q3m8Body (pk : ℕ) : Stmt :=
  m8Zero ;; .ite (v 11 =' k 1) (.set 0 (v 3))
    (.set 6 (v 3) ;; .set 7 (v 4) ;; Stmt.for 8 (v 0) (m8Round pk false) ;;
      Stmt.for 8 (v 0) (m8Round pk true) ;; .set 0 (v 6))

/-- The descriptor entries of unit `g`: `um`, `cat`, `dout`. -/
def m8Dsc {F : ℕ} (um cat dout : Fin F → ℕ) (g : Fin F) : ℕ → ℕ
  | 0 => um g
  | 1 => cat g
  | _ => dout g

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_tp_addr (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {t : ℕ}
    (ht : t < 3*F) : (tp+t < a₁ ∨ a₂+V ≤ tp+t) ∧ (tp+t < dp ∨ dp+F ≤ tp+t) := by
  have h1 := K.tpin.2.1
  have h2 := K.top1
  refine ⟨Or.inl (by omega), ?_⟩
  rcases K.dis1 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The cell `tp+3g+e` as an expression. -/
theorem m8_cell (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {μ : ℕ → ℤ} {r : Set ℤ}
    (hs : SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ) (hlr : live ⊆ r)
    {σ : State} (hm : σ.mem = μ) (l2 : σ.loc 2 = tp) {g : Fin F} (l8 : σ.loc 8 = g.val) {e : ℕ}
    (he : e < 3) :
    IPR lim σ r (M (m8Tpg +' k e)) ((m8Dsc um cat dout g e : ℕ) : ℤ) := by
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have hg := g.2
  have hlt : tp+3*g.val+e < tp+3*F := by omega
  have h3 := K.tpin.2.1
  have h4 := K.top1
  have h5 := K.sep
  have h6 := K.sp
  have hsp : tp+3*g.val+e < lim.space := by omega
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  have ha : IPR lim σ r (m8Tpg +' k e) ((tp+3*g.val+e : ℕ) : ℤ) := by
    have h1 : IPR lim σ r (k 3 *' v 8) ((3*g.val : ℕ) : ℤ) :=
      IPR.mulN (IPR.const (n := 3) (by omega)) (IPR.var l8) (cS _ (by omega))
    have h2 : IPR lim σ r m8Tpg ((tp+3*g.val : ℕ) : ℤ) :=
      IPR.addN (IPR.var l2) h1 (cS _ (by omega))
    exact IPR.addN h2 (IPR.const (n := e) (by omega)) (cS _ (by omega))
  have hv : μ (tp+3*g.val+e) = (m8Dsc um cat dout g e : ℕ) := by
    have e1 := hs (tp+3*g.val+e) (by
      have := m8_tp_addr K (t := 3*g.val+e) (by omega)
      simpa [add_assoc] using this)
    rw [e1]
    have := K.desc g e (by simp; omega)
    interval_cases e <;> simpa [m8Dsc] using this
  refine IPR.load ha hsp (by rw [hm]; exact hv) ?_
  have := K.tpin.2.2 (3*g.val+e) (by positivity) (by exact_mod_cast (by omega : 3*g.val+e < 3*F))
  have := hlr this
  convert this using 1; push_cast; ring

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8StepE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the code of one step (`kpass`, then swap)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_step_ends {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {S : Finset (Fin F)} {g : Fin F} (hf : g ∉ S) {cur oth : ℕ} {σ : State} {r : Set ℤ}
    (hI : M8I K S cur oth σ.mem r)
    (hv : ∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h ≤ V)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (l8 : σ.loc 8 = g.val) :
    IEnds lim P d (m8Step A.kpass) σ r
      (60+c7*((∏ h, h2Q3MDims din dout S h)*(cat g+1)+
        (∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h)+F+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K (insert g S) cur' oth' σ'.mem r') := by
  have hp := m8_step_sem hK K hpos hd hf hI hv
  obtain ⟨hco, hsame, hlr, -⟩ := hI
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  have hcell : ∀ e, e < 3 → IPR lim σ r (M (m8Tpg +' k e)) ((m8Dsc um cat dout g e : ℕ) : ℤ) :=
    fun e he => m8_cell K hsame hlr rfl l2 l8 he
  have hargs : List.Forall₂ (IPR lim σ r) [v 0, v 1, v 8, M (m8Tpg +' k 2), M (m8Tpg +' k 0),
      M (m8Tpg +' k 1), v 6, v 7] [(F : ℤ),(dp : ℤ),(g.val : ℤ),(dout g : ℤ),(um g : ℤ),(cat g : ℤ),
        (cur : ℤ),(oth : ℤ)] :=
    .cons (IPR.var l0) (.cons (IPR.var l1) (.cons (IPR.var l8) (.cons (hcell 2 (by norm_num))
      (.cons (hcell 0 (by norm_num)) (.cons (hcell 1 (by norm_num))
        (.cons (IPR.var l6) (.cons (IPR.var l7) .nil)))))))
  unfold m8Step
  refine IEnds.callI hp hargs (by omega) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro ret μ' r' hR σ' h10 hl hm'
  have e6 : σ'.loc 6 = cur := by rw [hl 6 (by omega), l6]
  have e7 : σ'.loc 7 = oth := by rw [hl 7 (by omega), l7]
  refine IEnds.setI (IPR.var e6) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ2 h9 hl2 hm2
  refine IEnds.setI (z := (oth : ℤ)) (IPR.var (by rw [hl2 7 (by omega), e7])) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ3 h6 hl3 hm3
  refine IEnds.setL (IPR.var (by rw [hl3 9 (by omega), h9])) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ4 h7 hl4 hm4
  refine ⟨fun y h6' h7' h9' h10' => ?_, oth, cur, ?_, h7, ?_⟩
  · rw [hl4 y h7', hl3 y h6', hl2 y h9', hl y h10']
  · rw [hl4 6 (by omega), h6]
  · rw [hm4, hm3, hm2, hm']; exact hR

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one round of a pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

/-- The cell `dp+g` as an expression. -/
theorem m8_dimcell (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {S : Finset (Fin F)}
    {cur oth : ℕ} {σ : State} {r : Set ℤ} (hI : M8I K S cur oth σ.mem r) (l1 : σ.loc 1 = dp)
    {g : Fin F} (l8 : σ.loc 8 = g.val) :
    IPR lim σ r (M (v 1 +' v 8)) ((h2Q3MDims din dout S g : ℕ) : ℤ) := by
  obtain ⟨hco, hsame, hlr, hseg, -⟩ := hI
  have hsw := K.std.space_le
  have hg := g.2
  have h1 := K.dpt
  have h2 := K.top1
  have h3 := K.sep
  have h4 := K.sp
  have ha : IPR lim σ r (v 1 +' v 8) ((dp+g.val : ℕ) : ℤ) :=
    IPR.addN (IPR.var l1) (IPR.var l8) (le_trans (by exact_mod_cast (by omega : dp+g.val ≤ lim.space)) hsw)
  refine IPR.load ha (by omega) (by simpa using hseg g.val (by simpa using hg)) ?_
  have := hlr (K.dsp g.val (by positivity) (by exact_mod_cast hg))
  exact_mod_cast this

theorem m8_round {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {flip : Bool} {S S' : Finset (Fin F)} {g : Fin F} {cur oth : ℕ} {σ : State} {r : Set ℤ}
    (pr : Prop) (hpr : pr ↔ ((flip = true) ↔ h2Q3MDims din dout S g < dout g))
    (hS' : (pr → g ∉ S ∧ S' = insert g S ∧
        ∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h ≤ V) ∧ (¬ pr → S' = S))
    (hI : M8I K S cur oth σ.mem r)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (l8 : σ.loc 8 = g.val) :
    IEnds lim P d (m8Round A.kpass flip) σ r (100+c7*(V*(cat g+1)+V+F+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
  classical
  have hI' := hI
  obtain ⟨hco, hsame, hlr, -⟩ := hI
  have hc : ICR lim σ r m8Cond
      (((h2Q3MDims din dout S g : ℕ) : ℤ) < ((m8Dsc um cat dout g 2 : ℕ) : ℤ)) :=
    ICR.lt (m8_dimcell K hI' l1 l8) (m8_cell K hsame hlr rfl l2 l8 (e := 2) (by norm_num))
  have hcost : m8Cond.cost + 1 ≤ 20 := by simp [m8Cond, m8Tpg, Cond.cost, Expr.cost]
  have hskip : ¬ pr → IEnds lim P d .skip σ r (100+c7*(V*(cat g+1)+V+F+1)-(m8Cond.cost+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
    intro hn
    refine IEnds.skip ⟨fun _ _ _ _ _ => rfl, cur, oth, l6, l7, ?_⟩
    rw [hS'.2 hn]; exact hI'
  have hstep : pr → IEnds lim P d (m8Step A.kpass) σ r
      (100+c7*(V*(cat g+1)+V+F+1)-(m8Cond.cost+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
    intro hp
    obtain ⟨hg, hS2, hv⟩ := hS'.1 hp
    subst hS2
    refine (m8_step_ends hK K hpos hd hg hI' hv l0 l1 l2 l6 l7 l8).mono ?_ (fun _ _ h => h)
    have h1 := K.vin
    have h2 : (∏ h, h2Q3MDims din dout S h) ≤ V := hI'.2.2.2.2.2.2
    have : c7*((∏ h, h2Q3MDims din dout S h)*(cat g+1)+
        (∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h)+F+1) ≤
        c7*(V*(cat g+1)+V+F+1) :=
      Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right (cat g+1) h2
        omega)
    omega
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by omega)
  · cases flip
    · simp only [Bool.false_eq_true, if_false]
      exact hskip (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
    · simp only [if_true]
      exact hstep (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
  · cases flip
    · simp only [Bool.false_eq_true, if_false]
      exact hstep (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
    · simp only [if_true]
      exact hskip (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Pass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the processed sets of a pass and the volume bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

section

open Classical

variable {F : ℕ}

/-- The units that a pass processes: those with `(flip = true) ↔ dims < dout`. -/
def m8Sel (din dout : Fin F → ℕ) (S0 : Finset (Fin F)) (flip : Bool) (g : Fin F) : Prop :=
  (flip = true) ↔ h2Q3MDims din dout S0 g < dout g

/-- `S0` and the selected units below `j`. -/
def m8Sj (Sel : Fin F → Prop) (S0 : Finset (Fin F)) (j : ℕ) : Finset (Fin F) :=
  S0 ∪ Finset.univ.filter (fun g => g.val < j ∧ Sel g)

theorem m8Sj_zero (Sel : Fin F → Prop) (S0 : Finset (Fin F)) : m8Sj Sel S0 0 = S0 := by
  ext g; simp [m8Sj]

theorem m8Sj_succ (Sel : Fin F → Prop) (S0 : Finset (Fin F)) (g : Fin F) :
    m8Sj Sel S0 (g.val+1) = if Sel g then insert g (m8Sj Sel S0 g.val) else m8Sj Sel S0 g.val := by
  ext h
  by_cases hg : Sel g
  · rw [if_pos hg]; simp only [m8Sj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl h1)
      · by_cases e : h = g
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨by
            have : h.val ≠ g.val := fun x => e (Fin.ext x)
            omega, h2⟩)
    · rintro (e | h1 | ⟨h1, h2⟩)
      · subst e; exact Or.inr ⟨by omega, hg⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2⟩
  · rw [if_neg hg]; simp only [m8Sj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨?_, h2⟩
        have : h ≠ g := fun e => hg (e ▸ h2)
        have : h.val ≠ g.val := fun x => this (Fin.ext x)
        omega
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2⟩

theorem m8_prod_le (f w : Fin F → ℕ) (h : ∀ g, f g ≤ w g) : ∏ g, f g ≤ ∏ g, w g :=
  Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun g _ => h g

/-- Pointwise bound on the dims of every intermediate set of a pass. -/
theorem m8_dims_le (din dout : Fin F → ℕ) (Sel : Fin F → Prop) (S0 : Finset (Fin F))
    (w : Fin F → ℕ) (hw0 : ∀ g, h2Q3MDims din dout S0 g ≤ w g) (hw1 : ∀ g, Sel g → dout g ≤ w g)
    (j : ℕ) (g : Fin F) : h2Q3MDims din dout (m8Sj Sel S0 j) g ≤ w g := by
  by_cases h0 : g ∈ S0
  · have := hw0 g
    simpa [h2Q3MDims, m8Sj, h0] using this
  · by_cases h1 : g.val < j ∧ Sel g
    · have := hw1 g h1.2
      simpa [h2Q3MDims, m8Sj, h0, h1] using this
    · have := hw0 g
      have hn : g ∉ m8Sj Sel S0 j := by simp [m8Sj, h0, h1]
      simpa [h2Q3MDims, h0, hn] using this

theorem m8_dims_ge_eq (din dout : Fin F → ℕ) (Sel : Fin F → Prop) (S0 : Finset (Fin F))
    (j : ℕ) (g : Fin F) (hj : j ≤ g.val) :
    h2Q3MDims din dout (m8Sj Sel S0 j) g = h2Q3MDims din dout S0 g := by
  have : g ∈ m8Sj Sel S0 j ↔ g ∈ S0 := by simp [m8Sj]; intro h; omega
  simp only [h2Q3MDims]
  by_cases h : g ∈ S0
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one pass over the units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section Sum

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.m8whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (∑ i ∈ Finset.range n, (c.cost+1+b i)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (∑ m ∈ Finset.Ico i n, (c.cost+1+b m)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < n by omega)]
      omega
  rw [Finset.range_eq_Ico]
  exact aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.m8forSum {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost+b j+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.m8whileSum (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) = ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _


end Sum

/-- `cat j` (`0` out of range). -/
def m8CatN {F : ℕ} (cat : Fin F → ℕ) (j : ℕ) : ℕ := if h : j < F then cat ⟨j, h⟩ else 0

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_pass {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    (flip : Bool) (S0 : Finset (Fin F)) (w : Fin F → ℕ)
    (hS0 : ∀ g ∈ S0, ¬ m8Sel din dout S0 flip g)
    (hw0 : ∀ g, h2Q3MDims din dout S0 g ≤ w g) (hw1 : ∀ g, m8Sel din dout S0 flip g → dout g ≤ w g)
    (hwV : ∏ g, w g ≤ V) {σ : State} {r : Set ℤ} {cur oth : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (hI : M8I K S0 cur oth σ.mem r) :
    IEnds lim P d (Stmt.for 8 (v 0) (m8Round A.kpass flip)) σ r
      (∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7)+1+5)
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧
          M8I K (m8Sj (m8Sel din dout S0 flip) S0 F) cur' oth' σ'.mem r') := by
  have hFw : (F : ℤ) ≤ lim.word := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp
    exact le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) K.std.space_le
  refine IEnds.m8forSum (i := 8) (hi := v 0)
    (fun j σ1 r1 => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → σ1.loc y = σ.loc y) ∧
      ∃ cur' oth' : ℕ, σ1.loc 6 = cur' ∧ σ1.loc 7 = oth' ∧
        M8I K (m8Sj (m8Sel din dout S0 flip) S0 j) cur' oth' σ1.mem r1) F
    (fun j => 100+c7*(V*(m8CatN cat j+1)+V+F+1)) ?_ ?_ ?_ ?_ hFw (by simp [Expr.cost])
  · refine ⟨fun y h6 h7 h8 _ _ => by simp [Function.update_apply, h8], cur, oth, ?_, ?_, ?_⟩
    · simpa using l6
    · simpa using l7
    · rw [m8Sj_zero]; exact hI
  · rintro j σ1 r1 hj hl8 ⟨hloc, cur1, oth1, h6, h7, hI1⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    set g : Fin F := ⟨j, hj⟩ with hg
    have hcat : m8CatN cat j = cat g := by simp [m8CatN, hj, g]
    have hdim := m8_dims_ge_eq din dout (m8Sel din dout S0 flip) S0 j g (le_refl _)
    have hsucc := m8Sj_succ (m8Sel din dout S0 flip) S0 g
    have hgj : g.val = j := rfl
    rw [hgj] at hsucc
    refine (m8_round hK K hpos hd (pr := m8Sel din dout S0 flip g)
      (S := m8Sj (m8Sel din dout S0 flip) S0 j) (S' := m8Sj (m8Sel din dout S0 flip) S0 (j+1)) (g := g)
      (by rw [hdim]; rfl) ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hn => ?_⟩ hI1 e0 e1 e2 h6 h7 hl8).mono
      (by rw [hcat]) ?_
    · intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact hS0 g h hs
      · simp [hgj] at h
    · rw [hsucc, if_pos hs]
    · refine (m8_prod_le _ w fun h => ?_).trans hwV
      by_cases e : h = g
      · subst e; simp; exact hw1 _ hs
      · rw [Function.update_of_ne e]
        exact m8_dims_le din dout _ S0 w hw0 hw1 j h
    · rw [hsucc, if_neg hn]
    · rintro σ' r' ⟨hl, cur', oth', h6', h7', hI'⟩
      refine ⟨by rw [hl 8 (by omega) (by omega) (by omega) (by omega)]; exact hl8, ?_⟩
      refine ⟨fun y h6 h7 h8 h9 h10 => ?_, cur', oth', by simpa using h6', by simpa using h7', hI'⟩
      simp only [Function.update_apply, if_neg h8]
      rw [hl y h6 h7 h9 h10, hloc y h6 h7 h8 h9 h10]
  · rintro σ1 r1 hl8 ⟨hloc, hr⟩
    exact ⟨hloc, hr⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, cur1, oth1, h6, h7, hI1⟩
    refine ⟨trivial, ?_, trivial⟩
    have : σ1.loc 0 = F := by
      rw [hloc 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
    simpa [Expr.val] using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the zero scan (`z := 1` iff some `dout = 0`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

open Classical

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_zero (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {σ : State}
    (hm : σ.mem = mem) (l0 : σ.loc 0 = F) (l2 : σ.loc 2 = tp) :
    IEnds lim P d m8Zero σ live (38*F+20)
      (fun σ' r' => r' = live ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 8 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
        σ'.loc 11 = if ∃ g, dout g = 0 then 1 else 0) := by
  have hw := K.std.const_le
  have hFw : (F : ℤ) ≤ lim.word := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp
    exact le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) K.std.space_le
  unfold m8Zero
  refine IEnds.setI (z := 0) (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ2 h11 hl2 hm2
  refine (IEnds.for (i := 8) (hi := v 0) (body := .ite (M (m8Tpg +' k 2) =' k 0) (.set 11 (k 1)) .skip)
    (T := 38*F+20-((k 0).cost+1))
    (fun j σ1 r1 => r1 = live ∧ σ1.mem = σ.mem ∧ (∀ y, y ≠ 8 → y ≠ 11 → σ1.loc y = σ.loc y) ∧
      σ1.loc 11 = if ∃ g : Fin F, g.val < j ∧ dout g = 0 then 1 else 0) F 30 ?_ ?_ ?_ ?_ hFw ?_)
  · refine ⟨rfl, hm2, fun y h8 h11' => ?_, ?_⟩
    · simp [Function.update_apply, h8, hl2 y h11', ]
    · simp [Function.update_apply, h11]
  · rintro j σ1 r1 hj hl8 ⟨hr, hm1, hloc, h111⟩
    have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega)]; exact l2
    set g : Fin F := ⟨j, hj⟩ with hg
    have hc := ICR.eq (m8_cell K (μ := σ1.mem) (r := r1) (by rw [hm1, hm]; exact fun _ _ => rfl)
      (by rw [hr]) rfl e2 (g := g) hl8 (e := 2) (by norm_num)) (IPR.const (n := 0) (by omega) : IPR lim σ1 r1 (k 0) 0)
    refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [m8Tpg, Cond.cost, Expr.cost])
    · have hz : dout g = 0 := by simpa [m8Dsc] using ht
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [m8Tpg, Cond.cost, Expr.cost]) ?_
      intro σ' h1 hl' hm'
      refine ⟨by rw [hl' 8 (by omega)]; exact hl8, hr, by rw [hm', hm1], fun y h8 h11' => ?_, ?_⟩
      · simp [Function.update_apply, h8, hl' y (by omega), hloc y h8 h11']
      · have : ∃ g' : Fin F, g'.val < j+1 ∧ dout g' = 0 := ⟨g, by simp [hg], hz⟩
        simp only [Function.update_apply, if_true, h1, if_pos this]; simp
    · have hz : dout g ≠ 0 := by simpa [m8Dsc] using ht
      refine IEnds.skip ⟨hl8, hr, hm1, fun y h8 h11' => ?_, ?_⟩
      · simp [Function.update_apply, h8, hloc y h8 h11']
      · simp only [Function.update_apply, if_neg (by omega : (11:ℕ) ≠ 8)]
        rw [h111]
        have : (∃ g' : Fin F, g'.val < j+1 ∧ dout g' = 0) ↔ ∃ g' : Fin F, g'.val < j ∧ dout g' = 0 := by
          constructor
          · rintro ⟨g', h1, h2⟩
            refine ⟨g', ?_, h2⟩
            by_contra hh
            have : g' = g := Fin.ext (by simp [hg]; omega)
            subst this; exact hz h2
          · rintro ⟨g', h1, h2⟩; exact ⟨g', by omega, h2⟩
        simp only [this]
  · rintro σ1 r1 hl8 ⟨hr, hm1, hloc, h111⟩
    refine ⟨hr, hm1, hloc, ?_⟩
    rw [h111]
    simp only [Fin.is_lt, true_and]
  · rintro j σ1 r1 hj hl8 ⟨hr, hm1, hloc, h111⟩
    refine ⟨trivial, ?_, trivial⟩
    have : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    simpa [Expr.val] using this
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the two passes' sets and the budget
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

section

variable {F : ℕ} (din dout : Fin F → ℕ)

/-- Pass 1 processes the units with `dout ≤ din`. -/
def m8S1 : Finset (Fin F) := m8Sj (m8Sel din dout ∅ false) ∅ F

theorem m8_mem_S1 (g : Fin F) : g ∈ m8S1 din dout ↔ dout g ≤ din g := by
  simp [m8S1, m8Sj, m8Sel, h2Q3MDims]

theorem m8_dims_S1 (g : Fin F) :
    h2Q3MDims din dout (m8S1 din dout) g = if dout g ≤ din g then dout g else din g := by
  simp [h2Q3MDims, m8_mem_S1]

theorem m8_dims_S1_le (g : Fin F) : h2Q3MDims din dout (m8S1 din dout) g ≤ dout g := by
  rw [m8_dims_S1]; split_ifs with h <;> omega

theorem m8_S2_univ : m8Sj (m8Sel din dout (m8S1 din dout) true) (m8S1 din dout) F = Finset.univ := by
  ext g
  simp only [m8Sj, m8Sel, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
  by_cases h : g ∈ m8S1 din dout
  · exact Or.inl h
  · right
    refine ⟨g.2, ?_⟩
    have h' := (m8_mem_S1 din dout g).not.mp h
    simp only [h2Q3MDims, h, if_false]
    simp; omega

theorem m8_dims_univ : h2Q3MDims din dout Finset.univ = dout := by
  funext g; simp [h2Q3MDims]

theorem m8_sum_catN (cat : Fin F → ℕ) (c7 V : ℕ) :
    ∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7) =
      108*F + c7*(V*(∑ g, cat g)+2*V*F+F*F+F) := by
  rw [Finset.sum_range]
  have : ∀ g : Fin F, m8CatN cat g.val = cat g := fun g => by simp [m8CatN, g.2]
  simp only [this]
  have e : ∀ g : Fin F, 1+(100+c7*(V*(cat g+1)+V+F+1))+7 = 108 + (c7*V*cat g + c7*(2*V+F+1)) :=
    fun g => by ring
  rw [Finset.sum_congr rfl (fun g _ => e g), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem m8_budget (c7 F V S : ℕ) (hV : 1 ≤ V) :
    38*F+20+4+2+2+(2*(108*F + c7*(V*S+2*V*F+F*F+F)+6))+2 ≤
      (4*c7+400)*((S+F+1)*V+(F+1)^2) := by
  nlinarith [Nat.zero_le (c7*V*S), Nat.zero_le (c7*V*F), Nat.zero_le (c7*F*F), Nat.zero_le (c7*F),
    Nat.zero_le (c7*V), Nat.zero_le (S*V), Nat.zero_le (F*V), Nat.zero_le (F*F),
    Nat.mul_le_mul_left F hV, Nat.mul_le_mul_left c7 hV]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

/-- The postcondition of the spec, from the invariant of the full set. -/
def M8Post (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (ret : ℤ) (μ : ℕ → ℤ)
    (r : Set ℤ) : Prop :=
  (ret = a₁ ∨ ret = a₂) ∧
    SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ ∧ live ⊆ r ∧
    H2Q3SIn r 0 (a₂+V) ret.toNat (∏ f, dout f) ∧
    H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x) μ ret.toNat

theorem m8_post (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {cur oth : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hI : M8I K Finset.univ cur oth μ r) : M8Post K (cur : ℤ) μ r := by
  obtain ⟨hco, hsame, hlr, hseg, hspan, harr, hvol⟩ := hI
  rw [m8_dims_univ] at hseg hspan harr hvol
  have h1 := K.sep
  have h2 := K.vout
  refine ⟨?_, hsame, hlr, ?_, by rw [Int.toNat_natCast]; exact harr⟩
  · rcases hco with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  · rw [Int.toNat_natCast]
    refine ⟨Nat.zero_le _, ?_, hspan⟩
    rcases hco with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem m8_meets_zero (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top)
    (hz : ∃ g, dout g = 0) (r : Set ℤ) (hr : live ⊆ r) : M8Post K (a₁ : ℤ) mem r := by
  obtain ⟨g, hg⟩ := hz
  have h0 : ∏ f, dout f = 0 := Finset.prod_eq_zero (Finset.mem_univ g) hg
  have h1 := K.sep
  refine ⟨Or.inl rfl, fun _ _ => rfl, hr, ?_, ?_⟩
  · rw [Int.toNat_natCast, h0]
    exact ⟨Nat.zero_le _, by omega, fun i h1 h2 => absurd h2 (by simp; omega)⟩
  · intro k hk
    exfalso
    have := Fintype.mem_piFinset.mp hk g
    simp [hg] at this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Meets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the body meets the spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_meets {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P) {addr : ℕ}
    (hP : P[addr]? = some (h2q3m8Body A.kpass))
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hd : d+3 ≤ lim.depth)
    (hV1 : 1 ≤ V) :
    IMeets lim P addr d [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)] mem live
      ((4*c7+400)*((∑ f, cat f+F+1)*V+(F+1)^2))
      (fun ret μ' r' => M8Post K ret μ' r') := by
  obtain ⟨T, hT⟩ : ∃ T, T = (4*c7+400)*((∑ f, cat f+F+1)*V+(F+1)^2) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = ∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7)+1+5 :=
    ⟨_, rfl⟩
  have hbud : 38*F+20+4+2+2+Tp+Tp+2 ≤ T := by
    have h1 := m8_budget c7 F V (∑ f, cat f) hV1
    have h2 := m8_sum_catN cat c7 V
    rw [hT, hTp, h2]; omega
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have hF : F ≤ lim.space := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp; omega
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  refine IMeets.of_body hP ?_
  unfold h2q3m8Body
  set σ0 : State := ⟨frame [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)], mem⟩ with hσ0
  have l0 : σ0.loc 0 = F := by simp [σ0, frame]
  have l1 : σ0.loc 1 = dp := by simp [σ0, frame]
  have l2 : σ0.loc 2 = tp := by simp [σ0, frame]
  have l3 : σ0.loc 3 = a₁ := by simp [σ0, frame]
  have l4 : σ0.loc 4 = a₂ := by simp [σ0, frame]
  refine IEnds.thenI (38*F+20) (m8_zero K (P := P) (d := d) (σ := σ0) rfl l0 l2) (by omega) ?_
  rintro σ1 r1 ⟨hr, hm1, hloc, h11⟩
  have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
  have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega)]; exact l1
  have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega)]; exact l2
  have e3 : σ1.loc 3 = a₁ := by rw [hloc 3 (by omega) (by omega)]; exact l3
  have e4 : σ1.loc 4 = a₂ := by rw [hloc 4 (by omega) (by omega)]; exact l4
  have hm1' : σ1.mem = mem := hm1
  have hlr : live ⊆ r1 := by rw [hr]
  by_cases hz : ∃ g, dout g = 0
  · rw [if_pos hz] at h11
    refine IEnds.iteL (t := (1 : ℤ) = 1) (ICR.eq (IPR.var h11) (IPR.const (n := 1) (by omega)))
      (fun _ => ?_) (fun hn => absurd rfl hn) (by simp [Cond.cost, Expr.cost]; omega)
    refine IEnds.setL (IPR.var e3) (by simp [Expr.cost]; omega) ?_
    intro σ' h0 hl hm
    rw [show σ'.mem = mem from by rw [hm, hm1']]
    rw [h0]
    exact m8_meets_zero K hz r1 hlr
  · rw [if_neg hz] at h11
    push_neg at hz
    have hpos : ∀ g, 1 ≤ dout g := fun g => Nat.pos_of_ne_zero (hz g)
    refine IEnds.iteL (t := (0 : ℤ) = 1) (ICR.eq (IPR.var h11) (IPR.const (n := 1) (by omega)))
      (fun h => absurd h (by norm_num)) (fun _ => ?_) (by simp [Cond.cost, Expr.cost]; omega)
    refine IEnds.setI (IPR.var e3) (by simp [Expr.cost]; omega) ?_
    intro σ2 h6 hl2 hm2
    refine IEnds.setI (IPR.var (by rw [hl2 4 (by omega), e4])) (by simp [Expr.cost]; omega) ?_
    intro σ3 h7 hl3 hm3
    have hmem3 : σ3.mem = mem := by rw [hm3, hm2, hm1']
    have hI0 : M8I K ∅ a₁ a₂ σ3.mem r1 := by
      rw [hmem3, hr]; exact m8_init K
    have f0 : σ3.loc 0 = F := by rw [hl3 0 (by omega), hl2 0 (by omega), e0]
    have f1 : σ3.loc 1 = dp := by rw [hl3 1 (by omega), hl2 1 (by omega), e1]
    have f2 : σ3.loc 2 = tp := by rw [hl3 2 (by omega), hl2 2 (by omega), e2]
    have f6 : σ3.loc 6 = a₁ := by rw [hl3 6 (by omega), h6]
    refine IEnds.thenI Tp (hTp ▸ m8_pass hK K hpos hd false ∅ din (by simp) (fun g => by simp [h2Q3MDims])
      (fun g h => by simp [m8Sel, h2Q3MDims] at h; omega) K.vin f0 f1 f2 f6 h7 hI0) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨hl4, cur1, oth1, h6', h7', hI4⟩
    have g0 : σ4.loc 0 = F := by rw [hl4 0 (by omega) (by omega) (by omega) (by omega) (by omega), f0]
    have g1 : σ4.loc 1 = dp := by rw [hl4 1 (by omega) (by omega) (by omega) (by omega) (by omega), f1]
    have g2 : σ4.loc 2 = tp := by rw [hl4 2 (by omega) (by omega) (by omega) (by omega) (by omega), f2]
    refine IEnds.thenI Tp (hTp ▸ m8_pass hK K hpos hd true (m8S1 din dout) dout
      (fun g hg h => by
        have := h.mp rfl
        simp [h2Q3MDims, hg] at this)
      (m8_dims_S1_le din dout) (fun _ _ => le_rfl) K.vout g0 g1 g2 h6' h7' hI4) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ5 r5 ⟨hl5, cur2, oth2, h6'', h7'', hI5⟩
    rw [m8_S2_univ] at hI5
    refine IEnds.setL (IPR.var h6'') (by simp only [Cond.cost, Expr.cost]; omega) ?_
    intro σ6 h0 hl6 hm6
    rw [h0]
    have := m8_post K hI5
    rw [show σ6.mem = σ5.mem from hm6]
    exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM8Part` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the part

STATUS: DONE (once built). `h2Q3M_m8_kron_done` (constant `4*c7+400`). No sorting: pass 1
processes in index order the units with `dout ≤ din` (volume only decreases from `∏din ≤ V`),
pass 2 those with `din < dout` (volume only grows to `∏dout ≤ V`); the only comparison is
`dims[g] < dout[g]`, so no product exceeds a word. If some `dout = 0` the output is empty and
`a₁` is returned. Chain: Math (`Kr` step, word bound), Inv (`M8Ctx`, `M8I`, init), Step
(`m8_step_sem`: one `kpass`), Code (`h2q3m8Body`, cell reads), StepE (call + swap), Round, Pass
(`m8Sj`, volume), Loop (`m8_pass`), Zero (zero scan), Fin (sets, budget), Main (`M8Post`), Meets
(`m8_meets`), this file. Uses the revised `H2Q3MKpassSpec` (input only live and in range).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `4*c7+400`. -/
def h2q3m8Part (c7 : ℕ) : H2Q3MPart 1 (fun A _ => A.kron) (fun A P => H2Q3MKpassSpec c7 A P)
    (H2Q3MKronSpec (4*c7+400)) where
  lib A := [h2q3m8Body A.kpass]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hK
    have hA : A.kron = base := by simpa using hown 0
    have hP : P[A.kron]? = some (h2q3m8Body A.kpass) := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live din dout um cat x dp tp a₁ a₂ V top hS hd hdin hseg hdsp hdesc htp hum
      hmap hcnt hdis1 hdis2 hdis3 harr hV hin htop hsep hsp hdpt hX
    have hV1 : 1 ≤ V := by
      have h1 : 0 < ∏ f, din f := Finset.prod_pos (fun f _ => hdin f)
      have h2 : ∏ f, din f ≤ V := le_trans (le_max_left _ _) hV
      omega
    exact m8_meets hK hP ⟨hS, hseg, hdsp, hdesc, htp, hum, hmap, hcnt, hdis1, hdis2, harr,
      le_trans (le_max_left _ _) hV, le_trans (le_max_right _ _) hV, hin, htop, hsep, hsp, hdpt, hX⟩
      hd hV1

/-- (M8, M) -/
theorem h2Q3M_m8_kron_done : type_of% @h2Q3M_m8_kron :=
  fun c7 => ⟨4*c7+400, ⟨h2q3m8Part c7⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathTot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: every-input upper bounds on the key totals
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_card_word (n : ℕ) : Fintype.card (Word n) = 5^n := by
  simp [Word, Ltr]

theorem h2q3mm_card_rawKey (U : UnitSpec) : Fintype.card (UnitAct.RawKey U) ≤ 2^((U.L+4)*U.n) := by
  unfold UnitAct.RawKey
  rw [Fintype.card_prod, h2q3mm_card_word, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : 5^U.n ≤ 2^(3*U.n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : (U.n+1)^(U.L+1) ≤ 2^(U.n*(U.L+1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
  calc 5^U.n*(U.n+1)^(U.L+1) ≤ 2^(3*U.n)*2^(U.n*(U.L+1)) := Nat.mul_le_mul h1 h2
    _ = 2^(3*U.n+U.n*(U.L+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem h2q3mm_pre_le (U : UnitSpec) (A : UnitAct U) :
    Fintype.card A.Pre ≤ 2^((U.L+1)*(U.n+1)) := by
  have h := h2Q3_pre_card_le A
  have h1 : ((U.n : ℝ)+2)^U.L*2^U.n ≤ ((2^((U.L+1)*(U.n+1)) : ℕ) : ℝ) := by
    have e : ((2^((U.L+1)*(U.n+1)) : ℕ) : ℝ) = ((2 : ℝ)^(U.n+1))^U.L*2^U.n*2^(U.L+U.n+1) /
        2^(U.L+U.n) * 1 := by
      push_cast; rw [← pow_mul]; field_simp; ring
    have hn : (U.n : ℝ)+2 ≤ 2^(U.n+1) := by
      have : U.n+2 ≤ 2^(U.n+1) := by
        have := Nat.lt_two_pow_self (n := U.n+1); omega
      exact_mod_cast this
    have h2 : ((U.n : ℝ)+2)^U.L ≤ ((2 : ℝ)^(U.n+1))^U.L :=
      pow_le_pow_left₀ (by positivity) hn _
    have h3 : (2 : ℝ)^((U.L+1)*(U.n+1)) = ((2 : ℝ)^(U.n+1))^U.L*2^(U.n+1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    push_cast
    rw [h3]
    have : ((2 : ℝ)^(U.n+1))^U.L*2^U.n ≤ ((2 : ℝ)^(U.n+1))^U.L*2^(U.n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans this
  exact_mod_cast h.trans h1

open Classical in
theorem h2q3mm_unit_tot (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hS : ∀ p, (S p).length ≤ 2*25^U.n) :
    (A.unitSys ρ S).tot ≤ 2^((2*U.L+12)*(U.n+1)) := by
  have hK : ∀ g : A.Grp S, @Fintype.card ((A.unitSys ρ S).K g) ((A.unitSys ρ S).fK g) ≤ 2^((U.L+4)*U.n)+1 := by
    intro g
    show Fintype.card (Option {κ : UnitAct.RawKey U // A.FitsG ρ S g κ}) ≤ _
    rw [Fintype.card_option]
    have := (Fintype.card_subtype_le (α := UnitAct.RawKey U) (fun κ => A.FitsG ρ S g κ)).trans
      (h2q3mm_card_rawKey U)
    omega
  have hG : Fintype.card (A.Grp S) ≤ 2^((U.L+1)*(U.n+1))*(2*25^U.n)+1 := by
    unfold UnitAct.Grp
    rw [Fintype.card_option, Fintype.card_sigma]
    have : ∑ p : A.Pre, Fintype.card (A.Smp S p) ≤ ∑ _p : A.Pre, 2*25^U.n :=
      Finset.sum_le_sum fun p _ => by
        unfold UnitAct.Smp
        rw [Fintype.card_coe]
        exact (List.toFinset_card_le _).trans (hS p)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have h2 := Nat.mul_le_mul_right (2*25^U.n) (h2q3mm_pre_le U A)
    omega
  unfold MixSys.tot
  calc ∑ g : A.Grp S, @Fintype.card ((A.unitSys ρ S).K g) ((A.unitSys ρ S).fK g)
      ≤ ∑ _g : A.Grp S, (2^((U.L+4)*U.n)+1) := Finset.sum_le_sum fun g _ => hK g
    _ = Fintype.card (A.Grp S)*(2^((U.L+4)*U.n)+1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (2^((U.L+1)*(U.n+1))*(2*25^U.n)+1)*(2^((U.L+4)*U.n)+1) := Nat.mul_le_mul hG le_rfl
    _ ≤ 2^((2*U.L+12)*(U.n+1)) := by
        have a1 : 25^U.n ≤ 2^(5*U.n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
        have a2 : 2^((U.L+1)*(U.n+1))*(2*25^U.n) ≤ 2^((U.L+1)*(U.n+1)+1+5*U.n) := by
          rw [pow_add, pow_add, pow_one]
          calc _ = 2^((U.L+1)*(U.n+1))*2*25^U.n := by ring
            _ ≤ 2^((U.L+1)*(U.n+1))*2*2^(5*U.n) := Nat.mul_le_mul le_rfl a1
        have b1 : 1 ≤ 2^((U.L+1)*(U.n+1)+1+5*U.n) := Nat.one_le_two_pow
        have b2 : 1 ≤ 2^((U.L+4)*U.n) := Nat.one_le_two_pow
        have c1 : 2^((U.L+1)*(U.n+1))*(2*25^U.n)+1 ≤ 2^((U.L+1)*(U.n+1)+2+5*U.n) := by
          have : 2^((U.L+1)*(U.n+1)+2+5*U.n) = 2*2^((U.L+1)*(U.n+1)+1+5*U.n) := by ring
          omega
        have c2 : 2^((U.L+4)*U.n)+1 ≤ 2^((U.L+4)*U.n+1) := by
          have : 2^((U.L+4)*U.n+1) = 2*2^((U.L+4)*U.n) := by ring
          omega
        refine (Nat.mul_le_mul c1 c2).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

open Classical in
theorem h2q3mm_class_tot {F : ℕ} (fam : UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (ℓ S : ℕ) (hS : ∀ f p, (smp c f p).length ≤ 2*25^(fam.U f).n)
    (hsum : ∑ f, (fam.U f).n = S) (hL : fam.L ≤ ℓ) :
    (fam.classSys anchor pol smp c).tot ≤ 2^((2*ℓ+12)*(S+F)) := by
  unfold UnitFam.classSys
  split_ifs with hv
  · rw [MixSys.tot_pi]
    calc ∏ f, ((fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f)).tot
        ≤ ∏ f : Fin F, 2^((2*ℓ+12)*((fam.U f).n+1)) :=
          Finset.prod_le_prod' fun f _ => by
            refine (h2q3mm_unit_tot _ _ _ _ (hS f)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
            have := fam.hL f
            exact Nat.mul_le_mul_right _ (by omega)
      _ = 2^∑ f : Fin F, (2*ℓ+12)*((fam.U f).n+1) := (Finset.prod_pow_eq_pow_sum _ _ _)
      _ ≤ _ := by
        refine Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum]; simp
  · have h1 : (MixSys.empty fam.UW fam.UW).tot = 1 := rfl
    rw [h1]
    exact Nat.one_le_two_pow

open Classical in
theorem h2q3mm_keys_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (ℓ S : ℕ) (hS : ∀ τ c f p, (smp τ c f p).length ≤ 2*25^((G.fam τ).U f).n)
    (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = S) (hL : ∀ τ, (G.fam τ).L ≤ ℓ) :
    ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g ≤
      (∑ τ, Fintype.card (G.fam τ).Cls*2^((2*ℓ+12)*(S+F)))*D.tags := by
  rw [h2Q3Owner_keys_sum]
  unfold ownerSys
  rw [MixSys.tot_tagged, MixSys.tot_sigma]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun τ _ => ?_)
  unfold partSys
  rw [MixSys.tot_restrict, MixSys.tot_comap]
  unfold UnitFam.globalSys
  rw [MixSys.tot_sigma]
  calc ∑ c, ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).tot
      ≤ ∑ _c : (G.fam τ).Cls, 2^((2*ℓ+12)*(S+F)) :=
        Finset.sum_le_sum fun c _ => h2q3mm_class_tot _ _ _ _ c ℓ S (hS τ c) (hsum τ) (hL τ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathVol1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: per-class volume bounds, every input
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The per-class factor of the marg work is at most `M^3` times two. -/
theorem h2q3mm_term_le (cat inn out cnt W M : ℕ) (hc : cat+1 ≤ M) (hi : inn ≤ M) (ho : out ≤ M)
    (hn : cnt ≤ M) (hW : W ≤ M) :
    ((cat+1)*max inn out+cnt)*W ≤ 2*M^3 := by
  have hm : max inn out ≤ M := max_le hi ho
  have h1 : (cat+1)*max inn out ≤ M*M := Nat.mul_le_mul hc hm
  have hM : 1 ≤ M := by omega
  have h2 : M ≤ M*M := Nat.le_mul_of_pos_left _ hM
  calc ((cat+1)*max inn out+cnt)*W ≤ (M*M+M)*M := Nat.mul_le_mul (by omega) hW
    _ ≤ (M*M+M*M)*M := Nat.mul_le_mul (by omega) le_rfl
    _ = 2*M^3 := by ring

open Classical in
theorem h2q3mm_cat_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) (ℓ S : ℕ)
    (hn : ∀ f, (fam.U f).n ≤ S) (hF : F ≤ S) (hL : fam.L+1 ≤ ℓ) :
    h2Q3MargCat fam pol c+1 ≤ 2^((ℓ+2)*(S+1)) := by
  unfold h2Q3MargCat
  have h1 : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*(S+1)) := fun f => by
    refine (h2q3mm_pre_le _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := fam.hL f
    exact Nat.mul_le_mul (by omega) (by have := hn f; omega)
  have h2 : ∑ f, Fintype.card (fam.uact pol c f).Pre ≤ ∑ _f : Fin F, 2^(ℓ*(S+1)) :=
    Finset.sum_le_sum fun f _ => h1 f
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  have h4 : F*2^(ℓ*(S+1)) ≤ 2^(S+ℓ*(S+1)) := by rw [pow_add]; exact Nat.mul_le_mul h3 le_rfl
  have h5 : 1 ≤ 2^(S+ℓ*(S+1)) := Nat.one_le_two_pow
  have h6 : 2^(S+ℓ*(S+1)+1) = 2*2^(S+ℓ*(S+1)) := by ring
  calc _ ≤ 2^(S+ℓ*(S+1)+1) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

open Classical in
theorem h2q3mm_in_le {F : ℕ} (fam : UnitFam F) (c : fam.Cls) (S : ℕ)
    (hsum : ∑ f, (fam.U f).n = S) : h2Q3MargIn fam c ≤ 5^S := by
  unfold h2Q3MargIn
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  unfold UnitFam.UW
  rw [Fintype.card_pi]
  simp_rw [h2q3mm_card_word]
  rw [Finset.prod_pow_eq_pow_sum, hsum]

theorem h2q3mm_W_le {F : ℕ} (fam : UnitFam F) (S : ℕ) (hn : ∀ f, (fam.U f).n ≤ S) (hF : F ≤ S) :
    h2Q3MargW fam S ≤ 2^(5*S+2) := by
  unfold h2Q3MargW
  have h1 : ∑ f, 5^(fam.U f).n ≤ ∑ _f : Fin F, 5^S :=
    Finset.sum_le_sum fun f _ => Nat.pow_le_pow_right (by norm_num) (hn f)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : 5^S ≤ 2^(3*S) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : S+2 ≤ 2^(S+1) := by
    have := Nat.lt_two_pow_self (n := S+1); omega
  have h4 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  calc (S+2)*∑ f, 5^(fam.U f).n ≤ 2^(S+1)*(2^S*2^(3*S)) :=
        Nat.mul_le_mul h3 (h1.trans (Nat.mul_le_mul h4 h2))
    _ = 2^(S+1+(S+3*S)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathVol2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the marg work, every input
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

open Classical in
theorem h2q3mm_margWork_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (ℓ Ncl : ℕ) (hS : ∀ τ c f p, (smp τ c f p).length ≤ 2*25^((G.fam τ).U f).n)
    (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = h2QSites x hp) (hF : F ≤ h2QSites x hp)
    (hL : ∀ τ, (G.fam τ).L+1 ≤ ℓ) (hcount : D.count ≤ 5^(h2QSites x hp))
    (hNcl : ∑ τ, Fintype.card (G.fam τ).Cls ≤ Ncl) :
    h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) ≤
      Ncl*(3*(2^((4*ℓ+24)*(h2QSites x hp+1)))^3)*(D.tags*D.cols) := by
  set S := h2QSites x hp with hSdef
  set M : ℕ := 2^((4*ℓ+24)*(S+1)) with hM
  have hn : ∀ τ f, ((G.fam τ).U f).n ≤ S := fun τ f => by
    rw [← hsum τ]
    exact Finset.single_le_sum (f := fun f => ((G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hMp : ∀ e, e ≤ (4*ℓ+24)*(S+1) → 2^e ≤ M := fun e he => Nat.pow_le_pow_right (by norm_num) he
  have h5 : 5^S ≤ M := by
    refine le_trans ?_ (hMp (3*S) (by nlinarith))
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hterm : ∀ τ, ∀ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+
        D.count)*h2Q3MargW (G.fam τ) S ≤ 2*M^3 := by
    intro τ c hcv
    have hv := (Finset.mem_filter.mp hcv).2
    refine h2q3mm_term_le _ _ _ _ _ M ?_ ?_ ?_ (hcount.trans h5) ?_
    · exact (h2q3mm_cat_le _ _ c ℓ S (hn τ) hF (hL τ)).trans (hMp _ (by nlinarith))
    · exact (h2q3mm_in_le _ c S (hsum τ)).trans h5
    · refine (h2Q3_out_le_classTot _ _ _ _ c hv).trans ((h2q3mm_class_tot _ _ _ _ c ℓ S (hS τ c)
        (hsum τ) (by have := hL τ; omega)).trans (hMp _ ?_))
      nlinarith
    · exact (h2q3mm_W_le _ S (hn τ) hF).trans (hMp _ (by nlinarith))
  have hA : ∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+
        D.count)*h2Q3MargW (G.fam τ) S ≤ Ncl*(2*M^3) := by
    calc _ ≤ ∑ τ, ∑ _c : (G.fam τ).Cls, 2*M^3 := Finset.sum_le_sum fun τ _ =>
          (Finset.sum_le_sum fun c hcv => hterm τ c hcv).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _)
      _ = (∑ τ, Fintype.card (G.fam τ).Cls)*(2*M^3) := by
          simp [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hNcl
  have hK := h2q3mm_keys_le C G sel smp hreq entC ℓ S hS hsum (fun τ => by have := hL τ; omega)
  have hB : 2^((2*ℓ+12)*(S+F)) ≤ M := hMp _ (by nlinarith)
  have hK' : ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g ≤ Ncl*M*D.tags := by
    refine hK.trans (Nat.mul_le_mul_right _ ?_)
    calc ∑ τ, Fintype.card (G.fam τ).Cls*2^((2*ℓ+12)*(S+F))
        = (∑ τ, Fintype.card (G.fam τ).Cls)*2^((2*ℓ+12)*(S+F)) := by rw [Finset.sum_mul]
      _ ≤ Ncl*M := Nat.mul_le_mul hNcl hB
  unfold h2Q3MargWork
  have hF1 : F+1 ≤ M := by
    refine le_trans ?_ (hMp (S+1) (by nlinarith))
    have := Nat.lt_two_pow_self (n := S+1); omega
  have e1 := Nat.mul_le_mul_right (D.tags*D.cols) hA
  have e2 : (F+1)*(∑ g, (h2Q3Owner C G sel smp hreq entC).keys g)*D.cols ≤
      M*(Ncl*M*D.tags)*D.cols :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hF1 hK')
  have e3 : M*(Ncl*M*D.tags)*D.cols ≤ Ncl*(M^3)*(D.tags*D.cols) := by
    have : M ≤ M^3 := by nlinarith [Nat.mul_pos hM1 hM1]
    calc M*(Ncl*M*D.tags)*D.cols = Ncl*(M*M)*(D.tags*D.cols) := by ring
      _ ≤ Ncl*(M^3)*(D.tags*D.cols) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          nlinarith [Nat.mul_pos hM1 hM1]
  calc _ ≤ Ncl*(2*M^3)*(D.tags*D.cols)+Ncl*(M^3)*(D.tags*D.cols) := Nat.add_le_add e1 (e2.trans e3)
    _ = Ncl*(3*M^3)*(D.tags*D.cols) := by ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathWs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the class workspace
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_x16 (v : ℕ) : v+16 ≤ 2^(v+4) := by
  have := Nat.lt_two_pow_self (n := v)
  rw [pow_add]; norm_num; omega

theorem h2q3mm_len_prof (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) :
    (h2Q3MProf U ρ).length ≤ 5^U.n := by
  unfold h2Q3MProf
  exact (List.length_filter_le _ _).trans (le_of_eq (length_allWords _))

open Classical in
theorem h2q3mm_len_slots (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (h2Q3MSlots U A ρ S).length ≤ Fintype.card A.Pre * 5^U.n := by
  unfold h2Q3MSlots
  rw [List.length_flatMap]
  have h : ∀ p ∈ List.finRange (U.catalog A.j).length,
      (((allWords U.n).filter fun γ => ∃ ω ∈ S p, A.KeyFits ρ p ω (γ, A.canonKey ρ)).map
        fun γ => (p.val, h2Q3WordCode γ)).length ≤ 5^U.n := fun p _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (le_of_eq (length_allWords _))
  refine (List.sum_le_card_nsmul _ (5^U.n) ?_).trans ?_
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact h p hp
  · simp [Fintype.card_fin]

/-- The class workspace (with the unit contexts and the odometer digits) is at most `2^((4ℓ+40)(S+1))`. -/
theorem h2q3mm_Ws_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) (count ℓ S : ℕ) (hn : ∀ f, (fam.U f).n ≤ S) (hsum : ∑ f, (fam.U f).n = S)
    (hF : F ≤ S) (hL : fam.L+1 ≤ ℓ) (hcount : count ≤ 5^S) :
    h2Q3MWs fam pol smp c count+F*h2Q3SCtxW fam.L+F*(fam.L+1) ≤ 2^((4*ℓ+40)*(S+1)) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = 2^(ℓ*(S+1)+3*S+6) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2^((4*ℓ+35)*(S+1)) := ⟨_, rfl⟩
  have hp2 : ∀ e e', e ≤ e' → 2^e ≤ 2^e' := fun e e' h => Nat.pow_le_pow_right (by norm_num) h
  have h5 : 5^S ≤ 2^(3*S) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hF2 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  have hS2 : S ≤ 2^S := Nat.lt_two_pow_self.le
  have hl2 : ℓ ≤ 2^ℓ := Nat.lt_two_pow_self.le
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_two_pow
  -- per unit pieces
  have hpre : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*((fam.U f).n+1)) := fun f =>
    (h2q3mm_pre_le _ _).trans (hp2 _ _ (Nat.mul_le_mul (by have := fam.hL f; omega) le_rfl))
  have hpreS : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*(S+1)) := fun f =>
    (hpre f).trans (hp2 _ _ (Nat.mul_le_mul le_rfl (by have := hn f; omega)))
  have h5f : ∀ f, 5^(fam.U f).n ≤ 2^(3*S) := fun f =>
    (Nat.pow_le_pow_right (by norm_num) (hn f)).trans h5
  have ht : ∀ f, h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L ≤ 2^9*X := by
    intro f
    have hn' := hn f
    have hL' : (fam.U f).L = fam.L := by have := fam.hL f; omega
    have hcat : ((fam.U f).catalog (fam.uact pol c f).j).length ≤ 2^(ℓ*(S+1)) := by
      have := hpreS f
      simpa using this
    have hdin : h2Q3MDin fam c f ≤ 5^(fam.U f).n := h2q3mm_len_prof _ _
    have hbig : ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)
        ≤ 2*X := by
      calc _ ≤ 2^(ℓ*(S+1))*(2^(3*S)+2^(3*S)) :=
            Nat.mul_le_mul hcat (Nat.add_le_add (h5f f) (hdin.trans (h5f f)))
        _ = 2*2^(ℓ*(S+1)+3*S) := by rw [pow_add]; ring
        _ ≤ 2*X := Nat.mul_le_mul_left _ (by rw [hX]; exact hp2 _ _ (by omega))
    have hX' : ∀ e, e ≤ ℓ*(S+1)+3*S+6 → 2^e ≤ X := fun e he => by rw [hX]; exact hp2 _ _ he
    have hl16 := h2q3mm_x16 ℓ
    have hs16 := h2q3mm_x16 (S+ℓ)
    have hlx : 2^(ℓ+4) ≤ X := hX' _ (by linarith [Nat.zero_le (ℓ*S)])
    have hsx : 2^(S+ℓ+4) ≤ X := hX' _ (by linarith [Nat.zero_le (ℓ*S)])
    have hq : (2:ℕ)^(2*S+2) ≤ 4*X := (hX' _ (by linarith [Nat.zero_le (ℓ*S)])).trans (by omega)
    have hsc : h2Q3MScr (fam.U f).n fam.L ≤ 4*X+4*(2^(S+ℓ+4)) := by
      unfold h2Q3MScr
      have h1 : ((fam.U f).n+2)^2 ≤ 2^(2*S+2) := by
        have : (fam.U f).n+2 ≤ 2^(S+1) := by
          have := Nat.lt_two_pow_self (n := S+1); omega
        calc _ ≤ (2^(S+1))^2 := Nat.pow_le_pow_left this 2
          _ = 2^(2*S+2) := by rw [← pow_mul]; congr 1; ring
      have : (fam.U f).n+fam.L+16 ≤ 2^(S+ℓ+4) := by
        have := h2q3mm_x16 (S+ℓ); omega
      omega
    have hc1 : h2Q3SCtxW fam.L ≤ 4*2^(ℓ+4) := by
      unfold h2Q3SCtxW; omega
    have hc2 : (fam.U f).n+(fam.U f).L+8+8 ≤ 2^(S+ℓ+4) := by
      have := h2q3mm_x16 (S+ℓ); omega
    have e : 2^9*X = 512*X := by norm_num
    rw [e]
    have : h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L ≤ 4*2^(ℓ+4)+2^(S+ℓ+4)+2*X+(4*X+4*(2^(S+ℓ+4))) := by omega
    omega
  have hD : ∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L) ≤ 2^S*(2^9*X) := by
    refine (Finset.sum_le_sum fun f _ => ht f).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul hF2 le_rfl
  have hPin : ∏ f, h2Q3MDin fam c f ≤ 2^(3*S) := by
    calc _ ≤ ∏ f, 5^(fam.U f).n := Finset.prod_le_prod' fun f _ => h2q3mm_len_prof _ _
      _ = 5^S := by rw [Finset.prod_pow_eq_pow_sum, hsum]
      _ ≤ _ := h5
  have hPout : ∏ f, h2Q3MDout fam pol smp c f ≤ 2^(2*(ℓ*(S+1))+3*S) := by
    calc _ ≤ ∏ f, 2^(ℓ*((fam.U f).n+1)+3*(fam.U f).n) := Finset.prod_le_prod' fun f _ => by
          refine (h2q3mm_len_slots _ _ _ _).trans ?_
          rw [pow_add]
          exact Nat.mul_le_mul (hpre f) (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _)
      _ = 2^(∑ f, (ℓ*((fam.U f).n+1)+3*(fam.U f).n)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := hp2 _ _ (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            hsum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          nlinarith)
  have hmax : max (∏ f, h2Q3MDin fam c f) (∏ f, h2Q3MDout fam pol smp c f) ≤ N := by
    refine max_le ?_ ?_
    · refine hPin.trans ?_; rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
    · refine hPout.trans ?_; rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hA : count*(F+1) ≤ N := by
    calc count*(F+1) ≤ 2^(3*S)*2^(S+1) := Nat.mul_le_mul (hcount.trans h5)
          (by have := Nat.lt_two_pow_self (n := S+1); have := hF2; omega)
      _ ≤ N := by rw [← pow_add, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hC : F*(fam.L+1) ≤ N := by
    calc F*(fam.L+1) ≤ 2^S*2^ℓ := Nat.mul_le_mul hF2 (hL.trans hl2)
      _ ≤ N := by rw [← pow_add, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hNpos : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hS' : S ≤ N := hS2.trans (by rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)]))
  have hD' : 2^S*(2^9*X) ≤ N := by
    have : 2^S*(2^9*X) = 2^(S+9+(ℓ*(S+1)+3*S+6)) := by rw [hX]; ring
    rw [this, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hfin : 2^((4*ℓ+40)*(S+1)) = 2^((4*ℓ+35)*(S+1))*2^(5*(S+1)) := by
    rw [← pow_add]; congr 1; ring
  have h32 : 32 ≤ 2^(5*(S+1)) := by
    calc 32 = 2^5 := by norm_num
      _ ≤ _ := hp2 _ _ (by omega)
  have hCtx : F*h2Q3SCtxW fam.L ≤ 2^S*(2^9*X) := by
    refine le_trans ?_ hD
    have : ∑ f : Fin F, h2Q3SCtxW fam.L ≤ ∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L) := Finset.sum_le_sum fun f _ => by omega
    simpa using this
  unfold h2Q3MWs
  rw [hfin, ← hN]
  have : ∑ f, (fam.U f).n = S := hsum
  nlinarith [Nat.mul_le_mul_left N h32]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathCapsF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: atoms of the marg record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_base_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    0 < o.F ∧ H2MGeoCap C o.G ∧ 0 < o.T ∧
    (∀ τ, ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp) ∧
    (∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax) ∧
    H2ADictCellCap o.D mem o.rd ∧ @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
  obtain ⟨-, -, -, hB, -⟩ := h
  obtain ⟨-, hD, hLn, -⟩ := hB
  obtain ⟨hF, hNat, hCap, hCell, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hgeo⟩ := hNat
  refine ⟨hF, hCap, ?_, ?_, hLn, hCell, ?_⟩
  · by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  · intro τ
    obtain ⟨φ, -⟩ := h2q3nsm_geoEquiv o.G e mem live geo _ hgeo τ
    have := Fintype.card_congr φ
    simpa using this
  · letI := o.D.fin
    rw [Fintype.card_congr e, Fintype.card_fin]

theorem h2q3mm_routes_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    o.ng ≤ ∑ z, (o.rl z).length ∧ (∑ z, (o.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hR, hNC⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsurj, -, hP, -⟩ := hR
  exact ⟨h2q3nsm_ng_le o.rl hsurj, hP, hNC⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathCapsW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the work and cells, arithmetic
-/

namespace APSPResearch
namespace Frontier

set_option exponentiation.threshold 30000

noncomputable section

theorem h2q3mm_pb_lift {Q a b y : ℕ} (hQ : 1 ≤ Q) (a' b' : ℕ) (ha : a ≤ a') (hb : b ≤ b')
    (h : y ≤ 2^a*Q^b) : y ≤ 2^a'*Q^b' := h2q3nsmPB_mono hQ ha hb h

/-- the common scalar facts -/
structure H2Q3MCapScal (Q ℓ S n L F T NC : ℕ) : Prop where
  hQ : 1 ≤ Q
  hn : n+1 ≤ Q
  hS : S+1 ≤ 2^7*Q
  h5 : 5^S ≤ 2^144*Q^36
  hL : L+1 ≤ ℓ
  hF : F ≤ S
  hT : T*NC ≤ n+S+1
  hNC : 1 ≤ NC

theorem h2q3mm_pb_2S {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC) :
    h2q3nsmPB Q 145 36 (2^(S+1)) := by
  unfold h2q3nsmPB
  have : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have h5 := h.h5
  calc 2^(S+1) = 2*2^S := by ring
    _ ≤ 2*(2^144*Q^36) := by omega
    _ = _ := by ring

theorem h2q3mm_pb_lin {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC) :
    h2q3nsmPB Q 8 1 (n+S+1) := by
  unfold h2q3nsmPB
  have := h.hS; have := h.hn; have := h.hQ
  calc n+S+1 ≤ 2^7*Q+Q := by omega
    _ ≤ 2^8*Q^1 := by norm_num; omega

/-- the fill work -/
theorem h2q3mm_work_pb {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC)
    (ng P tags cols mw : ℕ) (hng : ng ≤ P) (hP : P ≤ 2^64*Q^32)
    (htc : tags*cols ≤ 2^4096*Q^4096)
    (hmw : mw ≤ (n+S+1)*(3*(2^((4*ℓ+24)*(S+1)))^3)*(tags*cols)) :
    h2q3nsmPB Q (1800*ℓ+20000) (432*ℓ+7000) ((L+2)^3*mw+ng+T*NC*(F*(L+1)+1)+T*(S+F+1)+1) := by
  unfold h2q3nsmPB
  have hQ := h.hQ
  have pB := h2q3mm_pb_2S h
  have pl := h2q3mm_pb_lin h
  have pM : h2q3nsmPB Q (145*(3*(4*ℓ+24))) (36*(3*(4*ℓ+24))) ((2^((4*ℓ+24)*(S+1)))^3) := by
    have := h2q3nsmPB_pow (3*(4*ℓ+24)) pB
    have e : (2^((4*ℓ+24)*(S+1)))^3 = (2^(S+1))^(3*(4*ℓ+24)) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [e]; exact this
  have p3 : h2q3nsmPB Q 2 0 3 := h2q3nsmPB_const (by norm_num) hQ
  have pt : h2q3nsmPB Q 4096 4096 (tags*cols) := htc
  have pw := h2q3nsmPB_mul (h2q3nsmPB_mul pl (h2q3nsmPB_mul p3 pM)) pt
  have pLc : h2q3nsmPB Q (3*ℓ) 0 ((L+2)^3) := by
    refine h2q3nsmPB_const ?_ hQ
    have h1 : L+2 ≤ 2^ℓ := by
      have := Nat.lt_two_pow_self (n := ℓ); have := h.hL; omega
    calc (L+2)^3 ≤ (2^ℓ)^3 := Nat.pow_le_pow_left h1 3
      _ = 2^(3*ℓ) := by rw [← pow_mul]; congr 1; ring
  have pmw := h2q3nsmPB_mul pLc (h2q3nsmPB_le hmw pw)
  have png : h2q3nsmPB Q 64 32 ng := hng.trans hP
  -- T*NC*(F(L+1)+1)
  have hFL : F*(L+1)+1 ≤ 2^(7+ℓ)*Q := by
    have h1 : F*(L+1) ≤ S*ℓ := Nat.mul_le_mul h.hF (by have := h.hL; omega)
    have h2 : ℓ ≤ 2^ℓ := Nat.lt_two_pow_self.le
    have h3 := h.hS
    have h4 := Nat.mul_le_mul_left S h2
    have h6 : 1 ≤ 2^ℓ := Nat.one_le_two_pow
    have : S*ℓ+1 ≤ (S+1)*2^ℓ := by nlinarith
    calc F*(L+1)+1 ≤ (S+1)*2^ℓ := by omega
      _ ≤ (2^7*Q)*2^ℓ := Nat.mul_le_mul h3 le_rfl
      _ = _ := by ring
  have pTN : h2q3nsmPB Q (8+(7+ℓ)) (1+1) (T*NC*(F*(L+1)+1)) :=
    h2q3nsmPB_mul (h2q3nsmPB_le h.hT pl) (a' := 7+ℓ) (b' := 1) (y' := _)
      (by unfold h2q3nsmPB; simpa using hFL)
  have hTle : T ≤ n+S+1 := le_trans (Nat.le_mul_of_pos_right _ h.hNC) h.hT
  have hSF : S+F+1 ≤ 2^8*Q := by have := h.hF; have := h.hS; omega
  have pT2 : h2q3nsmPB Q (8+8) (1+1) (T*(S+F+1)) :=
    h2q3nsmPB_mul (h2q3nsmPB_le hTle pl) (by unfold h2q3nsmPB; simpa using hSF)
  have p1 : h2q3nsmPB Q 0 0 1 := h2q3nsmPB_const (by norm_num) hQ
  -- combine
  have l1 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pmw
  have l2 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) png
  have l3 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pTN
  have l4 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pT2
  have l5 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) p1
  unfold h2q3nsmPB at l1 l2 l3 l4 l5
  have e : 2^(1800*ℓ+20000) = 2^(1800*ℓ+19990)*2^10 := by rw [← pow_add]
  rw [e]
  have : 0 ≤ 2^(1800*ℓ+19990)*Q^(432*ℓ+7000) := Nat.zero_le _
  nlinarith

/-- the fill cells -/
theorem h2q3mm_cells_pb {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC)
    (ng P tags cols K sp : ℕ) (hng : ng ≤ P) (hP : P ≤ 2^64*Q^32)
    (htc : tags*cols ≤ 2^4096*Q^4096)
    (hK : K ≤ (n+S+1)*(2^((4*ℓ+24)*(S+1)))*tags)
    (hsp : sp ≤ 2^((4*ℓ+40)*(S+1))) :
    h2q3nsmPB Q (1800*ℓ+20000) (432*ℓ+7000) (3+4*ng+K*cols+(10+T*F)+sp) := by
  have hQ := h.hQ
  have pB := h2q3mm_pb_2S h
  have pl := h2q3mm_pb_lin h
  have pM : h2q3nsmPB Q (145*(4*ℓ+24)) (36*(4*ℓ+24)) (2^((4*ℓ+24)*(S+1))) := by
    have := h2q3nsmPB_pow (4*ℓ+24) pB
    have e : 2^((4*ℓ+24)*(S+1)) = (2^(S+1))^(4*ℓ+24) := by
      rw [← pow_mul]; congr 1; ring
    rw [e]; exact this
  have pt : h2q3nsmPB Q 4096 4096 (tags*cols) := htc
  have pk := h2q3nsmPB_mul (h2q3nsmPB_mul pl pM) pt
  have pk' : h2q3nsmPB Q _ _ (K*cols) := h2q3nsmPB_le (by
    calc K*cols ≤ (n+S+1)*(2^((4*ℓ+24)*(S+1)))*tags*cols := Nat.mul_le_mul_right _ hK
      _ = (n+S+1)*(2^((4*ℓ+24)*(S+1)))*(tags*cols) := by ring) pk
  have psp : h2q3nsmPB Q (145*(4*ℓ+40)) (36*(4*ℓ+40)) sp := by
    have := h2q3nsmPB_pow (4*ℓ+40) pB
    have e : 2^((4*ℓ+40)*(S+1)) = (2^(S+1))^(4*ℓ+40) := by
      rw [← pow_mul]; congr 1; ring
    exact hsp.trans (by rw [e]; exact this)
  have hTle : T ≤ n+S+1 := le_trans (Nat.le_mul_of_pos_right _ h.hNC) h.hT
  have pTF : h2q3nsmPB Q (8+8) (1+1) (T*F) :=
    h2q3nsmPB_mul (h2q3nsmPB_le hTle pl) (by
      unfold h2q3nsmPB; have := h.hF; have := h.hS
      calc F ≤ 2^8*Q^1 := by rw [pow_one]; omega)
  have png : h2q3nsmPB Q 64 32 ng := hng.trans hP
  have p1 : h2q3nsmPB Q 4 0 (3+10) := h2q3nsmPB_const (by norm_num) hQ
  have l1 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pk'
  have l2 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) png
  have l3 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pTF
  have l4 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) psp
  have l5 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) p1
  unfold h2q3nsmPB at l1 l2 l3 l4 l5
  unfold h2q3nsmPB
  have e : 2^(1800*ℓ+20000) = 2^(1800*ℓ+19990)*2^10 := by rw [← pow_add]
  rw [e]
  have : 0 ≤ 2^(1800*ℓ+19990)*Q^(432*ℓ+7000) := Nat.zero_le _
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathCaps5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`, conjuncts 1-5 (conjunct 6, the keys·cols volume, is not derivable from `o.Rec`)
-/

set_option exponentiation.threshold 30000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_card_cls {F : ℕ} (fam : UnitFam F) :
    Fintype.card fam.Cls = (fam.nmax+1)^(F*(fam.L+1)) := by
  simp only [UnitFam.Cls, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

theorem h2q3mm_caps5 (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∀ t < o.D.tags, ∀ r < o.D.count, ∀ k' < o.D.cols,
        (o.D.count+1)*((mem (o.D.cell t r k')).natAbs+1) ≤
          polyBound s k (foldedScratchOracleTask.pars x)) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  obtain ⟨sS, kS, hSC⟩ := h2Q3S_caps_done C
  refine ⟨OW+(ℓ+56)*(ℓ+40)+1800*ℓ+20000+sS+1, 500*ℓ+7000+kS, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  classical
  have hRec' := hRec
  obtain ⟨hF0, hGC, hT0, hsum, hLn, hCell, hI⟩ := h2q3mm_base_facts o hRec
  obtain ⟨hngle, hP, hNC⟩ := h2q3mm_routes_facts o hRec
  have hSmp : H2Q3OSmpGood C Nb o.G o.sel o.smp := hRec.2.2.2.2.2.2.2.1
  obtain ⟨hFS, hLT⟩ := hGC
  have hQg := h2q3nsm_Q_ge x
  obtain ⟨hs8, h5⟩ := h2q3kc_sizes x hp _ hQg.2
  have hcnt : o.D.count ≤ 5^(h2QSites x hp) := hI ▸ h2q3kc_count_le o.D
  have hcnt1 := h2q3kc_count_pos o.D
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  have hLℓ : o.L+1 ≤ ℓ := by have := (hLT hτ0).1; rwa [(hLn hτ0).1, ← hℓ] at this
  have hTNC : o.T*o.NC ≤ x.n+h2QSites x hp+1 := by
    rw [hNC]
    have := (hLT hτ0).2
    rwa [(hLn hτ0).2, (hLn hτ0).1] at this
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hsc : H2Q3MCapScal ((foldedScratchOracleTask.pars x).map (·+1)).prod ℓ (h2QSites x hp)
      x.n o.L o.F o.T o.NC :=
    ⟨h2q3nsm_Q_pos _, hQg.1, by omega, h5, hLℓ, hFS, hTNC, hNC1⟩
  have hn' : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp := fun τ f => by
    rw [← hsum τ]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hLall : ∀ τ, (o.G.fam τ).L+1 ≤ ℓ := fun τ => by
    have := (hLT τ).1; rwa [← hℓ] at this
  have hNcl : ∑ τ, Fintype.card (o.G.fam τ).Cls ≤ x.n+h2QSites x hp+1 := by
    refine le_trans (le_of_eq ?_) hTNC
    simp_rw [h2q3mm_card_cls, (hLn _).1, (hLn _).2, ← hNC]
    simp
  have hSl : ∀ τ c f p, (o.smp τ c f p).length ≤ 2*25^((o.G.fam τ).U f).n := fun τ c f p => by
    have := hSmp.2.1 τ c f p
    have h1 : 5^((o.G.fam τ).U f).n ≤ 25^((o.G.fam τ).U f).n := Nat.pow_le_pow_left (by norm_num) _
    have h2 : 5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n = 25^((o.G.fam τ).U f).n := by
      rw [← mul_pow]; norm_num
    omega
  have hmw := h2q3mm_margWork_le C o.G o.sel o.smp o.hreq o.entC ℓ (x.n+h2QSites x hp+1) hSl hsum
    hFS hLall (hcnt.trans (le_refl _)) hNcl
  have htc : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 4096 4096 (o.D.tags*o.D.cols) := by
    unfold h2q3nsmPB
    have h1 := hCell.2.2
    have h2 : o.D.tags*o.D.cols ≤ o.D.tags*(o.D.cols*o.D.count) := by
      calc o.D.tags*o.D.cols = o.D.tags*(o.D.cols*1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcnt1)
    exact (h2.trans h1).trans (h2Q3_polyBound_n_le _ _ x)
  have hPb : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 64 32 (∑ z, (o.rl z).length) :=
    hP.trans (h2Q3_polyBound_n_le _ _ x)
  have hngP := hngle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h2q3mm_work_pb hsc o.ng _ o.D.tags o.D.cols _ hngle hPb htc hmw
    have hNCu : ∀ τ, h2Q3NC (o.G.fam τ) = o.NC := fun τ => by
      unfold h2Q3NC; rw [(hLn τ).1, (hLn τ).2, hNC]
    have hSW : h2Q3SmpWork o.G o.NC ≤ polyBound sS kS (foldedScratchOracleTask.pars x) :=
      hSC o.G o.NC o.L ⟨hFS, hLT⟩ (fun τ => (hLn τ).1) hNCu hn' |>.1
    have h2 := h2q3nsmPB_add (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (show 1800*ℓ+20000 ≤ 1800*ℓ+20000+sS by omega)
      (show 432*ℓ+7000 ≤ 432*ℓ+7000+kS by omega) this)
      (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (show sS ≤ 1800*ℓ+20000+sS by omega)
      (show kS ≤ 432*ℓ+7000+kS by omega) (show h2q3nsmPB _ sS kS _ from hSW))
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h2)
  · have hK := h2q3mm_keys_le C o.G o.sel o.smp o.hreq o.entC ℓ (h2QSites x hp) hSl hsum
      (fun τ => by have := hLall τ; omega)
    have hM : ∀ τ : Fin o.T, 2^((2*ℓ+12)*(h2QSites x hp+o.F)) ≤ 2^((4*ℓ+24)*(h2QSites x hp+1)) :=
      fun τ => Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.mul_le_mul_left (2*ℓ+12) (show h2QSites x hp+o.F ≤ 2*(h2QSites x hp+1) by omega)
        calc _ ≤ (2*ℓ+12)*(2*(h2QSites x hp+1)) := this
          _ = _ := by ring)
    have hK' : ∑ g, o.O.keys g ≤
        (x.n+h2QSites x hp+1)*(2^((4*ℓ+24)*(h2QSites x hp+1)))*o.D.tags := by
      refine hK.trans (Nat.mul_le_mul_right _ ?_)
      calc ∑ τ, Fintype.card (o.G.fam τ).Cls*2^((2*ℓ+12)*(h2QSites x hp+o.F))
          ≤ ∑ τ, Fintype.card (o.G.fam τ).Cls*2^((4*ℓ+24)*(h2QSites x hp+1)) :=
            Finset.sum_le_sum fun τ _ => Nat.mul_le_mul_left _ (hM τ)
        _ = (∑ τ, Fintype.card (o.G.fam τ).Cls)*2^((4*ℓ+24)*(h2QSites x hp+1)) := by
            rw [Finset.sum_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hNcl
    have hsp : (Finset.univ.sup fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
        (h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+o.F*h2Q3SCtxW (o.G.fam τ).L+
          o.F*((o.G.fam τ).L+1))) ≤
        2^((4*ℓ+40)*(h2QSites x hp+1)) := by
      refine Finset.sup_le fun τ _ => Finset.sup_le fun c _ => ?_
      exact h2q3mm_Ws_le _ _ _ c o.D.count ℓ _ (hn' τ) (hsum τ) hFS (hLall τ) hcnt
    have := h2q3mm_cells_pb hsc o.ng _ o.D.tags o.D.cols _ _ hngle hPb htc hK' hsp
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) this)
  · have h5' : 5^(h2QSites x hp+1) ≤ 2^147*((foldedScratchOracleTask.pars x).map (·+1)).prod^36 := by
      calc 5^(h2QSites x hp+1) = 5*5^(h2QSites x hp) := by ring
        _ ≤ 5*(2^144*((foldedScratchOracleTask.pars x).map (·+1)).prod^36) :=
            Nat.mul_le_mul_left _ h5
        _ ≤ 8*(2^144*((foldedScratchOracleTask.pars x).map (·+1)).prod^36) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h5')
  · intro hT
    obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
    have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
      rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hLℓ
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · have := Nat.mul_le_mul_left (ℓ+56) (show ℓ+23 ≤ ℓ+40 by omega)
      omega
    · omega
  · intro t ht r hr k' hk'
    have h1 := hCell.cell ht hr hk'
    have h2 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 4096 4096 _ :=
      h1.trans (h2Q3_polyBound_n_le _ _ x)
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h2)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargGlobCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the code and the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loads. Registers: `2 rd, 3 dsc, 4 geo, 5 pol, 30 sites, 7 F, 8 T, 10 L, 11 nmax,
9 partTab, 13 unitTab, 12 NC, 16 polTab, 15 cat, 17 anchor, 14 nTab`. -/
def h2q3m1Load : Stmt :=
  .set 2 (M (v 0 +' k 1)) ;; .set 3 (M (v 2 +' k 2)) ;; .set 4 (M (v 2 +' k 3)) ;;
  .set 5 (M (v 0 +' k 5)) ;; .set 30 (M (v 3 +' k 0)) ;; .set 7 (M (v 4 +' k 0)) ;;
  .set 8 (M (v 4 +' k 1)) ;; .set 10 (M (v 4 +' k 2)) ;; .set 11 (M (v 4 +' k 3)) ;;
  .set 9 (M (v 4 +' k 4)) ;; .set 13 (M (v 4 +' k 6)) ;; .set 12 (M (v 5 +' k 0)) ;;
  .set 16 (M (v 5 +' k 1)) ;; .set 15 (M (v 0 +' k 2)) ;; .set 17 (M (v 3 +' k 4)) ;;
  .set 14 (v 1 +' k 10) ;; .skip

/-- The counting round of row `τ = v 18`: unit of site `i = v 6`, count it. -/
def h2q3m1Cnt : Stmt :=
  .set 19 (M ((v 9 +' (v 18 *' v 30)) +' v 6)) ;;
  .store (v 4 +' v 19) (M (v 4 +' v 19) +' k 1)

/-- One `τ`: zero the `F` counters at `nTab + τF`, then count the `sites` rows. -/
def h2q3m1Tau : Stmt :=
  .set 4 (v 14 +' (v 18 *' v 7)) ;; .set 5 (v 7) ;;
  Stmt.for 6 (v 5) h2q3m6Zero ;; Stmt.for 6 (v 30) h2q3m1Cnt

def h2q3m1Body : Stmt :=
  h2q3m1Load ;; h2q3s7cStores 1 0 [8,7,10,11,12,13,14,15,16,17] ;;
  Stmt.for 18 (v 8) h2q3m1Tau

/-- What the loads read. -/
structure H2q3m1D (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ)
    (r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ) : Prop where
  sp : g+10+T*F ≤ lim.space
  hT : T ≤ lim.space
  hF : F ≤ lim.space
  hs : sites ≤ lim.space
  b0 : r0+6 ≤ g
  bd : rd+4 ≤ g
  bs : dsc+9 ≤ g
  bg : geo+7 ≤ g
  bp : pol+3 ≤ g
  m1 : μ (r0+1) = rd
  m2 : μ (r0+2) = cat
  m5 : μ (r0+5) = pol
  d2 : μ (rd+2) = dsc
  d3 : μ (rd+3) = geo
  s0 : μ dsc = sites
  s4 : μ (dsc+4) = anchor
  g0 : μ geo = F
  g1 : μ (geo+1) = T
  g2 : μ (geo+2) = L
  g3 : μ (geo+3) = nmax
  g4 : μ (geo+4) = partTab
  g6 : μ (geo+6) = unitTab
  p0 : μ pol = NC
  p1 : μ (pol+1) = polTab
  l1 : ((r0+1 : ℕ) : ℤ) ∈ r
  l2 : ((r0+2 : ℕ) : ℤ) ∈ r
  l5 : ((r0+5 : ℕ) : ℤ) ∈ r
  ld2 : ((rd+2 : ℕ) : ℤ) ∈ r
  ld3 : ((rd+3 : ℕ) : ℤ) ∈ r
  ls0 : (dsc : ℤ) ∈ r
  ls4 : ((dsc+4 : ℕ) : ℤ) ∈ r
  lg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ r
  lp0 : (pol : ℤ) ∈ r
  lp1 : ((pol+1 : ℕ) : ℤ) ∈ r

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := M[v y + c] ; s`. -/
theorem h2q3m1_ld {σ : State} {r : Set ℤ} {T x y c a : ℕ} {w : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hy : σ.loc y = a) (hz : a+c < lim.space)
    (hm : σ.mem (a+c) = w) (hl : ((a+c : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r (T-5) Q) :
    IEnds lim P d (.set x (M (v y +' k c)) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have he : IPR lim σ r (M (v y +' k c)) w :=
    IPR.load (IPR.addN (IPR.var hy) (IPR.const (n := c) (cS _ (by omega))) (cS _ (by omega)))
      hz hm hl
  exact IEnds.setThenP5 w he.1 he.2.1 he.2.2 (by simp [Expr.cost]; omega)
    (by simpa [Expr.cost] using h)

/-- `x := v y + c ; s`. -/
theorem h2q3m1_add {σ : State} {r : Set ℤ} {T x y c a : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hy : σ.loc y = a) (hz : a+c ≤ lim.space)
    (hT : 4 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x ((a+c : ℕ) : ℤ) } r (T-4) Q) :
    IEnds lim P d (.set x (v y +' k c) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have he : IPR lim σ r (v y +' k c) ((a+c : ℕ) : ℤ) :=
    IPR.addN (IPR.var hy) (IPR.const (n := c) (cS _ (by omega))) (cS _ hz)
  exact IEnds.setThenP5 _ he.1 he.2.1 he.2.2 (by simp [Expr.cost]; omega)
    (by simpa [Expr.cost] using h)

theorem h2q3m1_load {r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    {Q : State → Set ℤ → Prop}
    (hQ : ∀ σ' : State, σ'.mem = μ → σ'.loc 0 = r0 → σ'.loc 1 = g → σ'.loc 7 = F → σ'.loc 8 = T →
      σ'.loc 9 = partTab → σ'.loc 30 = sites → σ'.loc 10 = L → σ'.loc 11 = nmax →
      σ'.loc 12 = NC → σ'.loc 13 = unitTab → σ'.loc 14 = ((g+10 : ℕ) : ℤ) → σ'.loc 15 = cat →
      σ'.loc 16 = polTab → σ'.loc 17 = anchor → Q σ' r) :
    IEnds lim P d h2q3m1Load ⟨frame [(r0 : ℤ),(g : ℤ)], μ⟩ r 100 Q := by
  have := D.sp
  have := D.hT
  have := D.b0; have := D.bd; have := D.bs; have := D.bg; have := D.bp
  unfold h2q3m1Load
  have L1 := D.lg 0 (by norm_num); have L2 := D.lg 1 (by norm_num)
  have L3 := D.lg 2 (by norm_num); have L4 := D.lg 3 (by norm_num)
  have L5 := D.lg 4 (by norm_num); have L7 := D.lg 6 (by norm_num)
  simp only [Nat.add_zero] at L1
  refine h2q3m1_ld (a := r0) hS (by simp [frame]) (by omega) D.m1 D.l1 (by omega) ?_
  refine h2q3m1_ld (a := rd) hS (by simp [frame, Function.update_apply]) (by omega) D.d2 D.ld2 (by omega) ?_
  refine h2q3m1_ld (a := rd) hS (by simp [frame, Function.update_apply]) (by omega) D.d3 D.ld3 (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) D.m5 D.l5 (by omega) ?_
  refine h2q3m1_ld (a := dsc) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.s0)
    (by simpa using D.ls0) (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.g0)
    (by simpa using L1) (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g1 L2 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g2 L3 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g3 L4 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g4 L5 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g6 L7 (by omega) ?_
  refine h2q3m1_ld (a := pol) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.p0)
    (by simpa using D.lp0) (by omega) ?_
  refine h2q3m1_ld (a := pol) hS (by simp [frame, Function.update_apply]) (by omega) D.p1 D.lp1 (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) D.m2 D.l2 (by omega) ?_
  refine h2q3m1_ld (a := dsc) hS (by simp [frame, Function.update_apply]) (by omega) D.s4 D.ls4 (by omega) ?_
  refine h2q3m1_add (a := g) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.skip (hQ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [frame, Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargPackCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the code and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, r, fr]`. Writes the record `[fr+6, rd, ng, grp', rOff, aOff]` at `fr` and returns
`fr`. Registers `3 r₀, 4 grp', 5 rd, 6 ng, 7 rOff, 8 aOff, 9 fr'`. -/
def h2q3mpBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 3 +' k 7)) ;; .set 7 (M (v 3 +' k 9)) ;; .set 8 (M (v 3 +' k 10)) ;;
  .set 9 (v 2 +' k 6) ;; h2q3s7cStores 2 0 [9,5,6,4,7,8] ;; .set 0 (v 2)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3mp_run {b r fr r0 grp rd ng rOff aOff : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hS : Std lim) (hsp : fr+6 ≤ lim.space) (hrf : r+3 ≤ fr) (h0 : r0+11 ≤ fr)
    (m1 : mem (r+1) = r0) (m2 : mem (r+2) = grp) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (n1 : mem (r0+1) = rd) (n7 : mem (r0+7) = ng) (n9 : mem (r0+9) = rOff)
    (n10 : mem (r0+10) = aOff) (k1 : ((r0+1 : ℕ) : ℤ) ∈ live) (k7 : ((r0+7 : ℕ) : ℤ) ∈ live)
    (k9 : ((r0+9 : ℕ) : ℤ) ∈ live) (k10 : ((r0+10 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3mpBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live 200 fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧
      Seg σ'.mem fr [((fr+6 : ℕ) : ℤ),(rd : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
      (∀ i < 6, ((fr+i : ℕ) : ℤ) ∈ r') ∧ ∀ z, (z < fr ∨ fr+6 ≤ z) → σ'.mem z = mem z := by
  have hw := hS.const_le
  unfold h2q3mpBody
  refine h2q3m1_ld (a := r) hS (by simp [frame]) (by omega) m1 l1 (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m2 l2
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n1 k1
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n7 k7
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n9 k9
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n10 k10
    (by omega) ?_
  refine h2q3m1_add (a := fr) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.thenI 37 (h2q3s7c_stores hS 2 [9,5,6,4,7,8] 0 _ live fr ?_ ?_) (by omega) ?_
  · simp [frame, Function.update_apply]
  · simp; omega
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hv : IPR lim σ2 r2 (v 2) (fr : ℤ) := IPR.var (by rw [hl2]; simp [frame, Function.update_apply])
  refine IEnds.setL hv (by simp [Expr.cost]) fun σ3 s0 sl sm => ?_
  refine ⟨s0, hr2, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [sm]
    have := (hc2 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    interval_cases i <;> simp [hl2, frame, Function.update_apply]
  · intro i hi
    have := (hc2 i (by simpa using hi)).2
    rwa [Nat.add_zero] at this
  · intro z hz
    rw [sm, ho2 z (by simpa using hz)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargPackFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: frame of the dictionary record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3mp_dictedNat_frame {ps : PlanStage} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rd frd : ℕ} (h : H2ADictedNat ps D G lim hn source plan b hb mem live rd frd)
    (hSame : ∀ z < frd, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedNat ps D G lim hn source plan b hb mem' live' rd frd := by
  obtain ⟨ra, fra, dsc, geo, e, s1, s2, s3, s4, s5, s6, s7⟩ := h
  refine ⟨ra, fra, dsc, geo, e, s1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive s2, s3, s4, H2ADictAt.frame s5 (fun z hz => hSame z (by omega)) hLive,
    H2ADictNat.frame s6 (fun z hz => hSame z (by omega)) hLive,
    H2MGeomAt.frame s7 (fun z hz => hSame z (by omega)) hLive⟩

theorem h2q3mp_dicted_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {rd frd : ℕ}
    (h : H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd)
    (hSame : ∀ z < frd, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem' live' rd frd := by
  obtain ⟨hF, hNat, hCap, hCell, hReg⟩ := h
  exact ⟨hF, h2q3mp_dictedNat_frame hNat hSame hLive, hCap,
    hCell.frame (fun z hz => hSame z (by
      obtain ⟨ra, fra, dsc, geo, e, -, -, -, h4, -⟩ := hNat
      omega)), hReg⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargPackPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the postcondition from the fill's record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3mp_tag_lt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    (h2Q3Owner C G sel smp hreq entC).tag g < D.tags :=
  ((Fintype.equivFin _).symm g).2.isLt

theorem h2q3mp_post (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem mem' : ℕ → ℤ) (live live' : Set ℤ) (r fr : ℕ) (o : H2Q3MObj C x hp) (grp' : ℕ)
    (valPtr : Fin o.ng → ℕ) (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hf0 : o.fr₀ ≤ r) (hrfr : r+3 ≤ fr) (hGrpIn : H2Q3SIn live 0 r grp' (4*o.ng))
    (hvol : (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n])
    (hper : ∀ s, Seg mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
        (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧
      H2Q3SIn live 0 r (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (c : Fin o.D.cols),
        mem (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val c.val)) (o.gs s) k)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hSeg' : Seg mem' fr [((fr+6 : ℕ) : ℤ),(o.rd : ℤ),(o.ng : ℤ),(grp' : ℤ),(o.rOff : ℤ),
      (o.aOff : ℤ)]) (hSpan' : oracleLightDenseSpan live' fr 6) :
    H2Q3OMarg C Q Nb M ε ps lim x hp hn source plan b hb mem' live' fr (fr+6) := by
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, hPolGood, -, hSmpGood, hRoutes, -⟩ := hRec
  obtain ⟨hfrd, hDA, -, -, -⟩ := hBase
  obtain ⟨hinj, -, -, hrO1, hrO2, haO1, haO2, -, hroute, hanc, hcover, -, hsum, hsk⟩ := hRoutes
  have hDA1 := hDA
  obtain ⟨-, -, -, hCell, -⟩ := hDA1
  have hcl : ∀ t i c, t < o.D.tags → i < o.D.count → c < o.D.cols → o.D.cell t i c < o.rd := by
    intro t i c ht hi hc
    have h1 := hCell.1
    unfold H2ADict.cell
    have e1 : o.D.cols*i+c < o.D.cols*o.D.count := by nlinarith
    have e2 : (t+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
      Nat.mul_le_mul_right _ ht
    nlinarith
  have hDA0 := hDA
  obtain ⟨-, hNat, -, -, -⟩ := hDA0
  obtain ⟨ra, fra, dsc, geo, e, -, -, hfra, hrdfr, -⟩ := hNat
  refine ⟨o.rd, o.frd, o.ng, grp', o.rOff, o.aOff, o.D, o.hc, o.F, o.T, o.G, o.sel, o.entC,
    o.smp, o.hreq, hSeg', hSpan', by omega, le_rfl,
    h2q3mp_dicted_frame hDA (fun z hz => hSame z (by omega)) hLive, hPolGood, hSmpGood,
    o.gs, o.slot, valPtr, o.rl, o.sk, o.rPtr, o.aPtr, ?_⟩
  change H2MTabsAt' o.hc o.O o.gs o.slot valPtr o.rl o.sk o.rPtr o.aPtr mem' live' grp' o.rOff
    o.aOff fr
  obtain ⟨hgi1, hgi2, hgi3⟩ := hGrpIn
  refine ⟨hinj, by omega, h2q3_dense_mono hLive hgi3, by omega, h2q3_dense_mono hLive hrO2,
    by omega, h2q3_dense_mono hLive haO2, fun s => ?_, fun z => ?_, fun z => ?_, hcover, hsum, hsk,
    hvol, fun s => h2Q3Owner_keys_pos C o.G o.sel o.smp o.hreq o.entC (o.gs s),
    h2Q3Owner_query C o.G o.sel o.smp o.hreq o.entC, fun s k c => ?_⟩
  · obtain ⟨p1, ⟨q1, q2, q3⟩, p3⟩ := hper s
    have := s.isLt
    have hcell : ∀ k : o.O.K (o.gs s), ∀ c : Fin o.D.cols,
        valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val < valPtr s+o.O.keys (o.gs s)*o.D.cols := by
      intro k c
      have : (o.slot (o.gs s) k).val*o.D.cols+c.val < o.O.keys (o.gs s)*o.D.cols :=
        h2q3_idx_lt (o.slot (o.gs s) k).isLt c.isLt
      omega
    refine ⟨p1.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive q3, fun k c => ?_⟩
    rw [hSame _ (by have := hcell k c; omega), p3 k c]
    congr 1
    funext β
    exact (hSame _ (lt_of_lt_of_le (hcl _ _ _ (h2q3mp_tag_lt C o.G o.sel o.smp o.hreq o.entC
      (o.gs s)) (o.D.rank β).isLt c.isLt) (by omega))).symm
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hroute z
    have := z.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega),
      a2.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive a4, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hanc z
    have := z.isLt
    refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive a3, a4, a5, fun t => ?_⟩
    obtain ⟨kp, c1, c2, c3, c4, c5⟩ := a6 t
    have := t.isLt
    refine ⟨kp, by rw [hSame (o.aPtr z+2*t.val) (by omega)]; exact c1,
      by rw [hSame (o.aPtr z+2*t.val+1) (by omega)]; exact c2,
      c3.congr fun i hi => hSame _ (by simp at hi; simp only [List.get_eq_getElem] at c4; omega), by omega, h2q3_dense_mono hLive c5⟩
  · obtain ⟨-, q2, -⟩ := hper s
    have := s.isLt
    have hk : k.val*o.D.cols+c.val < o.O.keys (o.gs s)*o.D.cols := h2q3_idx_lt k.isLt c.isLt
    rw [hSame (valPtr s+k.val*o.D.cols+c.val) (by have := q2.2.1; omega)]
    obtain ⟨-, -, p3⟩ := hper s
    have hv := p3 ((o.slot (o.gs s)).symm k) c
    rw [Equiv.apply_symm_apply] at hv
    rw [hv]
    have key := H2ADictCellCap.compressed hCell o.O.copied o.O.key (o.gs s)
      ((o.slot (o.gs s)).symm k) (t := o.O.tag (o.gs s)) (c := c.val)
      (h2q3mp_tag_lt C o.G o.sel o.smp o.hreq o.entC (o.gs s)) c.isLt
    exact key

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargGlobCnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The number of the first `j` sites of row `τ` that are in unit `f`. -/
def h2q3m1Cnt_ (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) : ℕ :=
  ((List.range j).filter fun i => μ (partTab+τ*sites+i) = (f : ℤ)).length

theorem h2q3m1Cnt_succ (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) :
    h2q3m1Cnt_ μ partTab sites τ (j+1) f =
      h2q3m1Cnt_ μ partTab sites τ j f + if μ (partTab+τ*sites+j) = (f : ℤ) then 1 else 0 := by
  unfold h2q3m1Cnt_
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : μ (partTab+τ*sites+j) = (f : ℤ) <;> simp [h]

theorem h2q3m1Cnt_congr {μ μ' : ℕ → ℤ} (partTab sites τ j f : ℕ)
    (h : ∀ i < j, μ' (partTab+τ*sites+i) = μ (partTab+τ*sites+i)) :
    h2q3m1Cnt_ μ' partTab sites τ j f = h2q3m1Cnt_ μ partTab sites τ j f := by
  unfold h2q3m1Cnt_
  congr 1
  refine List.filter_congr fun i hi => ?_
  rw [h i (List.mem_range.mp hi)]

theorem h2q3m1Cnt_le (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) :
    h2q3m1Cnt_ μ partTab sites τ j f ≤ j := by
  unfold h2q3m1Cnt_
  exact (List.length_filter_le _ _).trans (by simp)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_cnt {σ : State} {r : Set ℤ} {base F partTab τ sites : ℕ} (hS : Std lim)
    (l4 : σ.loc 4 = base) (l9 : σ.loc 9 = partTab) (l18 : σ.loc 18 = τ)
    (l30 : σ.loc 30 = sites)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧
      ∃ f < F, σ.mem (partTab+τ*sites+i) = (f : ℤ))
    (hcell : ∀ f < F, σ.mem (base+f) = 0 ∧ ((base+f : ℕ) : ℤ) ∈ r)
    (hdisj : ∀ i < sites, partTab+τ*sites+i < base ∨ base+F ≤ partTab+τ*sites+i)
    (hsp : base+F ≤ lim.space) (hsites : sites+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 6 (v 30) h2q3m1Cnt) σ r (80*sites+20) fun σ' r' =>
      (∀ x, x ≠ 6 → x ≠ 19 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ f < F, σ'.mem (base+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((base+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < base ∨ base+F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → x ≠ 19 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ f < F, σ1.mem (base+f) = (h2q3m1Cnt_ σ.mem partTab sites τ j f : ℤ) ∧
        ((base+f : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < base ∨ base+F ≤ z) → σ1.mem z = σ.mem z) sites 70 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h6 _ => by simp [Function.update_apply, h6], subset_rfl, fun f hf => ?_,
      fun z _ => rfl⟩
    simpa [h2q3m1Cnt_] using hcell f hf
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    have a4 : σ1.loc 4 = base := by rw [hloc 4 (by omega) (by omega)]; exact l4
    have a9 : σ1.loc 9 = partTab := by rw [hloc 9 (by omega) (by omega)]; exact l9
    have a18 : σ1.loc 18 = τ := by rw [hloc 18 (by omega) (by omega)]; exact l18
    have a30 : σ1.loc 30 = sites := by rw [hloc 30 (by omega) (by omega)]; exact l30
    obtain ⟨hr1, hr2, f0, hf0, hrv⟩ := hrow j hj
    have hts : τ*sites < lim.space := by omega
    have mrow : σ1.mem (partTab+τ*sites+j) = σ.mem (partTab+τ*sites+j) :=
      hout _ (hdisj j hj)
    have ha : IPR lim σ1 r1 ((v 9 +' (v 18 *' v 30)) +' v 6) ((partTab+τ*sites+j : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var a9) (IPR.mulN (IPR.var a18) (IPR.var a30) (cS _ hts.le))
        (cS _ (by omega))) (IPR.var hl6) (cS _ (by omega))
    have hld : IPR lim σ1 r1 (M ((v 9 +' (v 18 *' v 30)) +' v 6)) (f0 : ℤ) :=
      IPR.load ha hr1 (by rw [mrow]; exact hrv) (hr hr2)
    unfold h2q3m1Cnt
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s19 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have b4 : σ2.loc 4 = base := by rw [sl 4 (by omega)]; exact a4
    have hxa : IPR lim σ2 r1 (v 4 +' v 19) ((base+f0 : ℕ) : ℤ) :=
      IPR.addN (IPR.var b4) (IPR.var s19) (cS _ (by omega))
    have hcur : σ2.mem (base+f0) = (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) := by
      rw [hm2]; exact (hk f0 hf0).1
    have hle := h2q3m1Cnt_le σ.mem partTab sites τ j f0
    have hld2 : IPR lim σ2 r1 (M (v 4 +' v 19)) (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) :=
      IPR.load hxa (by omega) hcur (hk f0 hf0).2
    have hsucc := h2q3m1Cnt_succ σ.mem partTab sites τ j f0
    rw [if_pos hrv] at hsucc
    have hnew : IPR lim σ2 r1 (M (v 4 +' v 19) +' k 1)
        (h2q3m1Cnt_ σ.mem partTab sites τ (j+1) f0 : ℤ) := by
      have e1 : (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) + ((1 : ℕ) : ℤ) =
          (h2q3m1Cnt_ σ.mem partTab sites τ (j+1) f0 : ℤ) := by rw [hsucc]; push_cast; ring
      refine (IPR.add hld2 (IPR.const (n := 1) (by omega)) ?_).eq e1
      rw [abs_of_nonneg (by positivity)]
      push_cast
      have : ((h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℕ) : ℤ) + 1 ≤ lim.space := by
        exact_mod_cast (by omega)
      linarith
    refine IEnds.storeL (b := base+f0) hxa hnew (by omega) (by simp [Expr.cost]) ?_
    intro σ4 hl hm hm'
    refine ⟨by simp [hl, sl 6 (by omega), hl6], fun x h6 h19 => ?_, hr.trans (fun z hz => Set.mem_insert_of_mem _ hz),
      fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h6, hl, sl x h19, hloc x h6 h19]
    · by_cases hff : f = f0
      · rw [hff]; exact ⟨hm, Set.mem_insert _ _⟩
      · have hs2 := h2q3m1Cnt_succ σ.mem partTab sites τ j f
        rw [if_neg (by rw [hrv]; exact_mod_cast Ne.symm hff), add_zero] at hs2
        rw [hm' _ (by omega), hm2, hs2]
        exact ⟨(hk f hf).1, Set.mem_insert_of_mem _ (hk f hf).2⟩
    · rw [hm' z (by omega), hm2]; exact hout z hz
  · intro σ1 r1 hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 30 (by omega) (by omega)).trans l30, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargGlobTau` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the loop over the partition rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_tau {σ : State} {r : Set ℤ} {nTab F T partTab sites : ℕ} (hS : Std lim)
    (l7 : σ.loc 7 = F) (l8 : σ.loc 8 = T) (l9 : σ.loc 9 = partTab) (l14 : σ.loc 14 = nTab)
    (l30 : σ.loc 30 = sites)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < nTab ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, σ.mem (partTab+τ*sites+i) = (f : ℤ))
    (hsp : nTab+T*F ≤ lim.space) (hT : T ≤ lim.space) (hF : F ≤ lim.space)
    (hsites : sites+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 18 (v 8) h2q3m1Tau) σ r (120*(T*(F+sites+1))+20) fun σ' r' =>
      (∀ x, x ≠ 18 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 19 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ τ < T, ∀ f < F, σ'.mem (nTab+τ*F+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((nTab+τ*F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < nTab ∨ nTab+T*F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 =>
      (∀ x, x ≠ 18 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 19 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ τ < j, ∀ f < F, σ1.mem (nTab+τ*F+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((nTab+τ*F+f : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < nTab ∨ nTab+j*F ≤ z) → σ1.mem z = σ.mem z) T (20*F+80*sites+100) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h18 _ _ _ _ => by simp [Function.update_apply, h18], subset_rfl,
      fun τ hτ => by omega, fun z hz => rfl⟩
  · rintro j σ1 r1 hj hl18 ⟨hloc, hr, hk, hout⟩
    have a7 : σ1.loc 7 = F := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
    have a9 : σ1.loc 9 = partTab := by rw [hloc 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l9
    have a14 : σ1.loc 14 = nTab := by rw [hloc 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l14
    have a30 : σ1.loc 30 = sites := by rw [hloc 30 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l30
    have hjF : j*F+F ≤ T*F := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hjF' : j*F ≤ T*F := by omega
    have hmul : IPR lim σ1 r1 (v 18 *' v 7) ((j*F : ℕ) : ℤ) :=
      IPR.mulN (IPR.var hl18) (IPR.var a7) (cS _ (by omega))
    have hbase : IPR lim σ1 r1 (v 14 +' (v 18 *' v 7)) ((nTab+j*F : ℕ) : ℤ) :=
      IPR.addN (IPR.var a14) hmul (cS _ (by omega))
    unfold h2q3m1Tau
    refine IEnds.setI hbase (by simp [Expr.cost]) fun σ2 s4 sl2 sm2 => ?_
    have hm2 : σ2.mem = σ1.mem := sm2
    refine IEnds.setI (z := (F : ℤ)) (IPR.var (by rw [sl2 7 (by omega)]; exact a7))
      (by simp [Expr.cost]) fun σ3 s5 sl3 sm3 => ?_
    have hm3 : σ3.mem = σ1.mem := sm3.trans hm2
    have b4 : σ3.loc 4 = nTab+j*F := by rw [sl3 4 (by omega)]; exact s4
    have b9 : σ3.loc 9 = partTab := by rw [sl3 9 (by omega), sl2 9 (by omega)]; exact a9
    have b30 : σ3.loc 30 = sites := by rw [sl3 30 (by omega), sl2 30 (by omega)]; exact a30
    have b18 : σ3.loc 18 = j := by rw [sl3 18 (by omega), sl2 18 (by omega)]; exact hl18
    have b30' := b30
    refine IEnds.thenI (20*F+20)
      (h2q3m6_zero (xa := nTab+j*F) (nin := F) hS b4 s5 (by omega)) (by simp [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨l4, hr4, hz4, ho4⟩
    have m4 : ∀ z, z < nTab → σ4.mem z = σ.mem z := fun z hz =>
      (ho4 z (Or.inl (by omega))).trans (by rw [hm3]; exact hout z (Or.inl hz))
    have e1 : (j+1)*F = j*F+F := by ring
    have fr3 : ∀ y, y ≠ 4 → y ≠ 5 → σ3.loc y = σ1.loc y := fun y h4 h5 => by
      rw [sl3 y h5, sl2 y h4]
    refine (h2q3m1_cnt (σ := σ4) (r := r4) (base := nTab+j*F) (F := F) (partTab := partTab)
      (τ := j) (sites := sites) hS ?_ ?_ ?_ ?_ ?_ hz4 ?_ (by omega) hsites).mono (by simp [Expr.cost]; omega) ?_
    · rw [l4 4 (by omega)]; exact b4
    · rw [l4 9 (by omega)]; exact b9
    · rw [l4 18 (by omega)]; exact b18
    · rw [l4 30 (by omega)]; exact b30
    · intro i hi
      obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow j hj i hi
      refine ⟨by omega, hr4 (hr h2), f0, hf0, ?_⟩
      rw [m4 _ (by omega)]; exact h3
    · intro i hi
      have := (hrow j hj i hi).1
      left; omega
    · rintro σ5 r5 ⟨l5, hr5, hc5, ho5⟩
      have hd : ∀ z, (z < nTab+j*F ∨ nTab+j*F+F ≤ z) → σ5.mem z = σ1.mem z := fun z hz =>
        (ho5 z hz).trans ((ho4 z hz).trans (by rw [hm3]))
      refine ⟨by simp [l5 18 (by omega) (by omega), l4 18 (by omega), b18], ?_⟩
      refine ⟨fun x h18 h4 h5 h6 h19 => ?_, hr.trans (hr4.trans hr5), fun τ hτ f hf => ?_,
        fun z hz => ?_⟩
      · simp only [Function.update_apply, if_neg h18]
        rw [l5 x h6 h19, l4 x h6, fr3 x h4 h5, hloc x h18 h4 h5 h6 h19]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hτ | rfl
        · have hlt : nTab+τ*F+f < nTab+j*F := by
            have : (τ+1)*F ≤ j*F := Nat.mul_le_mul_right _ hτ
            nlinarith
          obtain ⟨c1, c2⟩ := hk τ hτ f hf
          exact ⟨by rw [hd _ (Or.inl hlt)]; exact c1, hr5 (hr4 c2)⟩
        · obtain ⟨c1, c2⟩ := hc5 f hf
          have hc : h2q3m1Cnt_ σ4.mem partTab sites τ sites f =
              h2q3m1Cnt_ σ.mem partTab sites τ sites f :=
            h2q3m1Cnt_congr (μ := σ.mem) (μ' := σ4.mem) _ _ _ _ _ fun i hi => by
              have := (hrow _ hj i hi).1
              exact m4 _ (by omega)
          exact ⟨by rw [c1, hc], c2⟩
      · rw [hd z (by omega)]; exact hout z (by omega)
  · intro σ1 r1 hl18 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl18 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 8 (by omega) (by omega) (by omega) (by omega) (by omega)).trans l8, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargGlobRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the procedure, on abstract data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_run {addr r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[addr]? = some h2q3m1Body) (hS : Std lim)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, μ (partTab+τ*sites+i) = (f : ℤ))
    (hsites : sites+1 ≤ lim.space) :
    IMeets lim P addr d [(r0 : ℤ),(g : ℤ)] μ r (1000*(T*(F+sites+1)+1))
      (fun _ μ' r' => (∀ z, (z < g ∨ g+(10+T*F) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        Seg μ' g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),((g+10 : ℕ) : ℤ),
          (cat : ℤ),(polTab : ℤ),(anchor : ℤ)] ∧ oracleLightDenseSpan r' g 10 ∧
        ∀ τ < T, ∀ f < F, μ' (g+10+τ*F+f) = (h2q3m1Cnt_ μ partTab sites τ sites f : ℤ) ∧
          ((g+10+τ*F+f : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsp := D.sp
  refine IMeets.of_body hP ?_
  unfold h2q3m1Body
  refine IEnds.thenI 100 (h2q3m1_load hS D (Q := fun σ' r' => r' = r ∧ σ'.mem = μ ∧
      σ'.loc 0 = r0 ∧ σ'.loc 1 = g ∧ σ'.loc 7 = F ∧ σ'.loc 8 = T ∧ σ'.loc 9 = partTab ∧
      σ'.loc 30 = sites ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = NC ∧
      σ'.loc 13 = unitTab ∧ σ'.loc 14 = ((g+10 : ℕ) : ℤ) ∧ σ'.loc 15 = cat ∧ σ'.loc 16 = polTab ∧
      σ'.loc 17 = anchor)
    fun σ' m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
      ⟨rfl, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩) (by omega) ?_
  rintro σ1 r1 ⟨rfl, m1, a0, a1, a7, a8, a9, a30, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine IEnds.thenI 61 (h2q3s7c_stores hS 1 [8,7,10,11,12,13,14,15,16,17] 0 σ1 r1 g a1
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hrow' : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g+10 ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r2 ∧ ∃ f < F, σ2.mem (partTab+τ*sites+i) = (f : ℤ) := by
    intro τ hτ i hi
    obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow τ hτ i hi
    exact ⟨by omega, hr2 h2, f0, hf0, by rw [ho2 _ (Or.inl h1), m1]; exact h3⟩
  have key := h2q3m1_tau (P := P) (d := d) (σ := σ2) (r := r2) (nTab := g+10) (F := F) (T := T)
    (partTab := partTab) (sites := sites) hS (by rw [hl2]; exact a7) (by rw [hl2]; exact a8)
    (by rw [hl2]; exact a9) (by rw [hl2]; simpa using a14) (by rw [hl2]; exact a30) hrow'
    (by omega) D.hT D.hF hsites
  refine key.mono (by omega) ?_
  rintro σ3 r3 ⟨-, hr3, hc3, ho3⟩
  have hnc : ∀ τ < T, ∀ f < F,
      h2q3m1Cnt_ σ2.mem partTab sites τ sites f = h2q3m1Cnt_ μ partTab sites τ sites f := by
    intro τ hτ f hf
    refine h2q3m1Cnt_congr _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, -⟩ := hrow τ hτ i hi
    rw [ho2 _ (Or.inl h1), m1]
  refine ⟨fun z hz => ?_, hr2.trans hr3, ?_, ?_, fun τ hτ f hf => ?_⟩
  · rw [ho3 z (by omega), ho2 z (by simp; omega), m1]
  · intro i hi
    have hi' : i < 10 := by simpa using hi
    have e := (hc2 i (by simpa using hi')).1
    rw [Nat.add_zero] at e
    rw [ho3 (g+i) (Or.inl (by omega)), e]
    interval_cases i <;> simp [a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hl2]
  · exact h2q3m6_span_of fun i hi => hr3 (by
      have := (hc2 i (by simpa using hi)).2
      rwa [Nat.add_zero] at this)
  · obtain ⟨c1, c2⟩ := hc3 τ hτ f hf
    exact ⟨by rw [c1, hnc τ hτ f hf], c2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargGlob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3m1_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 1000000 in
theorem h2q3m1_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3MAddr) (P : Program)
    (hP : P[A.glob]? = some h2q3m1Body) : H2Q3MGlobSpec C Q Nb M ε ps 1000 A P := by
  intro lim d x _ hp o mem live g hEnv hS hd hfr hg
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, -, hNC⟩ := hRec
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  obtain ⟨hr11, hr0⟩ : o.r₀+11 ≤ o.fr₀ ∧ o.fr₀ ≤ g := ⟨hr0fr, hfr⟩
  have hSp : ∀ i, i < 11 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3m1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3m1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3m1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3m1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3m1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3m1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3m1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3m1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3m1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3m1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3m1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3m1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3m1_run (addr := A.glob) (d := d) hP hS D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3m1Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3MPart 1 (fun A _ => A.glob) (fun _ _ => True) (H2Q3MGlobSpec C Q Nb M ε ps 1000) where
  lib _ := [h2q3m1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.glob = base := by simpa using hown 0
    have hP : P[A.glob]? = some h2q3m1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3m1_spec C Q Nb M ε ps A P hP

/-- (M1, S) -/
theorem h2Q3M_m1_glob_done : type_of% @h2Q3M_m1_glob :=
  fun C Q Nb M ε ps => ⟨1000, ⟨h2q3m1Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_m1_glob_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKCostB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, cost: a log factor on the incidence count fits the envelope
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `X·(log n+1) ≤ K·(env+1)` for `X ≤ rowC·n^{incidence exponent}`. -/
theorem h2q3ngkc_env (M : H2MMenu) : ∃ K : ℕ, ∀ (x : OracleInst) [NeZero x.p],
    h2Regular 0 (foldedScratchOracleTask.pars x) → ∀ X : ℕ,
    (X : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
      (h2Phase (foldedScratchOracleTask.pars x)) M.rate) →
    ((X*(Nat.log 2 x.n+1) : ℕ) : ℝ) ≤ K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  set ε : ℝ := h2EnvSlack with hεd
  have hε0 : 0 < ε := by norm_num [ε, h2EnvSlack]
  set A : ℝ := 2/ε+1 with hA
  have hA1 : 0 ≤ A := by positivity
  refine ⟨⌈M.rowC*A⌉₊, fun x _ hReg X hX => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  set n := parN pars with hn
  set p := parP pars with hpdef
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have : (p : ℝ) ≤ 0 := by
      have := hpb
      rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hrate : M.rate ≤ savedHighSparseReadBudget+1/10^10 := M.hRate
  have hE1 : savedHighSparseIncidenceExponent φ M.rate ≤
      savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) := by
    unfold savedHighSparseIncidenceExponent
    nlinarith [mul_le_mul_of_nonneg_left hrate (add_nonneg hb hφ)]
  have hE2 : savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) ≤
      savedHighSparsePerTrialReadExponent φ := by
    have h1 := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
      savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at *
    nlinarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 hε0
  have hP : (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate)*(n : ℝ)^ε ≤ (h2Env pars : ℝ) := by
    rw [← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hnR (by
      have := hE1.trans hE2
      linarith)).trans hEnv
  have hRC := M.hRowC
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate) := by positivity
  have hmain : ((X*(Nat.log 2 n+1) : ℕ) : ℝ) ≤ (M.rowC*A)*(h2Env pars : ℝ) := by
    push_cast
    calc (X : ℝ)*((Nat.log 2 n : ℝ)+1) ≤ (M.rowC*(n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate))*
          (A*(n : ℝ)^ε) := mul_le_mul hX hL (by positivity) (by positivity)
      _ = (M.rowC*A)*((n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate)*(n : ℝ)^ε) := by ring
      _ ≤ (M.rowC*A)*(h2Env pars : ℝ) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hRC.le hA1)
  have hC : M.rowC*A ≤ (⌈M.rowC*A⌉₊ : ℝ) := Nat.le_ceil _
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have hnn : (0 : ℝ) ≤ M.rowC*A := mul_nonneg hRC.le hA1
  calc _ ≤ _ := hmain
    _ ≤ (⌈M.rowC*A⌉₊ : ℝ)*(h2Env pars : ℝ) := mul_le_mul_of_nonneg_right hC h0
    _ ≤ _ := by nlinarith [(Nat.cast_nonneg ⌈M.rowC*A⌉₊ : (0:ℝ) ≤ _)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): bit lemmas for masks of sets of positions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The mask of a set of naturals. -/
def h2q3s2aMsk (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

theorem h2q3s2a_msk_lt {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range m) : h2q3s2aMsk S < 2^m := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.subset_empty.mp (by simpa using h)
    subst this; simp [h2q3s2aMsk]
  | succ m ih =>
    have hS : S = insert m (S.erase m) ∨ S = S.erase m := by
      by_cases hm : m ∈ S
      · exact Or.inl (Finset.insert_erase hm).symm
      · exact Or.inr (Finset.erase_eq_of_notMem hm).symm
    have h' : S.erase m ⊆ Finset.range m := by
      intro i hi
      have := h (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      simp at this ⊢; omega
    have := ih h'
    rcases hS with hS | hS
    · rw [hS, h2q3s2aMsk, Finset.sum_insert (Finset.notMem_erase m S)]
      unfold h2q3s2aMsk at this; rw [pow_succ]; omega
    · rw [hS]; rw [pow_succ]; omega

/-- Splitting off the top position. -/
theorem h2q3s2a_msk_split {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range (m+1)) :
    h2q3s2aMsk S = h2q3s2aMsk (S.erase m) + (if m ∈ S then 2^m else 0) ∧
      S.erase m ⊆ Finset.range m := by
  have h' : S.erase m ⊆ Finset.range m := by
    intro i hi
    have := h (Finset.mem_of_mem_erase hi)
    have hne := Finset.ne_of_mem_erase hi
    simp at this ⊢; omega
  refine ⟨?_, h'⟩
  by_cases hm : m ∈ S
  · rw [if_pos hm]
    conv_lhs => rw [← Finset.insert_erase hm]
    rw [h2q3s2aMsk, Finset.sum_insert (Finset.notMem_erase m S)]
    unfold h2q3s2aMsk; ring
  · rw [if_neg hm, Finset.erase_eq_of_notMem hm]; simp

theorem h2q3s2a_msk_bit {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range m) (i : ℕ) :
    (h2q3s2aMsk S / 2^i) % 2 = if i ∈ S then 1 else 0 := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.subset_empty.mp (by simpa using h)
    subst this; simp [h2q3s2aMsk]
  | succ m ih =>
    obtain ⟨hsp, h'⟩ := h2q3s2a_msk_split h
    have hlt := h2q3s2a_msk_lt h'
    have ih' := ih h'
    rw [hsp]
    set a := h2q3s2aMsk (S.erase m) with ha
    rcases lt_trichotomy i m with hi | hi | hi
    · have e : (if m ∈ S then 2^m else 0) = 2^(i+1) * (if m ∈ S then 2^(m-i-1) else 0) := by
        split_ifs
        · rw [← pow_add]; congr 1; omega
        · simp
      rw [e]
      have e2 : 2^(i+1) * (if m ∈ S then 2^(m-i-1) else 0) =
          2^i * (2 * (if m ∈ S then 2^(m-i-1) else 0)) := by ring
      rw [e2, Nat.add_mul_div_left _ _ (by positivity)]
      have e3 : (a / 2^i + 2 * (if m ∈ S then 2^(m-i-1) else 0)) % 2 = (a/2^i) % 2 := by
        omega
      rw [e3, ih']
      have : i ∈ S.erase m ↔ i ∈ S := by simp; omega
      simp only [this]
    · subst hi
      by_cases hm : i ∈ S
      · rw [if_pos hm, if_pos hm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
      · rw [if_neg hm, if_neg hm, add_zero, Nat.div_eq_of_lt hlt]
    · have hi' : i ∉ S := fun hmem => by
        have := h hmem; simp at this; omega
      rw [if_neg hi']
      have hl : a + (if m ∈ S then 2^m else 0) < 2^i := by
        have : 2^(m+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
        rw [pow_succ] at this
        split_ifs <;> omega
      rw [Nat.div_eq_of_lt hl]

theorem h2q3s2a_mask_eq {n : ℕ} (s : Finset (Fin n)) :
    h2Q3Mask s = h2q3s2aMsk (s.map Fin.valEmbedding) := by
  unfold h2Q3Mask h2q3s2aMsk
  rw [Finset.sum_map]; rfl

theorem h2q3s2a_map_sub {n : ℕ} (s : Finset (Fin n)) : s.map Fin.valEmbedding ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
  simp

theorem h2q3s2a_mask_lt {n : ℕ} (s : Finset (Fin n)) : h2Q3Mask s < 2^n := by
  rw [h2q3s2a_mask_eq]; exact h2q3s2a_msk_lt (h2q3s2a_map_sub s)

theorem h2q3s2a_mask_bit {n : ℕ} (s : Finset (Fin n)) (i : ℕ) (hi : i < n) :
    (h2Q3Mask s / 2^i) % 2 = if (⟨i, hi⟩ : Fin n) ∈ s then 1 else 0 := by
  rw [h2q3s2a_mask_eq, h2q3s2a_msk_bit (h2q3s2a_map_sub s)]
  have : i ∈ s.map Fin.valEmbedding ↔ (⟨i, hi⟩ : Fin n) ∈ s := by
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨_, h, rfl⟩
  simp only [this]

theorem h2q3s2a_subset_iff {n : ℕ} (s t : Finset (Fin n)) :
    s ⊆ t ↔ ∀ i, i < n → (h2Q3Mask s / 2^i) % 2 ≤ (h2Q3Mask t / 2^i) % 2 := by
  constructor
  · intro h i hi
    rw [h2q3s2a_mask_bit s i hi, h2q3s2a_mask_bit t i hi]
    by_cases h1 : (⟨i, hi⟩ : Fin n) ∈ s
    · rw [if_pos h1, if_pos (h h1)]
    · rw [if_neg h1]; exact Nat.zero_le _
  · intro h x hx
    have := h x.val x.isLt
    rw [h2q3s2a_mask_bit s x.val x.isLt, h2q3s2a_mask_bit t x.val x.isLt] at this
    rw [if_pos (by simpa using hx)] at this
    by_contra hn
    rw [if_neg (by simpa using hn)] at this
    omega

theorem h2q3s2a_mask_inj {n : ℕ} {s t : Finset (Fin n)} (h : h2Q3Mask s = h2Q3Mask t) : s = t :=
  Finset.Subset.antisymm ((h2q3s2a_subset_iff s t).2 fun i _ => by rw [h])
    ((h2q3s2a_subset_iff t s).2 fun i _ => by rw [h])

theorem h2q3s2a_mask_sdiff {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) :
    h2Q3Mask (t \ s) + h2Q3Mask s = h2Q3Mask t := by
  unfold h2Q3Mask
  exact Finset.sum_sdiff h

theorem h2q3s2a_mask_empty (n : ℕ) : h2Q3Mask (∅ : Finset (Fin n)) = 0 := by simp [h2Q3Mask]

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

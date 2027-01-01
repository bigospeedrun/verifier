module

public import Submission.M10
public import Submission.M11
public import Submission.M15
public import Submission.M35
public meta import Submission.M4
public import Submission.M42
public import Submission.M43
public import Submission.M5
public import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
Fixed code for loading a tensor transform's descriptor and composing both
input transforms, the rank-product pass, and the output transform.
-/

namespace APSPResearch

def selectorSetDescriptorPtr (cell : ℤ) : List SelectorRegisterOp :=
  [.sub 20 20 20, .add 20 cell 20]

/-- Read the past-the-end descriptor pointer from a fixed caller cell, load
the transform arguments, and run the initialized evaluator. -/
def selectorTransformFromDescriptor (entry : ℕ) (cell : ℤ) : List EndStatement.Instr :=
  (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor ++
    selectorTransformEvaluator (entry+31)

@[simp] theorem selectorTransformFromDescriptor_length (entry : ℕ) (cell : ℤ) :
    (selectorTransformFromDescriptor entry cell).length = 296 := by
  simp [selectorTransformFromDescriptor,selectorSetDescriptorPtr,selectorLoadDescriptor_length,
    selectorTransformEvaluator_length]

private theorem selectorLoadDescriptorAt_continue {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val]) :
    let pre := (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor
    let P := before ++ pre ++ after
    ∃ next, EndStatement.exec P (t+31) before.length m = EndStatement.exec P t (before.length+31) next ∧
      SelectorInitArguments c next base ib stride ∧ ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → next x = m x := by
  let setup := selectorSetDescriptorPtr cell
  let middle := setup.foldl SelectorRegisterOp.apply m
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let P := pre ++ selectorLoadDescriptor ++ after
  have hp' : pre.length = before.length+2 := by simp [pre,setup,selectorSetDescriptorPtr]
  have hM (x : ℤ) (hx : x < 0 ∨ 46 ≤ x) : middle x = m x := by
    have hne : x ≠ 20 := by omega
    simp [middle,setup,selectorSetDescriptorPtr,SelectorRegisterOp.apply,hne]
  have hMptr : middle 20 = BitVec.ofInt w (p+14) := by
    have hne : cell ≠ 20 := by omega
    simp [middle,setup,selectorSetDescriptorPtr,SelectorRegisterOp.apply,hne,hptr]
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
  refine ⟨next,?_,hargs,?_⟩
  · have htime : t+29+setup.length = t+31 := by simp [setup,selectorSetDescriptorPtr]
    rw [htime] at hsetup
    change EndStatement.exec P (t+29) pre.length middle = EndStatement.exec P t (pre.length+29) next at he
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [hlen] at hsetup
    have h := hsetup.trans he
    simpa [P,pre,setup,selectorSetDescriptorPtr,hp',List.append_assoc,Nat.add_assoc] using h
  · intro x hx
    have hn : x ∉ selectorDescriptorRegisters := by
      simp only [selectorDescriptorRegisters,List.mem_cons,List.mem_nil_iff,or_false]
      omega
    exact (hframe _ (by omega) (by omega) hn).trans (hM x hx)

/-- Run the concrete descriptor loader and evaluator as one fragment. The
caller's transform contract is checked against the post-load ABI and frame. -/
theorem selectorTransformFromDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val])
    (postcondition : (ℤ → BitVec w) → Prop)
    (heval : ∀ (pre : List EndStatement.Instr) (mid : ℤ → BitVec w),
      SelectorInitArguments c mid base ib stride →
      (∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → mid x = m x) →
      let P := pre ++ selectorTransformEvaluator pre.length ++ after
      ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base ib stride) pre.length mid =
        EndStatement.exec P t (pre.length+265) next ∧ postcondition next) :
    let P := before ++ selectorTransformFromDescriptor before.length cell ++ after
    ∃ next, EndStatement.exec P (t+(31+selectorTransformFuel c weight base ib stride)) before.length m =
        EndStatement.exec P t (before.length+296) next ∧ postcondition next := by
  let entry := before.length
  let preEval := before ++ (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor
  let nextCode := selectorTransformEvaluator (entry+31)
  let P := before ++ selectorTransformFromDescriptor entry cell ++ after
  let fuel := selectorTransformFuel c weight base ib stride
  have hpreEval : preEval.length = entry+31 := by
    simp [preEval,entry,selectorSetDescriptorPtr,selectorLoadDescriptor_length]
  obtain ⟨mid,hin,hargs,hmem⟩ := selectorLoadDescriptorAt_continue c before (nextCode ++ after)
    m cell p base ib stride (t+fuel) hcell hp hend hptr hdesc
  obtain ⟨next,hout,hpost⟩ := heval preEval mid hargs hmem
  have hi : EndStatement.exec P (t+(31+fuel)) entry m =
      EndStatement.exec P (t+fuel) preEval.length mid := by
    simpa [P,selectorTransformFromDescriptor,nextCode,List.append_assoc,hpreEval,entry,Nat.add_assoc,Nat.add_comm] using hin
  have hP : preEval ++ selectorTransformEvaluator preEval.length ++ after = P := by
    rw [hpreEval]
    simp [P,preEval,selectorTransformFromDescriptor,List.append_assoc]
  rw [hP,hpreEval] at hout
  refine ⟨next,hi.trans ?_,hpost⟩
  change EndStatement.exec P (t+fuel) preEval.length mid = EndStatement.exec P t (entry+296) next
  simpa only [hpreEval,fuel,Nat.add_assoc] using hout


/-- Diagonal positionwise products use contiguous accumulator output ranges.
All transform and pointwise descriptor addresses are fixed caller cells. -/
structure SelectorTileDispatch where
  left : ℤ
  right : ℤ
  products : ℤ
  output : ℤ

def selectorRectangularTileCore (entry : ℕ) (dispatch : SelectorTileDispatch) : List EndStatement.Instr :=
  selectorTransformFromDescriptor entry dispatch.left ++
  selectorTransformFromDescriptor (entry+296) dispatch.right ++
  selectorPointwiseFromDescriptor (entry+592) dispatch.products ++
  selectorTransformFromDescriptor (entry+610) dispatch.output

@[simp] theorem selectorRectangularTileCore_length (entry : ℕ) (dispatch : SelectorTileDispatch) :
    (selectorRectangularTileCore entry dispatch).length = 906 := by
  simp [selectorRectangularTileCore]

structure SelectorTilePhase {w a b : ℕ} (c : SelectorGeneratorConfig w a b) where
  table : SelectorDepthTableLayout c
  footprint : SelectorTransformFootprint c
  base : ℕ
  inputBase : ℕ
  stride : ℕ
  pointer : ℕ
  descriptor : ℕ
  pointerLower : 46 ≤ pointer
  descriptorLower : 46 ≤ descriptor
  descriptorUpper : (descriptor : ℤ)+14 < (2 : ℤ)^(w-1)
  reserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1)
  zero : 46 ≤ c.zero ∧ c.zero < c.power
  work : footprint.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ footprint.workHi
  input : footprint.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase stride < footprint.inputHi

namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

def Protected (p : SelectorTilePhase c) (x : ℕ) : Prop :=
  SelectorTransformDataCell c x ∧ (x : ℤ) ≠ c.temp ∧
    (x < p.base ∨ p.base+selectorTraceSpace a b c.depth ≤ x)

/-- A cell beyond the transform's tables, stack, generated record stream,
and numeric workspace. -/
def ProtectedSuffix (p : SelectorTilePhase c) (x : ℕ) : Prop :=
  46 ≤ x ∧ c.offset+c.depth ≤ (x : ℤ) ∧ c.stack+6 ≤ (x : ℤ) ∧
    c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) ∧
    (x : ℤ) ≠ c.zero ∧ (x : ℤ) ≠ c.temp ∧ p.base+selectorTraceSpace a b c.depth ≤ x

structure StaticReady (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (m : ℤ → BitVec w) : Prop where
  pointer : m p.pointer = BitVec.ofInt w ((p.descriptor : ℤ)+14)
  descriptor : ∀ i : Fin 14, m ((p.descriptor : ℤ)+i.val) =
    BitVec.ofInt w (c.descriptor p.base p.inputBase p.stride)[i.val]
  coefficients : ∀ i j, m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)

def InputReady (p : SelectorTilePhase c) (input : ℕ → ℤ) (m : ℤ → BitVec w) : Prop :=
  ∀ i, p.footprint.readable i → m i = BitVec.ofInt w (input i)

def OutputReady (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (m : ℤ → BitVec w) : Prop :=
  ∀ out : Fin c.depth → Fin a,
    m (selectorTraceAddress a b c.depth p.base (finFunctionFinEquiv out)) =
      BitVec.ofInt w (alignedTensorLinearPower weight c.depth
        (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val)) out)

def fuel (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) : ℕ :=
  31+selectorTransformFuel c weight p.base p.inputBase p.stride

theorem run (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hstatic : p.StaticReady weight m) (hin : p.InputReady input m) :
    let P := before ++ selectorTransformFromDescriptor before.length p.pointer ++ after
    ∃ next, EndStatement.exec P (t+p.fuel weight) before.length m =
        EndStatement.exec P t (before.length+296) next ∧
      p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x, p.ProtectedSuffix x → next x = m x) := by
  refine selectorTransformFromDescriptor_continue c weight before after m p.pointer p.descriptor
    p.base p.inputBase p.stride t (by exact_mod_cast p.pointerLower) (by exact_mod_cast p.descriptorLower)
    p.descriptorUpper hstatic.pointer hstatic.descriptor _ ?_
  intro preEval mid hargs hframe
  have hinput (i : ℕ) (hi : p.footprint.readable i) : mid i = BitVec.ofInt w (input i) :=
    (hframe i (Or.inr (p.footprint.inputCells i hi).1)).trans (hin i hi)
  have hcoef (i : Fin a) (j : Fin b) :
      mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) :=
    (hframe _ (Or.inr (p.footprint.coefficientCells i j).1)).trans (hstatic.coefficients i j)
  obtain ⟨next,he,hout,hpres,hneg,hsuffix⟩ := selectorTransformEvaluator_footprint_frame c p.table p.footprint
    weight preEval after mid p.base p.inputBase p.stride t input hargs p.reserve p.zero p.work p.input hinput hcoef
  refine ⟨next,he,hout,?_,?_,?_⟩
  · intro x hx
    exact (hpres x hx.1 hx.2.1 hx.2.2).trans (hframe x (Or.inr hx.1.1))
  · intro x hx
    exact (hneg x hx).trans (hframe x (Or.inl hx))
  · rintro x ⟨hlo,hOffset,hStack,hCap,hZero,hTemp,hWork⟩
    exact (hsuffix x hlo hOffset hStack hCap hZero hTemp hWork).trans (hframe x (Or.inr (by omega)))

end SelectorTilePhase



/-- Runtime descriptor and address side conditions for the pointwise pass. -/
structure SelectorTileProductReady {w : ℕ} (m : ℤ → BitVec w)
    (desc : ℤ) (left right output : ℕ) (len : ℕ) : Prop where
  descLower : 8 ≤ desc
  leftPtr : m desc = BitVec.ofInt w left
  rightPtr : m (desc+1) = BitVec.ofInt w right
  outputPtr : m (desc+2) = BitVec.ofInt w output
  count : m (desc+3) = BitVec.ofInt w (-(len : ℤ))
  unit : m (desc+4) = 1
  jump : (m (desc+5)).toInt < 0
  leftLower : 8 ≤ left
  rightLower : 8 ≤ right
  outputLower : 8 ≤ output
  leftWord : (left : ℤ)+len < (2 : ℤ)^(w-1)
  rightWord : (right : ℤ)+len < (2 : ℤ)^(w-1)
  outputWord : (output : ℤ)+len < (2 : ℤ)^(w-1)
  leftApart : left+len ≤ output ∨ output+len ≤ left
  rightApart : right+len ≤ output ∨ output+len ≤ right

theorem SelectorTileProductReady.run {w : ℕ}
    {m : ℤ → BitVec w} {desc : ℤ} {left right output len : ℕ}
    (h : SelectorTileProductReady m desc left right output len)
    (before after : List EndStatement.Instr) (t : ℕ) (hw : 0 < w) :
    let P := before ++ selectorPointwiseFromDescriptor before.length desc ++ after
    ∃ next, EndStatement.exec P (t+(10*len+9)) before.length m =
        EndStatement.exec P t (before.length+18) next ∧
      (∀ i : ℕ, i < len → next ((output : ℤ)+i) = m ((left : ℤ)+i)*m ((right : ℤ)+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < output ∨ (output : ℤ)+len ≤ x) → next x = m x := by
  exact selectorPointwiseFromDescriptor_continue before after m desc left right output len t hw
    h.descLower h.leftPtr h.rightPtr h.outputPtr h.count h.unit h.jump
    (by exact_mod_cast h.leftLower) (by exact_mod_cast h.rightLower) (by exact_mod_cast h.outputLower)
    h.leftWord h.rightWord h.outputWord
    (h.leftApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·))
    (h.rightApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·))

set_option maxHeartbeats 1000000 in
/-- Compose the three fixed transform calls with the executable pointwise
pass. The two setup implications express only live-memory compatibility
between the adjacent phases and do not assume their computational results. -/
theorem selectorRectangularTileCore_continue {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR inputO : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (prodDesc : ℤ) (leftOut rightOut prodOut prodLen : ℕ)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRightSetup : ∀ mL, (∀ x, pL.Protected x → mL x = m x) →
      pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) mL ∧ pR.InputReady inputR mL)
    (hProducts : ∀ mL mR,
      pL.OutputReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) inputL mL →
      (∀ x, pL.Protected x → mL x = m x) →
      pR.OutputReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) inputR mR →
      (∀ x, pR.Protected x → mR x = mL x) →
      SelectorTileProductReady mR prodDesc leftOut rightOut prodOut prodLen ∧
      (∀ i < prodLen, mR ((leftOut : ℤ)+i)*mR ((rightOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) ∧
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR)
    (hOutputSetup : ∀ mR mP,
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR →
      (∀ i : ℕ, i < prodLen → mP ((prodOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) →
      (∀ x : ℤ, 8 ≤ x → (x < prodOut ∨ (prodOut : ℤ)+prodLen ≤ x) → mP x = mR x) →
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mP ∧ pO.InputReady inputO mP) :
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) +
      pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) + (10*prodLen+9) +
      pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
      EndStatement.exec P t (before.length+906) next ∧
      pO.OutputReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) inputO next ∧
      (∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < prodOut ∨ prodOut+prodLen ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, pL.ProtectedSuffix x → pR.ProtectedSuffix x → pO.ProtectedSuffix x →
        prodOut+prodLen ≤ x → next x = m x) := by
  let left := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let right := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let output := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
  let e := before.length
  let leftCode := selectorTransformFromDescriptor e pL.pointer
  let rightCode := selectorTransformFromDescriptor (e+296) pR.pointer
  let prodCode := selectorPointwiseFromDescriptor (e+592) prodDesc
  let outCode := selectorTransformFromDescriptor (e+610) pO.pointer
  let b₁ := before ++ leftCode
  let b₂ := b₁ ++ rightCode
  let b₃ := b₂ ++ prodCode
  let P := before ++ selectorRectangularTileCore e ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩ ++ after
  let Fl := pL.fuel left
  let Fr := pR.fuel right
  let Fp := 10*prodLen+9
  let Fo := pO.fuel output
  have hb₁ : b₁.length = e+296 := by simp [b₁,leftCode,e]
  have hb₂ : b₂.length = e+592 := by simp [b₂,hb₁,rightCode]
  have hb₃ : b₃.length = e+610 := by simp [b₃,hb₂,prodCode]
  obtain ⟨mL,hL,hvalsL,hframeL,hnegL,hsuffixL⟩ := pL.run left inputL before (rightCode++prodCode++outCode++after)
    m (t+Fo+Fp+Fr) hLeft hInputL
  obtain ⟨hstaticR,hinputR⟩ := hRightSetup mL hframeL
  obtain ⟨mR,hR,hvalsR,hframeR,hnegR,hsuffixR⟩ := pR.run right inputR b₁ (prodCode++outCode++after)
    mL (t+Fo+Fp) hstaticR hinputR
  obtain ⟨hprod,hmul,hstaticO⟩ := hProducts mL mR hvalsL hframeL hvalsR hframeR
  have hw : 0 < w := by have := cL.wordWidth; omega
  obtain ⟨mP,hP,hvalsP,hframeP⟩ := hprod.run b₂ (outCode++after) (t+Fo) hw
  obtain ⟨hstaticO',hinO⟩ := hOutputSetup mR mP hstaticO
    (fun i hi => (hvalsP i hi).trans (hmul i hi)) (fun x hx => hframeP x (Or.inr hx))
  obtain ⟨mO,hO,hvalsO,hframeO,hnegO,hsuffixO⟩ := pO.run output inputO b₃ after mP t hstaticO' hinO
  have hleft : EndStatement.exec P (t+Fo+Fp+Fr+Fl) e m =
      EndStatement.exec P (t+Fo+Fp+Fr) b₁.length mL := by
    simpa [P,b₁,e,leftCode,selectorRectangularTileCore,List.append_assoc,Fl] using hL
  have hright : EndStatement.exec P (t+Fo+Fp+Fr) b₁.length mL =
      EndStatement.exec P (t+Fo+Fp) b₂.length mR := by
    simpa [P,b₁,b₂,hb₁,hb₂,e,leftCode,rightCode,selectorRectangularTileCore,List.append_assoc,Fr,Nat.add_assoc] using hR
  have hprodRun : EndStatement.exec P (t+Fo+Fp) b₂.length mR =
      EndStatement.exec P (t+Fo) b₃.length mP := by
    simpa [P,b₁,b₂,b₃,hb₂,hb₃,e,leftCode,rightCode,prodCode,selectorRectangularTileCore,List.append_assoc,Fp,Nat.add_assoc] using hP
  have hout : EndStatement.exec P (t+Fo) b₃.length mP = EndStatement.exec P t (e+906) mO := by
    simpa [P,b₁,b₂,b₃,hb₃,e,leftCode,rightCode,prodCode,outCode,selectorRectangularTileCore,List.append_assoc,Fo,Nat.add_assoc] using hO
  refine ⟨mO,?_,hvalsO,?_,?_,?_⟩
  · change EndStatement.exec P (t+(Fl+Fr+Fp+Fo)) e m = EndStatement.exec P t (e+906) mO
    rw [show t+(Fl+Fr+Fp+Fo) = t+Fo+Fp+Fr+Fl by omega]
    exact hleft.trans (hright.trans (hprodRun.trans hout))
  · intro x hxL hxR hxO hxProd
    have hx : (8 : ℤ) ≤ x := (by norm_num : (8 : ℤ) ≤ 46).trans hxL.1.1
    exact (hframeO x hxO).trans
      ((hframeP x (Or.inr hx) (hxProd.imp (by exact_mod_cast ·) (by exact_mod_cast ·))).trans
        ((hframeR x hxR).trans (hframeL x hxL)))
  · intro x hx
    exact (hnegO x hx).trans ((hframeP x (Or.inl hx) (Or.inl (by omega))).trans
      ((hnegR x hx).trans (hnegL x hx)))
  · intro x hxL hxR hxO hxProd
    exact (hsuffixO x hxO).trans
      ((hframeP x (Or.inr (by have := hxL.1; omega)) (Or.inr (by exact_mod_cast hxProd))).trans
        ((hsuffixR x hxR).trans (hsuffixL x hxL)))


namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

theorem OutputReady.atIndex {p : SelectorTilePhase c} {weight : Fin a → Fin b → ℤ}
    {input : ℕ → ℤ} {m : ℤ → BitVec w} (h : p.OutputReady weight input m)
    (idx : Fin (a^c.depth)) :
    m ((p.base+selectorTraceOffset a b c.depth+idx.val : ℕ) : ℤ) =
      BitVec.ofInt w (alignedTensorLinearPower weight c.depth
        (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val))
        (finFunctionFinEquiv.symm idx)) := by
  simpa only [selectorTraceAddress,Equiv.apply_symm_apply] using h (finFunctionFinEquiv.symm idx)

end SelectorTilePhase



def selectorTileDecodeSetup (desc : ℤ) : List SelectorRegisterOp :=
  [.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9,
    .add 3 (desc+2) 9, .add 4 (desc+3) 9, .add 5 9 9,
    .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9]

/-- Decode one selected tile output. The immutable descriptor holds its
address, positive scale power, negative quotient bit count, one, past-table
pointer minus one, and negative jump flag. -/
def selectorTileDecode (entry : ℕ) (desc : ℤ) : List EndStatement.Instr :=
  (selectorTileDecodeSetup desc).map SelectorRegisterOp.instr ++ [.load 1 1] ++
    wordDivisionSigned (entry+11)


theorem selectorTileDecode_continue_frame {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (desc source table x y : ℤ) (d bits t : ℕ)
    (hw : 0 < w) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1)) (hvalue : m source = BitVec.ofInt w x)
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^bits)
    (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d bits, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorTileDecode before.length desc ++ after
    ∃ next, EndStatement.exec P (t+(16*bits+24)) before.length m =
        EndStatement.exec P t (before.length+44) next ∧ (next 0).toInt = y ∧
      (∀ z, (z < 0 ∨ 10 ≤ z) → (z < table ∨ table+bits ≤ z) → next z = m z) := by
  let setup := selectorTileDecodeSetup desc
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let pre' := pre ++ [EndStatement.Instr.load 1 1]
  let P := before ++ selectorTileDecode before.length desc ++ after
  let mid := setup.foldl SelectorRegisterOp.apply m
  let ready := Function.update mid 1 (m source)
  have hpre : pre.length = before.length+10 := by simp [pre,setup,selectorTileDecodeSetup]
  have hpre' : pre'.length = before.length+11 := by simp [pre',hpre,Nat.add_assoc]
  have hP : pre' ++ wordDivisionSigned pre'.length ++ after = P := by
    rw [hpre']
    simp [P,pre',pre,setup,selectorTileDecode,List.append_assoc]
  have hsetup := SelectorRegisterOp.run_continue before
    ([EndStatement.Instr.load 1 1] ++ wordDivisionSigned (before.length+11) ++ after)
    setup m (t+(16*bits+14))
  have hcode : before ++ setup.map SelectorRegisterOp.instr ++
      ([EndStatement.Instr.load 1 1] ++ wordDivisionSigned (before.length+11) ++ after) = P := by
    simp [P,setup,selectorTileDecode,List.append_assoc]
  rw [hcode] at hsetup
  have hfirst : EndStatement.exec P (t+(16*bits+24)) before.length m =
      EndStatement.exec P (t+(16*bits+14)) pre.length mid := by
    have htime : t+(16*bits+14)+setup.length = t+(16*bits+24) := by simp [setup,selectorTileDecodeSetup]; omega
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [htime,hlen] at hsetup
    exact hsetup
  have hne (k : ℤ) (hk : 0 ≤ k) (j : ℤ) (hj : j < 10) : desc+k ≠ j := by omega
  have hsrcReg : mid 1 = BitVec.ofInt w source := by
    have hne₀ : desc ≠ 0 := by omega
    have hne₉ : desc ≠ 9 := by omega
    simp [mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne₀,hne₉,hSrc]
  have hvalue' : mid source = m source := by
    have hh (j : ℤ) (hj : j < 10) : source ≠ j := by omega
    simp [mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hh]
  have hload : EndStatement.exec P (t+(16*bits+14)) pre.length mid =
      EndStatement.exec P (t+(16*bits+13)) pre'.length ready := by
    have hat : P.getD pre.length .reject = .load 1 1 := by
      rw [← hP]
      simp [pre',List.getD,List.append_assoc]
    rw [show t+(16*bits+14) = t+(16*bits+13)+1 by omega,EndStatement.exec,hat]
    have hpow : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    have hsourceExact : (BitVec.ofInt w source).toInt = source :=
      BitVec.toInt_ofInt_eq_self hw (by omega) hsourceWord
    simp only [hsrcReg,hsourceExact,hvalue']
    change EndStatement.exec P (t+(16*bits+13)) (pre.length+1) _ =
      EndStatement.exec P (t+(16*bits+13)) pre'.length ready
    have hlen : pre'.length = pre.length+1 := by simp [pre']
    rw [hlen]
    congr 1
    funext address
    rw [show ready address = _ from Function.update_apply ..]
  have hq : ready 0 = BitVec.ofInt w 0 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply]
  have hr : ready 1 = BitVec.ofInt w x := by simp [ready,hvalue]
  have h₂ : ready 2 = BitVec.ofInt w d := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hD]
  have h₃ : ready 3 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hN]
  have h₄ : ready 4 = BitVec.ofInt w 1 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hOne]
  have h₅ : ready 5 = 0 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply]
  have h₆ : ready 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hN]
  have h₇ : ready 7 = BitVec.ofInt w (table+bits-1) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hT]
  have h₈ : (ready 8).toInt < 0 := by
    simpa [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne] using hJump
  obtain ⟨next,he,hval,hframe⟩ := wordDivisionSigned_continue_exact_frame pre' after ready table x y d bits t hw
    hdiv hdpos hy hq hr h₂ h₃ h₄ h₅ h₆ h₇ h₈ hn ha ha' hx hfit
  rw [hP] at he
  rw [show pre'.length+33 = before.length+44 by omega] at he
  have hmag : y.natAbs ≤ x.natAbs := by
    rw [hdiv, Int.natAbs_mul, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_right y.natAbs hdpos
  have habs : |y| < (2 : ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact (by exact_mod_cast hmag : (y.natAbs : ℤ) ≤ x.natAbs).trans_lt hx
  refine ⟨next,?_,?_,?_⟩
  · change EndStatement.exec P (t+(16*bits+24)) before.length m =
      EndStatement.exec P t (before.length+44) next
    exact hfirst.trans (hload.trans he)
  · rw [hval,BitVec.toInt_ofInt_eq_self hw (abs_lt.mp habs).1.le (abs_lt.mp habs).2]


  · intro z hz hsep
    have hz1 : z ≠ 1 := by omega
    have hdigit (a : ℤ) (ha : 0 ≤ a) (ha' : a < 10) : z ≠ a := by omega
    simpa [ready,hz1,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hdigit] using
      hframe z hz hsep







namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

/-- The top-level transformed values are stored in ascending radix index. -/
def outputStart (p : SelectorTilePhase c) : ℕ :=
  p.base+selectorTraceOffset a b c.depth

def valueAt (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (i : Fin (a^c.depth)) : ℤ :=
  alignedTensorLinearPower weight c.depth
    (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val)) (finFunctionFinEquiv.symm i)

end SelectorTilePhase

/-- The rank-product launch reads the pair of genuine transform outputs,
provided the right transform protects the contiguous left-output range. -/
theorem selectorTileProductValues
    {w r a b : ℕ} {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inputL inputR : ℕ → ℤ) (mL mR : ℤ → BitVec w)
    (hdepth : cR.depth = cL.depth)
    (hleft : pL.OutputReady weightL inputL mL) (hright : pR.OutputReady weightR inputR mR)
    (hframe : ∀ x, pR.Protected x → mR x = mL x)
    (hprotect : ∀ i : Fin (r^cL.depth), pR.Protected (pL.outputStart+i.val))
    (i : Fin (r^cL.depth)) :
    let ir := Fin.cast (congrArg (fun n : ℕ => r^n) hdepth.symm) i
    mR ((pL.outputStart : ℤ)+i.val)*mR ((pR.outputStart : ℤ)+i.val) =
      BitVec.ofInt w (pL.valueAt weightL inputL i * pR.valueAt weightR inputR ir) := by
  let ir := Fin.cast (congrArg (fun n : ℕ => r^n) hdepth.symm) i
  have hL : mR ((pL.outputStart : ℤ)+i.val) = BitVec.ofInt w (pL.valueAt weightL inputL i) := by
    rw [← Nat.cast_add, hframe _ (hprotect i)]
    exact hleft.atIndex i
  have hR : mR ((pR.outputStart : ℤ)+i.val) = BitVec.ofInt w (pR.valueAt weightR inputR ir) := by
    rw [← Nat.cast_add]
    exact hright.atIndex ir
  dsimp only
  rw [hL,hR]
  exact (BitVec.ofInt_mul _ _).symm



end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- A contiguous interval is protected by one transform whenever it misses
its tables, stack, zero cell, temporary and work area. -/
structure SelectorTileProtectedInterval {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  lower : 46 ≤ lo
  belowStack : (hi:ℤ) ≤ c.stack
  awayTables : (hi:ℤ) ≤ c.power ∨ c.offset+c.depth ≤ lo
  awayZero : c.zero < lo ∨ (hi:ℤ) ≤ c.zero
  awayTemp : c.temp < lo ∨ (hi:ℤ) ≤ c.temp
  awayWork : hi ≤ p.base ∨ p.base+selectorTraceSpace a b c.depth ≤ lo

theorem SelectorTileProtectedInterval.protect {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {p : SelectorTilePhase c} {lo hi : ℕ}
    (h : SelectorTileProtectedInterval p lo hi) {x : ℕ} (hl : lo ≤ x) (hh : x < hi) :
    p.Protected x := by
  have hl' : (lo:ℤ) ≤ x := by exact_mod_cast hl
  have hh' : (x:ℤ) < hi := by exact_mod_cast hh
  have hbase : 46 ≤ (x:ℤ) := by exact_mod_cast h.lower.trans hl
  exact ⟨⟨hbase,hh'.trans_le h.belowStack, h.awayTables.imp (by omega) (by omega),by
    obtain hf := h.awayZero
    omega⟩,by obtain hf := h.awayTemp; omega,h.awayWork.imp (by omega) (by omega)⟩




/-- Each serialized transform descriptor and its coefficient cells belong
to the common static-data interval. -/
structure SelectorTilePhase.StaticSpan {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  pointer : lo ≤ p.pointer ∧ p.pointer < hi
  descriptor : lo ≤ p.descriptor ∧ p.descriptor+14 ≤ hi
  coefficients : ∀ i : Fin a, ∀ j : Fin b,
    (lo:ℤ) ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < hi


structure SelectorTilePhase.StaticTablesSpan {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  descriptor : lo ≤ p.descriptor ∧ p.descriptor+14 ≤ hi
  coefficients : ∀ i : Fin a, ∀ j : Fin b,
    (lo:ℤ) ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < hi

theorem SelectorTilePhase.StaticReady.transportTables {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {p : SelectorTilePhase c} {weight : Fin a → Fin b → ℤ} {m m' : ℤ → BitVec w}
    {lo hi : ℕ} (h : p.StaticReady weight m) (span : p.StaticTablesSpan lo hi)
    (pointerFrame : m' p.pointer = m p.pointer)
    (frame : ∀ x : ℕ, lo ≤ x → x < hi → m' x = m x) : p.StaticReady weight m' := by
  refine ⟨pointerFrame.trans h.pointer,?_,?_⟩
  · intro i
    have hh : p.descriptor+i.val < hi := by have h := i.isLt; have h' := span.descriptor.2; omega
    have hf := frame (p.descriptor+i.val) (by have h := span.descriptor.1; omega) hh
    have hf' : m' ((p.descriptor:ℤ)+i.val) = m ((p.descriptor:ℤ)+i.val) := by
      simpa only [Nat.cast_add] using hf
    exact hf'.trans (h.descriptor i)
  · intro i j
    let x := c.coefficient+i.val*b+j.val
    have hx := span.coefficients i j
    have hn : 0 ≤ x := by dsimp [x]; omega
    have he : (x.toNat:ℤ) = x := Int.toNat_of_nonneg hn
    have hl : lo ≤ x.toNat := by exact_mod_cast (show (lo:ℤ) ≤ x.toNat by rw [he]; exact hx.1)
    have hh : x.toNat < hi := by exact_mod_cast (show (x.toNat:ℤ) < hi by rw [he]; exact hx.2)
    have hf := frame x.toNat hl hh
    change m' (x.toNat:ℤ) = m (x.toNat:ℤ) at hf
    rw [he] at hf
    exact hf.trans (h.coefficients i j)

/-- A single packed transform header supplies the pointer and descriptor
coordinates consumed by the rectangular tile ABI. -/
theorem selectorTileStaticReady_of_metadata {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (m : ℤ → BitVec w)
    (hdesc : p.descriptor = p.pointer+1)
    (h : SelectorMetadataLoaded m p.pointer
      (c.descriptorWithPointer p.pointer p.base p.inputBase p.stride))
    (hc : ∀ i j, m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) :
    p.StaticReady weight m := by
  have h' : SelectorMetadataLoaded m p.pointer ([(p.pointer:ℤ)+15] ++
      c.descriptor p.base p.inputBase p.stride) := h
  obtain ⟨hp,hd⟩ := selectorMetadataLoaded_split m _ _ _ h'
  have hv : m p.pointer = BitVec.ofInt w ((p.pointer:ℤ)+15) := by
    simpa using hp ⟨0,by simp⟩
  refine ⟨?_,?_,hc⟩
  · rw [hv,hdesc]
    norm_cast
  · intro i
    rw [hdesc]
    simp only [Nat.cast_add,Nat.cast_one]
    exact hd (i.cast (by simp))

/-- Numeric address and non-overlap requirements of the rank-product
kernel, independent of the values stored in its six-word descriptor. -/
structure SelectorTileProductGeometry (w : ℕ) (desc left right output len : ℕ) : Prop where
  descLower : 8 ≤ desc
  leftLower : 8 ≤ left
  rightLower : 8 ≤ right
  outputLower : 8 ≤ output
  leftWord : (left:ℤ)+len < (2:ℤ)^(w-1)
  rightWord : (right:ℤ)+len < (2:ℤ)^(w-1)
  outputWord : (output:ℤ)+len < (2:ℤ)^(w-1)
  leftApart : left+len ≤ output ∨ output+len ≤ left
  rightApart : right+len ≤ output ∨ output+len ≤ right

theorem SelectorTileProductGeometry.ready {w desc left right output len : ℕ}
    {m : ℤ → BitVec w} (g : SelectorTileProductGeometry w desc left right output len)
    (hw : 0 < w) (h : SelectorMetadataLoaded m desc (selectorProductDescriptorWords left right output len)) :
    SelectorTileProductReady m desc left right output len := by
  have hcell (i : Fin 6) := h (i.cast (by simp))
  have hj : (m ((desc:ℤ)+5)).toInt < 0 := by
    have he : m ((desc:ℤ)+5) = BitVec.ofInt w (-1) := hcell 5
    have hp : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
    rw [he,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    decide
  refine ⟨by exact_mod_cast g.descLower,?_,hcell 1,hcell 2,hcell 3,hcell 4,hj,g.leftLower,g.rightLower,
    g.outputLower,g.leftWord,g.rightWord,g.outputWord,g.leftApart,g.rightApart⟩
  simpa [selectorProductDescriptorWords] using hcell 0


/-- The pointwise array interpreted as the input of the output transform. -/
def selectorTileProductInput {w r a b : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inL inR : ℕ → ℤ) (depth : cR.depth = cL.depth) (base : ℕ) (x : ℕ) : ℤ :=
  if h : x-base < r^cL.depth then
    let i : Fin (r^cL.depth) := ⟨x-base,h⟩
    let ir := Fin.cast (congrArg (fun n : ℕ => r^n) depth.symm) i
    pL.valueAt weightL inL i * pR.valueAt weightR inR ir
  else 0

theorem selectorTileProductInput_at {w r a b : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inL inR : ℕ → ℤ) (depth : cR.depth = cL.depth) (base : ℕ) (i : Fin (r^cL.depth)) :
    selectorTileProductInput pL pR weightL weightR inL inR depth base (base+i.val) =
      pL.valueAt weightL inL i *
        pR.valueAt weightR inR (Fin.cast (congrArg (fun n : ℕ => r^n) depth.symm) i) := by
  unfold selectorTileProductInput
  simp only [Nat.add_sub_cancel_left,dif_pos i.isLt]

/-- Placement conditions for one tile. Earlier phases preserve a shared
static interval. The right transform also preserves the left rank array. -/
structure SelectorRectangularTileLayout {w r a b d : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    {cO : SelectorGeneratorConfig w d r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO) where
  staticLow : ℕ
  staticHigh : ℕ
  productDesc : ℕ
  productArray : ℕ
  sameDepth : cR.depth = cL.depth
  leftProtects : SelectorTileProtectedInterval pL staticLow staticHigh
  rightProtects : SelectorTileProtectedInterval pR staticLow staticHigh
  leftRankProtected : SelectorTileProtectedInterval pR pL.outputStart (pL.outputStart+r^cL.depth)
  rightStatic : pR.StaticTablesSpan staticLow staticHigh
  rightPointer : pL.Protected pR.pointer
  outputStatic : pO.StaticTablesSpan staticLow staticHigh
  outputPointerLeft : pL.Protected pO.pointer
  outputPointerRight : pR.Protected pO.pointer
  outputPointerAway : pO.pointer < productArray ∨ productArray+r^cL.depth ≤ pO.pointer
  rightInput : ∀ x, pR.footprint.readable x → staticLow ≤ x ∧ x < staticHigh
  productDescLeft : ∀ j < 6, pL.Protected (productDesc+j)
  productDescRight : ∀ j < 6, pR.Protected (productDesc+j)
  productApartStatic : staticHigh ≤ productArray ∨ productArray+r^cL.depth ≤ staticLow
  outputInputLow : pO.footprint.inputLo = productArray
  outputInputHigh : pO.footprint.inputHi = productArray+r^cL.depth
  productGeometry : SelectorTileProductGeometry w productDesc pL.outputStart pR.outputStart productArray (r^cL.depth)

theorem selectorRectangularTileCore_layout_continue {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (layout : SelectorRectangularTileLayout pL pR pO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRight : pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) m)
    (hInputR : pR.InputReady inputR m)
    (hOutput : pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) m)
    (hProductDesc : SelectorMetadataLoaded m layout.productDesc
      (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth))) :
    let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
    let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
    let weightO := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
    let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel weightL+pR.fuel weightR+(10*r^cL.depth+9)+pO.fuel weightO
    ∃ out, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+906) out ∧
      pO.OutputReady weightO inputO out ∧
      (∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x) → out x = m x) ∧
      (∀ x : ℤ, x < 0 → out x = m x) ∧
      (∀ x : ℕ, pL.ProtectedSuffix x → pR.ProtectedSuffix x → pO.ProtectedSuffix x →
        layout.productArray+r^cL.depth ≤ x → out x = m x) := by
  let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
  refine selectorRectangularTileCore_continue pL pR pO f inputL inputR inputO before after m t
    layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth) hLeft hInputL ?_ ?_ ?_
  · intro mL frame
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mL x = m x :=
      frame x (layout.leftProtects.protect hl hh)
    exact ⟨hRight.transportTables layout.rightStatic (frame _ layout.rightPointer) preserve,
      fun x hx => (preserve x (layout.rightInput x hx).1 (layout.rightInput x hx).2).trans (hInputR x hx)⟩
  · intro mL mR hL frameL hR frameR
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mR x = m x :=
      (frameR x (layout.rightProtects.protect hl hh)).trans (frameL x (layout.leftProtects.protect hl hh))
    have hdesc : SelectorMetadataLoaded mR layout.productDesc
        (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth)) := by
      intro j
      have hj : j.val < 6 := by simpa only [selectorProductDescriptorWords_length] using j.isLt
      have hf : mR ((layout.productDesc:ℤ)+j.val) = m ((layout.productDesc:ℤ)+j.val) := by
        rw [← Nat.cast_add]
        exact (frameR _ (layout.productDescRight j.val hj)).trans
          (frameL _ (layout.productDescLeft j.val hj))
      exact hf.trans (hProductDesc j)
    refine ⟨layout.productGeometry.ready (by have h := cL.wordWidth; omega) hdesc,?_,
      hOutput.transportTables layout.outputStatic
        ((frameR _ layout.outputPointerRight).trans (frameL _ layout.outputPointerLeft)) preserve⟩
    intro i hi
    let index : Fin (r^cL.depth) := ⟨i,hi⟩
    have hLeftLane (j : Fin (r^cL.depth)) : pR.Protected (pL.outputStart+j.val) :=
      layout.leftRankProtected.protect (by omega) (by have h := j.isLt; omega)
    have he := selectorTileProductValues pL pR weightL weightR inputL inputR mL mR
      layout.sameDepth hL hR frameR hLeftLane index
    rw [show inputO (layout.productArray+i) =
      pL.valueAt weightL inputL index *
        pR.valueAt weightR inputR (Fin.cast (congrArg (fun n : ℕ => r^n) layout.sameDepth.symm) index)
      from selectorTileProductInput_at pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray index]
    exact he
  · intro mR mP hstatic hproducts hframe
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mP x = mR x := by
      have hlo := layout.leftProtects.lower
      have hp : (8:ℤ) ≤ x := by exact_mod_cast (show 8 ≤ x by omega)
      have h := layout.productApartStatic
      have hx : x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x := by omega
      exact hframe x hp (hx.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    have hptr : mP pO.pointer = mR pO.pointer :=
      hframe _ (by have h := pO.pointerLower; omega)
        (layout.outputPointerAway.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    refine ⟨hstatic.transportTables layout.outputStatic hptr preserve,?_⟩
    intro x hx
    change pO.footprint.inputLo ≤ x ∧ x < pO.footprint.inputHi at hx
    rw [layout.outputInputLow,layout.outputInputHigh] at hx
    let i := x-layout.productArray
    have hi : i < r^cL.depth := by dsimp [i]; omega
    have he : layout.productArray+i = x := by dsimp [i]; omega
    have he' := hproducts i hi
    rwa [← Nat.cast_add,he] at he'

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Adjacent, statically sized ranges for one rectangular tensor-power tile. -/
structure SelectorTileArena where
  start : ℕ
  rows : ℕ
  inner : ℕ
  cols : ℕ
  rank : ℕ
  depth : ℕ

namespace SelectorTileArena

def leftWidth (p : SelectorTileArena) := p.rows*p.inner
def rightWidth (p : SelectorTileArena) := p.inner*p.cols
def outWidth (p : SelectorTileArena) := p.rows*p.cols
def zero (p : SelectorTileArena) := p.start
def temp (p : SelectorTileArena) := p.start+1
def leftCoef (p : SelectorTileArena) := p.start+2
def rightCoef (p : SelectorTileArena) := p.leftCoef+p.rank*p.leftWidth
def outCoef (p : SelectorTileArena) := p.rightCoef+p.rank*p.rightWidth
def metadata (p : SelectorTileArena) : SelectorTileMetadataLayout := ⟨p.outCoef+p.outWidth*p.rank⟩
def leftInput (p : SelectorTileArena) := p.metadata.limit
def rightInput (p : SelectorTileArena) := p.leftInput+p.leftWidth^p.depth
def leftWork (p : SelectorTileArena) := p.rightInput+p.rightWidth^p.depth
def rightWork (p : SelectorTileArena) := p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
def products (p : SelectorTileArena) := p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
def outputWork (p : SelectorTileArena) := p.products+p.rank^p.depth
def power (p : SelectorTileArena) := p.outputWork+selectorTraceSpace p.outWidth p.rank p.depth
def space (p : SelectorTileArena) := p.power+p.depth
def offset (p : SelectorTileArena) := p.space+p.depth
def stack (p : SelectorTileArena) := p.offset+p.depth
def records (p : SelectorTileArena) := p.stack+6*(2*p.depth+1)
def reserve (p : SelectorTileArena) (a b : ℕ) := 6*(1+2*b)*SelectorBuildTask.visitFuel a b p.depth

/-- The three phases share the stack and records. The reserve sum bounds
the largest phase reserve. -/
def endAddress (p : SelectorTileArena) : ℕ :=
  p.records+(p.reserve p.rank p.leftWidth+p.reserve p.rank p.rightWidth+p.reserve p.outWidth p.rank)+
    (p.leftWidth+p.rightWidth+p.outWidth+p.rank)

structure Fits (p : SelectorTileArena) (w : ℕ) : Prop where
  width : 3 ≤ w
  low : 46 ≤ p.start
  rows : 0 < p.rows
  inner : 0 < p.inner
  cols : 0 < p.cols
  rank : 0 < p.rank
  top : (p.endAddress:ℤ) < (2:ℤ)^(w-1)

theorem chain (p : SelectorTileArena) :
    p.start ≤ p.leftCoef ∧ p.leftCoef ≤ p.rightCoef ∧ p.rightCoef ≤ p.outCoef ∧
    p.outCoef ≤ p.metadata.start ∧ p.metadata.start ≤ p.leftInput ∧
    p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧ p.leftWork ≤ p.rightWork ∧
    p.rightWork ≤ p.products ∧ p.products ≤ p.outputWork ∧ p.outputWork ≤ p.power ∧
    p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack ∧ p.stack ≤ p.records ∧
    p.records ≤ p.endAddress := by
  simp [leftCoef,rightCoef,outCoef,metadata,leftInput,SelectorTileMetadataLayout.limit,
    rightInput,leftWork,rightWork,products,outputWork,power,space,offset,stack,records,endAddress]
  omega


theorem power_le_traceSpace (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace]

theorem outputEnd (a b n base : ℕ) :
    base+selectorTraceOffset a b n+a^n = base+selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace,selectorTraceOffset,Nat.add_assoc]


theorem tableAddress {w : ℕ} {p : SelectorTileArena} (h : p.Fits w)
    {t n : ℕ} (hlo : p.start ≤ t) (hhi : t+p.depth ≤ p.stack) (hn : n < p.depth) :
    (44:ℤ) ≤ (t:ℤ)+n ∧ (t:ℤ)+n < p.stack := by
  have h := h.low
  exact ⟨by exact_mod_cast (show 44 ≤ t+n by omega),
    by exact_mod_cast (show t+n < p.stack by omega)⟩

def config {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (a b coeff : ℕ)
    (ha : 0 < a) (hb : b ≤ p.endAddress) (hpow : a^p.depth ≤ p.endAddress) :
    SelectorGeneratorConfig w a b := by
  have hh := p.chain
  have hlow := h.low
  have htop := h.top
  have hdepth : p.depth ≤ p.endAddress := by
    have hs : p.depth ≤ p.space := by simp [space]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hh
    omega
  have hstartPower : p.start ≤ p.power := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,_,_,_,_,_⟩ := hh
    omega
  have hsOrd : p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,_,_⟩ := hh
    exact ⟨h₁₂,h₁₃,h₁₄⟩
  have h₁₂ := hsOrd.1
  have h₁₃ := hsOrd.2.1
  have h₁₄ := hsOrd.2.2
  refine ⟨p.depth,p.stack,p.records,p.temp,p.zero,coeff,p.power,p.space,p.offset,h.width,ha,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh : (b:ℤ) ≤ p.endAddress := by exact_mod_cast hb
    omega
  · have hh : ((a^p.depth:ℕ):ℤ) ≤ p.endAddress := by exact_mod_cast hpow
    exact hh.trans htop.le
  · have hh : (p.depth:ℤ) ≤ p.endAddress := by exact_mod_cast hdepth
    omega
  · exact_mod_cast (show 44 ≤ p.stack by omega)
  · simp [records,Nat.cast_add,Nat.cast_mul]
  · exact fun n hn => tableAddress h (by omega) (show p.space ≤ p.stack by omega) hn
  · exact fun n hn => tableAddress h (by omega) (show p.offset ≤ p.stack by omega) hn
  · exact fun n hn => tableAddress h (by omega) (show p.stack ≤ p.stack by rfl) hn

def leftConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.rank p.leftWidth :=
  p.config h _ _ p.leftCoef h.rank
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.rank p.leftWidth p.depth
        have h₂ : selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.rightWork := by simp [rightWork]
        obtain ⟨_,_,_,_,_,_,_,_,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

def rightConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.rank p.rightWidth :=
  p.config h _ _ p.rightCoef h.rank
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.rank p.rightWidth p.depth
        have h₂ : selectorTraceSpace p.rank p.rightWidth p.depth ≤ p.products := by simp [products]
        obtain ⟨_,_,_,_,_,_,_,_,_,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

def outputConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.outWidth p.rank :=
  p.config h _ _ p.outCoef (Nat.mul_pos h.rows h.cols)
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.outWidth p.rank p.depth
        have h₂ : selectorTraceSpace p.outWidth p.rank p.depth ≤ p.power := by simp [power]
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

theorem beforePowerData {w : ℕ} {p : SelectorTileArena} {h : p.Fits w}
    {a b coef : ℕ} {aPos : 0 < a} {bFit : b ≤ p.endAddress} {aFit : a^p.depth ≤ p.endAddress}
    {x : ℕ} (hl : p.leftCoef ≤ x) (hh : x < p.power) :
    SelectorTransformDataCell (p.config h a b coef aPos bFit aFit) x := by
  have hlow := h.low
  obtain ⟨h₁,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,_,_⟩ := p.chain
  have hzero : p.start < p.leftCoef := by simp [leftCoef]
  change (46:ℤ) ≤ x ∧ (x:ℤ) < p.stack ∧ ((x:ℤ) < p.power ∨ (p.offset:ℤ)+p.depth ≤ x) ∧ (x:ℤ) ≠ p.start
  exact ⟨by exact_mod_cast (show 46 ≤ x by omega),by exact_mod_cast (show x < p.stack by omega),
    Or.inl (by exact_mod_cast hh),by exact_mod_cast (show x ≠ p.start by omega)⟩

theorem pairs_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.val*b+j.val < a*b := by
  have hi : i.val+1 ≤ a := i.isLt
  have hh := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul,one_mul] at hh
  have hj := j.isLt
  omega

theorem selectorSpanEnd (b n x : ℕ) (hb : 0 < b) :
    selectorInputLimit b n x 1 < x+b^n := by
  have h : 0 < b^n := Nat.pow_pos hb
  simp only [selectorInputLimit,one_mul]
  omega


def makePhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (a b coef input work ptr : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hB : b ≤ p.endAddress) (hA : a^p.depth ≤ p.endAddress)
    (hReserve : p.records+p.reserve a b ≤ p.endAddress)
    (hInLo : p.leftCoef ≤ input) (hInEnd : input+b^p.depth ≤ work)
    (hWorkEnd : work+selectorTraceSpace a b p.depth ≤ p.power)
    (hCoefLo : p.leftCoef ≤ coef) (hCoefEnd : coef+a*b ≤ work)
    (hPtrLo : p.leftCoef ≤ ptr) (hDescEnd : ptr+15 ≤ p.power) :
    SelectorTilePhase (p.config h a b coef ha hB hA) := by
  let c := p.config h a b coef ha hB hA
  have hlow := h.low
  have htop := h.top
  have hchain := p.chain
  have hPowerRec : p.power ≤ p.records := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,_⟩ := hchain
    omega
  have hWorkLo : p.leftCoef ≤ work := by omega
  have hTemp : c.temp < (work:ℤ) := by
    change (p.temp:ℤ) < work
    exact_mod_cast (show p.temp < work from (show p.temp < p.leftCoef by simp [temp,leftCoef]).trans_le hWorkLo)
  have hZero : c.zero < (work:ℤ) := by
    change (p.zero:ℤ) < work
    exact_mod_cast (show p.zero < work from (show p.zero < p.leftCoef by simp [zero,leftCoef]).trans_le hWorkLo)
  have hWorkRec : ((work+selectorTraceSpace a b p.depth:ℕ):ℤ) ≤ c.records := by
    change ((work+selectorTraceSpace a b p.depth:ℕ):ℤ) ≤ p.records
    exact_mod_cast hWorkEnd.trans hPowerRec
  have hrecReserve : ((p.records+p.reserve a b:ℕ):ℤ) < (2:ℤ)^(w-1) := by
    exact (show ((p.records+p.reserve a b:ℕ):ℤ) ≤ p.endAddress by exact_mod_cast hReserve).trans_lt htop
  refine {
    table := ⟨?_,?_,?_,?_⟩
    footprint := {
      inputLo := input
      inputHi := input+b^p.depth
      workLo := work
      workHi := work+selectorTraceSpace a b p.depth
      workLow := ?_
      workEnd := hWorkRec
      temporaryLow := ?_
      temporaryEnd := ?_
      temporaryOutside := fun h => (not_le.mpr hTemp) h.1
      zeroOutside := ?_
      inputOutside := ?_
      coefficientOutside := ?_
      inputCells := ?_
      coefficientCells := ?_ }
    base := work
    inputBase := input
    stride := 1
    pointer := ptr
    descriptor := ptr+1
    pointerLower := ?_
    descriptorLower := ?_
    descriptorUpper := ?_
    reserve := ?_
    zero := ?_
    work := ⟨le_rfl,le_rfl⟩
    input := ⟨le_rfl,selectorSpanEnd b p.depth input hb⟩
  }
  · change (46:ℤ) ≤ p.power
    exact_mod_cast (show 46 ≤ p.power by unfold leftCoef at hWorkLo; omega)
  · change (p.power:ℤ)+p.depth ≤ p.space
    simp [space]
  · change (p.space:ℤ)+p.depth ≤ p.offset
    simp [offset]
  · change (p.offset:ℤ)+p.depth ≤ p.stack
    simp [stack]
  · unfold leftCoef at hWorkLo
    omega
  · change (12:ℤ) ≤ p.temp
    exact_mod_cast (show 12 ≤ p.temp by simp [temp]; omega)
  · have hh : (work:ℤ) ≤ (work+selectorTraceSpace a b p.depth:ℕ) := by
      exact_mod_cast Nat.le_add_right work (selectorTraceSpace a b p.depth)
    exact hTemp.trans_le (hh.trans hWorkRec)
  · intro hz
    rcases hz with hz|hz
    · change (p.zero:ℤ) = p.temp at hz
      simp [zero,temp] at hz
    · exact (not_le.mpr hZero) hz.1
  · intro x hx hs
    have h₁ : p.leftCoef ≤ x := hInLo.trans hx.1
    have h₂ : x < work := hx.2.trans_le hInEnd
    rcases hs with hs|hs
    · change (x:ℤ) = p.temp at hs
      have hh : (p.leftCoef:ℤ) ≤ x := by exact_mod_cast h₁
      simp [leftCoef,temp] at hh hs
      omega
    · exact (not_le.mpr (show (x:ℤ) < work by exact_mod_cast h₂)) hs.1
  · intro i j hmem
    let x := coef+i.val*b+j.val
    have h₁ : p.leftCoef ≤ x := by dsimp [x]; omega
    have h₂ : x < work := by have hf := pairs_lt i j; dsimp [x]; omega
    have hx : c.coefficient+i.val*b+j.val = (x:ℤ) := by
      change (coef:ℤ)+i.val*b+j.val = (x:ℤ)
      simp [x]
    rw [hx] at hmem
    rcases hmem with he|he
    · change (x:ℤ) = p.temp at he
      have h' : (p.leftCoef:ℤ) ≤ x := by exact_mod_cast h₁
      simp [leftCoef,temp] at h' he
      omega
    · exact (not_le.mpr (show (x:ℤ) < work by exact_mod_cast h₂)) he.1
  · intro i hi
    have hlo : p.leftCoef ≤ i := hInLo.trans hi.1
    have hhi : i < p.power := by
      have h := hi.2
      omega
    exact beforePowerData hlo hhi
  · intro i j
    let x := coef+i.val*b+j.val
    have h₁ : p.leftCoef ≤ x := by dsimp [x]; omega
    have h₂ : x < p.power := by have ht := pairs_lt i j; dsimp [x]; omega
    have hx : c.coefficient+i.val*b+j.val = (x:ℤ) := by
      change (coef:ℤ)+i.val*b+j.val = (x:ℤ)
      simp [x]
    rw [hx]
    exact beforePowerData h₁ h₂
  · unfold leftCoef at hPtrLo
    omega
  · unfold leftCoef at hPtrLo
    omega
  · have he : ((ptr+1:ℕ):ℤ)+14 = ((ptr+15:ℕ):ℤ) := by push_cast; ring
    rw [he]
    exact (show ((ptr+15:ℕ):ℤ) ≤ p.records by exact_mod_cast hDescEnd.trans hPowerRec).trans_lt
      ((show (p.records:ℤ) ≤ p.endAddress by exact_mod_cast hchain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans_lt htop)
  · change (p.records:ℤ)+6*(1+2*(b:ℤ))*SelectorBuildTask.visitFuel a b p.depth < _
    simpa [reserve,Nat.cast_add,Nat.cast_mul] using hrecReserve
  · change (46:ℤ) ≤ p.start ∧ (p.start:ℤ) < p.power
    exact ⟨by exact_mod_cast hlow,by exact_mod_cast (show p.start < p.power by unfold leftCoef at hWorkLo; omega)⟩


theorem leftPowBound (p : SelectorTileArena) : p.rank^p.depth ≤ p.endAddress := by
  have h₁ := power_le_traceSpace p.rank p.leftWidth p.depth
  have h₂ : selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.rightWork := by simp [rightWork]
  obtain ⟨_,_,_,_,_,_,_,_,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
  omega

theorem outPowBound (p : SelectorTileArena) : p.outWidth^p.depth ≤ p.endAddress := by
  have h₁ := power_le_traceSpace p.outWidth p.rank p.depth
  have h₂ : selectorTraceSpace p.outWidth p.rank p.depth ≤ p.power := by simp [power]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
  omega

def leftPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.leftConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.rank p.leftWidth p.leftCoef p.leftInput p.leftWork p.metadata.leftPointer
    h.rank (Nat.mul_pos h.rows h.inner) (by unfold endAddress; omega) p.leftPowBound
    (by unfold endAddress; omega) (by omega) ?_ ?_ (by rfl) ?_ ?_ ?_
  · exact h₇
  · change p.rightWork ≤ p.power
    omega
  · change p.rightCoef ≤ p.leftWork
    omega
  · change p.leftCoef ≤ p.metadata.start
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+15 ≤ p.power
    omega

def rightPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.rightConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.rank p.rightWidth p.rightCoef p.rightInput p.rightWork p.metadata.rightPointer
    h.rank (Nat.mul_pos h.inner h.cols) (by unfold endAddress; omega) p.leftPowBound
    (by unfold endAddress; omega) (by omega) ?_ ?_ h₂ ?_ ?_ ?_
  · change p.leftWork ≤ p.rightWork
    exact h₈
  · change p.products ≤ p.power
    omega
  · change p.outCoef ≤ p.rightWork
    omega
  · change p.leftCoef ≤ p.metadata.start+15
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+15+15 ≤ p.power
    omega

def outputPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.outputConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.outWidth p.rank p.outCoef p.products p.outputWork p.metadata.outputPointer
    (Nat.mul_pos h.rows h.cols) h.rank (by unfold endAddress; omega) p.outPowBound
    (by unfold endAddress; omega) (by omega) (by rfl) (by rfl) (by omega) ?_ ?_ ?_
  · change p.metadata.start ≤ p.outputWork
    omega
  · change p.leftCoef ≤ p.metadata.start+36
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+36+15 ≤ p.power
    omega

/-- The arithmetic arena satisfies the cross-phase memory requirements. -/
def layout {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    SelectorRectangularTileLayout (p.leftPhase h) (p.rightPhase h) (p.outputPhase h) := by
  let pL := p.leftPhase h
  let pR := p.rightPhase h
  have hlow := h.low
  have htop := h.top
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRecTop : (p.records:ℤ) < (2:ℤ)^(w-1) :=
    (show (p.records:ℤ) ≤ p.endAddress by exact_mod_cast h₁₆).trans_lt htop
  have hMeta : p.leftInput = p.metadata.start+51 := rfl
  have hZero : p.zero < p.leftCoef := by simp [zero,leftCoef]
  have hTemp : p.temp < p.leftCoef := by simp [temp,leftCoef]
  have hOutL : pL.outputStart+p.rank^p.depth = p.rightWork :=
    outputEnd p.rank p.leftWidth p.depth p.leftWork
  have hOutR : pR.outputStart+p.rank^p.depth = p.products :=
    outputEnd p.rank p.rightWidth p.depth p.rightWork
  have hOutL' : p.leftWork ≤ pL.outputStart := Nat.le_add_right _ _
  have hOutR' : p.rightWork ≤ pR.outputStart := Nat.le_add_right _ _
  have hSharedLo : 46 ≤ p.leftCoef := by omega
  have hSharedStack : (p.leftWork:ℤ) ≤ p.stack := by exact_mod_cast (show p.leftWork ≤ p.stack by omega)
  have hSharedTables : (p.leftWork:ℤ) ≤ p.power := by exact_mod_cast (show p.leftWork ≤ p.power by omega)
  have hSharedZero : (p.zero:ℤ) < p.leftCoef := by exact_mod_cast hZero
  have hSharedTemp : (p.temp:ℤ) < p.leftCoef := by exact_mod_cast hTemp
  have hLeftStatic : SelectorTileProtectedInterval pL p.leftCoef p.leftWork :=
    ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,Or.inl hSharedTemp,Or.inl (by rfl)⟩
  have hRightStatic : SelectorTileProtectedInterval pR p.leftCoef p.leftWork :=
    ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,Or.inl hSharedTemp,Or.inl h₈⟩
  have hRightPtr : p.leftCoef ≤ pR.pointer ∧ pR.pointer < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+15 ∧ p.metadata.start+15 < p.leftWork
    omega
  have hOutputPtr : p.leftCoef ≤ (p.outputPhase h).pointer ∧ (p.outputPhase h).pointer < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+36 ∧ p.metadata.start+36 < p.leftWork
    omega
  have hProdStatic (j : ℕ) (hj : j < 6) :
      p.leftCoef ≤ p.metadata.products+j ∧ p.metadata.products+j < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+30+j ∧ p.metadata.start+30+j < p.leftWork
    omega
  refine {
    staticLow := p.leftCoef
    staticHigh := p.leftWork
    productDesc := p.metadata.products
    productArray := p.products
    sameDepth := rfl
    leftProtects := ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,
      Or.inl hSharedTemp,Or.inl (by rfl)⟩
    rightProtects := ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,
      Or.inl hSharedTemp,Or.inl h₈⟩
    leftRankProtected := ⟨?_,?_,?_,?_,?_,?_⟩
    rightStatic := ⟨?_,?_⟩
    rightPointer := hLeftStatic.protect hRightPtr.1 hRightPtr.2
    outputStatic := ⟨?_,?_⟩
    outputPointerLeft := hLeftStatic.protect hOutputPtr.1 hOutputPtr.2
    outputPointerRight := hRightStatic.protect hOutputPtr.1 hOutputPtr.2
    outputPointerAway := Or.inl (by omega)
    rightInput := ?_
    productDescLeft := fun j hj => hLeftStatic.protect (hProdStatic j hj).1 (hProdStatic j hj).2
    productDescRight := fun j hj => hRightStatic.protect (hProdStatic j hj).1 (hProdStatic j hj).2
    productApartStatic := Or.inl (by omega)
    outputInputLow := rfl
    outputInputHigh := rfl
    productGeometry := ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  }
  · change 46 ≤ pL.outputStart
    exact hSharedLo.trans (by omega)
  · change ((pL.outputStart+p.rank^p.depth:ℕ):ℤ) ≤ p.stack
    rw [hOutL]
    exact_mod_cast (show p.rightWork ≤ p.stack by omega)
  · left
    change ((pL.outputStart+p.rank^p.depth:ℕ):ℤ) ≤ p.power
    rw [hOutL]
    exact_mod_cast (show p.rightWork ≤ p.power by omega)
  · left
    change (p.zero:ℤ) < pL.outputStart
    exact_mod_cast (show p.zero < pL.outputStart by omega)
  · left
    change (p.temp:ℤ) < pL.outputStart
    exact_mod_cast (show p.temp < pL.outputStart by omega)
  · exact Or.inl hOutL.le
  · change p.leftCoef ≤ p.metadata.start+16 ∧ p.metadata.start+16+14 ≤ p.leftWork
    omega
  · intro i j
    have h := pairs_lt i j
    have h' : p.rightCoef+i.val*p.rightWidth+j.val < p.outCoef := by
      unfold outCoef
      omega
    change (p.leftCoef:ℤ) ≤ (p.rightCoef:ℤ)+i.val*p.rightWidth+j.val ∧
      (p.rightCoef:ℤ)+i.val*p.rightWidth+j.val < p.leftWork
    exact ⟨by exact_mod_cast (show p.leftCoef ≤ p.rightCoef+i.val*p.rightWidth+j.val by omega),
      by exact_mod_cast (show p.rightCoef+i.val*p.rightWidth+j.val < p.leftWork by omega)⟩
  · change p.leftCoef ≤ p.metadata.start+37 ∧ p.metadata.start+37+14 ≤ p.leftWork
    omega
  · intro i j
    have h := pairs_lt i j
    have h' : p.outCoef+i.val*p.rank+j.val < p.metadata.start := by
      change p.outCoef+i.val*p.rank+j.val < p.outCoef+p.outWidth*p.rank
      omega
    change (p.leftCoef:ℤ) ≤ (p.outCoef:ℤ)+i.val*p.rank+j.val ∧
      (p.outCoef:ℤ)+i.val*p.rank+j.val < p.leftWork
    exact ⟨by exact_mod_cast (show p.leftCoef ≤ p.outCoef+i.val*p.rank+j.val by omega),
      by exact_mod_cast (show p.outCoef+i.val*p.rank+j.val < p.leftWork by omega)⟩
  · intro x hx
    change p.rightInput ≤ x ∧ x < p.leftWork at hx
    omega
  · change 8 ≤ p.metadata.start+30
    omega
  · change 8 ≤ pL.outputStart
    omega
  · change 8 ≤ pR.outputStart
    omega
  · omega
  · have h : (pL.outputStart:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show pL.outputStart+p.rank^p.depth ≤ p.records by rw [hOutL]; omega)
    exact h.trans_lt hRecTop
  · have h : (pR.outputStart:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show pR.outputStart+p.rank^p.depth ≤ p.records by rw [hOutR]; omega)
    exact h.trans_lt hRecTop
  · have h : (p.products:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show p.outputWork ≤ p.records by omega)
    exact h.trans_lt hRecTop
  · exact Or.inl (hOutL.trans_le h₉)
  · exact Or.inl hOutR.le

def leftHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.leftConfig h).descriptorWithPointer p.metadata.leftPointer p.leftWork p.leftInput 1

def rightHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.rightConfig h).descriptorWithPointer p.metadata.rightPointer p.rightWork p.rightInput 1

def productsHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  selectorProductDescriptorWords (p.leftPhase h).outputStart (p.rightPhase h).outputStart p.products
    (p.rank^p.depth)

def outputHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.outputConfig h).descriptorWithPointer p.metadata.outputPointer p.outputWork p.products 1

def packedMetadata {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  p.leftHeader h ++ p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h

theorem packedMetadata_length {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    (p.packedMetadata h).length = 51 := by
  simp [packedMetadata,leftHeader,rightHeader,productsHeader,outputHeader]

theorem packedMetadata_split {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (m : ℤ → BitVec w)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h)) :
    SelectorMetadataLoaded m p.metadata.leftPointer (p.leftHeader h) ∧
    SelectorMetadataLoaded m p.metadata.rightPointer (p.rightHeader h) ∧
    SelectorMetadataLoaded m p.metadata.products (p.productsHeader h) ∧
    SelectorMetadataLoaded m p.metadata.outputPointer (p.outputHeader h) := by
  obtain ⟨hl,ht⟩ := selectorMetadataLoaded_split m (p.metadata.start:ℤ) (p.leftHeader h)
    (p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h) hload
  have hRight : SelectorMetadataLoaded m p.metadata.rightPointer
      (p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h) := by
    simpa [leftHeader,SelectorTileMetadataLayout.rightPointer,Nat.cast_add] using ht
  obtain ⟨hr,ht'⟩ := selectorMetadataLoaded_split m (p.metadata.rightPointer:ℤ) (p.rightHeader h)
    (p.productsHeader h ++ p.outputHeader h) hRight
  have hProduct : SelectorMetadataLoaded m p.metadata.products
      (p.productsHeader h ++ p.outputHeader h) := by
    simpa [rightHeader,SelectorTileMetadataLayout.products,SelectorTileMetadataLayout.rightPointer,
      Nat.cast_add,add_assoc] using ht'
  obtain ⟨hp,ho⟩ := selectorMetadataLoaded_split m (p.metadata.products:ℤ) (p.productsHeader h)
    (p.outputHeader h) hProduct
  refine ⟨hl,hr,hp,?_⟩
  simpa [productsHeader,SelectorTileMetadataLayout.products,SelectorTileMetadataLayout.outputPointer,
    Nat.cast_add,add_assoc] using ho

/-- Initial tile state needs only the packed descriptor words and coefficient
data. The handoff invariant is obtained from the arena geometry. -/
theorem staticReady_of_packed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (m : ℤ → BitVec w)
    (weightL : Fin p.rank → Fin p.leftWidth → ℤ)
    (weightR : Fin p.rank → Fin p.rightWidth → ℤ)
    (weightO : Fin p.outWidth → Fin p.rank → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ i j, m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (weightL i j))
    (hcoefR : ∀ i j, m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (weightR i j))
    (hcoefO : ∀ i j, m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (weightO i j)) :
    (p.leftPhase h).StaticReady weightL m ∧ (p.rightPhase h).StaticReady weightR m ∧
    (p.outputPhase h).StaticReady weightO m ∧
    SelectorMetadataLoaded m (p.layout h).productDesc
      (selectorProductDescriptorWords (p.leftPhase h).outputStart (p.rightPhase h).outputStart
        (p.layout h).productArray (p.rank^(p.leftConfig h).depth)) := by
  obtain ⟨hl,hr,hp,ho⟩ := p.packedMetadata_split h m hload
  exact ⟨selectorTileStaticReady_of_metadata _ weightL m rfl hl hcoefL,
    selectorTileStaticReady_of_metadata _ weightR m rfl hr hcoefR,
    selectorTileStaticReady_of_metadata _ weightO m rfl ho hcoefO,hp⟩











/-- Launch one tile using the concrete arena and packed metadata. -/
theorem run {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (f : RectangularBilinearFormula ℤ (Fin p.rows) (Fin p.inner) (Fin p.cols) (Fin p.rank))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth), m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) =
      BitVec.ofInt w (f.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth), m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) =
      BitVec.ofInt w (f.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank), m ((p.outCoef:ℤ)+i.val*p.rank+j.val) =
      BitVec.ofInt w (f.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m) :
    let weightL := fun t j => f.leftWeight t (finProdFinEquiv.symm j)
    let weightR := fun t j => f.rightWeight t (finProdFinEquiv.symm j)
    let weightO := fun j t => f.outputWeight (finProdFinEquiv.symm j) t
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR rfl p.products
    let dispatch : SelectorTileDispatch :=
      ⟨p.metadata.leftPointer,p.metadata.rightPointer,p.metadata.products,p.metadata.outputPointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel weightL+pR.fuel weightR+(10*p.rank^p.depth+9)+pO.fuel weightO
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+906) next ∧
      pO.OutputReady weightO inputO next ∧
      ∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < p.products ∨ p.products+p.rank^p.depth ≤ x) → next x = m x := by
  obtain ⟨hl,hr,ho,hprod⟩ := p.staticReady_of_packed h m
    (fun i j => f.leftWeight i (finProdFinEquiv.symm j))
    (fun i j => f.rightWeight i (finProdFinEquiv.symm j))
    (fun i j => f.outputWeight (finProdFinEquiv.symm i) j) hload hcoefL hcoefR hcoefO
  obtain ⟨next,hrun,hOutput,hFrame,_⟩ :=
    selectorRectangularTileCore_layout_continue (p.leftPhase h) (p.rightPhase h) (p.outputPhase h)
      (p.layout h) f inputL inputR before after m t hl hinL hr hinR ho hprod
  exact ⟨next,hrun,hOutput,hFrame⟩

end SelectorTileArena
end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! Read a packed list of requested entries from one scaled rectangular tile. -/

namespace APSPResearch

open EndStatement

/-- The caller block contains input cursor, output cursor, negative length,
unit, jump flag, one reserved word, and the six-word division descriptor.
The loop sets the source field of that descriptor from each request. -/
def selectorTileBatchRead (entry : ℕ) (state : ℤ) : List Instr :=
  [.bltz (state+2) (entry+2), .bltz (state+4) (entry+52), .load (state+6) state] ++
  selectorTileDecode (entry+3) (state+6) ++
  [.store (state+1) 0, .add state state (state+3),
   .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3),
   .bltz (state+4) entry]

@[simp] theorem selectorTileBatchRead_length (entry : ℕ) (state : ℤ) :
    (selectorTileBatchRead entry state).length = 52 := rfl

structure SelectorTileBatchReadDivisor (w : ℕ) where
  table : ℤ
  divisor : ℕ
  bits : ℕ
  word : 0 < w
  divisorPos : 0 < divisor
  tableLower : 10 ≤ table
  tableUpper : table+bits < (2 : ℤ)^(w-1)
  bitsFit : (bits : ℤ) ≤ (2 : ℤ)^(w-1)
  tableFit : ∀ e ∈ wordDivisionTable divisor bits, (e : ℤ) < (2 : ℤ)^(w-1)

namespace SelectorTileBatchReadDivisor

def Protected {w : ℕ} (d : SelectorTileBatchReadDivisor w) (x : ℤ) : Prop :=
  10 ≤ x ∧ (x < d.table ∨ d.table+d.bits ≤ x)

structure Ready {w : ℕ} (d : SelectorTileBatchReadDivisor w)
    (state : ℤ) (m : ℤ → BitVec w) : Prop where
  divisor : m (state+7) = BitVec.ofInt w d.divisor
  bits : m (state+8) = BitVec.ofInt w (-(d.bits : ℤ))
  unit : m (state+9) = 1
  table : m (state+10) = BitVec.ofInt w (d.table+d.bits-1)
  jump : (m (state+11)).toInt < 0

end SelectorTileBatchReadDivisor

private theorem tileBatchUpdate {w : ℕ} (m : ℤ → BitVec w) (x : ℤ) (v : BitVec w) :
    (fun a => if a = x then v else m a) = Function.update m x v := by
  funext z
  rw [Function.update_apply]

private def tileBatchAdvance {w : ℕ} (m : ℤ → BitVec w) (state out : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update (Function.update m out (m 0))
    state (m state + 1)) (state+1) (m (state+1)+1)) (state+2) (m (state+2)+1)

private theorem selectorTileBatchRead_lookup (before after : List Instr) (state : ℤ)
    (i : ℕ) (hi : i < 52) :
    (before ++ selectorTileBatchRead before.length state ++ after).getD (before.length+i) .reject =
      (selectorTileBatchRead before.length state).getD i .reject := by
  simp only [List.getD,List.append_assoc,List.getElem?_append_right (by omega :
    before.length ≤ before.length+i),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hi)]

private theorem selectorTileBatchRead_stop {w : ℕ} (before after : List Instr) (state : ℤ)
    (m : ℤ → BitVec w) (t : ℕ) (hcount : 0 ≤ (m (state+2)).toInt)
    (hjump : (m (state+4)).toInt < 0) :
    let P := before ++ selectorTileBatchRead before.length state ++ after
    exec P (t+2) before.length m = exec P t (before.length+52) m := by
  dsimp only
  have h₀ := selectorTileBatchRead_lookup before after state 0 (by decide)
  have h₁ := selectorTileBatchRead_lookup before after state 1 (by decide)
  change (before ++ selectorTileBatchRead before.length state ++ after).getD before.length .reject =
    .bltz (state+2) (before.length+2) at h₀
  change (before ++ selectorTileBatchRead before.length state ++ after).getD (before.length+1) .reject =
    .bltz (state+4) (before.length+52) at h₁
  rw [show t+2 = t+1+1 by omega, exec, h₀]
  simp only [if_neg (not_lt.mpr hcount)]
  rw [exec,h₁]
  simp only [if_pos hjump]

set_option maxHeartbeats 800000 in
private theorem selectorTileBatchRead_step {w : ℕ} (before after : List Instr)
    (d : SelectorTileBatchReadDivisor w) (state request output source x y : ℤ)
    (m : ℤ → BitVec w) (t : ℕ)
    (hstate : 10 ≤ state)
    (hstateFrame : ∀ z, state ≤ z → z < state+12 → d.Protected z)
    (houtside : state+12 ≤ output) (hsource : 10 ≤ source) (hsrcNe : source ≠ state+6)
    (hsourceWord : source < (2 : ℤ)^(w-1))
    (hrequest : (m state).toInt = request) (hout : (m (state+1)).toInt = output)
    (hreqVal : m request = BitVec.ofInt w source) (hsrcVal : m source = BitVec.ofInt w x)
    (hunit : m (state+3) = 1) (hcount : (m (state+2)).toInt < 0)
    (hjump : (m (state+4)).toInt < 0) (hd : d.Ready state m)
    (hdiv : x = (d.divisor : ℤ)*y) (hy : y.natAbs < 2^d.bits)
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorTileBatchRead before.length state ++ after
    ∃ next, exec P (t+(16*d.bits+31)) before.length m = exec P t before.length next ∧
      (next output).toInt = y ∧
      next state = m state+1 ∧ next (state+1) = m (state+1)+1 ∧
      next (state+2) = m (state+2)+1 ∧
      (∀ z, (z < 0 ∨ d.Protected z) → z ≠ output → z ≠ state → z ≠ state+1 →
        z ≠ state+2 → z ≠ state+6 → next z = m z) := by
  let e := before.length
  let preDecode := before ++ [.bltz (state+2) (e+2), .bltz (state+4) (e+52), .load (state+6) state]
  let postDecode := [.store (state+1) 0, .add state state (state+3),
    .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3), .bltz (state+4) e] ++ after
  let P := before ++ selectorTileBatchRead e state ++ after
  let m' := Function.update m (state+6) (m request)
  have hpref : preDecode.length = e+3 := by simp [preDecode,e]
  have hP : preDecode ++ selectorTileDecode preDecode.length (state+6) ++ postDecode = P := by
    simp [preDecode,postDecode,P,selectorTileBatchRead,e,List.append_assoc]
  have e0 := selectorTileBatchRead_lookup before after state 0 (by decide)
  have e2 := selectorTileBatchRead_lookup before after state 2 (by decide)
  change P.getD e .reject = .bltz (state+2) (e+2) at e0
  change P.getD (e+2) .reject = .load (state+6) state at e2
  have hstart : exec P (t+(16*d.bits+31)) e m = exec P (t+5+(16*d.bits+24)) preDecode.length m' := by
    rw [show t+(16*d.bits+31) = t+5+(16*d.bits+24)+1+1 by omega]
    rw [exec,e0]
    simp only [if_pos hcount]
    rw [exec,e2]
    simp only [hrequest,tileBatchUpdate]
    rw [hpref]
  have hread (z : ℤ) (hz : z ≠ state+6) : m' z = m z := Function.update_of_ne hz ..
  obtain ⟨mid, hmid, hval, hframe⟩ :=
    selectorTileDecode_continue_frame preDecode postDecode m' (state+6) source d.table x y d.divisor d.bits (t+5)
      d.word (by omega) (by simp [m',hreqVal]) hsource hsourceWord ((hread _ hsrcNe).trans hsrcVal)
      (by simpa [m',show state+6+1 = state+7 by omega,show state+7 ≠ state+6 by omega] using hd.divisor)
      (by simpa [m',show state+6+2 = state+8 by omega,show state+8 ≠ state+6 by omega] using hd.bits)
      (by simpa [m',show state+6+3 = state+9 by omega,show state+9 ≠ state+6 by omega] using hd.unit)
      (by simpa [m',show state+6+4 = state+10 by omega,show state+10 ≠ state+6 by omega] using hd.table)
      (by simpa [m',show state+6+5 = state+11 by omega,show state+11 ≠ state+6 by omega] using hd.jump)
      hdiv d.divisorPos hy d.bitsFit d.tableLower d.tableUpper hx d.tableFit
  rw [hP,hpref,show e+3+44 = e+47 by omega] at hmid
  have hsame (z : ℤ) (hz : z < 0 ∨ d.Protected z) (hne : z ≠ state+6) : mid z = m z := by
    have hbound : z < 0 ∨ 10 ≤ z := hz.imp id And.left
    have htable : z < d.table ∨ d.table+d.bits ≤ z := by
      rcases hz with hneg | hp
      · exact Or.inl (by have := d.tableLower; omega)
      · exact hp.2
    exact (hframe z hbound htable).trans (hread z hne)
  have hregs (k : ℤ) (hk0 : 0 ≤ k) (hk5 : k ≤ 4) : mid (state+k) = m (state+k) :=
    hsame _ (Or.inr (hstateFrame _ (by omega) (by omega))) (by omega)
  have hptr : (mid (state+1)).toInt = output := by rw [hregs 1 (by decide) (by decide),hout]
  have hu : mid (state+3) = 1 := by rw [hregs 3 (by decide) (by decide),hunit]
  have hj : (mid (state+4)).toInt < 0 := by rw [hregs 4 (by decide) (by decide)]; exact hjump
  have lookup (i : ℕ) (hi : i < 52) :
      P.getD (e+i) .reject = (selectorTileBatchRead e state).getD i .reject :=
    selectorTileBatchRead_lookup before after state i hi
  have e47 := lookup 47 (by decide)
  have e48 := lookup 48 (by decide)
  have e49 := lookup 49 (by decide)
  have e50 := lookup 50 (by decide)
  have e51 := lookup 51 (by decide)
  change P.getD (e+47) .reject = .store (state+1) 0 at e47
  change P.getD (e+48) .reject = .add state state (state+3) at e48
  change P.getD (e+49) .reject = .add (state+1) (state+1) (state+3) at e49
  change P.getD (e+50) .reject = .add (state+2) (state+2) (state+3) at e50
  change P.getD (e+51) .reject = .bltz (state+4) e at e51
  let next := tileBatchAdvance mid state output
  have hend : exec P (t+5) (e+47) mid = exec P t e next := by
    have sep (a : ℤ) (ha : a ≤ 4) : state+a ≠ output := by omega
    have sep' : state ≠ output := by omega
    have neq (a b : ℤ) (h : a ≠ b) : state+a ≠ state+b := by omega
    change exec P (t+4+1) (e+47) mid = _
    rw [exec,show P.getD (e+47) .reject = .store (state+1) 0 from e47]
    simp only [hptr,tileBatchUpdate]
    change exec P (t+3+1) (e+48) _ = _
    rw [exec,show P.getD (e+48) .reject = .add state state (state+3) from e48]
    simp only [tileBatchUpdate,Function.update_of_ne sep',Function.update_of_ne (sep 3 (by decide)),hu]
    change exec P (t+2+1) (e+49) _ = _
    rw [exec,show P.getD (e+49) .reject = .add (state+1) (state+1) (state+3) from e49]
    simp only [tileBatchUpdate,Function.update_of_ne (show state+1 ≠ state by omega),
      Function.update_of_ne (show state+3 ≠ state by omega),Function.update_of_ne (sep 1 (by decide)),
      Function.update_of_ne (sep 3 (by decide)),hu]
    change exec P (t+1+1) (e+50) _ = _
    rw [exec,show P.getD (e+50) .reject = .add (state+2) (state+2) (state+3) from e50]
    simp only [tileBatchUpdate,Function.update_of_ne (neq 2 1 (by decide)),
      Function.update_of_ne (neq 3 1 (by decide)),Function.update_of_ne (show state+2 ≠ state by omega),
      Function.update_of_ne (show state+3 ≠ state by omega),Function.update_of_ne (sep 2 (by decide)),
      Function.update_of_ne (sep 3 (by decide)),hu]
    rw [exec,show P.getD (e+51) .reject = .bltz (state+4) e from e51]
    simp only [Function.update_of_ne (neq 4 2 (by decide)),Function.update_of_ne (neq 4 1 (by decide)),
      Function.update_of_ne (show state+4 ≠ state by omega),
      Function.update_of_ne (sep 4 (by decide)),hj,ite_true]
    rfl
  rw [hpref] at hstart
  refine ⟨next,hstart.trans (hmid.trans hend),?_,?_,?_,?_,?_⟩
  · simpa [next,tileBatchAdvance,show output ≠ state by omega,show output ≠ state+1 by omega,
      show output ≠ state+2 by omega] using hval
  · simp [next,tileBatchAdvance,show state ≠ state+1 by omega, show state ≠ state+2 by omega,
      show mid state = m state by simpa using hregs 0 (by decide) (by decide)]
  · simp [next,tileBatchAdvance,show state+1 ≠ state+2 by omega,hregs 1 (by decide) (by decide)]
  · simp [next,tileBatchAdvance,hregs 2 (by decide) (by decide)]
  · intro z hz ho h0 h1 h2 h6
    simpa [next,tileBatchAdvance,ho,h0,h1,h2] using hsame z hz h6


/-- Prepared request table with immutable source addresses and scaled values. -/
structure SelectorTileBatch {w : ℕ} (d : SelectorTileBatchReadDivisor w) where
  state : ℤ
  requests : ℤ
  results : ℤ
  count : ℕ
  source : ℕ → ℤ
  value : ℕ → ℤ
  stateLower : 10 ≤ state
  stateFrame : ∀ z, state ≤ z → z < state+12 → d.Protected z
  requestLower : state+12 ≤ requests
  resultLower : requests+count ≤ results
  addressUpper : results+count < (2 : ℤ)^(w-1)
  requestFrame : ∀ j : ℕ, j < count → d.Protected (requests+j)
  resultFrame : ∀ j : ℕ, j < count → d.Protected (results+j)
  sourceFrame : ∀ j : ℕ, j < count → d.Protected (source j)
  sourceOutsideState : ∀ j : ℕ, j < count → source j < state ∨ state+12 ≤ source j
  sourceOutsideResults : ∀ j : ℕ, j < count → source j < results ∨ results+count ≤ source j
  sourceWord : ∀ j : ℕ, j < count → source j < (2 : ℤ)^(w-1)
  valueBits : ∀ j : ℕ, j < count → (value j).natAbs < 2^d.bits
  scaledWord : ∀ j : ℕ, j < count →
    (((d.divisor : ℤ)*value j).natAbs : ℤ) < (2 : ℤ)^(w-1)

namespace SelectorTileBatch

structure Ready {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) (done : ℕ) : Prop where
  reqPtr : m b.state = BitVec.ofInt w (b.requests+done)
  outPtr : m (b.state+1) = BitVec.ofInt w (b.results+done)
  counter : m (b.state+2) = BitVec.ofInt w ((done : ℤ)-b.count)
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m
  request : ∀ j : ℕ, j < b.count → m (b.requests+j) = BitVec.ofInt w (b.source j)
  scaled : ∀ j : ℕ, j < b.count → m (b.source j) = BitVec.ofInt w ((d.divisor : ℤ)*b.value j)
  output : ∀ j : ℕ, j < done → (m (b.results+j)).toInt = b.value j

end SelectorTileBatch


private theorem SelectorTileBatch.step {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr)
    (m : ℤ → BitVec w) (j t : ℕ) (hj : j < b.count) (h : b.Ready m j) :
    let P := before ++ selectorTileBatchRead before.length b.state ++ after
    ∃ next, exec P (t+(16*d.bits+31)) before.length m = exec P t before.length next ∧
      b.Ready next (j+1) ∧
      (∀ z, (z < 0 ∨ d.Protected z) → z ≠ b.results+j → z ≠ b.state → z ≠ b.state+1 →
        z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
  have hreq : (m b.state).toInt = b.requests+j := by
    rw [h.reqPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hout : (m (b.state+1)).toInt = b.results+j := by
    rw [h.outPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hcount : (m (b.state+2)).toInt < 0 := by
    rw [h.counter,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hsource := b.sourceOutsideState j hj
  have ho := b.resultLower
  have hr := b.requestLower
  obtain ⟨next,he,hval,hreqNext,houtNext,hcNext,hframe⟩ :=
    selectorTileBatchRead_step before after d b.state (b.requests+j) (b.results+j)
      (b.source j) ((d.divisor : ℤ)*b.value j) (b.value j) m t
      b.stateLower b.stateFrame (by omega) (b.sourceFrame j hj).1 (by omega) (b.sourceWord j hj)
      hreq hout (h.request j hj) (h.scaled j hj) h.unit hcount h.jump h.division
      rfl (b.valueBits j hj) (b.scaledWord j hj)
  have hreg (a : ℤ) (h₀ : 3 ≤ a) (h₁₁ : a ≤ 11) (hne : a ≠ 6) :
      next (b.state+a) = m (b.state+a) :=
    hframe _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hstep (z : ℤ) :
      BitVec.ofInt w z + 1 = BitVec.ofInt w (z+1) :=
    (BitVec.ofInt_add z 1).symm
  refine ⟨next,he,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hframe⟩
  · rw [hreqNext,h.reqPtr,hstep]
    congr 1
    omega
  · rw [houtNext,h.outPtr,hstep]
    congr 1
    omega
  · rw [hcNext,h.counter,hstep]
    congr 1
    omega
  · rw [hreg 3 (by decide) (by decide) (by decide),h.unit]
  · rw [hreg 4 (by decide) (by decide) (by decide)]
    exact h.jump
  · exact ⟨(hreg 7 (by decide) (by decide) (by decide)).trans h.division.divisor,
      (hreg 8 (by decide) (by decide) (by decide)).trans h.division.bits,
      (hreg 9 (by decide) (by decide) (by decide)).trans h.division.unit,
      (hreg 10 (by decide) (by decide) (by decide)).trans h.division.table,
      by rw [hreg 11 (by decide) (by decide) (by decide)]; exact h.division.jump⟩
  · intro k hk
    rw [hframe _ (Or.inr (b.requestFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.request k hk
  · intro k hk
    have hs := b.sourceOutsideState k hk
    have ht := b.sourceOutsideResults k hk
    rw [hframe _ (Or.inr (b.sourceFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.scaled k hk
  · intro k hk
    by_cases heq : k = j
    · subst k
      exact hval
    · rw [hframe _ (Or.inr (b.resultFrame k (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.output k (by omega)


/-- The actual fixed loop decodes each selected output exactly, with one division
and one write per request and no repeated multiplication work. -/
theorem SelectorTileBatch.continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ready : b.Ready m 0) :
    let P := before ++ selectorTileBatchRead before.length b.state ++ after
    ∃ next,
      exec P (t+(16*d.bits+31)*b.count+2) before.length m =
        exec P t (before.length+52) next ∧ b.Ready next b.count ∧
      (∀ z, (z < 0 ∨ d.Protected z) → (z < b.results ∨ b.results+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  let P := before ++ selectorTileBatchRead before.length b.state ++ after
  let cost := 16*d.bits+31
  have run (remaining j : ℕ) (hcount : j+remaining = b.count) (m : ℤ → BitVec w)
      (hready : b.Ready m j) :
      ∃ next, exec P (t+cost*remaining+2) before.length m = exec P t (before.length+52) next ∧
        b.Ready next b.count ∧
        (∀ z, (z < 0 ∨ d.Protected z) → (z < b.results ∨ b.results+b.count ≤ z) →
          z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
    induction remaining generalizing j m with
    | zero =>
      have hj : j = b.count := by omega
      subst j
      have hcounter : 0 ≤ (m (b.state+2)).toInt := by simp [hready.counter]
      refine ⟨m,?_,hready,fun _ _ _ _ _ _ _ => rfl⟩
      simpa [P] using selectorTileBatchRead_stop before after b.state m t hcounter hready.jump
    | succ remaining ih =>
      obtain ⟨mid,he,hm,hstep⟩ := b.step before after m j (t+cost*remaining+2) (by omega) hready
      obtain ⟨next,hend,hnext,hframe⟩ := ih (j+1) (by omega) mid hm
      refine ⟨next,?_,hnext,?_⟩
      · rw [show t+cost*(remaining+1)+2 = t+cost*remaining+2+cost by rw [Nat.mul_succ]; omega]
        exact he.trans hend
      · intro z hz hout h₀ h₁ h₂ h₆
        exact (hframe z hz hout h₀ h₁ h₂ h₆).trans (hstep z hz (by omega) h₀ h₁ h₂ h₆)
  exact run b.count 0 (by omega) m ready

/-- Single tile-core launch followed by the packed selected-output scan. -/
def selectorRectangularTileBatchRead (entry : ℕ) (dispatch : SelectorTileDispatch)
    (state : ℤ) : List Instr :=
  selectorRectangularTileCore entry dispatch ++ selectorTileBatchRead (entry+906) state

@[simp] theorem selectorRectangularTileBatchRead_length
    (entry : ℕ) (dispatch : SelectorTileDispatch) (state : ℤ) :
    (selectorRectangularTileBatchRead entry dispatch state).length = 958 := by
  simp [selectorRectangularTileBatchRead]



end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true
namespace APSPResearch

open EndStatement

/-- Immutable metadata needed by a batch, with its cursors still at zero. -/
structure SelectorTileBatch.Prepared {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) : Prop where
  reqPtr : m b.state = BitVec.ofInt w b.requests
  outPtr : m (b.state+1) = BitVec.ofInt w b.results
  counter : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ))
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m
  request : ∀ j : ℕ, j < b.count → m (b.requests+j) = BitVec.ofInt w (b.source j)










end APSPResearch

end
end

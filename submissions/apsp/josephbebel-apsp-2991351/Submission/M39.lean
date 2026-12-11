import Mathlib.Data.Nat.Bitwise
import Submission.M30
import Submission.M31
import Submission.M32
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorArenaMetadataRuntime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Trace geometry needs both radix powers and the work span. Computing the
three values together takes one pass through the runtime depth. -/
def selectorArenaShapeRound : Stmt :=
  .set 4 (v 4 *' v 1) ;;
  .set 5 (v 5 *' v 2) ;;
  .set 6 (v 2 *' v 6 +' v 4)

def selectorArenaShapeBody : Stmt :=
  .set 4 (k 1) ;;
  .set 5 (k 1) ;;
  .set 6 (k 1) ;;
  .for 7 (v 0) selectorArenaShapeRound ;;
  .store (v 3) (v 4) ;;
  .store (v 3 +' k 1) (v 5) ;;
  .store (v 3 +' k 2) (v 6) ;;
  .set 0 (k 0)

def selectorArenaShapeTime (n : ℕ) := 35*n+60

private theorem selectorArenaTraceSpace_mono (a b : ℕ) (hb : 0 < b) :
    Monotone (selectorTraceSpace a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [selectorTraceSpace]
  exact (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 700000 in
theorem selectorArenaShape_meets {lim : Limits} {P : Program}
    {d entry n a b dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorArenaShapeBody)
    (ha : 0 < a) (hb : 0 < b)
    (hN : (n : ℤ) ≤ lim.word) (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hPowA : ((a^n : ℕ) : ℤ) ≤ lim.word) (hPowB : ((b^n : ℕ) : ℤ) ≤ lim.word)
    (hTrace : (selectorTraceSpace a b n : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [n,a,b,dst] μ (selectorArenaShapeTime n) fun _ out =>
      out dst = ((a^n : ℕ) : ℤ) ∧ out (dst+1) = ((b^n : ℕ) : ℤ) ∧
      out (dst+2) = (selectorTraceSpace a b n : ℤ) ∧ SameOutside μ out dst 3 := by
  apply Meets.of_body hentry
  let args : List ℤ := [n,a,b,dst]
  let S (j : ℕ) : State := ⟨frame (args ++ ([a^j,b^j,selectorTraceSpace a b j,j] : List ℤ)),μ⟩
  let Inv (j : ℕ) (σ : State) : Prop := σ = S j
  have hOne : 1 ≤ lim.word := by omega
  have bounds (j : ℕ) (hj : j ≤ n) :
      ((a^j : ℕ) : ℤ) ≤ lim.word ∧ ((b^j : ℕ) : ℤ) ≤ lim.word ∧
        (selectorTraceSpace a b j : ℤ) ≤ lim.word := by
    exact ⟨(by exact_mod_cast Nat.pow_le_pow_right ha hj : ((a^j : ℕ) : ℤ) ≤ a^n).trans hPowA,
      (by exact_mod_cast Nat.pow_le_pow_right hb hj : ((b^j : ℕ) : ℤ) ≤ b^n).trans hPowB,
      (by exact_mod_cast selectorArenaTraceSpace_mono a b hb hj :
        (selectorTraceSpace a b j : ℤ) ≤ selectorTraceSpace a b n).trans hTrace⟩
  unfold selectorArenaShapeBody selectorArenaShapeTime
  refine Ends.setToThen 1 ?_ ?_ ?_
  · refine Ends.setToThen 1 ?_ ?_ ?_
    · refine Ends.setToThen 1 ?_ ?_ ?_
      · refine Ends.pieceThen (T₁ := 35*n+6) (Ends.for (Q := Inv n) Inv n 23 ?_ ?_ ?_ ?_ hN ?_) ?_ ?_
        · simp [Inv,S,args,selectorTraceSpace,update_frame_setLocal,setLocal]
        · intro j σ hj _ h
          change σ = S j at h
          subst σ
          change Ends lim P d selectorArenaShapeRound (S j) 23 _
          have hps := bounds (j+1) (by omega)
          have hA' : (a : ℤ)^j*a ≤ lim.word := by rw [← pow_succ]; exact_mod_cast hps.1
          have hB' : (b : ℤ)^j*b ≤ lim.word := by rw [← pow_succ]; exact_mod_cast hps.2.1
          have hNonA : 0 ≤ (a : ℤ)^j*a := by positivity
          have hNonB : 0 ≤ (b : ℤ)^j*b := by positivity
          have hNonWork : 0 ≤ (b : ℤ)*selectorTraceSpace a b j := by positivity
          have hTrace' : (b : ℤ)*selectorTraceSpace a b j+((a : ℤ)^(j+1)) ≤ lim.word := by
            simpa only [selectorTraceSpace,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hps.2.2
          have hPA : 0 ≤ (a : ℤ)^(j+1) := by positivity
          unfold selectorArenaShapeRound
          change Ends lim P d _ ⟨frame (args ++ ([a^j,b^j,selectorTraceSpace a b j,j] : List ℤ)),μ⟩ 23 _
          refine Ends.setToThen (((a^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_
          · refine Ends.setToThen (((b^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_
            · refine Ends.setTo (selectorTraceSpace a b (j+1) : ℤ) ?_ ?_ ?_
              · refine ⟨?_,?_⟩
                · simp [args]
                · change _ = S (j+1)
                  simp only [S,args,update_frame_setLocal,Nat.cast_succ]
                  rfl
              · light_side [args,selectorTraceSpace,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
              · light_time
            · light_side [args,pow_succ,Nat.cast_pow]
            · light_time
          · light_side [args,pow_succ,Nat.cast_pow]
          · light_time
        · intro σ _ h
          exact h
        · intro j σ _ _ h
          change σ = S j at h
          subst σ
          light_side [S,args]
        · simp [Expr.cost]
          omega
        · intro σ h
          change σ = S n at h
          subst σ
          change Ends lim P d _ ⟨frame (args ++ ([a^n,b^n,selectorTraceSpace a b n,n] : List ℤ)),μ⟩ _ _
          refine Ends.storeToThen dst (((a^n : ℕ) : ℤ)) ?_ ?_ ?_
          · refine Ends.storeToThen (dst+1) (((b^n : ℕ) : ℤ)) ?_ ?_ ?_
            · refine Ends.storeToThen (dst+2) (selectorTraceSpace a b n : ℤ) ?_ ?_ ?_
              · refine Ends.setTo 0 ?_ (by light_side) (by light_time)
                refine ⟨?_,?_,?_,?_⟩
                · simp [Function.update_of_ne (show dst ≠ dst+1 by omega),
                    Function.update_of_ne (show dst ≠ dst+2 by omega)]
                · simp [Function.update_of_ne (show dst+1 ≠ dst+2 by omega)]
                · simp
                · intro z hz
                  unfold Outside at hz
                  simp [show z ≠ dst by omega,show z ≠ dst+1 by omega,show z ≠ dst+2 by omega]
              · light_side [args]
              · light_time
            · light_side [args]
            · light_time
          · light_side [args]
          · light_time
        · light_time
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time


/-- Store a fixed list of scalar expressions at consecutive addresses,
starting at an offset within the metadata row. -/
def selectorArenaEmit (addr : Expr) (offset : ℕ) : List Expr → Stmt
  | [] => .set 0 (k 0)
  | e::es => .store (addr +' k offset) e ;; selectorArenaEmit addr (offset+1) es

def selectorArenaEmitTime (addr : Expr) : List Expr → ℕ
  | [] => 2
  | e::es => addr.cost+e.cost+3+selectorArenaEmitTime addr es

theorem selectorArenaEmit_ends {lim : Limits} {P : Program} {d : ℕ} (loc : List ℤ)
    (addr : Expr) (base offset : ℕ) (es : List Expr) (words : List ℤ)
    (μ : ℕ → ℤ) (hLen : es.length = words.length)
    (hRoom : base+offset+es.length ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBase : ∀ mem, addr.Gives lim ⟨frame loc,mem⟩ (base : ℤ))
    (hWord : ∀ i (hi : i < es.length) mem,
      es[i].Gives lim ⟨frame loc,mem⟩ (words.get ⟨i,by omega⟩)) :
    Ends lim P d (selectorArenaEmit addr offset es) ⟨frame loc,μ⟩
      (selectorArenaEmitTime addr es) fun s =>
      Seg s.mem (base+offset) words ∧ SameOutside μ s.mem (base+offset) es.length := by
  induction es generalizing offset words μ with
  | nil =>
    cases words with
    | nil =>
      exact Ends.setTo 0 ⟨Seg.nil,SameOutside.refl⟩ (by light_side) (by light_time [selectorArenaEmitTime])
    | cons v vs => simp at hLen
  | cons e es ih =>
    cases words with
    | nil => simp at hLen
    | cons w ws =>
      have hn : es.length = ws.length := by simpa using hLen
      have he : e.Gives lim ⟨frame loc,μ⟩ w := hWord 0 (by simp) μ
      have hTail (i : ℕ) (hi : i < es.length) (mem : ℕ → ℤ) :
          es[i].Gives lim ⟨frame loc,mem⟩ (ws.get ⟨i,by omega⟩) :=
        hWord (i+1) (by simp [hi]) mem
      let mem := Function.update μ (base+offset) w
      have hRoom' : base+(offset+1)+es.length ≤ lim.space := by simp at hRoom; omega
      have hNext := ih (offset+1) ws mem hn hRoom' hTail
      simp only [selectorArenaEmit,selectorArenaEmitTime]
      refine Ends.storeToThen (base+offset) w ?_ ?_ ?_
      · refine hNext.mono (by simp [Expr.cost]; omega) ?_
        rintro out ⟨hSeg,hFrame⟩
        refine ⟨?_,?_⟩
        · intro i hi
          cases i with
          | zero =>
            have hf := hFrame (base+offset) (Or.inl (by omega))
            simpa [mem] using hf
          | succ j =>
            have hj : j < ws.length := by simpa using hi
            change out.mem (base+offset+j.succ) = ws[j]
            simpa only [Nat.add_assoc,Nat.add_comm j 1,Nat.succ_eq_add_one] using hSeg j hj
        · intro z hz
          have h₁ : Outside (base+offset) (es.length+1) z := hz
          have h₂ : Outside (base+(offset+1)) es.length z := by unfold Outside at h₁ ⊢; omega
          rw [hFrame z h₂]
          unfold mem
          apply Function.update_of_ne
          unfold Outside at h₁
          omega
      · obtain ⟨hBS,hBV⟩ := hBase μ
        have hOff : (offset : ℤ) ≤ lim.word := by simp at hRoom; omega
        have hAddr : ((base+offset : ℕ) : ℤ) ≤ lim.word := by simp at hRoom; omega
        exact ⟨by simp [Expr.Gives,Expr.Safe,Expr.val,Op.eval,abs_le,hBS,hBV,hOff]; omega,
          he,by simp at hRoom; omega⟩
      · simp [Expr.cost]
        omega


/-- Scalar arguments used by the metadata emitter. All addresses are supplied
through ordinary runtime locals, never literals specialized to one tile. -/
def SelectorTileArena.headerScalars {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  [p.metadata.start,p.temp,p.leftWork,p.leftInput,p.rightWork,p.rightInput,p.outputWork,p.products,
    p.depth,p.stack,p.space,p.offset,p.leftWidth,p.rightWidth,p.outWidth,p.rank,
    p.leftCoef,p.rightCoef,p.outCoef,p.zero,p.power,p.records,
    (p.leftPhase h).outputStart,(p.rightPhase h).outputStart,p.rank^p.depth]

private def selectorArenaTransformFields (pointer : ℕ) (base input right coef left : Expr) : List Expr :=
  [v 0 +' k pointer,v 1,base,input,k 1,v 8,v 9,v 10,v 11,right,coef,v 19,left,v 20,v 21]

def selectorArenaMetadataFields : List Expr :=
  selectorArenaTransformFields 15 (v 2) (v 3) (v 12) (v 16) (v 15) ++
  selectorArenaTransformFields 30 (v 4) (v 5) (v 13) (v 17) (v 15) ++
  [v 22,v 23,v 7,k 0 -' v 24,k 1,k 0 -' k 1] ++
  selectorArenaTransformFields 51 (v 6) (v 7) (v 15) (v 18) (v 14)

def selectorArenaMetadataBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorArenaMetadataFields

def selectorArenaMetadataTime : ℕ := selectorArenaEmitTime (v 0) selectorArenaMetadataFields

set_option maxHeartbeats 2400000 in
/-- Emit the complete 51-word arena descriptor from its runtime scalar
geometry. Coefficients, operands, and caller tables are preserved. -/
theorem selectorArenaMetadata_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[entry]? = some selectorArenaMetadataBody)
    (hRoom : p.metadata.start+51 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hScalars : ∀ x ∈ p.headerScalars h, |x| ≤ lim.word) :
    Meets lim P entry d (p.headerScalars h) μ selectorArenaMetadataTime fun _ out =>
      Seg out p.metadata.start (p.packedMetadata h) ∧ SameOutside μ out p.metadata.start 51 := by
  apply Meets.of_body hentry
  unfold selectorArenaMetadataBody selectorArenaMetadataTime
  have hword51 : (51 : ℤ) ≤ lim.word := by omega
  have hBase (mem : ℕ → ℤ) :
      (v 0).Gives lim ⟨frame (p.headerScalars h),mem⟩ p.metadata.start := by
    light_side [SelectorTileArena.headerScalars]
  have hfLen : selectorArenaMetadataFields.length = 51 := rfl
  have hlen : selectorArenaMetadataFields.length = (p.packedMetadata h).length := by
    rw [p.packedMetadata_length h,hfLen]
  have hWords (i : ℕ) (hi : i < selectorArenaMetadataFields.length) (mem : ℕ → ℤ) :
      selectorArenaMetadataFields[i].Gives lim ⟨frame (p.headerScalars h),mem⟩
        ((p.packedMetadata h).get ⟨i,by omega⟩) := by
    have hidx : i < 51 := hi
    have hw0 : |((p.metadata.start : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw1 : |((p.temp : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw2 : |((p.leftWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw3 : |((p.leftInput : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw4 : |((p.rightWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw5 : |((p.rightInput : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw6 : |((p.outputWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw7 : |((p.products : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw8 : |((p.depth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw9 : |((p.stack : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw10 : |((p.space : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw11 : |((p.offset : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw12 : |((p.leftWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw13 : |((p.rightWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw14 : |((p.outWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw15 : |((p.rank : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw16 : |((p.leftCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw17 : |((p.rightCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw18 : |((p.outCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw19 : |((p.zero : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw20 : |((p.power : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw21 : |((p.records : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw22 : |(((p.leftPhase h).outputStart : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw23 : |(((p.rightPhase h).outputStart : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw24 : |((p.rank^p.depth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hPow : (p.rank : ℤ)^p.depth ≤ lim.word := by
      exact_mod_cast (le_abs_self _).trans hw24
    refine ⟨?_,?_⟩
    · interval_cases i <;>
        light_side [selectorArenaMetadataFields,selectorArenaTransformFields,SelectorTileArena.headerScalars]
    · interval_cases i <;>
        first | rfl | simp [selectorArenaMetadataFields,selectorArenaTransformFields,SelectorTileArena.headerScalars,
          SelectorTileArena.packedMetadata,SelectorTileArena.leftHeader,SelectorTileArena.rightHeader,
          SelectorTileArena.productsHeader,SelectorTileArena.outputHeader,SelectorGeneratorConfig.descriptorWithPointer,
          SelectorGeneratorConfig.descriptor,selectorProductDescriptorWords,SelectorTileMetadataLayout.leftPointer,
          SelectorTileMetadataLayout.rightPointer,SelectorTileMetadataLayout.outputPointer] <;> try rfl
  refine (selectorArenaEmit_ends (p.headerScalars h) (v 0) p.metadata.start 0
    selectorArenaMetadataFields (p.packedMetadata h) μ hlen (by simpa only [hfLen,add_zero] using hRoom)
    hw hBase hWords).mono le_rfl ?_
  intro out ho
  simpa only [hfLen,add_zero] using ho


/-- Materialize the three trace shapes in adjacent scratch records. Inputs
are depth, rank, left/right/output widths, and the scratch base. -/
def selectorArenaShapesBody (pShape : ℕ) : Stmt :=
  .call pShape [v 0,v 1,v 2,v 5] 6 ;;
  .call pShape [v 0,v 1,v 3,v 5 +' k 3] 6 ;;
  .call pShape [v 0,v 4,v 1,v 5 +' k 6] 6 ;;
  .set 0 (k 0)

def SelectorTileArena.shapeWords (p : SelectorTileArena) : List ℤ :=
  [p.rank^p.depth,p.leftWidth^p.depth,selectorTraceSpace p.rank p.leftWidth p.depth,
    p.rank^p.depth,p.rightWidth^p.depth,selectorTraceSpace p.rank p.rightWidth p.depth,
    p.outWidth^p.depth,p.rank^p.depth,selectorTraceSpace p.outWidth p.rank p.depth]

@[simp] theorem SelectorTileArena.shapeWords_length (p : SelectorTileArena) : p.shapeWords.length = 9 := rfl

/-- The work arena sizes and radix powers are calculated from the finite
shape and runtime tensor depth in three logarithmic-length passes. -/
theorem selectorArenaShapes_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pShape scratch : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[entry]? = some (selectorArenaShapesBody pShape))
    (hshape : P[pShape]? = some selectorArenaShapeBody)
    (hScratch : scratch+9 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hN : (p.depth : ℤ) ≤ lim.word) (hRank : (p.rank : ℤ) ≤ lim.word)
    (hL : (p.leftWidth : ℤ) ≤ lim.word) (hR : (p.rightWidth : ℤ) ≤ lim.word)
    (hO : (p.outWidth : ℤ) ≤ lim.word)
    (hValues : ∀ x ∈ p.shapeWords, x ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [p.depth,p.rank,p.leftWidth,p.rightWidth,p.outWidth,scratch] μ
      (3*selectorArenaShapeTime p.depth+110) fun _ out =>
      Seg out scratch p.shapeWords ∧ SameOutside μ out scratch 9 := by
  apply Meets.of_body hentry
  unfold selectorArenaShapesBody
  have hpRank : ((p.rank^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpL : ((p.leftWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpR : ((p.rightWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpO : ((p.outWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have htL : (selectorTraceSpace p.rank p.leftWidth p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have htR : (selectorTraceSpace p.rank p.rightWidth p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have htO : (selectorTraceSpace p.outWidth p.rank p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have hl : 0 < p.leftWidth := Nat.mul_pos h.rows h.inner
  have hr : 0 < p.rightWidth := Nat.mul_pos h.inner h.cols
  have ho : 0 < p.outWidth := Nat.mul_pos h.rows h.cols
  refine Ends.callToThen (selectorArenaShape_meets (dst := scratch) hshape h.rank hl hN hRank hL hpRank hpL htL (by omega) hw)
    ?_ ?_ hdepth ?_
  · rintro _ memL ⟨haL,hbL,hsL,hfL⟩
    refine Ends.callToThen (selectorArenaShape_meets (dst := scratch+3)
      hshape h.rank hr hN hRank hR hpRank hpR htR (by omega) hw) ?_ ?_ hdepth ?_
    · rintro _ memR ⟨haR,hbR,hsR,hfR⟩
      refine Ends.callToThen (selectorArenaShape_meets (dst := scratch+6)
        hshape ho h.rank hN hO hRank hpO hpRank htO (by omega) hw) ?_ ?_ hdepth ?_
      · rintro _ out ⟨haO,hbO,hsO,hfO⟩
        refine Ends.setTo 0 ?_ (by light_side) (by light_time)
        refine ⟨?_,?_⟩
        · intro i hi
          have hFin : i < 9 := by simpa only [SelectorTileArena.shapeWords_length] using hi
          have hOL (j : ℕ) (hj : j < 3) : out (scratch+j) = memL (scratch+j) :=
            (hfO _ (Or.inl (by omega))).trans (hfR _ (Or.inl (by omega)))
          have hOR (j : ℕ) (hj : j < 3) : out (scratch+3+j) = memR (scratch+3+j) :=
            hfO _ (Or.inl (by omega))
          interval_cases i <;>
            simp only [SelectorTileArena.shapeWords,List.getElem_cons_zero,List.getElem_cons_succ] <;>
            first
            | exact (hOL 0 (by decide)).trans haL
            | exact (hOL 1 (by decide)).trans hbL
            | exact (hOL 2 (by decide)).trans hsL
            | exact (hOR 0 (by decide)).trans haR
            | exact (hOR 1 (by decide)).trans hbR
            | exact (hOR 2 (by decide)).trans hsR
            | exact haO
            | exact hbO
            | exact hsO
        · intro z hz
          unfold Outside at hz
          exact (hfO z (by unfold Outside; omega)).trans
            ((hfR z (by unfold Outside; omega)).trans (hfL z (by unfold Outside; omega)))
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time

/-- Compute the concrete arena addresses from dimensions and the generated
shape words. Input locals are arena start, depth, row/inner/column/rank
dimensions, and the shape scratch base. -/
def selectorArenaMetadataFromShapesBody (pEmit : ℕ) : Stmt :=
  .set 7 (v 2 *' v 3) ;;
  .set 8 (v 3 *' v 4) ;;
  .set 9 (v 2 *' v 4) ;;
  .set 10 (M (v 6 +' k 1)) ;;
  .set 11 (M (v 6 +' k 2)) ;;
  .set 12 (M (v 6 +' k 4)) ;;
  .set 13 (M (v 6 +' k 5)) ;;
  .set 14 (M (v 6)) ;;
  .set 15 (M (v 6 +' k 8)) ;;
  .set 16 (v 0 +' k 1) ;;
  .set 17 (v 16 +' k 1) ;;
  .set 18 (v 17 +' v 5 *' v 7) ;;
  .set 19 (v 18 +' v 5 *' v 8) ;;
  .set 20 (v 19 +' v 9 *' v 5) ;;
  .set 21 (v 20 +' k 51) ;;
  .set 22 (v 21 +' v 10) ;;
  .set 23 (v 22 +' v 12) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 13) ;;
  .set 26 (v 25 +' v 14) ;;
  .set 27 (v 26 +' v 15) ;;
  .set 28 (v 27 +' v 1) ;;
  .set 29 (v 28 +' v 1) ;;
  .set 30 (v 29 +' v 1) ;;
  .set 31 (v 30 +' k 6 *' (k 2 *' v 1 +' k 1)) ;;
  .set 32 (v 24 -' v 14) ;;
  .set 33 (v 25 -' v 14) ;;
  .call pEmit [v 20,v 16,v 23,v 21,v 24,v 22,v 26,v 25,v 1,v 30,v 28,v 29,
    v 7,v 8,v 9,v 5,v 17,v 18,v 19,v 0,v 27,v 31,v 32,v 33,v 14] 0

private theorem selectorArenaShapeLimit (p : SelectorTileArena) : p.metadata.start+51 ≤ p.endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- From the nine generated shape words, the fixed program computes all
arena addresses and emits the descriptor used by the runtime dispatcher. -/
theorem selectorArenaMetadataFromShapes_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pEmit scratch : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[entry]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hShapes : Seg μ scratch p.shapeWords) (hScratch : scratch+9 ≤ lim.space)
    (hArena : p.endAddress ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ
      (selectorArenaMetadataTime+260) fun _ out =>
      Seg out p.metadata.start (p.packedMetadata h) ∧ SameOutside μ out p.metadata.start 51 := by
  apply Meets.of_body hentry
  unfold selectorArenaMetadataFromShapesBody
  have hEnd : (p.endAddress : ℤ) ≤ lim.word := (by exact_mod_cast hArena :
    (p.endAddress : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hRoom := (selectorArenaShapeLimit p).trans hArena
  have hL : p.leftWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hR : p.rightWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hO : p.outWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hRows := Nat.le_mul_of_pos_right p.rows h.inner
  have hInner := Nat.le_mul_of_pos_left p.inner h.rows
  have hCols := Nat.le_mul_of_pos_left p.cols h.inner
  have hRank : p.rank ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hDepthNat : p.depth ≤ p.endAddress := by simp [SelectorTileArena.endAddress,SelectorTileArena.records,
    SelectorTileArena.stack,SelectorTileArena.offset]; omega
  have hLeftOutput : (p.leftPhase h).outputStart+p.rank^p.depth = p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth+p.rank^p.depth = p.rightWork
    unfold SelectorTileArena.rightWork
    cases p.depth <;> simp [selectorTraceOffset,selectorTraceSpace,Nat.add_assoc]
  have hRightOutput : (p.rightPhase h).outputStart+p.rank^p.depth = p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth+p.rank^p.depth = p.products
    unfold SelectorTileArena.products
    cases p.depth <;> simp [selectorTraceOffset,selectorTraceSpace,Nat.add_assoc]
  have hRoomInt : (p.metadata.start : ℤ)+51 ≤ lim.word := by omega
  have hb10 : (p.leftWidth^p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb11 : (selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb12 : (p.rightWidth^p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb13 : (selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb15 : (selectorTraceSpace p.outWidth p.rank p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb16 : (p.temp : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb17 : (p.leftCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb18 : (p.rightCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb19 : (p.outCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb20 : (p.metadata.start : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb21 : (p.leftInput : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb22 : (p.rightInput : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb23 : (p.leftWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb24 : (p.rightWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb25 : (p.products : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb26 : (p.outputWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb27 : (p.power : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb28 : (p.space : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb29 : (p.offset : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb30 : (p.stack : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb31 : (p.records : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb14 : p.rank^p.depth ≤ p.endAddress := by omega
  have hb32 : (p.leftPhase h).outputStart ≤ p.endAddress := by omega
  have hb33 : (p.rightPhase h).outputStart ≤ p.endAddress := by omega
  have hRec : 6*(2*p.depth+1) ≤ p.endAddress := by simp [SelectorTileArena.endAddress,SelectorTileArena.records]; omega
  have shape10 := hShapes 1 (by simp)
  change μ (scratch+1) = ((p.leftWidth^p.depth : ℕ) : ℤ) at shape10
  have shape11 := hShapes 2 (by simp)
  change μ (scratch+2) = ((selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) : ℤ) at shape11
  have shape12 := hShapes 4 (by simp)
  change μ (scratch+4) = ((p.rightWidth^p.depth : ℕ) : ℤ) at shape12
  have shape13 := hShapes 5 (by simp)
  change μ (scratch+5) = ((selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) : ℤ) at shape13
  have shape14 := hShapes 0 (by simp)
  change μ (scratch+0) = ((p.rank^p.depth : ℕ) : ℤ) at shape14
  have shape15 := hShapes 8 (by simp)
  change μ (scratch+8) = ((selectorTraceSpace p.outWidth p.rank p.depth : ℕ) : ℤ) at shape15
  simp only [add_zero] at shape14
  have asWord (n : ℕ) (hn : n ≤ p.endAddress) : (n : ℤ) ≤ lim.word := by omega
  have hw7 : (p.rows : ℤ)*p.inner ≤ lim.word := by exact_mod_cast asWord _ hL
  have hw8 : (p.inner : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hR
  have hw9 : (p.rows : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hO
  have hN7 : (0 : ℤ) ≤ (p.rows : ℤ)*p.inner := by positivity
  have hN8 : (0 : ℤ) ≤ (p.inner : ℤ)*p.cols := by positivity
  have hN9 : (0 : ℤ) ≤ (p.rows : ℤ)*p.cols := by positivity
  have hpL' : p.rank*p.leftWidth ≤ p.endAddress := by
    have hL : p.rank*p.leftWidth ≤ p.rightCoef := Nat.le_add_left _ _
    exact hL.trans hb18
  have hpR' : p.rank*p.rightWidth ≤ p.endAddress := by
    have hR : p.rank*p.rightWidth ≤ p.outCoef := Nat.le_add_left _ _
    exact hR.trans hb19
  have hpO' : p.outWidth*p.rank ≤ p.endAddress := by
    have hO : p.outWidth*p.rank ≤ p.metadata.start := Nat.le_add_left _ _
    exact hO.trans hb20
  have hpL : (p.rank : ℤ)*p.leftWidth ≤ lim.word := by exact_mod_cast asWord _ hpL'
  have hpR : (p.rank : ℤ)*p.rightWidth ≤ lim.word := by exact_mod_cast asWord _ hpR'
  have hpO : (p.outWidth : ℤ)*p.rank ≤ lim.word := by exact_mod_cast asWord _ hpO'
  have hPL : (0 : ℤ) ≤ (p.rank : ℤ)*p.leftWidth := by positivity
  have hPR : (0 : ℤ) ≤ (p.rank : ℤ)*p.rightWidth := by positivity
  have hPO : (0 : ℤ) ≤ (p.outWidth : ℤ)*p.rank := by positivity
  have hRecW : (6 : ℤ)*(2*p.depth+1) ≤ lim.word := by exact_mod_cast asWord _ hRec
  have hRecN : 0 ≤ (6 : ℤ)*(2*p.depth+1) := by positivity
  have hRecMid : (2 : ℤ)*p.depth+1 ≤ lim.word := by omega
  have hLeftEq : ((p.leftPhase h).outputStart : ℤ)+(p.rank : ℤ)^p.depth = p.rightWork := by
    exact_mod_cast hLeftOutput
  have hRightEq : ((p.rightPhase h).outputStart : ℤ)+(p.rank : ℤ)^p.depth = p.products := by
    exact_mod_cast hRightOutput
  have hw32 := asWord _ hb32
  have hw33 := asWord _ hb33
  have hwLPower : (p.leftWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb10
  have hwRPower : (p.rightWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb12
  have hwRankPower : (p.rank : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb14
  have hNLPower : (0 : ℤ) ≤ (p.leftWidth : ℤ)^p.depth := by positivity
  have hNRPower : (0 : ℤ) ≤ (p.rightWidth : ℤ)^p.depth := by positivity
  have hNRankPower : (0 : ℤ) ≤ (p.rank : ℤ)^p.depth := by positivity
  simp only [Nat.cast_pow] at shape10 shape12 shape14
  have hwGeom16 := asWord _ hb16
  simp only [SelectorTileArena.temp,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom16
  have hwGeom17 := asWord _ hb17
  simp only [SelectorTileArena.leftCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom17
  have hwGeom18 := asWord _ hb18
  simp only [SelectorTileArena.rightCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom18
  have hwGeom19 := asWord _ hb19
  simp only [SelectorTileArena.outCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom19
  have hwGeom20 := asWord _ hb20
  simp only [SelectorTileArena.metadata,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom20
  have hwGeom21 := asWord _ hb21
  simp only [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom21
  have hwGeom22 := asWord _ hb22
  simp only [SelectorTileArena.rightInput,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom22
  have hwGeom23 := asWord _ hb23
  simp only [SelectorTileArena.leftWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom23
  have hwGeom24 := asWord _ hb24
  simp only [SelectorTileArena.rightWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom24
  have hwGeom25 := asWord _ hb25
  simp only [SelectorTileArena.products,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom25
  have hwGeom26 := asWord _ hb26
  simp only [SelectorTileArena.outputWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom26
  have hwGeom27 := asWord _ hb27
  simp only [SelectorTileArena.power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom27
  have hwGeom28 := asWord _ hb28
  simp only [SelectorTileArena.space,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom28
  have hwGeom29 := asWord _ hb29
  simp only [SelectorTileArena.offset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom29
  have hwGeom30 := asWord _ hb30
  simp only [SelectorTileArena.stack,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom30
  have hwGeom31 := asWord _ hb31
  simp only [SelectorTileArena.records,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom31
  have hScratch2 : ((scratch : ℤ)+2).toNat = scratch+2 := by omega
  have hScratch4 : ((scratch : ℤ)+4).toNat = scratch+4 := by omega
  have hScratch5 : ((scratch : ℤ)+5).toNat = scratch+5 := by omega
  have hScratch8 : ((scratch : ℤ)+8).toNat = scratch+8 := by omega
  light_set ((p.leftWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftWidth
  light_set ((p.rightWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightWidth
  light_set ((p.outWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outWidth
  light_set ((p.leftWidth^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set ((selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch2
  light_set ((p.rightWidth^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch4
  light_set ((selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch5
  light_set ((p.rank^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set ((selectorTraceSpace p.outWidth p.rank p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch8
  light_set ((p.temp : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.temp
  light_set ((p.leftCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftCoef,SelectorTileArena.temp
  light_set ((p.rightCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightCoef
  light_set ((p.outCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outCoef
  light_set ((p.metadata.start : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.metadata
  light_set ((p.leftInput : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit
  light_set ((p.rightInput : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightInput
  light_set ((p.leftWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftWork
  light_set ((p.rightWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightWork
  light_set ((p.products : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.products
  light_set ((p.outputWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outputWork
  light_set ((p.power : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.power
  light_set ((p.space : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.space
  light_set ((p.offset : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.offset
  light_set ((p.stack : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.stack
  light_set ((p.records : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.records
  light_set (((p.leftPhase h).outputStart : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set (((p.rightPhase h).outputStart : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  have hScalars : ∀ x ∈ p.headerScalars h, |x| ≤ lim.word := by
    intro x hx
    simp only [SelectorTileArena.headerScalars,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [SelectorTileArena.zero] <;> omega
  refine Ends.callTo (selectorArenaMetadata_meets p h hEmit hRoom hw hScalars) ?_ ?_ hDepth ?_
  · intro _ _ hh
    exact hh
  · light_side [SelectorTileArena.headerScalars,SelectorTileArena.zero]
  · light_time


/-- Compute the 51-word selector-arena metadata row from runtime dimensions,
with one nine-word scratch array. -/
def selectorArenaGenerateMetadataBody (pShapes pPlace : ℕ) : Stmt :=
  .call pShapes [v 1,v 5,v 2 *' v 3,v 3 *' v 4,v 2 *' v 4,v 6] 7 ;;
  .call pPlace [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

set_option maxRecDepth 4096 in
theorem selectorArenaGenerateMetadata_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pShapes pShape pPlace pEmit scratch : ℕ} {μ : ℕ → ℤ}
    (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[entry]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : p.endAddress ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ
      (3*selectorArenaShapeTime p.depth+selectorArenaMetadataTime+460) fun _ out =>
      Seg out p.metadata.start (p.packedMetadata h) ∧
      ∀ z, Outside scratch 9 z → Outside p.metadata.start 51 z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaGenerateMetadataBody
  have hEnd : (p.endAddress : ℤ) ≤ lim.word := by omega
  have hn : p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset]
    omega
  have hrank : p.rank ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hleft : p.leftWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hright : p.rightWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hout : p.outWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hRows := Nat.le_mul_of_pos_right p.rows h.inner
  have hInner := Nat.le_mul_of_pos_left p.inner h.rows
  have hCols := Nat.le_mul_of_pos_left p.cols h.inner
  have hRankPow : p.rank^p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork]
    omega
  have hOutPow : p.outWidth^p.depth ≤ selectorTraceSpace p.outWidth p.rank p.depth := by
    cases p.depth <;> simp [selectorTraceSpace]
  have hTotals : p.leftWidth^p.depth ≤ p.endAddress ∧ p.rightWidth^p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.rank p.rightWidth p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.outWidth p.rank p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
      SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput]
    omega
  obtain ⟨hlp,hrp,htl,htr,hto⟩ := hTotals
  have asWord (n : ℕ) (hn : n ≤ p.endAddress) : (n : ℤ) ≤ lim.word := by omega
  have hpRank : (p.rank : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hRankPow
  have hpL : (p.leftWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hlp
  have hpR : (p.rightWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hrp
  have hpONat : p.outWidth^p.depth ≤ p.endAddress := hOutPow.trans hto
  have hpO : (p.outWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hpONat
  have hwL : (p.rows : ℤ)*p.inner ≤ lim.word := by exact_mod_cast asWord _ hleft
  have hwR : (p.inner : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hright
  have hwO : (p.rows : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hout
  have hLpos : 0 ≤ (p.rows : ℤ)*p.inner := by positivity
  have hRpos : 0 ≤ (p.inner : ℤ)*p.cols := by positivity
  have hOpos : 0 ≤ (p.rows : ℤ)*p.cols := by positivity
  have hValues : ∀ x ∈ p.shapeWords, x ≤ lim.word := by
    intro x hx
    simp only [SelectorTileArena.shapeWords,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine Ends.callToThen (selectorArenaShapes_meets (scratch := scratch) p h hShapes hShape hScratch hw
    (by omega) (by omega) (by omega) (by omega) (by omega) hValues (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hShapeWords,hFrame⟩
    refine Ends.callTo (selectorArenaMetadataFromShapes_meets p h hPlace hEmit hShapeWords
      hScratch hArena hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hPacked,hPreserved⟩
      exact ⟨hPacked,fun z hs hm => (hPreserved z hm).trans (hFrame z hs)⟩
    · light_side
    · light_time
  · light_side [Nat.cast_mul,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth]
  · light_time

/-- A verified Light metadata segment is the raw dispatcher descriptor
without an additional copy. -/
theorem selectorMetadataLoaded_ofLight {w : ℕ} {sz : Light.Compiler.Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w} {base : ℕ} {words : List ℤ}
    (frame : Light.Compiler.Framed sz state q m)
    (room : base+words.length ≤ sz.lim.space) (packed : Seg state.mem base words) :
    SelectorMetadataLoaded m base words := by
  intro i
  have hi := i.isLt
  rw [← Nat.cast_add,frame.rel.mem _ (by omega),packed.get hi]
  rfl

/-- A Light packer writes exactly the canonical signed tensor operand. The
same bytes now satisfy the two raw operand-read preconditions. -/
theorem SelectorTileScheduledJob.inputReady_ofTensorPacking {w : ℕ} {sz : Light.Compiler.Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w} (J : SelectorTileScheduledJob w)
    (frame : Light.Compiler.Framed sz state q m)
    (hEndL : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ sz.lim.space)
    (hEndR : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ sz.lim.space)
    (left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      state.mem (J.p.leftInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inl word))
    (right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      state.mem (J.p.rightInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inr word)) :
    (J.p.leftPhase J.h).InputReady J.inputL m ∧
      (J.p.rightPhase J.h).InputReady J.inputR m := by
  constructor
  · intro x hx
    change J.p.leftInput ≤ x ∧ x < J.p.leftInput+J.p.leftWidth^J.p.depth at hx
    let j : Fin (J.p.leftWidth^J.p.depth) := ⟨x-J.p.leftInput,by omega⟩
    let word := finFunctionFinEquiv.symm j
    have hr : (finFunctionFinEquiv word).val = x-J.p.leftInput :=
      congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv j)
    have hval := (left word).trans (J.packL word).symm
    rw [hr,Nat.add_sub_of_le hx.1] at hval
    rw [frame.rel.mem _ (by omega),hval]
  · intro x hx
    change J.p.rightInput ≤ x ∧ x < J.p.rightInput+J.p.rightWidth^J.p.depth at hx
    let j : Fin (J.p.rightWidth^J.p.depth) := ⟨x-J.p.rightInput,by omega⟩
    let word := finFunctionFinEquiv.symm j
    have hr : (finFunctionFinEquiv word).val = x-J.p.rightInput :=
      congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv j)
    have hval := (right word).trans (J.packR word).symm
    rw [hr,Nat.add_sub_of_le hx.1] at hval
    rw [frame.rel.mem _ (by omega),hval]

end APSPResearch

end

/-! ### merged from `SelectorArenaJobPreparation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Encode a fixed signed coefficient as a Light expression. The immutable
finite bilinear formula is part of the program, so no coefficient input
array needs to be populated by the caller. -/
def selectorCoefficientLiteral (z : ℤ) : Expr :=
  if 0 ≤ z then k z.toNat else k 0 -' k z.natAbs

theorem selectorCoefficientLiteral_gives {lim : Limits} (σ : State) (z : ℤ)
    (hz : |z| ≤ lim.word) :
    (selectorCoefficientLiteral z).Gives lim σ z := by
  by_cases hp : 0 ≤ z
  · rw [selectorCoefficientLiteral,if_pos hp]
    have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hp
    have hz' := abs_le.mp hz
    light_side [hc]
  · rw [selectorCoefficientLiteral,if_neg hp]
    have hc : (z.natAbs : ℤ) = -z := by rw [Int.natCast_natAbs,abs_of_neg (by omega)]
    have hz' := abs_le.mp hz
    light_side [hc]

/-- Flatten one finite coefficient matrix in the row-major order read by
the raw transform generator. -/
def selectorArenaCoeffWords (a b : ℕ) (weight : Fin a → Fin b → ℤ) : List ℤ :=
  List.ofFn (fun i : Fin (a*b) => weight (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

@[simp] theorem selectorArenaCoeffWords_length (a b : ℕ) (weight : Fin a → Fin b → ℤ) :
    (selectorArenaCoeffWords a b weight).length = a*b := by simp [selectorArenaCoeffWords]

private theorem selectorArenaCoeffIndex_lt {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val*b+j.val < a*b := by
  simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

theorem selectorArenaCoeffWords_get {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (i : Fin a) (j : Fin b) :
    (selectorArenaCoeffWords a b weight).get
      ⟨i.val*b+j.val,by rw [selectorArenaCoeffWords_length]; exact selectorArenaCoeffIndex_lt i j⟩ =
      weight i j := by
  have he : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  simp only [selectorArenaCoeffWords,List.get_ofFn]
  have hg (q : Fin (a*b)) (hq : q.val = i.val*b+j.val) :
      weight (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = weight i j := by
    rw [show q = finProdFinEquiv (i,j) from Fin.ext (hq.trans he.symm),Equiv.symm_apply_apply]
  apply hg
  rfl


def SelectorTileArena.coefficientWords (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) : List ℤ :=
  selectorArenaCoeffWords p.rank p.leftWidth (fun i j => F.formula.leftWeight i (finProdFinEquiv.symm j)) ++
  selectorArenaCoeffWords p.rank p.rightWidth (fun i j => F.formula.rightWeight i (finProdFinEquiv.symm j)) ++
  selectorArenaCoeffWords p.outWidth p.rank (fun i j => F.formula.outputWeight (finProdFinEquiv.symm i) j)

theorem SelectorTileArena.coefficientWords_end (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) :
    p.leftCoef+(p.coefficientWords F).length = p.metadata.start := by
  simp [SelectorTileArena.coefficientWords,SelectorTileArena.metadata,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,Nat.add_assoc]

/-- The base input is the arena start. Each specialized finite formula is
installed directly at `start+2`. -/
def selectorArenaInstallCoefficientsBody (words : List ℤ) : Stmt :=
  selectorArenaEmit (v 0 +' k 2) 0 (words.map selectorCoefficientLiteral)

def selectorArenaInstallCoefficientsTime (words : List ℤ) : ℕ :=
  selectorArenaEmitTime (v 0 +' k 2) (words.map selectorCoefficientLiteral)

/-- Coefficient installation has a fixed cost per literal, independent
of tensor depth. -/
theorem selectorArenaInstallCoefficientsTime_le (words : List ℤ) :
    selectorArenaInstallCoefficientsTime words ≤ 9*words.length+2 := by
  induction words with
  | nil => decide
  | cons z zs ih =>
    change 3+(selectorCoefficientLiteral z).cost+3+
      selectorArenaInstallCoefficientsTime zs ≤ 9*(z::zs).length+2
    have hc : (selectorCoefficientLiteral z).cost ≤ 3 := by
      unfold selectorCoefficientLiteral
      split <;> simp [Expr.cost]
    simp only [List.length_cons]
    omega

theorem selectorArenaInstallCoefficients_meets {lim : Limits} {P : Program}
    {d entry start : ℕ} {μ : ℕ → ℤ} (words : List ℤ)
    (hentry : P[entry]? = some (selectorArenaInstallCoefficientsBody words))
    (hRoom : start+2+words.length ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ words, |z| ≤ lim.word) :
    Meets lim P entry d [start] μ (selectorArenaInstallCoefficientsTime words) fun _ out =>
      Seg out (start+2) words ∧ SameOutside μ out (start+2) words.length := by
  apply Meets.of_body hentry
  unfold selectorArenaInstallCoefficientsBody selectorArenaInstallCoefficientsTime
  have hBase (mem : ℕ → ℤ) : (v 0 +' k 2).Gives lim ⟨frame [start],mem⟩ ((start+2 : ℕ) : ℤ) := by
    light_side
  refine (selectorArenaEmit_ends [start] (v 0 +' k 2) (start+2) 0
    (words.map selectorCoefficientLiteral) words μ (by simp) (by simpa using hRoom)
    hw hBase ?_).mono le_rfl ?_
  · intro i hi mem
    have ht : i < words.length := by simpa using hi
    simp only [List.getElem_map]
    exact selectorCoefficientLiteral_gives _ _ (hWords _ (List.getElem_mem ht))
  · intro out h
    simpa using h


/-- Compute the arena metadata first, then install the finite formula's
coefficients directly below it. The prepared operand arrays survive both calls. -/
def selectorArenaPrepareFormulaBody (pGenerate pCoef : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7 ;;
  .call pCoef [v 0] 0

theorem selectorArenaPrepareFormula_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pGenerate pShapes pShape pPlace pEmit pCoef scratch : ℕ} {μ : ℕ → ℤ}
    (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (hentry : P[entry]? = some (selectorArenaPrepareFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some (selectorArenaInstallCoefficientsBody (p.coefficientWords F)))
    (hScratch : scratch+9 ≤ lim.space) (hArena : p.endAddress ≤ lim.space)
    (hCoefficient : ∀ z ∈ p.coefficientWords F, |z| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+2 < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ
      (3*selectorArenaShapeTime p.depth+selectorArenaMetadataTime+
        selectorArenaInstallCoefficientsTime (p.coefficientWords F)+520) fun _ out =>
      Seg out p.metadata.start (p.packedMetadata h) ∧ Seg out p.leftCoef (p.coefficientWords F) ∧
      ∀ z, Outside scratch 9 z → Outside p.metadata.start 51 z →
        Outside p.leftCoef (p.coefficientWords F).length z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaPrepareFormulaBody
  have hMeta : p.metadata.start ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
      SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
      SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    omega
  have hCoefRoom : p.start+2+(p.coefficientWords F).length ≤ lim.space := by
    change p.leftCoef+(p.coefficientWords F).length ≤ lim.space
    rw [p.coefficientWords_end F]
    exact hMeta.trans hArena
  refine Ends.callToThen (selectorArenaGenerateMetadata_meets p h hGen hShapes hShape hPlace hEmit
    hScratch hArena hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hMetaLoaded,hPreserve⟩
    refine Ends.callTo (selectorArenaInstallCoefficients_meets (start := p.start) (p.coefficientWords F)
      hCoef hCoefRoom hw hCoefficient) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hc,hf⟩
      refine ⟨hMetaLoaded.congr ?_,hc,fun z hs hm hl => (hf z hl).trans (hPreserve z hs hm)⟩
      intro j hj
      apply hf
      unfold Outside
      right
      change p.leftCoef+(p.coefficientWords F).length ≤ p.metadata.start+j
      rw [p.coefficientWords_end F]
      omega
    · light_side
    · light_time
  · light_side
  · light_time


/-- The independent scatter descriptor loaded by the raw scatter loop. -/
def SelectorTileScheduledJob.scatterWords {w : ℕ} (J : SelectorTileScheduledJob w) : List ℤ :=
  [J.ids,J.b.results,J.scatter.base,-(J.b.count : ℤ),-1,1]

private def selectorJobDispatchRowFields : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11 +' k 6]

/-- Write the batch row using runtime fields and the scatter descriptor's
start address. The loop uses its past-the-end pointer. -/
def selectorJobDispatchRowBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorJobDispatchRowFields

def selectorJobDispatchRowTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorJobDispatchRowFields

/-- Runtime values used to write a packed batch descriptor. -/
def SelectorTileScheduledJob.dispatchRowArgs {w : ℕ} (J : SelectorTileScheduledJob w)
    (row : ℕ) : List ℤ :=
  [row,J.p.metadata.start,J.ids,J.offsets,J.tile,J.b.requests,J.b.results,J.b.count,J.d.divisor,
    J.d.bits,J.d.table,J.scatter.desc]

theorem selectorJobDispatchRow_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry row : ℕ} {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some selectorJobDispatchRowBody)
    (hRoom : row+11 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hScatterEnd : |J.scatter.desc+6| ≤ lim.word) :
    Meets lim P entry d (J.dispatchRowArgs row) μ selectorJobDispatchRowTime fun _ out =>
      Seg out row J.rowWords ∧ SameOutside μ out row 11 := by
  apply Meets.of_body hentry
  unfold selectorJobDispatchRowBody selectorJobDispatchRowTime
  have hBase (m : ℕ → ℤ) :
      (v 0).Gives lim ⟨frame (J.dispatchRowArgs row),m⟩ (row : ℤ) := by
    light_side [SelectorTileScheduledJob.dispatchRowArgs]
  have hLen : selectorJobDispatchRowFields.length = J.rowWords.length := rfl
  refine (selectorArenaEmit_ends (J.dispatchRowArgs row) (v 0) row 0
    selectorJobDispatchRowFields J.rowWords μ hLen (by simpa [selectorJobDispatchRowFields] using hRoom)
    hw hBase ?_).mono le_rfl ?_
  · intro i hi mem
    have hIdx : i < 11 := hi
    have h1 := hWords J.p.metadata.start (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h2 := hWords J.ids (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h3 := hWords J.offsets (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h4 := hWords J.tile (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h5 := hWords J.b.requests (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h6 := hWords J.b.results (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h7 := hWords J.b.count (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h8 := hWords J.d.divisor (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h9 := hWords J.d.bits (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h10 := hWords J.d.table (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h11 := hWords J.scatter.desc (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have hEnd := abs_le.mp hScatterEnd
    interval_cases i <;>
      light_side [selectorJobDispatchRowFields,SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,
        SelectorTileScheduledJob.dispatchRowArgs]
  · intro out h
    simpa [selectorJobDispatchRowFields] using h

private def selectorJobScatterFields : List Expr :=
  [v 1,v 2,v 3,k 0 -' v 4,k 0 -' k 1,k 1]

def selectorJobScatterBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorJobScatterFields

def selectorJobScatterTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorJobScatterFields

theorem selectorJobScatter_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry desc : ℕ} {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some selectorJobScatterBody)
    (hRoom : desc+6 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (_hIds : |J.ids| ≤ lim.word) (_hResults : |J.b.results| ≤ lim.word)
    (_hBase : |J.scatter.base| ≤ lim.word) (hCount : (J.b.count : ℤ) ≤ lim.word) :
    Meets lim P entry d [desc,J.ids,J.b.results,J.scatter.base,J.b.count] μ selectorJobScatterTime fun _ out =>
      Seg out desc J.scatterWords ∧ SameOutside μ out desc 6 := by
  apply Meets.of_body hentry
  unfold selectorJobScatterBody selectorJobScatterTime
  refine (selectorArenaEmit_ends [desc,J.ids,J.b.results,J.scatter.base,J.b.count] (v 0) desc 0
    selectorJobScatterFields J.scatterWords μ rfl (by simpa [selectorJobScatterFields] using hRoom)
    hw (fun _ => by light_side) ?_).mono le_rfl ?_
  · intro i hi mem
    have hIdx : i < 6 := hi
    interval_cases i <;> light_side [selectorJobScatterFields,SelectorTileScheduledJob.scatterWords]
  · intro out h
    simpa [selectorJobScatterFields] using h


/-- Execute complete metadata and coefficient preparation, then emit both
outer descriptors consumed by one scheduled tile. -/
def selectorArenaPrepareJobBody (pFormula pRow pScatter : ℕ) : Stmt :=
  .call pFormula [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 20 ;;
  .call pRow [v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 20 ;;
  .call pScatter [v 18,v 9,v 13,v 19,v 14] 0

/-- Host-facing argument order for the complete tile preparation call. -/
def SelectorTileScheduledJob.prepareArgs {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch row : ℕ) : List ℤ :=
  ([J.p.start,J.p.depth,J.p.rows,J.p.inner,J.p.cols,J.p.rank,scratch] : List ℤ) ++
    J.dispatchRowArgs row ++ [J.scatter.base]

theorem selectorArenaPrepareJob_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pFormula pGenerate pShapes pShape pPlace pEmit pCoef pRow pScatter scratch row : ℕ}
    {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some (selectorArenaPrepareJobBody pFormula pRow pScatter))
    (hFormula : P[pFormula]? = some (selectorArenaPrepareFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F)))
    (hRow : P[pRow]? = some selectorJobDispatchRowBody)
    (hScatter : P[pScatter]? = some selectorJobScatterBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : J.p.endAddress ≤ lim.space)
    (hRowPlace : row+11 ≤ J.p.start)
    (hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start)
    (hApart : Apart row 11 J.scatter.desc.toNat 6)
    (hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word)
    (hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth) :
    Meets lim P entry d (J.prepareArgs scratch row) μ
      (3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
        selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
        selectorJobDispatchRowTime+selectorJobScatterTime+640) fun _ out =>
      (Seg out J.p.metadata.start (J.p.packedMetadata J.h) ∧ Seg out J.p.leftCoef (J.p.coefficientWords J.F) ∧
        Seg out row J.rowWords ∧ Seg out J.scatter.desc.toNat J.scatterWords) ∧
      ∀ z, Outside scratch 9 z → Outside J.p.metadata.start 51 z →
        Outside J.p.leftCoef (J.p.coefficientWords J.F).length z → Outside row 11 z →
        Outside J.scatter.desc.toNat 6 z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaPrepareJobBody
  have hStart := J.p.start_le_endAddress
  have hDesc := J.scatterLower
  have hDescNat : (J.scatter.desc.toNat : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
  have hDescEnd : |J.scatter.desc+6| ≤ lim.word := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hId := hAbi J.ids (by simp [SelectorTileScheduledJob.dispatchRowArgs])
  have hRes := hAbi J.b.results (by simp [SelectorTileScheduledJob.dispatchRowArgs])
  have hCount : (J.b.count : ℤ) ≤ lim.word := by
    exact (le_abs_self _).trans (hAbi J.b.count (by simp [SelectorTileScheduledJob.dispatchRowArgs]))
  have hMetaStart : J.p.start ≤ J.p.metadata.start := by
    simp [SelectorTileArena.metadata,SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef]
    omega
  have hCoefStart : J.p.start ≤ J.p.leftCoef := by simp [SelectorTileArena.leftCoef]
  refine Ends.callToThen (selectorArenaPrepareFormula_meets J.p J.h J.F hFormula hGen hShapes hShape
    hPlace hEmit hCoef hScratch hArena hCoefficient hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hMeta,hCoeffs,hKeep⟩
    refine Ends.callToThen (selectorJobDispatchRow_meets J hRow (by omega) hw hAbi hDescEnd) ?_ ?_ (by omega) ?_
    · rintro _ packed ⟨hRowSeg,hKeepRow⟩
      refine Ends.callTo (selectorJobScatter_meets (desc := J.scatter.desc.toNat) J hScatter
        (by omega) hw hId hRes hBase hCount) ?_ ?_ (by omega) ?_
      · rintro _ out ⟨hScat,hKeepScat⟩
        have keepArena (x : ℕ) (hx : J.p.start ≤ x) : out x = mid x :=
          (hKeepScat x (Or.inr (by omega))).trans (hKeepRow x (Or.inr (by omega)))
        refine ⟨⟨hMeta.congr (fun j _ => keepArena _ (by omega)),
          hCoeffs.congr (fun j _ => keepArena _ (by omega)),hRowSeg.congr ?_,hScat⟩,
          fun z hs hm hc hr ht => (hKeepScat z ht).trans ((hKeepRow z hr).trans (hKeep z hs hm hc))⟩
        intro j hj
        apply hKeepScat
        unfold Outside
        unfold Apart at hApart
        have hj' : j < 11 := hj
        omega
      · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs,hDescNat]
      · light_time
    · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs]
    · light_time
  · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs]
  · light_time


private theorem selectorArenaCoeffWords_loaded {w a b : ℕ} (m : ℤ → BitVec w)
    (base : ℤ) (weight : Fin a → Fin b → ℤ)
    (hload : SelectorMetadataLoaded m base (selectorArenaCoeffWords a b weight)) :
    ∀ i j, m (base+i.val*b+j.val) = BitVec.ofInt w (weight i j) := by
  intro i j
  have hi : i.val*b+j.val < (selectorArenaCoeffWords a b weight).length := by
    rw [selectorArenaCoeffWords_length]
    exact selectorArenaCoeffIndex_lt i j
  have hh := hload ⟨i.val*b+j.val,hi⟩
  rw [selectorArenaCoeffWords_get] at hh
  push_cast at hh
  simpa only [add_assoc] using hh

/-- The installed coefficient span resolves the raw left, right, and output
weight table preconditions in their actual arena positions. -/
theorem SelectorTileArena.coefficientsLoaded {w : ℕ}
    (p : SelectorTileArena) (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (m : ℤ → BitVec w)
    (loaded : SelectorMetadataLoaded m p.leftCoef (p.coefficientWords F)) :
    (∀ (i : Fin p.rank) (j : Fin p.leftWidth), m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) =
      BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j))) ∧
    (∀ (i : Fin p.rank) (j : Fin p.rightWidth), m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) =
      BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j))) ∧
    (∀ (i : Fin p.outWidth) (j : Fin p.rank), m ((p.outCoef:ℤ)+i.val*p.rank+j.val) =
      BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j)) := by
  let left := selectorArenaCoeffWords p.rank p.leftWidth (fun i j => F.formula.leftWeight i (finProdFinEquiv.symm j))
  let right := selectorArenaCoeffWords p.rank p.rightWidth (fun i j => F.formula.rightWeight i (finProdFinEquiv.symm j))
  let out := selectorArenaCoeffWords p.outWidth p.rank (fun i j => F.formula.outputWeight (finProdFinEquiv.symm i) j)
  have hLoad : SelectorMetadataLoaded m p.leftCoef (left++(right++out)) := by
    simpa only [SelectorTileArena.coefficientWords,List.append_assoc,left,right,out] using loaded
  obtain ⟨hLeft,hRemainder⟩ := selectorMetadataLoaded_split m p.leftCoef left (right++out) hLoad
  have hRightOut : SelectorMetadataLoaded m p.rightCoef (right++out) := by
    simpa only [left,selectorArenaCoeffWords_length,SelectorTileArena.rightCoef,Nat.cast_add,Nat.cast_mul] using hRemainder
  obtain ⟨hRight,hLast⟩ := selectorMetadataLoaded_split m p.rightCoef right out hRightOut
  have hOut : SelectorMetadataLoaded m p.outCoef out := by
    simpa only [right,selectorArenaCoeffWords_length,SelectorTileArena.outCoef,Nat.cast_add,Nat.cast_mul] using hLast
  exact ⟨selectorArenaCoeffWords_loaded _ _ _ hLeft,selectorArenaCoeffWords_loaded _ _ _ hRight,
    selectorArenaCoeffWords_loaded _ _ _ hOut⟩

/-- The concrete Light preparation and tensor packer postconditions imply
one raw dispatcher's complete prepared-memory invariant. -/
theorem SelectorTileScheduledJob.prepared_ofLight {w : ℕ} {sz : Light.Compiler.Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w} (J : SelectorTileScheduledJob w)
    (frame : Light.Compiler.Framed sz state q m) (row : ℕ)
    (hRow : Seg state.mem row J.rowWords) (hRowEnd : row+11 ≤ sz.lim.space)
    (hMeta : Seg state.mem J.p.metadata.start (J.p.packedMetadata J.h))
    (hMetaEnd : J.p.metadata.start+51 ≤ sz.lim.space)
    (hCoeff : Seg state.mem J.p.leftCoef (J.p.coefficientWords J.F))
    (hScatter : Seg state.mem J.scatter.desc.toNat J.scatterWords)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ sz.lim.space)
    (hEndL : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ sz.lim.space)
    (hEndR : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ sz.lim.space)
    (left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      state.mem (J.p.leftInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inl word))
    (right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      state.mem (J.p.rightInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inr word))
    (hIds : ∀ j < J.b.count, Light.Limits.Addr sz.lim (J.ids+j) ∧
      state.mem (J.ids+j).toNat = J.request j)
    (hOffsets : ∀ j < J.b.count, Light.Limits.Addr sz.lim (J.offsets+J.request j) ∧
      state.mem (J.offsets+J.request j).toNat = J.offset j) :
    J.Prepared m row := by
  have coeffEnd : J.p.leftCoef+(J.p.coefficientWords J.F).length ≤ sz.lim.space := by
    rw [J.p.coefficientWords_end J.F]
    omega
  obtain ⟨hL,hR,hO⟩ := J.p.coefficientsLoaded J.F m (selectorMetadataLoaded_ofLight frame coeffEnd hCoeff)
  obtain ⟨hInL,hInR⟩ := J.inputReady_ofTensorPacking frame hEndL hEndR left right
  have hs : SelectorMetadataLoaded m J.scatter.desc J.scatterWords := by
    have hd := J.scatterLower
    have hn : (J.scatter.desc.toNat : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
    simpa only [hn] using selectorMetadataLoaded_ofLight frame
      (show J.scatter.desc.toNat+J.scatterWords.length ≤ sz.lim.space from hScatterEnd) hScatter
  refine ⟨selectorMetadataLoaded_ofLight frame hRowEnd hRow,
    selectorMetadataLoaded_ofLight frame (by simpa only [J.p.packedMetadata_length J.h] using hMetaEnd) hMeta,
    hL,hR,hO,hInL,hInR,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [frame.rel.read (hIds j hj).1,(hIds j hj).2]
  · intro j hj
    rw [frame.rel.read (hOffsets j hj).1,(hOffsets j hj).2]
  · have h := hs ⟨0,by change _ < 6; decide⟩
    change m (J.scatter.desc+0) = BitVec.ofInt w J.ids at h
    simpa using h
  · exact hs ⟨1,by change _ < 6; decide⟩
  · exact hs ⟨2,by change _ < 6; decide⟩
  · exact hs ⟨3,by change _ < 6; decide⟩
  · exact hs ⟨4,by change _ < 6; decide⟩
  · exact hs ⟨5,by change _ < 6; decide⟩


/-- The preparation call and paired-radix operand packers leave this Light
heap interface for a scheduled tile. -/
structure SelectorTileScheduledJob.LightPrepared {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  rowEnd : row+11 ≤ lim.space
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  metadataEnd : J.p.metadata.start+51 ≤ lim.space
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
    μ (J.p.leftInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inl word)
  right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
    μ (J.p.rightInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inr word)
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j

theorem SelectorTileScheduledJob.LightPrepared.raw {w : ℕ} {sz : Light.Compiler.Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w} {J : SelectorTileScheduledJob w} {row : ℕ}
    (prepared : J.LightPrepared sz.lim state.mem row) (frame : Light.Compiler.Framed sz state q m) :
    J.Prepared m row :=
  J.prepared_ofLight frame row prepared.rowData prepared.rowEnd prepared.metadata prepared.metadataEnd
    prepared.coefficients prepared.scatter prepared.scatterEnd prepared.leftEnd prepared.rightEnd
    prepared.left prepared.right prepared.ids prepared.offsets

/-- Launch the real scheduled raw dispatcher with the heap supplied by the
compiled Light preparation. The entire machine result is measured from the
heap at that handoff, so earlier accumulator contributions are retained. -/
theorem selectorTileScheduledDispatch_fromLightHeap {w : ℕ} {sz : Light.Compiler.Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (jobs : ℕ → SelectorTileScheduledJob w) (base total t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (before after : List EndStatement.Instr) (baseCell countCell : ℕ) (hw : 0 < w)
    (frame : Light.Compiler.Framed sz state q m)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < sz.lim.space) (hCountFit : countCell < sz.lim.space)
    (hb : state.mem baseCell = (base : ℤ)) (hc : state.mem countCell = (total : ℤ))
    (prepared : ∀ j < total, (jobs j).LightPrepared sz.lim state.mem (base+11*j)) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, EndStatement.exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        EndStatement.exec P t (before.length+1083) next ∧
      SelectorTileBatchDispatchCursor next base total total ∧
      (∀ z ∈ tracked, next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  have h₀ : m (baseCell : ℤ) = BitVec.ofInt w base := by rw [frame.rel.mem _ hBaseFit,hb]
  have h₁ : m (countCell : ℤ) = BitVec.ofInt w total := by rw [frame.rel.mem _ hCountFit,hc]
  refine selectorTileScheduledDispatch_fromCells jobs base total t tracked layout before after
    m baseCell countCell hw (by omega) (by omega) h₀ h₁ ?_
  intro j hj
  have hReady := (prepared j hj).raw frame
  push_cast at hReady
  exact hReady

end APSPResearch

end

/-! ### merged from `SelectorArenaCoefficientCatalog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install a finite formula from its catalog segment.
ABI: source, coefficient count, destination arena start. -/
def selectorArenaCoefficientCatalogBody : Stmt :=
  .set 3 (v 2 +' k 2) ;;
  pass 4 (v 1) (v 3) (M (v 0 +' v 4)) ;;
  .set 0 (k 0)

theorem selectorArenaCoefficientCatalog_meets {lim : Limits} {P : Program}
    {d entry source start : ℕ} {μ : ℕ → ℤ} (words : List ℤ)
    (he : P[entry]? = some selectorArenaCoefficientCatalogBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hSrc : source+words.length ≤ lim.space)
    (hDst : start+2+words.length ≤ lim.space)
    (hApart : Apart source words.length (start+2) words.length)
    (hWords : Seg μ source words) :
    Meets lim P entry d [source,words.length,start] μ (20*words.length+50) fun _ out =>
      Seg out (start+2) words ∧ SameOutside μ out (start+2) words.length := by
  let vals (j : ℕ) := words[j]!
  have hAddr : ((start+2 : ℕ) : ℤ) = (start : ℤ)+2 := by omega
  apply Meets.of_body he
  unfold selectorArenaCoefficientCatalogBody
  light_set ((start+2 : ℕ) : ℤ) using hAddr
  refine Ends.next (20*words.length+6)
    (Ends.pass (c := 4) (x := 1) (y := 3) (n := words.length) (dst := start+2)
      (e := M (v 0 +' v 4)) vals ?_ ?_ hw hDst rfl rfl (hT := by light_time)) (by light_time)
  · intro j hj
    have hRead : wrote μ (start+2) vals j (source+j) = vals j := by
      rw [wrote_rest (by unfold Apart at hApart; unfold Outside; omega)]
      simpa [vals,hj] using hWords.get hj
    light_side [hRead]
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    refine ⟨?_,sameOutside_wrote (μ := μ) (dst := start+2) (f := vals) (j := words.length) le_rfl⟩
    intro j hj
    simpa [vals,hj] using
      (wrote_done (μ := μ) (dst := start+2) (f := vals) hj)

def selectorArenaPrepareCatalogFormulaBody (pGenerate pCoef : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 9 ;;
  .call pCoef [v 7,v 8,v 0] 0

theorem selectorArenaPrepareCatalogFormula_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pGenerate pShapes pShape pPlace pEmit pCoef scratch source : ℕ} {μ : ℕ → ℤ}
    (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (hentry : P[entry]? = some (selectorArenaPrepareCatalogFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some selectorArenaCoefficientCatalogBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : p.endAddress ≤ lim.space)
    (hSource : source+(p.coefficientWords F).length ≤ lim.space)
    (hNoOverlap : Apart source (p.coefficientWords F).length (p.start+2) (p.coefficientWords F).length)
    (hScratchSeparate : Apart source (p.coefficientWords F).length scratch 9)
    (hMetaSeparate : Apart source (p.coefficientWords F).length p.metadata.start 51)
    (hCatalog : Seg μ source (p.coefficientWords F))
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+2 < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch,source,(p.coefficientWords F).length] μ
      (3*selectorArenaShapeTime p.depth+selectorArenaMetadataTime+
        20*(p.coefficientWords F).length+600) fun _ out =>
      Seg out p.metadata.start (p.packedMetadata h) ∧ Seg out p.leftCoef (p.coefficientWords F) ∧
      ∀ z, Outside scratch 9 z → Outside p.metadata.start 51 z →
        Outside p.leftCoef (p.coefficientWords F).length z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaPrepareCatalogFormulaBody
  have hMeta : p.metadata.start ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
      SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
      SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    omega
  have hCoefRoom : p.start+2+(p.coefficientWords F).length ≤ lim.space := by
    change p.leftCoef+(p.coefficientWords F).length ≤ lim.space
    rw [p.coefficientWords_end F]
    exact hMeta.trans hArena
  refine Ends.callToThen (selectorArenaGenerateMetadata_meets p h hGen hShapes hShape hPlace hEmit
    hScratch hArena hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hMetaLoaded,hPreserve⟩
    have hCatalogMid : Seg mid source (p.coefficientWords F) := by
      apply hCatalog.congr
      intro j hj
      apply hPreserve
      · unfold Outside Apart at *
        omega
      · unfold Outside Apart at *
        omega
    refine Ends.callTo (selectorArenaCoefficientCatalog_meets (start := p.start) (p.coefficientWords F)
      hCoef hw hSource hCoefRoom hNoOverlap hCatalogMid) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hc,hf⟩
      refine ⟨hMetaLoaded.congr ?_,hc,fun z hs hm hl => (hf z hl).trans (hPreserve z hs hm)⟩
      intro j hj
      apply hf
      unfold Outside
      right
      change p.leftCoef+(p.coefficientWords F).length ≤ p.metadata.start+j
      rw [p.coefficientWords_end F]
      omega
    · light_side
    · light_time
  · light_side
  · light_time


/-- Prepare a scheduled job using the shared runtime coefficient installer.
The last two arguments identify the coefficient segment for this job. -/
def selectorArenaPrepareCatalogJobBody (pFormula pRow pScatter : ℕ) : Stmt :=
  .call pFormula [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 20,v 21] 22 ;;
  .call pRow [v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 22 ;;
  .call pScatter [v 18,v 9,v 13,v 19,v 14] 0

theorem selectorArenaPrepareCatalogJob_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pFormula pGenerate pShapes pShape pPlace pEmit pCoef pRow pScatter scratch row source : ℕ}
    {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some (selectorArenaPrepareCatalogJobBody pFormula pRow pScatter))
    (hFormula : P[pFormula]? = some (selectorArenaPrepareCatalogFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some selectorArenaCoefficientCatalogBody)
    (hRow : P[pRow]? = some selectorJobDispatchRowBody)
    (hScatter : P[pScatter]? = some selectorJobScatterBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : J.p.endAddress ≤ lim.space)
    (hRowPlace : row+11 ≤ J.p.start)
    (hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start)
    (hApart : Apart row 11 J.scatter.desc.toNat 6)
    (hSource : source+(J.p.coefficientWords J.F).length ≤ lim.space)
    (hNoOverlap : Apart source (J.p.coefficientWords J.F).length (J.p.start+2) (J.p.coefficientWords J.F).length)
    (hScratchSeparate : Apart source (J.p.coefficientWords J.F).length scratch 9)
    (hMetaSeparate : Apart source (J.p.coefficientWords J.F).length J.p.metadata.start 51)
    (hCatalog : Seg μ source (J.p.coefficientWords J.F))
    (hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth) :
    Meets lim P entry d (J.prepareArgs scratch row ++ ([source,(J.p.coefficientWords J.F).length] : List ℤ)) μ
      (3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
        20*(J.p.coefficientWords J.F).length+
        selectorJobDispatchRowTime+selectorJobScatterTime+760) fun _ out =>
      (Seg out J.p.metadata.start (J.p.packedMetadata J.h) ∧ Seg out J.p.leftCoef (J.p.coefficientWords J.F) ∧
        Seg out row J.rowWords ∧ Seg out J.scatter.desc.toNat J.scatterWords) ∧
      ∀ z, Outside scratch 9 z → Outside J.p.metadata.start 51 z →
        Outside J.p.leftCoef (J.p.coefficientWords J.F).length z → Outside row 11 z →
        Outside J.scatter.desc.toNat 6 z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaPrepareCatalogJobBody
  have hStart := J.p.start_le_endAddress
  have hDesc := J.scatterLower
  have hDescNat : (J.scatter.desc.toNat : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
  have hDescEnd : |J.scatter.desc+6| ≤ lim.word := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hId := hAbi J.ids (by simp [SelectorTileScheduledJob.dispatchRowArgs])
  have hRes := hAbi J.b.results (by simp [SelectorTileScheduledJob.dispatchRowArgs])
  have hCount : (J.b.count : ℤ) ≤ lim.word := by
    exact (le_abs_self _).trans (hAbi J.b.count (by simp [SelectorTileScheduledJob.dispatchRowArgs]))
  have hMetaStart : J.p.start ≤ J.p.metadata.start := by
    simp [SelectorTileArena.metadata,SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef]
    omega
  have hCoefStart : J.p.start ≤ J.p.leftCoef := by simp [SelectorTileArena.leftCoef]
  refine Ends.callToThen (selectorArenaPrepareCatalogFormula_meets J.p J.h J.F hFormula hGen hShapes hShape
    hPlace hEmit hCoef hScratch hArena hSource hNoOverlap hScratchSeparate hMetaSeparate hCatalog hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hMeta,hCoeffs,hKeep⟩
    refine Ends.callToThen (selectorJobDispatchRow_meets J hRow (by omega) hw hAbi hDescEnd) ?_ ?_ (by omega) ?_
    · rintro _ packed ⟨hRowSeg,hKeepRow⟩
      refine Ends.callTo (selectorJobScatter_meets (desc := J.scatter.desc.toNat) J hScatter
        (by omega) hw hId hRes hBase hCount) ?_ ?_ (by omega) ?_
      · rintro _ out ⟨hScat,hKeepScat⟩
        have keepArena (x : ℕ) (hx : J.p.start ≤ x) : out x = mid x :=
          (hKeepScat x (Or.inr (by omega))).trans (hKeepRow x (Or.inr (by omega)))
        refine ⟨⟨hMeta.congr (fun j _ => keepArena _ (by omega)),
          hCoeffs.congr (fun j _ => keepArena _ (by omega)),hRowSeg.congr ?_,hScat⟩,
          fun z hs hm hc hr ht => (hKeepScat z ht).trans ((hKeepRow z hr).trans (hKeep z hs hm hc))⟩
        intro j hj
        apply hKeepScat
        unfold Outside
        unfold Apart at hApart
        have hj' : j < 11 := hj
        omega
      · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs,hDescNat]
      · light_time
    · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs]
    · light_time
  · light_side [SelectorTileScheduledJob.prepareArgs,SelectorTileScheduledJob.dispatchRowArgs]
  · light_time


end APSPResearch

end

/-! ### merged from `SelectorArenaFixedMenu` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A finite base action. The formula is independent of the eventual
tensor depth and arena address. -/
structure SelectorArenaMenuAction where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  rank : ℕ
  formula : ScaledIntegerSelectorFormula rows inner cols rank

def SelectorArenaMenuAction.baseArena (a : SelectorArenaMenuAction) : SelectorTileArena :=
  ⟨0,a.rows,a.inner,a.cols,a.rank,0⟩

def SelectorArenaMenuAction.words (a : SelectorArenaMenuAction) : List ℤ :=
  a.baseArena.coefficientWords a.formula

def SelectorArenaMenuAction.header (a : SelectorArenaMenuAction) (offset : ℕ) : List ℤ :=
  [a.rows,a.inner,a.cols,a.rank,a.formula.scale,offset,a.words.length]

def selectorArenaMenuPayload (menu : List SelectorArenaMenuAction) : List ℤ :=
  menu.flatMap SelectorArenaMenuAction.words

/-- Each fixed-width action header contains a relative coefficient
offset. Coefficients follow the header table in the same action order. -/
def selectorArenaMenuHeaders : List SelectorArenaMenuAction → ℕ → List ℤ
  | [], _ => []
  | a::tail, off => a.header off ++ selectorArenaMenuHeaders tail (off+a.words.length)

def selectorArenaMenuWords (menu : List SelectorArenaMenuAction) : List ℤ :=
  selectorArenaMenuHeaders menu (7*menu.length) ++ selectorArenaMenuPayload menu

@[simp] theorem selectorArenaMenuHeaders_length (menu : List SelectorArenaMenuAction) (off : ℕ) :
    (selectorArenaMenuHeaders menu off).length = 7*menu.length := by
  induction menu generalizing off with
  | nil => rfl
  | cons a tail ih =>
    simp [selectorArenaMenuHeaders,SelectorArenaMenuAction.header,ih,Nat.mul_succ]

theorem selectorArenaMenuHeaders_split (left right : List SelectorArenaMenuAction) (off : ℕ) :
    selectorArenaMenuHeaders (left++right) off =
      selectorArenaMenuHeaders left off ++
        selectorArenaMenuHeaders right (off+(selectorArenaMenuPayload left).length) := by
  induction left generalizing off with
  | nil => simp [selectorArenaMenuHeaders,selectorArenaMenuPayload]
  | cons a tail ih =>
    simp [selectorArenaMenuHeaders,ih,selectorArenaMenuPayload,List.append_assoc,Nat.add_assoc]

private theorem selectorArenaMenu_seg_middle {μ : ℕ → ℤ} {dst : ℕ}
    {before middle after : List ℤ} (h : Seg μ dst (before ++ middle ++ after)) :
    Seg μ (dst+before.length) middle := by
  intro j hj
  have hIndices : before.length+j < (before++middle++after).length := by
    simp only [List.length_append]
    omega
  have hh := h.get hIndices
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)] at hh
  simpa [Nat.add_assoc] using hh

theorem selectorArenaMenuWords_loaded {μ : ℕ → ℤ} {dst : ℕ}
    (left right : List SelectorArenaMenuAction) (a : SelectorArenaMenuAction)
    (h : Seg μ dst (selectorArenaMenuWords (left++a::right))) :
    let menu := left++a::right
    let off := 7*menu.length+(selectorArenaMenuPayload left).length
    Seg μ (dst+7*left.length) (a.header off) ∧ Seg μ (dst+off) a.words := by
  intro menu off
  change Seg μ dst (selectorArenaMenuWords menu) at h
  have hHeader : Seg μ dst (selectorArenaMenuHeaders menu (7*menu.length)) := by
    intro j hj
    exact (h.get (by simp only [selectorArenaMenuWords,List.length_append]; omega)).trans
      (List.getElem_append_left hj)
  constructor
  · have hs := selectorArenaMenuHeaders_split left (a::right) (7*menu.length)
    change selectorArenaMenuHeaders menu _ = _ at hs
    rw [hs] at hHeader
    simp only [selectorArenaMenuHeaders,← List.append_assoc] at hHeader
    have load := selectorArenaMenu_seg_middle hHeader
    simpa [off] using load
  · have hFlat : selectorArenaMenuPayload menu =
        selectorArenaMenuPayload left ++ a.words ++ selectorArenaMenuPayload right := by
      simp [menu,selectorArenaMenuPayload,List.append_assoc]
    change Seg μ dst (selectorArenaMenuHeaders menu (7*menu.length) ++ selectorArenaMenuPayload menu) at h
    rw [hFlat,← List.append_assoc,← List.append_assoc] at h
    have load := selectorArenaMenu_seg_middle h
    simpa [off,Nat.add_assoc] using load

/-- Emit the complete fixed finite menu once into the common catalog.
The generated native program needs only the base address. -/
def selectorArenaInstallFixedMenuBody (menu : List SelectorArenaMenuAction) : Stmt :=
  selectorArenaEmit (v 0) 0 ((selectorArenaMenuWords menu).map selectorCoefficientLiteral)

def selectorArenaInstallFixedMenuTime (menu : List SelectorArenaMenuAction) : ℕ :=
  selectorArenaEmitTime (v 0) ((selectorArenaMenuWords menu).map selectorCoefficientLiteral)

theorem selectorArenaInstallFixedMenu_meets {lim : Limits} {P : Program}
    {d entry dst : ℕ} {μ : ℕ → ℤ} (menu : List SelectorArenaMenuAction)
    (he : P[entry]? = some (selectorArenaInstallFixedMenuBody menu))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hRoom : dst+(selectorArenaMenuWords menu).length ≤ lim.space)
    (hWord : ∀ z ∈ selectorArenaMenuWords menu, |z| ≤ lim.word) :
    Meets lim P entry d [dst] μ (selectorArenaInstallFixedMenuTime menu) (fun _ out =>
      Seg out dst (selectorArenaMenuWords menu) ∧
      SameOutside μ out dst (selectorArenaMenuWords menu).length) := by
  apply Meets.of_body he
  unfold selectorArenaInstallFixedMenuBody selectorArenaInstallFixedMenuTime
  refine (selectorArenaEmit_ends [dst] (v 0) dst 0
    ((selectorArenaMenuWords menu).map selectorCoefficientLiteral) (selectorArenaMenuWords menu) μ (by simp) (by simpa) hw
    (by intro; light_side) ?_).mono le_rfl ?_
  · intro i hi mem
    have hh : i < (selectorArenaMenuWords menu).length := by simpa using hi
    simp only [List.getElem_map]
    exact selectorCoefficientLiteral_gives _ _ (hWord _ (List.getElem_mem hh))
  · intro out h
    simpa using h

/-- Return the coefficient source of an action and store its runtime
length. The coefficient pointer is relocated from the catalog base. -/
def selectorArenaMenuLookupBody : Stmt :=
  .set 3 (v 0 +' k 7 *' v 1) ;;
  .store (v 2) (M (v 3 +' k 6)) ;;
  .set 0 (v 0 +' M (v 3 +' k 5))

set_option maxHeartbeats 1300000 in
theorem selectorArenaMenuLookup_meets {lim : Limits} {P : Program}
    {d entry catalog dst : ℕ} {μ : ℕ → ℤ}
    (left right : List SelectorArenaMenuAction) (a : SelectorArenaMenuAction)
    (he : P[entry]? = some selectorArenaMenuLookupBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hSmall : (7 : ℤ) ≤ lim.word)
    (hCatalog : catalog+(selectorArenaMenuWords (left++a::right)).length ≤ lim.space)
    (hDst : dst < lim.space)
    (hSeparate : Outside (catalog+7*left.length) 7 dst)
    (hLoad : Seg μ catalog (selectorArenaMenuWords (left++a::right))) :
    let off := 7*(left++a::right).length+(selectorArenaMenuPayload left).length
    Meets lim P entry d [catalog,left.length,dst] μ 45 fun ret out =>
      ret = ((catalog+off : ℕ) : ℤ) ∧ out dst = (a.words.length : ℤ) ∧
        SameOutside μ out dst 1 := by
  intro off
  let row := catalog+7*left.length
  have hRow : row+7 ≤ lim.space := by
    simp [selectorArenaMenuWords, Nat.mul_add] at hCatalog
    simp [row] at *
    omega
  have hTotal : catalog+off ≤ lim.space := by
    have hh : (selectorArenaMenuPayload (left++a::right)).length =
        (selectorArenaMenuPayload left).length+a.words.length+(selectorArenaMenuPayload right).length := by
      simp [selectorArenaMenuPayload,Nat.add_assoc]
    unfold selectorArenaMenuWords at hCatalog
    rw [List.length_append,selectorArenaMenuHeaders_length,hh] at hCatalog
    omega
  have hl := (selectorArenaMenuWords_loaded left right a hLoad).1
  have hOffset : μ (row+5) = (off : ℤ) := hl.get (i := 5) (by change 5 < 7; decide)
  have hLen : μ (row+6) = (a.words.length : ℤ) := hl.get (i := 6) (by change 6 < 7; decide)
  have hA5 : ((row : ℤ)+5).toNat = row+5 := by omega
  have hA6 : ((row : ℤ)+6).toNat = row+6 := by omega
  have hr : (row : ℤ) = (catalog : ℤ)+7*(left.length : ℤ) := by
    exact_mod_cast (show row = catalog+7*left.length from rfl)
  apply Meets.of_body he
  unfold selectorArenaMenuLookupBody
  light_set (row : ℤ) using hr
  light_store dst (a.words.length : ℤ) using hA6,hLen
  have hRead : (Function.update μ dst (a.words.length : ℤ)) (row+5) = (off : ℤ) := by
    rw [Function.update_of_ne (by unfold Outside at hSeparate; omega),hOffset]
  refine Ends.setTo ((catalog+off : ℕ) : ℤ) ?_ (by light_side [hA5,hRead,Nat.cast_add]) (by light_time)
  exact ⟨rfl,Function.update_self _ _ _,by
    intro z hz
    exact Function.update_of_ne (by unfold Outside at hz; omega) _ _⟩

/-- A fixed menu's RAM initialization fits every word bound above one
menu-dependent constant, including its relocation metadata. -/
theorem selectorArenaMenuWordBound_exists (menu : List SelectorArenaMenuAction) :
    ∃ bound : ℕ, ∀ z ∈ selectorArenaMenuWords menu, |z| ≤ (bound : ℤ) := by
  suffices h : ∀ words : List ℤ, ∃ bound : ℕ, ∀ z ∈ words, |z| ≤ (bound : ℤ) by
    exact h _
  intro words
  induction words with
  | nil => exact ⟨0,by simp⟩
  | cons a tail ih =>
    obtain ⟨bound,hbound⟩ := ih
    refine ⟨max a.natAbs bound,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [← Int.natCast_natAbs]
      exact_mod_cast le_max_left z.natAbs bound
    · exact (hbound z hz).trans (by exact_mod_cast le_max_right a.natAbs bound)

/-- The checked low selector rank theorem supplies an installable fixed
catalog with the same advertised rank and base dimensions. -/
theorem lowSelectorFixedMenu_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : SelectorArenaMenuAction, ∃ bound : ℕ,
      0 < n ∧ a.rows = (2^11)^n ∧ a.inner = (2^10)^n ∧ a.cols = (2^110)^n ∧
      (a.rank : ℝ) ≤ (↑((2^10)^n : ℕ) : ℝ)^(121/10+ε) ∧
      (∀ z ∈ selectorArenaMenuWords [a], |z| ≤ (bound : ℤ)) := by
  obtain ⟨n,r,hn,hr,_,_,_,⟨F⟩⟩ := lowIntegerSelector_exists ε hε
  let a : SelectorArenaMenuAction := ⟨(2^11)^n,(2^10)^n,(2^110)^n,r,F⟩
  obtain ⟨bound,hbound⟩ := selectorArenaMenuWordBound_exists [a]
  exact ⟨n,a,bound,hn,rfl,rfl,rfl,hr,hbound⟩

/-- The high selector rank theorem supplies the corresponding installable
fixed catalog, with its advertised rank and base dimensions. -/
theorem highSelectorFixedMenu_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : SelectorArenaMenuAction, ∃ bound : ℕ,
      0 < n ∧ a.rows = (2^9)^n ∧ a.inner = (2^10)^n ∧ a.cols = (2^100)^n ∧
      (a.rank : ℝ) ≤ (↑((2^10)^n : ℕ) : ℝ)^(11+ε) ∧
      (∀ z ∈ selectorArenaMenuWords [a], |z| ≤ (bound : ℤ)) := by
  obtain ⟨n,r,hn,hr,_,_,_,⟨F⟩⟩ := highIntegerSelector_exists ε hε
  let a : SelectorArenaMenuAction := ⟨(2^9)^n,(2^10)^n,(2^100)^n,r,F⟩
  obtain ⟨bound,hbound⟩ := selectorArenaMenuWordBound_exists [a]
  exact ⟨n,a,bound,hn,rfl,rfl,rfl,hr,hbound⟩

end APSPResearch

end

/-! ### merged from `SelectorCurveFormula` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Selector formulas on the full rectangular curve

`TensorSpectralRank`, `SelectorFormula` and `SelectorArenaFixedMenu` extract
integer selector formulas for two hard-coded shapes. This file proves the same
chain for every positive shape whose (sorted) rectangular curve value
(`rectangularCurve` from `RectangularCurve`) is below the advertised exponent:

* leg permutations of a tensor preserve rank bounds, hence asymptotic rank;
* the selector tensor is invariant under permutations of its three dimensions;
* every sorted natural selector shape has asymptotic rank `n^d` once
  `rectangularCurve a b c ≤ d` (over `ℂ`, then over `ℚ`);
* every matrix shape `⟨rows,inner,cols⟩` (in any order) admits a fixed scaled
  integer selector formula of rank `≤ inner^(ω+ε)` with `ω` the curve exponent
  relative to the inner dimension; the curve is homogeneous, so rational shapes
  `(a,1,k)` are covered after clearing denominators;
* an arbitrary finite list of such shapes yields an installable fixed menu.
-/

namespace APSPResearch

/-! ## Leg permutations and reindexing -/

section Permutation

variable {K X Y Z X' Y' Z' : Type} [CommSemiring K]

theorem finiteTensorRankLE_swap12 {T : X → Y → Z → K} {r : ℕ}
    (h : FiniteTensorRankLE T r) : FiniteTensorRankLE (fun y x z => T x y z) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨B,A,C,?_⟩
  intro y x z
  rw [h x y z]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem finiteTensorRankLE_swap23 {T : X → Y → Z → K} {r : ℕ}
    (h : FiniteTensorRankLE T r) : FiniteTensorRankLE (fun x z y => T x y z) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨A,C,B,?_⟩
  intro x z y
  rw [h x y z]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem finiteTensorRankLE_reindex {T : X → Y → Z → K} {r : ℕ}
    (f : X' → X) (g : Y' → Y) (k : Z' → Z)
    (h : FiniteTensorRankLE T r) :
    FiniteTensorRankLE (fun x y z => T (f x) (g y) (k z)) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  exact (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A t (f x), fun t y => B t (g y), fun t z => C t (k z), fun x y z => h _ _ _⟩

/-- Asymptotic rank is monotone along any transformation that preserves rank
bounds of all tensor powers. -/
theorem finiteTensorAsymptoticRank_le_of_power {T : X → Y → Z → K} {S : X' → Y' → Z' → K}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (h : ∀ m r : ℕ, FiniteTensorRankLE (finiteTensorPower T m) r →
      FiniteTensorRankLE (finiteTensorPower S m) r) :
    finiteTensorAsymptoticRank S ≤ finiteTensorAsymptoticRank T := by
  refine le_of_forall_gt fun R hR => ?_
  have hR0 : 0 < R := (finiteTensorAsymptoticRank_nonneg T).trans_lt hR
  obtain ⟨m,r,hm,hr,hrR⟩ := (finiteTensorAsymptoticRank_lt_iff T R hR0).1 hR
  exact (finiteTensorAsymptoticRank_lt_iff S R hR0).2 ⟨m,r,hm,h m r hr,hrR⟩

theorem finiteTensorAsymptoticRank_swap12_le [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) :
    finiteTensorAsymptoticRank (fun y x z => T x y z) ≤ finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun _ _ h => finiteTensorRankLE_swap12 h

theorem finiteTensorAsymptoticRank_swap23_le [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) :
    finiteTensorAsymptoticRank (fun x z y => T x y z) ≤ finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun _ _ h => finiteTensorRankLE_swap23 h

theorem finiteTensorAsymptoticRank_reindex_le [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (T : X → Y → Z → K) (f : X' → X) (g : Y' → Y) (k : Z' → Z) :
    finiteTensorAsymptoticRank (fun x y z => T (f x) (g y) (k z)) ≤
      finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun m _ h =>
    finiteTensorRankLE_reindex (fun (x : Fin m → X') i => f (x i))
      (fun (y : Fin m → Y') i => g (y i)) (fun (z : Fin m → Z') i => k (z i)) h

end Permutation

/-! ## The selector tensor under permutations of its dimensions -/

theorem finiteSelectorTensor_swap12_eq (K : Type) [Zero K] [One K] (a b c : ℕ) :
    finiteSelectorTensor K b a c =
      fun x y z => (fun y x z => finiteSelectorTensor K a b c x y z) x y z.swap := by
  funext x y z
  simp only [finiteSelectorTensor, Prod.fst_swap, Prod.snd_swap]
  congr 1
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₂,h₁,h₃.symm⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₂,h₁,h₃.symm⟩

theorem finiteSelectorTensor_swap23_eq (K : Type) [Zero K] [One K] (a b c : ℕ) :
    finiteSelectorTensor K a c b =
      fun x y z => (fun x z y => finiteSelectorTensor K a b c x y z) x.swap y z := by
  funext x y z
  simp only [finiteSelectorTensor, Prod.fst_swap, Prod.snd_swap]
  congr 1
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₁.symm,h₃,h₂⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₁.symm,h₃,h₂⟩

theorem finiteSelectorTensor_rankLE_swap12 {K : Type} [CommSemiring K] {a b c r : ℕ}
    (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    FiniteTensorRankLE (finiteSelectorTensor K b a c) r := by
  rw [finiteSelectorTensor_swap12_eq]
  exact finiteTensorRankLE_reindex id id Prod.swap (finiteTensorRankLE_swap12 h)

theorem finiteSelectorTensor_rankLE_swap23 {K : Type} [CommSemiring K] {a b c r : ℕ}
    (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    FiniteTensorRankLE (finiteSelectorTensor K a c b) r := by
  rw [finiteSelectorTensor_swap23_eq]
  exact finiteTensorRankLE_reindex Prod.swap id id (finiteTensorRankLE_swap23 h)

theorem finiteSelectorTensor_asymptoticRank_swap12_le (K : Type) [CommSemiring K] (a b c : ℕ) :
    finiteTensorAsymptoticRank (finiteSelectorTensor K b a c) ≤
      finiteTensorAsymptoticRank (finiteSelectorTensor K a b c) := by
  have h₁ := finiteTensorAsymptoticRank_reindex_le
    (fun (y : Fin a × Fin c) (x : Fin b × Fin c) (z : Fin a × Fin b) =>
      finiteSelectorTensor K a b c x y z) id id Prod.swap
  have h₂ := finiteTensorAsymptoticRank_swap12_le (finiteSelectorTensor K a b c)
  rw [finiteSelectorTensor_swap12_eq]
  exact h₁.trans h₂

theorem finiteSelectorTensor_asymptoticRank_swap23_le (K : Type) [CommSemiring K] (a b c : ℕ) :
    finiteTensorAsymptoticRank (finiteSelectorTensor K a c b) ≤
      finiteTensorAsymptoticRank (finiteSelectorTensor K a b c) := by
  have h₁ := finiteTensorAsymptoticRank_reindex_le
    (fun (x : Fin b × Fin c) (z : Fin a × Fin b) (y : Fin a × Fin c) =>
      finiteSelectorTensor K a b c x y z) Prod.swap id id
  have h₂ := finiteTensorAsymptoticRank_swap23_le (finiteSelectorTensor K a b c)
  rw [finiteSelectorTensor_swap23_eq]
  exact h₁.trans h₂

/-! ## The curve: symmetry, homogeneity, and the matrix-shape form -/

theorem rectangularCurve_comm (a b c : ℝ) :
    rectangularCurve a b c = rectangularCurve b a c := by
  unfold rectangularCurve
  rw [add_comm b a, mul_comm b a, mul_right_comm 4 b a]

theorem rectangularCurve_smul (m a b c : ℝ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rectangularCurve (m*a) (m*b) (m*c) = m*rectangularCurve a b c := by
  unfold rectangularCurve
  have h : (m*a+m*b)*(m*c)-m*a*(m*b) = m^2*((a+b)*c-a*b) := by ring
  have h0 : max 0 (m^2*((a+b)*c-a*b)) = m^2*max 0 ((a+b)*c-a*b) := by
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m^2), mul_zero]
  rw [h, h0]
  field_simp

/-- The curve exponent of the matrix product `⟨rows,inner,cols⟩`, in any order:
the smallest dimension is moved to the last coordinate of `rectangularCurve`
(which is symmetric in its first two coordinates). -/
noncomputable def matrixCurve (rows inner cols : ℝ) : ℝ :=
  if inner ≤ rows ∧ inner ≤ cols then rectangularCurve cols rows inner
  else if rows ≤ cols then rectangularCurve cols inner rows
  else rectangularCurve rows inner cols

theorem matrixCurve_smul (m rows inner cols : ℝ) (hm : 0 < m)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) :
    matrixCurve (m*rows) (m*inner) (m*cols) = m*matrixCurve rows inner cols := by
  unfold matrixCurve
  simp only [mul_le_mul_iff_of_pos_left hm]
  split_ifs <;> exact rectangularCurve_smul _ _ _ _ hm (by assumption) (by assumption)
    (by assumption)

/-- All pairwise dimension sums lie below the curve (the output-linear bound). -/
theorem pair_le_matrixCurve (rows inner cols : ℝ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) :
    rows+inner ≤ matrixCurve rows inner cols ∧ inner+cols ≤ matrixCurve rows inner cols ∧
      rows+cols ≤ matrixCurve rows inner cols := by
  unfold matrixCurve
  split_ifs with h₁ h₂
  · have := le_rectangularCurve cols rows inner hc hr hi
    refine ⟨?_,?_,?_⟩ <;> linarith [h₁.1, h₁.2]
  · have := le_rectangularCurve cols inner rows hc hi hr
    have : rows < inner := by
      by_contra! h
      exact h₁ ⟨h, h.trans h₂⟩
    refine ⟨?_,?_,?_⟩ <;> linarith
  · have := le_rectangularCurve rows inner cols hr hi hc
    have : cols < inner := by
      by_contra! h
      exact h₁ ⟨(h.trans (not_le.1 h₂).le), h⟩
    refine ⟨?_,?_,?_⟩ <;> linarith [not_le.1 h₂]

theorem matrixCurve_pos (rows inner cols : ℝ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) : 0 < matrixCurve rows inner cols := by
  linarith [(pair_le_matrixCurve rows inner cols hr hi hc).1]

/-- `matrixCurve` is the sorted curve value, as computed by the replay checker
(largest, middle and smallest coordinate). -/
theorem matrixCurve_eq_sorted (x y z : ℝ) :
    matrixCurve x y z =
      rectangularCurve (max x (max y z)) (x+y+z-max x (max y z)-min x (min y z))
        (min x (min y z)) := by
  unfold matrixCurve
  split_ifs with h₁ h₂
  · have hmin : min x (min y z) = y := by
      rw [min_eq_left h₁.2, min_eq_right h₁.1]
    rw [hmin]
    rcases le_total x z with h | h
    · rw [max_eq_right (h₁.2 : y ≤ z), max_eq_right h]
      congr 1; ring
    · rw [max_eq_right (h₁.2 : y ≤ z), max_eq_left h, rectangularCurve_comm]
      congr 1; ring
  · have hxy : x < y := by
      by_contra! h
      exact h₁ ⟨h, h.trans h₂⟩
    have hmin : min x (min y z) = x := min_eq_left (le_min hxy.le h₂)
    rw [hmin]
    rcases le_total y z with h | h
    · rw [max_eq_right h, max_eq_right h₂]
      congr 1; ring
    · rw [max_eq_left h, max_eq_right hxy.le, rectangularCurve_comm]
      congr 1; ring
  · have hzx : z < x := not_le.1 h₂
    have hzy : z < y := by
      by_contra! h
      exact h₁ ⟨h.trans hzx.le, h⟩
    have hmin : min x (min y z) = z := by
      rw [min_eq_right hzy.le, min_eq_right hzx.le]
    rw [hmin]
    rcases le_total x y with h | h
    · rw [max_eq_left hzy.le, max_eq_right h, rectangularCurve_comm]
      congr 1; ring
    · rw [max_eq_left hzy.le, max_eq_left h]
      congr 1; ring
/-! ## Asymptotic ranks on the curve -/

/-- Every sorted natural selector shape has asymptotic rank `n^d` over `ℂ`
whenever its curve value is at most `d`. -/
theorem convolutionSelector_asymptoticRank_curve (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℂ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  have hnz : finiteSelectorTensor ℂ (n^a) (n^b) (n^c)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩) ≠ 0 := by
    simp [finiteSelectorTensor]
  apply finiteTensorAsymptoticRank_le_of_spectral _ _ hnz
  intro f hf
  simpa only [FiniteTensorCharacter.ofSemiringHom, Nat.cast_pow] using
    convolutionCharacter_selector_value_curve (FiniteTensorCharacter.ofSemiringHom f hf)
      (FiniteTensorCharacter.ofSemiringHom_normalized f hf) n a b c d hn hc hcb hba hd

/-- The rational version of `convolutionSelector_asymptoticRank_curve`. -/
theorem convolutionSelector_asymptoticRank_curve_rat (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  have he : (fun x y z => algebraMap ℚ ℂ (finiteSelectorTensor ℚ (n^a) (n^b) (n^c) x y z)) =
      finiteSelectorTensor ℂ (n^a) (n^b) (n^c) := by
    funext x y z
    simp [finiteSelectorTensor,apply_ite]
  have h := finiteTensorAsymptoticRank_rat_le_complex
    (finiteSelectorTensor ℚ (n^a) (n^b) (n^c))
  rw [he] at h
  exact h.trans (convolutionSelector_asymptoticRank_curve n a b c d hn hc hcb hba hd)

/-- Only the last dimension needs to be the smallest. -/
theorem convolutionSelector_asymptoticRank_curve_rat_of_min (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  rcases le_total b a with hba | hab
  · exact convolutionSelector_asymptoticRank_curve_rat n a b c d hn hc hcb hba hd
  · exact (finiteSelectorTensor_asymptoticRank_swap12_le ℚ _ _ _).trans
      (convolutionSelector_asymptoticRank_curve_rat n b a c d hn hc hca hab
        (by rwa [rectangularCurve_comm]))

/-- The matrix-shape orientation: `finiteSelectorTensor _ cols rows inner` is the
tensor of `rows×inner` by `inner×cols` products (`finiteSelectorTensor_formula`).
Every positive natural shape, in any order, has asymptotic rank `n^d` once its
curve value is at most `d`. -/
theorem matrixSelector_asymptoticRank_curve_rat (n rows inner cols d : ℕ) (hn : 0 < n)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols)
    (hd : matrixCurve rows inner cols ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^cols) (n^rows) (n^inner)) ≤
      (n^d : ℕ) := by
  unfold matrixCurve at hd
  split_ifs at hd with h₁ h₂
  · exact convolutionSelector_asymptoticRank_curve_rat_of_min n cols rows inner d hn hi
      (by exact_mod_cast h₁.2) (by exact_mod_cast h₁.1) hd
  · have hri : rows < inner := by
      by_contra! h
      exact h₁ ⟨by exact_mod_cast h, (by exact_mod_cast h : (inner : ℝ) ≤ rows).trans h₂⟩
    exact (finiteSelectorTensor_asymptoticRank_swap23_le ℚ _ _ _).trans
      (convolutionSelector_asymptoticRank_curve_rat_of_min n cols inner rows d hn hr
        (by exact_mod_cast h₂) hri.le hd)
  · have hcr : cols < rows := by exact_mod_cast not_le.1 h₂
    have hci : cols < inner := by
      by_contra! h
      exact h₁ ⟨(by exact_mod_cast h : (inner : ℝ) ≤ cols).trans (not_le.1 h₂).le,
        by exact_mod_cast h⟩
    exact (finiteSelectorTensor_asymptoticRank_swap12_le ℚ _ _ _).trans
      ((finiteSelectorTensor_asymptoticRank_swap23_le ℚ _ _ _).trans
        (convolutionSelector_asymptoticRank_curve_rat_of_min n rows inner cols d hn hc
          hcr.le hci.le hd))

/-! ## Integer selector formulas on the curve -/

/-- Generalizes `lowIntegerSelector_exists` and `highIntegerSelector_exists` to
every positive natural shape `⟨rows,inner,cols⟩` (in any order). The exponent `ω`
is measured against the inner dimension: the shape is `(rows/inner, 1, cols/inner)`
and `ω` is any bound for its curve value. The advertised rank is
`inner^(ω+ε)`, and the three padding inequalities needed by
`tiledSelectorScalarWork_log_le` are included. -/
theorem curveIntegerSelector_exists (rows inner cols : ℕ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) (ω : ℝ)
    (hω : matrixCurve rows inner cols ≤ ω*inner) (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) ≤ (↑((2^inner)^n : ℕ) : ℝ)^(ω+ε) ∧
      (2^rows)^n*(2^inner)^n ≤ r ∧ (2^inner)^n*(2^cols)^n ≤ r ∧ (2^rows)^n*(2^cols)^n ≤ r ∧
      Nonempty (ScaledIntegerSelectorFormula ((2^rows)^n) ((2^inner)^n) ((2^cols)^n) r) := by
  have hr' : (0 : ℝ) < rows := by exact_mod_cast hr
  have hi' : (0 : ℝ) < inner := by exact_mod_cast hi
  have hc' : (0 : ℝ) < cols := by exact_mod_cast hc
  obtain ⟨hpri,hpic,hprc⟩ := pair_le_matrixCurve _ _ _ hr' hi' hc'
  have hcurve := matrixCurve_pos _ _ _ hr' hi' hc'
  -- Scale the shape so that the integer rounding of the exponent is absorbed by `ε`.
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(inner*ε))
  have hm' : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2/(inner*ε)).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have hmie : 2 < (m : ℝ)*inner*ε := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < inner*ε)).1 hm
    linarith
  have hω0 : 0 ≤ (m : ℝ)*(ω*inner) := mul_nonneg hm'.le (hcurve.le.trans hω)
  let d := ⌈(m : ℝ)*(ω*inner)⌉₊
  have hdlo : (m : ℝ)*(ω*inner) ≤ d := Nat.le_ceil _
  have hdhi : (d : ℝ) < (m : ℝ)*(ω*inner)+1 := Nat.ceil_lt_add_one hω0
  have hscaled : matrixCurve (↑(m*rows)) (↑(m*inner)) (↑(m*cols)) ≤ d := by
    push_cast
    rw [matrixCurve_smul _ _ _ _ hm' hr' hi' hc']
    exact (mul_le_mul_of_nonneg_left hω hm'.le).trans hdlo
  have hpair (x y : ℕ) (hxy : (x : ℝ)+y ≤ matrixCurve rows inner cols) : m*x+m*y ≤ d := by
    have : ((m*x+m*y : ℕ) : ℝ) ≤ d := by
      push_cast
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (hxy.trans hω) hm'.le).trans hdlo
    exact_mod_cast this
  have hrank := matrixSelector_asymptoticRank_curve_rat 2 (m*rows) (m*inner) (m*cols) d
    (by decide) (Nat.mul_pos hm0 hr) (Nat.mul_pos hm0 hi) (Nat.mul_pos hm0 hc) hscaled
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hrank
  obtain ⟨n,r,hn,hrR,hab,hac,hbc,⟨F⟩,_⟩ :=
    fixedIntegerSelectors_of_rank (a := m*cols) (b := m*rows) (c := m*inner) (w := d) 1
      one_pos (by simpa only [add_comm] using hpair cols rows (by linarith))
      (by simpa only [add_comm] using hpair cols inner (by linarith))
      (hpair rows inner hpri) hrank
  have hpow (x : ℕ) : (2^(m*x))^n = (2^x)^(m*n) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  simp only [hpow] at hab hac hbc
  rw [hpow, hpow, hpow] at F
  refine ⟨m*n,r,Nat.mul_pos hm0 hn,?_,hbc,by simpa only [mul_comm] using hac,
    by simpa only [mul_comm] using hab,⟨F⟩⟩
  apply hrR.le.trans
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ## Rational shapes -/

/-- A requested menu shape: base dimensions `2^rows × 2^inner × 2^cols` (before
the tensor power), with rank exponent `exponent` measured against the inner side.
The action shape `(a,1,k)` of the price model is `(rows/inner, 1, cols/inner)`. -/
structure SelectorCurveShape where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  exponent : ℝ

/-- Positive dimensions and an exponent above the curve value of the shape. -/
def SelectorCurveShape.Admissible (s : SelectorCurveShape) : Prop :=
  0 < s.rows ∧ 0 < s.inner ∧ 0 < s.cols ∧
    matrixCurve s.rows s.inner s.cols ≤ s.exponent*s.inner

/-- The natural shape obtained from the rational action shape `(a,1,k)` by
clearing denominators. -/
def SelectorCurveShape.ofRational (a k : ℚ) (ω : ℝ) : SelectorCurveShape :=
  ⟨a.num.toNat*k.den, a.den*k.den, k.num.toNat*a.den, ω⟩

theorem SelectorCurveShape.ofRational_spec (a k : ℚ) (ha : 0 < a) (hk : 0 < k) (ω : ℝ)
    (hω : matrixCurve a 1 k ≤ ω) :
    let s := SelectorCurveShape.ofRational a k ω
    s.Admissible ∧ (s.rows : ℝ) = a*s.inner ∧ (s.cols : ℝ) = k*s.inner := by
  intro s
  have hnum (q : ℚ) (hq : 0 < q) : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have h : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq).le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
  have hq (q : ℚ) : (q : ℝ) = (q.num : ℝ)/(q.den : ℝ) := by
    rw [Rat.cast_def]
  have hden (q : ℚ) : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hrows : (s.rows : ℝ) = a*s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul, hnum a ha, hq a]
    field_simp [(hden a).ne']
  have hcols : (s.cols : ℝ) = k*s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul, hnum k hk, hq k]
    field_simp [(hden k).ne']
  have hinner : (0 : ℝ) < s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul]
    exact mul_pos (hden a) (hden k)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨?_,?_,?_,?_⟩,hrows,hcols⟩
  · have : (0 : ℝ) < s.rows := by rw [hrows]; positivity
    exact_mod_cast this
  · exact_mod_cast hinner
  · have : (0 : ℝ) < s.cols := by rw [hcols]; positivity
    exact_mod_cast this
  · have h := matrixCurve_smul (s.inner : ℝ) a 1 k hinner ha' one_pos hk'
    rw [mul_one, mul_comm _ (a : ℝ), mul_comm _ (k : ℝ), ← hrows, ← hcols] at h
    rw [h, mul_comm]
    exact mul_le_mul_of_nonneg_right hω hinner.le

/-! ## Fixed menus on the curve -/

/-- An installed action realizes a requested shape at some tensor power `n`, with
the advertised rank `inner^(exponent+ε)` and the three padding inequalities used by
`tiledSelectorScalarWork_log_le`. -/
def SelectorCurveShape.Realizes (s : SelectorCurveShape) (ε : ℝ)
    (a : SelectorArenaMenuAction) : Prop :=
  ∃ n : ℕ, 0 < n ∧ a.rows = (2^s.rows)^n ∧ a.inner = (2^s.inner)^n ∧ a.cols = (2^s.cols)^n ∧
    (a.rank : ℝ) ≤ (a.inner : ℝ)^(s.exponent+ε) ∧
    a.rows*a.inner ≤ a.rank ∧ a.inner*a.cols ≤ a.rank ∧ a.rows*a.cols ≤ a.rank

theorem SelectorCurveShape.action_exists (s : SelectorCurveShape) (hs : s.Admissible)
    (ε : ℝ) (hε : 0 < ε) : ∃ a : SelectorArenaMenuAction, s.Realizes ε a := by
  obtain ⟨hr,hi,hc,hω⟩ := hs
  obtain ⟨n,r,hn,hrank,hri,hic,hrc,⟨F⟩⟩ :=
    curveIntegerSelector_exists s.rows s.inner s.cols hr hi hc s.exponent hω ε hε
  exact ⟨⟨_,_,_,r,F⟩,n,hn,rfl,rfl,rfl,hrank,hri,hic,hrc⟩

/-- The installed dimensions are the inner dimension raised to the action exponents,
as required by `tiledSelectorScalarWork_log_le` and `tiledProduct_log_correct`. -/
theorem SelectorCurveShape.Realizes.dims_rpow {s : SelectorCurveShape} {ε : ℝ}
    {a : SelectorArenaMenuAction} (h : s.Realizes ε a) (hi : 0 < s.inner) :
    1 < a.inner ∧ (a.rows : ℝ) = (a.inner : ℝ)^((s.rows : ℝ)/s.inner) ∧
      (a.cols : ℝ) = (a.inner : ℝ)^((s.cols : ℝ)/s.inner) := by
  obtain ⟨n,hn,hr,hin,hc,_⟩ := h
  have hi' : (0 : ℝ) < s.inner := by exact_mod_cast hi
  have key (x : ℕ) : (((2^x)^n : ℕ) : ℝ) = (((2^s.inner)^n : ℕ) : ℝ)^((x : ℝ)/s.inner) := by
    push_cast
    simp only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
  rw [hr, hin, hc]
  exact ⟨Nat.one_lt_pow hn.ne' (Nat.one_lt_two_pow hi.ne'), key _, key _⟩
/-- Generalizes `lowSelectorFixedMenu_exists` and `highSelectorFixedMenu_exists`
to a single action at any admissible shape. -/
theorem curveSelectorFixedMenu_single_exists (s : SelectorCurveShape) (hs : s.Admissible)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : SelectorArenaMenuAction, ∃ bound : ℕ,
      0 < n ∧ a.rows = (2^s.rows)^n ∧ a.inner = (2^s.inner)^n ∧ a.cols = (2^s.cols)^n ∧
      (a.rank : ℝ) ≤ (↑((2^s.inner)^n : ℕ) : ℝ)^(s.exponent+ε) ∧
      (∀ z ∈ selectorArenaMenuWords [a], |z| ≤ (bound : ℤ)) := by
  obtain ⟨a,n,hn,hrows,hinner,hcols,hrank,_⟩ := s.action_exists hs ε hε
  obtain ⟨bound,hbound⟩ := selectorArenaMenuWordBound_exists [a]
  exact ⟨n,a,bound,hn,hrows,hinner,hcols,hinner ▸ hrank,hbound⟩

/-- Every finite list of admissible shapes yields one installable fixed menu, in
the same order, whose words fit a single menu-dependent bound. -/
theorem curveSelectorFixedMenu_exists (shapes : List SelectorCurveShape)
    (hshapes : ∀ s ∈ shapes, s.Admissible) (ε : ℝ) (hε : 0 < ε) :
    ∃ menu : List SelectorArenaMenuAction, ∃ bound : ℕ,
      List.Forall₂ (fun s a => s.Realizes ε a) shapes menu ∧
      (∀ z ∈ selectorArenaMenuWords menu, |z| ≤ (bound : ℤ)) := by
  have hmenu : ∃ menu : List SelectorArenaMenuAction,
      List.Forall₂ (fun s a => s.Realizes ε a) shapes menu := by
    induction shapes with
    | nil => exact ⟨[],List.Forall₂.nil⟩
    | cons s tail ih =>
      obtain ⟨a,ha⟩ := s.action_exists (hshapes s List.mem_cons_self) ε hε
      obtain ⟨menu,hmenu⟩ := ih fun t ht => hshapes t (List.mem_cons_of_mem s ht)
      exact ⟨a::menu,List.Forall₂.cons ha hmenu⟩
  obtain ⟨menu,hmenu⟩ := hmenu
  obtain ⟨bound,hbound⟩ := selectorArenaMenuWordBound_exists menu
  exact ⟨menu,bound,hmenu,hbound⟩

/-- Rational action shapes `(a,1,k)`: every finite list of them, each with an
exponent above its curve value, yields one installable fixed menu. -/
theorem rationalCurveSelectorFixedMenu_exists (shapes : List (ℚ × ℚ × ℝ))
    (hshapes : ∀ x ∈ shapes, 0 < x.1 ∧ 0 < x.2.1 ∧ matrixCurve x.1 1 x.2.1 ≤ x.2.2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ menu : List SelectorArenaMenuAction, ∃ bound : ℕ,
      List.Forall₂ (fun x a =>
        (SelectorCurveShape.ofRational x.1 x.2.1 x.2.2).Realizes ε a) shapes menu ∧
      (∀ z ∈ selectorArenaMenuWords menu, |z| ≤ (bound : ℤ)) := by
  obtain ⟨menu,bound,hmenu,hbound⟩ := curveSelectorFixedMenu_exists
    (shapes.map fun x => SelectorCurveShape.ofRational x.1 x.2.1 x.2.2)
    (by
      intro s hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hs
      obtain ⟨ha,hk,hω⟩ := hshapes x hx
      exact (SelectorCurveShape.ofRational_spec x.1 x.2.1 ha hk x.2.2 hω).1) ε hε
  exact ⟨menu,bound,List.forall₂_map_left_iff.1 hmenu,hbound⟩

end APSPResearch

end

/-! ### merged from `FrontierH2_MixShape` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 4: one tile shape per mixture

A mixture of actions `j` with weights `λ_j` on one incidence class needs tiles whose costs
are the weighted costs. All three costs are linear in `(W_j z_j, k_j z_j, a_j z_j, z_j)`, so
the *z-weighted common shape*

  `a* = Σ λ_j a_j z_j / z̄`, `k* = Σ λ_j k_j z_j / z̄`, `W* = Σ λ_j W_j z_j / z̄`, `z̄ = Σ λ_j z_j`

has exactly the mixture's costs (`mixShape_costs`, proved). A single tile of shape `(a*,1,k*)`
and exponent `W*` exists if `W* ≥ Ω(a*,1,k*)`. This follows from `W_j ≥ Ω(a_j,1,k_j)` and
the convexity of `Ω` on `0 < a ≤ 1 ≤ k` (`matrixCurve_convexOn`, Jensen in
`mixShape_curve_le`). No tensor product of tiles is needed.

Numerical check: exact-rational midpoint convexity on random pairs (scratch `mix/shape2.py`
on the witness menu box, `mix/shape3.py` on `a ∈ (0,1], k ∈ [1,500]`) found worst defect
`0` (no violation).

Parts: `mixOmega_eq_matrixCurve` (S), `matrixCurve_convexOn` (M), `mixShape_curve_le` (S),
`mixShape_mesh` (S). Proved: `mixShape_costs`, `mixTile_exists`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

/-- The shape domain of the witness actions (inner side normalised to `1`). -/
def ShapeDom : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2}

/-- (S) The replay curve value is `matrixCurve`: both sort the three sides and apply
`rectangularCurve`, which is symmetric in its first two arguments (`rectangularCurve_comm`). -/
theorem mixOmega_eq_matrixCurve (a k : ℚ) (ha : 0 < a) (hk : 0 < k) :
    ((mixOmega a k : ℚ) : ℝ) = matrixCurve a 1 k := by
  sorry

/-- (M) Convexity of the curve on the witness shape domain. On `a ≤ 1 ≤ k` the value is
`k+1+max(0,(k+1)a-k)²/(4ka)`. The claim is joint convexity of the quotient on the region
where the bracket is positive, plus the `C¹` gluing along `(k+1)a = k`. Checked numerically
(exact rationals, no violation). -/
theorem matrixCurve_convexOn : ConvexOn ℝ ShapeDom (fun p : ℝ × ℝ => matrixCurve p.1 1 p.2) := by
  sorry

/-- The z-weight of a mixture. -/
def mixZBar {ι : Type*} (s : Finset ι) (lam z : ι → ℝ) : ℝ := ∑ i ∈ s, lam i*z i

/-- The z-weighted average of a per-action quantity. -/
def mixAvg {ι : Type*} (s : Finset ι) (lam z f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, lam i*f i*z i)/mixZBar s lam z

/-- (proved) The weighted costs are the costs of the common shape:
`Σ λ_j (W_j-k_j-c) z_j = (W*-k*-c) z̄`. -/
theorem mixShape_costs {ι : Type*} (s : Finset ι) (lam z W k : ι → ℝ) (c : ℝ)
    (hz : mixZBar s lam z ≠ 0) :
    (∑ i ∈ s, lam i*((W i-k i-c)*z i)) =
      (mixAvg s lam z W-mixAvg s lam z k-c)*mixZBar s lam z := by
  unfold mixAvg
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hz, div_mul_cancel₀ _ hz]
  unfold mixZBar
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- (S) Jensen for the common shape: if every action lies above the curve then so does the
common shape. Proof: `ConvexOn.map_sum_le` with weights `λ_j z_j / z̄`. -/
theorem mixShape_curve_le {ι : Type*} (s : Finset ι) (lam z a k W : ι → ℝ) (ξ : ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hz : ∀ i ∈ s, 0 ≤ z i) (hzbar : 0 < mixZBar s lam z)
    (hdom : ∀ i ∈ s, (a i, k i) ∈ ShapeDom) (hW : ∀ i ∈ s, matrixCurve (a i) 1 (k i)+ξ ≤ W i) :
    (mixAvg s lam z a, mixAvg s lam z k) ∈ ShapeDom ∧
      matrixCurve (mixAvg s lam z a) 1 (mixAvg s lam z k)+ξ ≤ mixAvg s lam z W := by
  sorry

/-- (S) A finite rational mesh above the shape box: every real shape in
`[a₀,1] × [1,k₁]` has a mesh point within `η` above it in both coordinates, inside the
domain. Rounding the shape up costs at most `Lip(Ω)·η` in the exponent. -/
theorem mixShape_mesh (a₀ k₁ η : ℚ) (ha₀ : 0 < a₀) (hη : 0 < η) :
    ∃ mesh : List (ℚ × ℚ), (∀ p ∈ mesh, 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2) ∧
      ∀ a k : ℝ, (a₀ : ℝ) ≤ a → a ≤ 1 → 1 ≤ k → k ≤ k₁ →
        ∃ p ∈ mesh, a ≤ p.1 ∧ (p.1 : ℝ) ≤ a+η ∧ k ≤ p.2 ∧ (p.2 : ℝ) ≤ k+η := by
  sorry

/-- (proved) A rational common shape above the curve is realised by one installed tile. -/
theorem mixTile_exists (a k : ℚ) (ha : 0 < a) (hk : 0 < k) (W : ℝ)
    (hW : matrixCurve a 1 k ≤ W) (ε : ℝ) (hε : 0 < ε) :
    let s := SelectorCurveShape.ofRational a k W
    (s.rows : ℝ) = a*s.inner ∧ (s.cols : ℝ) = k*s.inner ∧
      ∃ act : SelectorArenaMenuAction, s.Realizes ε act := by
  intro s
  obtain ⟨hs,hr,hc⟩ := SelectorCurveShape.ofRational_spec a k ha hk W hW
  exact ⟨hr,hc,SelectorCurveShape.action_exists s hs ε hε⟩

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.mixShape_costs
#print axioms APSPResearch.Mix.mixTile_exists

end

/-! ### merged from `OracleWalshDenseSweepContext` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Context layout consumed by the native dense sweep job. -/
def walshDenseSweepContextWords (slices middleCap bands blocks fr powers bits decodeDst
    digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth
    encDst : ℕ) : List ℤ :=
  [slices,middleCap,bands,blocks,fr,powers,bits,decodeDst,digitSide,n,p,encPowers,encBits,
    tmp,width,k,sideTable,blockTable,walshPowers,bandWidth,encDst]

private def walshDenseSweepContextExprs : List Expr :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21].map v

def walshDenseSweepContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 walshDenseSweepContextExprs

def walshDenseSweepContextTime : ℕ :=
  selectorArenaEmitTime (v 0) walshDenseSweepContextExprs

theorem walshDenseSweepContextTime_eq : walshDenseSweepContextTime = 107 := rfl

theorem walshDenseSweepContext_meets {lim : Limits} {P : Program}
    {d entry dst slices middleCap bands blocks fr powers bits decodeDst digitSide n p encPowers
      encBits tmp width k sideTable blockTable walshPowers bandWidth encDst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some walshDenseSweepContextBody)
    (hDst : dst+21 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let words := walshDenseSweepContextWords slices middleCap bands blocks fr powers bits decodeDst
      digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst
    (∀ z ∈ words, |z| ≤ lim.word) →
    Meets lim P entry d ((dst : ℤ)::words) μ walshDenseSweepContextTime (fun _ out =>
      (∀ i < 21, out (dst+i) = words[i]!) ∧ SameOutside μ out dst 21) := by
  intro words hFit
  apply Meets.of_body he
  let loc := (dst : ℤ)::words
  have hBase (mem : ℕ → ℤ) : (v 0).Gives lim ⟨frame loc,mem⟩ (dst : ℤ) := by
    light_side [loc]
  have hLen : walshDenseSweepContextExprs.length = words.length := rfl
  have hRoom : dst+0+walshDenseSweepContextExprs.length ≤ lim.space := by
    simpa [walshDenseSweepContextExprs] using hDst
  unfold walshDenseSweepContextBody walshDenseSweepContextTime
  refine (selectorArenaEmit_ends loc (v 0) dst 0 walshDenseSweepContextExprs words μ
    hLen hRoom hSpace hBase ?_).mono le_rfl ?_
  · intro i hi mem
    have hj : i < words.length := by omega
    have hWord := hFit (words.get ⟨i,hj⟩) (List.get_mem _ _)
    have hi' : i < 21 := hi
    interval_cases i <;> light_side [walshDenseSweepContextExprs,walshDenseSweepContextWords,loc,words]
  · intro out hOut
    obtain ⟨hSeg,hFrame⟩ := hOut
    refine ⟨?_,by simpa [walshDenseSweepContextExprs] using hFrame⟩
    intro i hi
    have hj : i < words.length := hi
    have h := hSeg.get hj
    simpa [getElem!_pos, hj] using h

end APSPResearch

end

/-! ### merged from `OracleWalshBandLookupRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- From the two actual raw selector words and the locator matrices, read
the required packed Walsh coefficient. The arithmetic front-end forms the
three ranks, the context loads the native table geometry, and the ranked
lookup handles both genuine and padded middle coordinates. -/
theorem walshBandLookup_fromFlatTable_meets
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool)
    {lim : Limits} {P : Program} {depth entry pRank pRow pCtx pRanked pMod pQuot pLookup
      gamma xi normalPtr oppositePtr ctx base fr powers divisionBits : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin (oracleUnitPackedLayout x index hp).middleBits)
      (Fin ((oracleUnitPackedLayout x index hp).middleBits+(oracleUnitPackedLayout x index hp).outerBits))
      (ZMod 2))
    (Ξ : Matrix (Fin (oracleUnitPackedLayout x index hp).outerBits)
      (Fin ((oracleUnitPackedLayout x index hp).middleBits+(oracleUnitPackedLayout x index hp).outerBits))
      (ZMod 2))
    (normal : Fin ((oracleUnitPackedLayout x index hp).middleBits+
      (oracleUnitPackedLayout x index hp).outerBits) → Fin 4)
    (opposite : Fin ((oracleUnitPackedLayout x index hp).middleBits+
      (oracleUnitPackedLayout x index hp).outerBits) → Fin 3) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := layout.outerBits
    let start := walshMiddleBlockStart x index
    let vertices := walshMiddleBlockVertices x index
    let capacity := 2^M*2^M
    let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    let h' := if right then h.swap else h
    let f := walshRawAddress Ξ opposite 1
    let rank := (walshMiddleLayout M h').val
    P[entry]? = some (walshBandLocatorRanksBody pRank pCtx) →
    P[pRank]? = some (walshLocatorRankBody pRow) →
    P[pRow]? = some walshLocatorParityRowBody →
    P[pCtx]? = some (walshRankedLookupContextBody pRanked) →
    P[pRanked]? = some (walshRankedNativeLookupBody pMod pQuot pLookup) →
    P[pMod]? = some emodBody →
    P[pQuot]? = some exactQuotientBody →
    P[pLookup]? = some walshNativeLookupBody →
    depth+2 < lim.depth →
    (∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ)) →
    (∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ)) →
    (∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ)) →
    (∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ)) →
    normalPtr+(M+k) ≤ lim.space → oppositePtr+(M+k) ≤ lim.space →
    gamma+M*(M+k) ≤ lim.space → xi+k*(M+k) ≤ lim.space → ctx+9 ≤ lim.space →
    8 ≤ lim.word → (x.n : ℤ) ≤ lim.word → ((2^k : ℕ) : ℤ) ≤ lim.word →
    Emod.Pre lim x.p capacity fr →
    start ≤ x.n → vertices ≤ 2^divisionBits → (x.p : ℤ)*(2 : ℤ)^divisionBits ≤ lim.word →
    Seg μ powers (powList 2 divisionBits) → powers+divisionBits ≤ fr →
    base+(x.n*x.p)*2^k ≤ fr →
    (∀ j : Fin 9, μ (ctx+j.val) =
      ([base,x.n,x.p,2^k,start,vertices,fr,powers,divisionBits] : List ℤ).get j) →
    (∀ i < (x.n*x.p)*2^k, μ (base+i) = oracleWalshUnitFlatTable hs hp source right i) →
    Meets lim P entry depth [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,ctx] μ
      (2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+
        (emodTime rank x.p+exactQuotientTime divisionBits+walshNativeLookupTime+90+50)+115)
      (fun ret out =>
        ret = ∑ a, binaryWalsh a f * (if right then layout.right source h' a else layout.left source h' a) ∧
          Kept μ out fr) := by
  intro layout M k start vertices capacity h h' f rank he hRank hRow hCtx hRanked hMod hQuot hLookup hDepth hN hO hΓ hΞ
    hNRegion hORegion hGRegion hXRegion hCRegion hEight hn hwidth hmod hstart hvertices
    hmax hpow hpowRegion hTable hFields hRead
  have hw := hmod.word
  have hfr := hmod.free
  have hspace := hmod.space
  have hCapacity : (capacity : ℤ) ≤ lim.word := by omega
  have hrank : rank < capacity := (walshMiddleLayout M h').isLt
  have hRankFit : (rank : ℤ) ≤ lim.word :=
    (by exact_mod_cast hrank.le : (rank : ℤ) ≤ (capacity : ℤ)).trans hCapacity
  have hFreqFit : ((walshWordIndex k f).val : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshWordIndex k f).isLt.le : _ ≤ ((2^k : ℕ) : ℤ)).trans hwidth
  have hpFit : (x.p : ℤ) ≤ lim.word := by omega
  have hCtxFit : (ctx : ℤ) ≤ lim.word := by omega
  have hRankLookup := walshRankedUnitLookup_fromFlatTable_meets (d := depth+2)
    hs hp source right h' f hRanked hMod hQuot hLookup (by omega) hmod hrank.le
    hstart hvertices hmax hpow hpowRegion hTable ⟨hn,hpFit,hwidth⟩ hRead
  have h0 : μ ctx = (base : ℤ) := by simpa using hFields ⟨0,by decide⟩
  have h1 : μ (ctx+1) = (x.n : ℤ) := hFields ⟨1,by decide⟩
  have h2 : μ (ctx+2) = (x.p : ℤ) := hFields ⟨2,by decide⟩
  have h3 : μ (ctx+3) = ((2^k : ℕ) : ℤ) := hFields ⟨3,by decide⟩
  have h4 : μ (ctx+4) = (start : ℤ) := hFields ⟨4,by decide⟩
  have h5 : μ (ctx+5) = (vertices : ℤ) := hFields ⟨5,by decide⟩
  have h6 : μ (ctx+6) = (fr : ℤ) := hFields ⟨6,by decide⟩
  have h7 : μ (ctx+7) = (powers : ℤ) := hFields ⟨7,by decide⟩
  have h8 : μ (ctx+8) = (divisionBits : ℤ) := hFields ⟨8,by decide⟩
  have hAbs (z : ℕ) : |(z : ℤ)| = z := abs_of_nonneg (by positivity)
  have hVer : vertices ≤ x.n := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hCtxArgs : ∀ j < 9, |μ (ctx+j)| ≤ lim.word := by
    intro j hj
    interval_cases j <;>

      simp only [Nat.add_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,hAbs] <;> omega
  have hSink := walshRankedLookupContext_meets (d := depth+1) hCtx (by omega) hCRegion hspace hEight
    hRankFit hFreqFit hCtxArgs
    (by simpa only [h0,h1,h2,h3,h4,h5,h6,h7,h8] using hRankLookup)
  exact walshBandLocatorRanks_meets right Γ Ξ normal opposite he hRank hRow (by omega)
    hN hO hΓ hΞ hNRegion hORegion hGRegion hXRegion hspace (by omega) hCtxFit hCapacity hwidth hSink

end APSPResearch

end

/-! ### merged from `OracleWalshGlobalOperandRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Count a selected raw symbol in a dense selector word. -/
def walshRawCountBody : Stmt :=
  .for 4 (v 1) (.ite (M (v 0 +' v 4) =' v 2) (.set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

def walshRawCountTime (len : ℕ) : ℕ := 40*len+20

def walshRawCount (word : ℕ → ℕ) (symbol len : ℕ) : ℕ :=
  ((Finset.range len).filter (fun j => word j = symbol)).card

theorem walshRawCount_succ (word : ℕ → ℕ) (symbol j : ℕ) :
    walshRawCount word symbol (j+1) =
      walshRawCount word symbol j + if word j = symbol then 1 else 0 := by
  simp only [walshRawCount, Finset.card_filter, Finset.sum_range_succ]

theorem walshRawCount_meets
    {lim : Limits} {P : Program} {d entry ptr len symbol : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (he : P[entry]? = some walshRawCountBody)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hPtr : ptr+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSymbol : (symbol : ℤ) ≤ lim.word) (_hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,len,symbol] μ (walshRawCountTime len) (fun ret mem =>
      ret = (walshRawCount word symbol len : ℤ) ∧ mem = μ) := by
  apply Meets.of_body he
  unfold walshRawCountBody walshRawCountTime
  let state := fun j count => State.mk (frame [ptr,len,symbol,count,j]) μ
  refine Ends.next (40*len+10)
    (Ends.for (fun j σ => σ = state j (walshRawCount word symbol j)) len 30
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [ptr,len,symbol]) 4 0, μ⟩ : State) = state 0 0
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑len,↑symbol] 2
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      rfl
    · simpa [state,hi] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have hval := hRead j hj
    have hvalZ : μ ((ptr : ℤ)+(j : ℤ)).toNat = (word j : ℤ) := by
      change μ ((ptr+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hval
    have hfit := hFit j hj
    have hcount : walshRawCount word symbol j ≤ j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    refine Ends.iteLast ?_ ?_ (by light_side [state,hvalZ]) (by light_time)
    · intro h
      have hh : word j = symbol := by
        simpa [state,Cond.Holds,Expr.val,frame,hval] using h
      refine Ends.setTo ((walshRawCount word symbol j : ℤ)+1) ?_ (by light_side [state]) (by light_time)
      simp [state,setLocal,update_frame_setLocal,walshRawCount_succ,hh]
    · intro h
      have hh : word j ≠ symbol := by
        simpa [state,Cond.Holds,Expr.val,frame,hval] using h
      exact Ends.skip (by simp [state,update_frame_setLocal,walshRawCount_succ,hh])
  · rintro _ _ rfl
    have hc : walshRawCount word symbol len ≤ len := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact Ends.setTo (walshRawCount word symbol len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

/-- The runtime dense scan counts the same rare sites as the finite raw word. -/
theorem walshRawCount_fin_meets
    {lim : Limits} {P : Program} {d entry ptr len alphabet : ℕ} {μ : ℕ → ℤ}
    (word : Fin len → Fin alphabet) (symbol : Fin alphabet)
    (he : P[entry]? = some walshRawCountBody)
    (hRead : ∀ j : Fin len, μ (ptr+j.val) = ((word j).val : ℤ))
    (hFit : (alphabet : ℤ) ≤ lim.word)
    (hPtr : ptr+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,len,symbol.val] μ (walshRawCountTime len) (fun ret mem =>
      ret = ((Finset.univ.filter (fun j => word j = symbol)).card : ℤ) ∧ mem = μ) := by
  let w : ℕ → ℕ := fun j => if h : j < len then (word ⟨j,h⟩).val else 0
  have hEq : walshRawCount w symbol.val len = (Finset.univ.filter (fun j => word j = symbol)).card := by
    simp only [walshRawCount,Finset.card_filter]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [w,j.isLt,Fin.ext_iff]
  refine (walshRawCount_meets w he (fun j hj => ?_) (fun j hj => ?_) hPtr hSpace
    (by have := symbol.isLt; omega) hOne).mono le_rfl ?_
  · simpa [w,hj] using hRead ⟨j,hj⟩
  · have := (word ⟨j,hj⟩).isLt
    simp only [w,dif_pos hj]
    omega
  · intro ret out h
    simpa only [hEq] using h


/-- Exactly the normal word's valid, catalogued private mask is eligible. -/
def walshGlobalGood {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) : Prop :=
  ∃ hc : (alignedNormalPrivate normal).card = M, ⟨alignedNormalPrivate normal,hc⟩ ∈ good

theorem walshGlobalRead_eq_zero_of_not_good {M k : ℕ} (right : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (normal : Fin (M+k) → Fin 4)
    (opposite : Fin (M+k) → Fin 3) (h : ¬ walshGlobalGood good normal) :
    walshGlobalRead right good Γ Ξ band normal opposite = 0 := by
  unfold walshGlobalRead
  split
  · rename_i hc
    have hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∉ good :=
      fun hh => h ⟨hc,hh⟩
    simp [hg]
  · rfl

/-- Read a weighted global operand. The good-block callback runs only on a
matching signed run, and misses return before evaluating the coefficient. -/
def walshGlobalOperandBody (pCount pGood pRead : ℕ) : Stmt :=
  .call pCount [v 0,v 2,k 3] 7 ;;
  .call pCount [v 1,v 2,k 2] 8 ;;
  .ite (v 3 =' k 1) (.set 9 (v 7 -' v 8)) (.set 9 (v 8 -' v 7)) ;;
  .ite (v 9 =' v 4)
    (.call pGood [v 0,v 2,v 6] 10 ;;
      .ite (v 10 =' k 1)
        (.call pRead [v 0,v 1,v 3,v 6] 11 ;;
          .set 0 (M (v 5 +' v 7) *' v 11))
        (.set 0 (k 0)))
    (.set 0 (k 0))

open Classical in
theorem walshGlobalOperand_meets
    {lim : Limits} {P : Program} {d entry pCount pGood pRead normalPtr oppositePtr powers ctx fr
      M k goodFuel readFuel : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hDepth : d < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hNRegion : normalPtr+(M+k) ≤ lim.space) (hORegion : oppositePtr+(M+k) ≤ lim.space)
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hPowRegion : powers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (_hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hGood : Meets lim P pGood (d+1) [normalPtr,((M+k : ℕ) : ℤ),ctx] μ goodFuel (fun ret out =>
      ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ))
    (hRead : walshGlobalGood good normal →
      Meets lim P pRead (d+1) [normalPtr,oppositePtr,walshLocatorBitWord right,ctx] μ readFuel
        (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧ Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx] μ
      (2*walshRawCountTime (M+k)+goodFuel+readFuel+150) (fun ret out =>
        ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧ Kept μ out fr) := by
  apply Meets.of_body he
  let nc := (alignedNormalRare normal).card
  let oc := (alignedOppositeRare opposite).card
  let actual := walshGlobalRun right normal opposite
  have hn : nc ≤ M+k := (Finset.card_filter_le _ _).trans_eq (by simp)
  have ho : oc ≤ M+k := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hWeight' : (2 : ℤ)^nc ≤ lim.word :=
    (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hn).trans hWeight
  have hCountN := walshRawCount_fin_meets (d := d+1) normal 3 hCount hN hFour hNRegion hSpace (by omega)
  have hCountO := walshRawCount_fin_meets (d := d+1) opposite 2 hCount hO (by omega)
    hORegion hSpace (by omega)
  change Meets lim P pCount (d+1) _ μ _ (fun ret out => ret = (nc : ℤ) ∧ out = μ) at hCountN
  change Meets lim P pCount (d+1) _ μ _ (fun ret out => ret = (oc : ℤ) ∧ out = μ) at hCountO
  unfold walshGlobalOperandBody
  light_call hCountN using walshLocatorBitWord with nret mem hnPost
  obtain ⟨hnret,hnMem⟩ := hnPost
  subst mem nret
  light_call hCountO using walshLocatorBitWord with oret mem hoPost
  obtain ⟨horet,hoMem⟩ := hoPost
  subst mem oret
  refine Ends.pieceThen (T₁ := 15)
    (R := fun σ => σ = ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),
      walshLocatorBitWord right,run,powers,ctx,nc,oc,actual],μ⟩) ?_ ?_ ?_
  · refine Ends.iteLast ?_ ?_ (by cases right <;> light_side [walshLocatorBitWord]) (by light_time)
    · intro h
      have hr : right = true := by
        cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at h ⊢
      refine Ends.setTo ((nc : ℤ)-oc) ?_ (by light_side) (by light_time)
      simp [actual,walshGlobalRun,hr,nc,oc,setLocal]
    · intro h
      have hr : right = false := by
        cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at h ⊢
      refine Ends.setTo ((oc : ℤ)-nc) ?_ (by light_side) (by light_time)
      simp [actual,walshGlobalRun,hr,nc,oc,setLocal]
  · intro σ hσ
    subst σ
    refine Ends.iteLast ?_ ?_ (by light_side [actual,walshGlobalRun]) (by light_time)
    · intro hh
      have hrun : actual = run := by simpa [Cond.Holds,Expr.val,frame] using hh
      light_call hGood using walshLocatorBitWord with ok mem hgood
      obtain ⟨htag,hmem⟩ := hgood
      subst mem ok
      have htagBounds : (0 : ℤ) ≤ (if walshGlobalGood good normal then 1 else 0) ∧
          (if walshGlobalGood good normal then (1 : ℤ) else 0) ≤ 1 := by split <;> omega
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hh'
        have hg : walshGlobalGood good normal := by
          by_contra hn
          simp [Cond.Holds,Expr.val,frame,setLocal,hn] at hh'
        light_call (hRead hg) using walshLocatorBitWord with value mem hpost
        obtain ⟨hval,hkept⟩ := hpost
        subst value
        have hcell : mem (powers+nc) = (2 : ℤ)^nc :=
          (hkept _ (by omega)).trans (hPow nc hn)
        have hcellZ : mem (((powers : ℤ)+(nc : ℤ)).toNat) = (2 : ℤ)^nc := by
          rw [show ((powers : ℤ)+(nc : ℤ)).toNat = powers+nc by omega,hcell]
        have hw := abs_le.mp (hOutput hg)
        have hv : |walshGlobalRead right good Γ Ξ band normal opposite| ≤ lim.word := by
          have hone : (1 : ℤ) ≤ (2 : ℤ)^nc := one_le_pow₀ (by decide)
          calc
            _ ≤ (2 : ℤ)^nc * |walshGlobalRead right good Γ Ξ band normal opposite| := by
              simpa using mul_le_mul_of_nonneg_right hone (abs_nonneg (_ : ℤ))
            _ = |(2 : ℤ)^nc * walshGlobalRead right good Γ Ξ band normal opposite| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ)^nc)]
            _ ≤ _ := hOutput hg
        refine Ends.setTo ((2 : ℤ)^nc * walshGlobalRead right good Γ Ξ band normal opposite)
          ⟨?_,hkept⟩ (by light_side [hcellZ,hcell,nc]) (by light_time)
        simp [walshGlobalOperand,show walshGlobalRun right normal opposite = run from hrun,nc,setLocal]
      · intro hh'
        have hg : ¬ walshGlobalGood good normal := by
          intro hy
          exact hh' (by simp [Cond.Holds,Expr.val,frame,setLocal,hy])
        refine Ends.setTo 0 ⟨?_,fun _ _ => rfl⟩ (by light_side) (by light_time)
        simp [walshGlobalOperand,walshGlobalRead_eq_zero_of_not_good right good Γ Ξ band normal opposite hg,setLocal]
    · intro hh
      have hrun : actual ≠ run := by simpa [Cond.Holds,Expr.val,frame] using hh
      refine Ends.setTo 0 ⟨?_,fun _ _ => rfl⟩ (by light_side) (by light_time)
      simp [walshGlobalOperand,show walshGlobalRun right normal opposite ≠ run from hrun,setLocal]
  · light_time


/-- Compute the catalog key directly from the normal word, treating both
normal-private symbols (2 and 3) as one. -/
def walshPrivateMaskKeyBody : Stmt :=
  .for 3 (v 1)
    (.ite (k 1 <' M (v 0 +' v 3))
      (.set 2 (v 2 +' v 2 +' k 1))
      (.set 2 (v 2 +' v 2))) ;;
  .set 0 (v 2)

theorem walshPrivateMaskKey_meets
    {lim : Limits} {P : Program} {d entry ptr len : ℕ} {μ : ℕ → ℤ}
    (normal : Fin len → Fin 4)
    (he : P[entry]? = some walshPrivateMaskKeyBody)
    (hRead : ∀ j : Fin len, μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^len : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [ptr,len] μ (45*len+20) (fun ret out =>
      ret = selectorFiniteMaskKey (alignedNormalPrivate normal) ∧ out = μ) := by
  apply Meets.of_body he
  let w : ℕ → ℕ := fun j => if h : j < len then (normal ⟨j,h⟩).val else 0
  let digit : ℕ → ℕ := fun j => if 1 < w j then 1 else 0
  let key := selectorKeyRank (fun _ => 2) digit
  have hkey : selectorFiniteMaskKey (alignedNormalPrivate normal) = (key len : ℤ) :=
    selectorFiniteMaskKey_eq_digits _ (fun j => 1 < w j) (fun j => by
      simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and,
        w,dif_pos j.isLt,Fin.eta]
      exact (by decide : ∀ z : Fin 4, z = 2 ∨ z = 3 ↔ 1 < z.val) (normal j))
  have hpow (j : ℕ) (hj : j ≤ len) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj :
      ((2^j : ℕ) : ℤ) ≤ ((2^len : ℕ) : ℤ)).trans hCap
  have hKeyLt (j : ℕ) : key j < 2^j := by
    rw [← selectorBinaryKeySpace]
    exact selectorKeyRank_lt _ _ _ (fun i _ => by unfold digit; split <;> decide)
  let state := fun j acc => State.mk (frame [ptr,len,acc,j]) μ
  unfold walshPrivateMaskKeyBody
  refine Ends.next (45*len+10)
    (Ends.for (fun j σ => σ = state j (key j)) len 35 ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [ptr,len]) 3 0, μ⟩ : State) = state 0 0
    congr 1
    funext i
    have hf := frame_append_zeros [↑ptr,↑len] 2
    rw [Function.update_apply]
    by_cases hi : i = 3
    · subst i
      rfl
    · simpa [state,hi] using congrFun hf.symm i
  · rintro j σ hj _ rfl
    have hval : μ (ptr+j) = (w j : ℤ) := by simpa [w,hj] using hRead ⟨j,hj⟩
    have hvalZ : μ ((ptr : ℤ)+(j : ℤ)).toNat = (w j : ℤ) := by
      change μ ((ptr+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hval
    have hraw : w j < 4 := by simp [w,hj]
    have hstep : key (j+1) = key j+key j+digit j := by
      unfold key
      rw [selectorKeyRank, Nat.mul_two]
    have hnext : (key (j+1) : ℤ) ≤ lim.word :=
      (by exact_mod_cast (hKeyLt (j+1)).le : _ ≤ ((2^(j+1) : ℕ) : ℤ)).trans
        (hpow (j+1) (by omega))
    refine Ends.iteLast ?_ ?_ (by light_side [state,hvalZ]) (by light_time)
    · intro hs
      have hh : 1 < w j := by simpa [state,Cond.Holds,Expr.val,frame,hval] using hs
      have hd : digit j = 1 := if_pos hh
      have hk : (key (j+1) : ℤ) = (key j : ℤ)+key j+1 := by exact_mod_cast (hd ▸ hstep)
      refine Ends.setTo (key (j+1)) ?_ (by light_side [state,hk]) (by light_time)
      simp [state,setLocal,update_frame_setLocal,Nat.cast_add]
    · intro hs
      have hh : ¬ 1 < w j := by simpa [state,Cond.Holds,Expr.val,frame,hval] using hs
      have hd : digit j = 0 := if_neg hh
      have hk : (key (j+1) : ℤ) = (key j : ℤ)+key j := by
        exact_mod_cast (show key (j+1) = key j+key j by rw [hstep,hd,Nat.add_zero])
      refine Ends.setTo (key (j+1)) ?_ (by light_side [state,hk]) (by light_time)
      simp [state,setLocal,update_frame_setLocal,Nat.cast_add]
  · rintro _ _ rfl
    have hfit : (key len : ℤ) ≤ lim.word :=
      (by exact_mod_cast (hKeyLt len).le : _ ≤ ((2^len : ℕ) : ℤ)).trans hCap
    exact Ends.setTo (key len) ⟨hkey.symm,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time


/-- The good-block callback consumes the normal word and a context with
levels, count, sorted keys, search powers, and unit payloads. -/
def walshGlobalGoodCatalogBody (pKey pFind : ℕ) : Stmt :=
  .call pKey [v 0,v 1] 3 ;;
  .call pFind [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),v 3,M (v 2 +' k 3),M (v 2 +' k 4)] 0

open Classical in
theorem walshGlobalGoodCatalog_meets
    {lim : Limits} {P : Program} {d entry pKey pFind pSearch pStep ptr ctx M k
      levels count keys powers payload : ℕ} {μ : ℕ → ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hSearch : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+2 < lim.depth)
    (hRead : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hCtx : ctx+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hC0 : μ ctx = (levels : ℤ))
    (hC1 : μ (ctx+1) = (count : ℤ))
    (hC2 : μ (ctx+2) = (keys : ℤ))
    (hC3 : μ (ctx+3) = (powers : ℤ))
    (hC4 : μ (ctx+4) = (payload : ℤ))
    (hMono : ∀ i j, i ≤ j → j < count → μ (keys+i) ≤ μ (keys+j))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hKeysFit : ∀ i < count, |μ (keys+i)| ≤ lim.word)
    (hPayload : ∀ i < count, μ (payload+i) = 1)
    (hSound : ∀ i < count, ∃ Q ∈ good, μ (keys+i) = selectorFiniteMaskKey Q.val)
    (hComplete : ∀ Q ∈ good, ∃ i < count, μ (keys+i) = selectorFiniteMaskKey Q.val) :
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ),ctx] μ (45*(M+k)+70*levels+130) (fun ret out =>
      ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ) := by
  apply Meets.of_body he
  let target := selectorFiniteMaskKey (alignedNormalPrivate normal)
  have hTarget : |target| ≤ lim.word := by
    have hh := selectorKeyRank_lt (fun _ => 2)
      (fun i => if h : i < M+k then if (⟨i,h⟩ : Fin (M+k)) ∈ alignedNormalPrivate normal then 1 else 0 else 0)
      (M+k) (fun i hi => by simp only [dif_pos hi]; split <;> decide)
    rw [selectorBinaryKeySpace] at hh
    unfold target selectorFiniteMaskKey
    rw [abs_of_nonneg (by positivity)]
    exact (by exact_mod_cast hh.le : _ ≤ ((2^(M+k) : ℕ) : ℤ)).trans hCap
  have hkeyIff : walshGlobalGood good normal ↔ ∃ i < count, μ (keys+i) = target := by
    constructor
    · rintro ⟨hc,hgood⟩
      exact hComplete ⟨alignedNormalPrivate normal,hc⟩ hgood
    · rintro ⟨i,hi,hval⟩
      obtain ⟨Q,hQ,hq⟩ := hSound i hi
      have hEQ : alignedNormalPrivate normal = Q.val :=
        selectorFiniteMaskKey_injective (hval.symm.trans hq)
      have hc : (alignedNormalPrivate normal).card = M :=
        (congrArg Finset.card hEQ).trans Q.prop
      exact ⟨hc,(Subtype.ext hEQ : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = Q) ▸ hQ⟩
  have hpayFit : ∀ i < count, |μ (payload+i)| ≤ lim.word := by
    intro i hi
    rw [hPayload i hi]
    simp
    omega
  have hcall := selectorMaskCatalogFind_meets (d := d+1) hFind hSearch hStep
    hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow hKeysFit hpayFit hTarget hSpace
    (by omega) (by omega)
  have hentry := walshPrivateMaskKey_meets (d := d+1) normal hKey hRead hPtr hSpace hFour hCap
  unfold walshGlobalGoodCatalogBody
  light_call hentry using target with key mem hp
  obtain ⟨hkey,hmem⟩ := hp
  subst mem key
  have hIndex (z : ℤ) (hz : 0 ≤ z) : ((ctx : ℤ)+z).toNat = ctx+z.toNat := by omega
  refine Ends.callTo hcall ?_ ?_ (by omega) (by light_time)
  · rintro ret out ⟨heq,cut,hcut,hbelow,hval⟩
    subst out
    have hh : (cut < count ∧ μ (keys+cut) = target) ↔ walshGlobalGood good normal := by
      rw [hkeyIff]
      constructor
      · exact fun ⟨h1,h2⟩ => ⟨cut,h1,h2⟩
      · rintro ⟨i,hi,hval⟩
        have hn : cut ≤ i := by
          by_contra! hlt
          have := (hbelow i hi).2 hlt
          omega
        have hc : cut < count := hn.trans_lt hi
        have hmono' := hMono cut i hn hi
        have hnot : ¬ μ (keys+cut) < target := fun h => (Nat.lt_irrefl cut) ((hbelow cut hc).1 h)
        exact ⟨hc,by omega⟩
    refine ⟨?_,rfl⟩
    rw [hval]
    by_cases hg : walshGlobalGood good normal
    · rw [if_pos (hh.mpr hg), if_pos hg, hPayload cut (hh.mpr hg).1]
      simp [setLocal]
    · rw [if_neg (fun h => hg (hh.mp h)), if_neg hg]
      simp [setLocal]
  · light_side [hIndex _ (by decide : (0 : ℤ) ≤ 1), hIndex _ (by decide : (0 : ℤ) ≤ 2),
      hIndex _ (by decide : (0 : ℤ) ≤ 3), hIndex _ (by decide : (0 : ℤ) ≤ 4),hC0,hC1,hC2,hC3,hC4]


/-- A successful guard selects the private mask of the normal word, and
the identical middle/frequency locator coordinates used by the RAM code. -/
theorem walshGlobalRead_of_good {M k : ℕ} (right : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) :
    let Q : WalshBandBlock M k := ⟨alignedNormalPrivate normal,hc⟩
    let bit := fun j : Fin k => decide (normal (APSP.PriceCertificate.binaryLocatorIndex M k Q (.inr j)) = 1)
    let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    let f := walshRawAddress Ξ opposite 1
    walshGlobalRead right good Γ Ξ band normal opposite =
      band Q bit f (if right then h.swap else h) := by
  simp [walshGlobalRead,hc,hg]

/-- Read the band lookup's static matrix and dimension fields at offsets
5–11 of the operand context. Offsets 0–4 remain the good catalog context. -/
def walshGlobalPhysicalReadBody (pBand : ℕ) : Stmt :=
  .call pBand [M (v 3 +' k 5),M (v 3 +' k 6),v 0,v 1,
    M (v 3 +' k 7),M (v 3 +' k 8),M (v 3 +' k 9),M (v 3 +' k 10),v 2,M (v 3 +' k 11)] 0

theorem walshGlobalPhysicalRead_meets
    {lim : Limits} {P : Program} {d entry pBand normalPtr oppositePtr ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} (right : Bool)
    (he : P[entry]? = some (walshGlobalPhysicalReadBody pBand))
    (hd : d < lim.depth) (hRegion : ctx+12 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (_hEleven : 11 ≤ lim.word)
    (_hN : (normalPtr : ℤ) ≤ lim.word) (_hO : (oppositePtr : ℤ) ≤ lim.word)
    (hFields : ∀ j, 5 ≤ j → j ≤ 11 → |μ (ctx+j)| ≤ lim.word)
    (hBand : Meets lim P pBand (d+1) [μ (ctx+5),μ (ctx+6),normalPtr,oppositePtr,
      μ (ctx+7),μ (ctx+8),μ (ctx+9),μ (ctx+10),walshLocatorBitWord right,μ (ctx+11)] μ fuel Q) :
    Meets lim P entry d [normalPtr,oppositePtr,walshLocatorBitWord right,ctx] μ (fuel+50) Q := by
  apply Meets.of_body he
  unfold walshGlobalPhysicalReadBody
  refine Ends.callTo hBand (fun _ _ h => h) ?_ hd (by light_time)
  have h5 := hFields 5 (by decide) (by decide)
  have h6 := hFields 6 (by decide) (by decide)
  have h7 := hFields 7 (by decide) (by decide)
  have h8 := hFields 8 (by decide) (by decide)
  have h9 := hFields 9 (by decide) (by decide)
  have h10 := hFields 10 (by decide) (by decide)
  have h11 := hFields 11 (by decide) (by decide)
  have hIndex (z : ℤ) (hz : 0 ≤ z) : ((ctx : ℤ)+z).toNat = ctx+z.toNat := by omega
  cases right <;>
    light_side [walshLocatorBitWord, hIndex _ (by decide : (0 : ℤ) ≤ 5),
      hIndex _ (by decide : (0 : ℤ) ≤ 6), hIndex _ (by decide : (0 : ℤ) ≤ 7),
      hIndex _ (by decide : (0 : ℤ) ≤ 8), hIndex _ (by decide : (0 : ℤ) ≤ 9),
      hIndex _ (by decide : (0 : ℤ) ≤ 10), hIndex _ (by decide : (0 : ℤ) ≤ 11)]


/-- A coefficient routine computed from the actual locator coordinates
can serve the global read on every accepted block. The proof checks the
normal bits and the right-middle swap in the selected band. -/
theorem walshGlobalPhysicalRead_band_meets
    {lim : Limits} {P : Program} {d entry pBand normalPtr oppositePtr ctx fuel fr M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (coefficient : ℤ)
    (he : P[entry]? = some (walshGlobalPhysicalReadBody pBand))
    (hd : d < lim.depth) (hRegion : ctx+12 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : 11 ≤ lim.word)
    (hN : (normalPtr : ℤ) ≤ lim.word) (hO : (oppositePtr : ℤ) ≤ lim.word)
    (hFields : ∀ j, 5 ≤ j → j ≤ 11 → |μ (ctx+j)| ≤ lim.word)
    (hBand : Meets lim P pBand (d+1) [μ (ctx+5),μ (ctx+6),normalPtr,oppositePtr,
      μ (ctx+7),μ (ctx+8),μ (ctx+9),μ (ctx+10),walshLocatorBitWord right,μ (ctx+11)] μ fuel
      (fun ret out => ret = coefficient ∧ Kept μ out fr))
    (hGood : walshGlobalGood good normal)
    (hCoefficient : ∀ (hc : (alignedNormalPrivate normal).card = M),
      let Q : WalshBandBlock M k := ⟨alignedNormalPrivate normal,hc⟩
      let bit := fun j : Fin k =>
        decide (normal (APSP.PriceCertificate.binaryLocatorIndex M k Q (.inr j)) = 1)
      let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
      let f := walshRawAddress Ξ opposite 1
      Q ∈ good →
      coefficient = band Q bit f (if right then h.swap else h)) :
    Meets lim P entry d [normalPtr,oppositePtr,walshLocatorBitWord right,ctx] μ (fuel+50)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧ Kept μ out fr) := by
  obtain ⟨hc,hg⟩ := hGood
  exact (walshGlobalPhysicalRead_meets right he hd hRegion hSpace hEleven hN hO hFields hBand).mono
    le_rfl (fun _ _ ⟨hret,hkeep⟩ => ⟨hret.trans ((hCoefficient hc hg).trans
      (walshGlobalRead_of_good right good Γ Ξ band normal opposite hc hg).symm),hkeep⟩)


/-- The reference band when every accepted normal block shares the native
full coefficient table and no translated/cyclic crop is applied. -/
def walshNativePhysicalBand {x : Filter2.OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (right : Bool) :
    WalshBandTransform ℤ layout.middleBits layout.outerBits :=
  fun _ _ f h => ∑ a, binaryWalsh a f *
    (if right then layout.right source h a else layout.left source h a)

/-- For the unshifted native full table, band agreement is definitional.
The guarded global read therefore consumes the exact coefficient returned
by the combined locator-to-flat-table routine. -/
theorem walshGlobalRead_nativePhysicalBand {x : Filter2.OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (right : Bool)
    (good : Finset (WalshBandBlock layout.middleBits layout.outerBits))
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (Ξ : Matrix (Fin layout.outerBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (normal : Fin (layout.middleBits+layout.outerBits) → Fin 4)
    (opposite : Fin (layout.middleBits+layout.outerBits) → Fin 3)
    (hGood : walshGlobalGood good normal) :
    let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    let f := walshRawAddress Ξ opposite 1
    walshGlobalRead right good Γ Ξ (walshNativePhysicalBand layout source right) normal opposite =
      ∑ a, binaryWalsh a f * (if right then layout.right source (if right then h.swap else h) a
        else layout.left source (if right then h.swap else h) a) := by
  obtain ⟨hc,hg⟩ := hGood
  exact walshGlobalRead_of_good right good Γ Ξ _ normal opposite hc hg

end APSPResearch

end

/-! ### merged from `OracleWalshShiftedBand` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The outer Walsh transform commutes with inverse middle translation.
This moves a physical translated-band lookup to the original table. -/
theorem walshTransformBand_translated {R : Type*} [CommRing R] {M k : ℕ}
    (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2) :
    walshTransformBand (walshTranslatedBand band s t) =
      walshTranslatedBand (walshTransformBand band) s t := rfl

/-- The route mask is independent of the outer input and frequency.
Consequently a translated/cropped band uses the original Walsh table,
with a zero return on an unselected middle coordinate. -/
theorem walshTransformBand_masked_translated {R : Type*} [CommRing R] {M k : ℕ}
    (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
    (keep : FoldMiddle M → Bool) :
    walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
      walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
  funext Q n f h
  by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]

/-- The little-endian rank used by the verified locator has the indicated
Boolean word as its binary digits. -/
theorem walshWordIndex_testBit {n : ℕ} (word : Fin n → Bool) (i : Fin n) :
    ((walshWordIndex n word).val).testBit i.val = word i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let lo : Fin n → Bool := fun j => word j.castSucc
    let hi := word (Fin.last n)
    let r := (walshWordIndex n lo).val
    have hRank : (walshWordIndex (n+1) word).val = r + if hi then 2^n else 0 := by
      have he : Fin.snoc lo hi = word := by
        funext j
        refine Fin.lastCases ?_ (fun a => ?_) j <;> simp [lo,hi]
      rw [← walshWordIndex_snoc lo hi, he]
    have hr : r < 2^n := (walshWordIndex n lo).isLt
    revert i
    apply Fin.lastCases
    · change ((walshWordIndex (n+1) word).val).testBit n = hi
      rw [hRank]
      have hTest (a : ℕ) : a.testBit n = (a / 2^n).testBit 0 := by
        simpa only [Nat.zero_add] using Nat.testBit_add a 0 n
      rw [hTest]
      cases hi
      · simp [Nat.div_eq_of_lt hr]
      · rw [if_pos (rfl : true = true), show r+2^n = r+1*2^n by simp,
          Nat.add_mul_div_right _ _ (by positivity : 0 < (2 : ℕ)^n), Nat.div_eq_of_lt hr]
        decide
    · intro i
      change ((walshWordIndex (n+1) word).val).testBit i.val = lo i
      have hm : ((walshWordIndex (n+1) word).val) % 2^n = r := by
        rw [hRank]
        cases hi <;> simp [Nat.mod_eq_of_lt hr]
      have ht := Nat.testBit_mod_two_pow (walshWordIndex (n+1) word).val n i.val
      rw [hm] at ht
      have hlow : r.testBit i.val = lo i := ih lo i
      rw [hlow] at ht
      simpa [i.isLt] using ht.symm

/-- In characteristic two the inverse translation toggles exactly the
shift bits. -/
theorem walshMiddleShift_symm_xor_digit {M : ℕ} (s : Fin M → ZMod 2)
    (word : Fin M → Bool) (i : Fin M) :
    (walshMiddleShift s).symm word i = (word i ^^ walshBitEquiv.symm (s i)) := by
  let x := (walshMiddleShift s).symm word
  have h := congrFun (walshMiddleShift_address s x) i
  rw [Equiv.apply_symm_apply] at h
  change walshBitEquiv (x i) + s i = walshBitEquiv (word i) at h
  have hs : walshBitEquiv (walshBitEquiv.symm (s i)) = s i := Equiv.apply_symm_apply _ _
  rw [← hs] at h
  change x i = (word i ^^ walshBitEquiv.symm (s i))
  generalize x i = a at *
  generalize word i = b at *
  generalize walshBitEquiv.symm (s i) = c at *
  cases a <;> cases b <;> cases c <;> revert h <;> decide

/-- An inverse middle translation can be performed on the rank by XOR,
without rebuilding a transformed coefficient table. -/
theorem walshMiddleShift_symm_xor_rank {M : ℕ} (s : Fin M → ZMod 2)
    (word : Fin M → Bool) :
    (walshWordIndex M ((walshMiddleShift s).symm word)).val =
      (walshWordIndex M word).val ^^^
        (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < M
  · let j : Fin M := ⟨i,hi⟩
    have h₁ := walshWordIndex_testBit ((walshMiddleShift s).symm word) j
    have h₂ := walshWordIndex_testBit word j
    have h₃ := walshWordIndex_testBit (fun i => walshBitEquiv.symm (s i)) j
    change _ at h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    exact walshMiddleShift_symm_xor_digit s word j
  · have hBound : (2 : ℕ)^M ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hh (w : Fin M → Bool) : (walshWordIndex M w).val.testBit i = false :=
      Nat.testBit_lt_two_pow ((walshWordIndex M w).isLt.trans_le hBound)
    simp only [hh, Bool.false_xor]


/-- Repack a pair of middle rank words after applying the inverse physical
translations. Shift s belongs to the first physical coordinate, even in
a right read where the two raw coordinates have already exchanged roles. -/
theorem walshShiftedMiddleRank_eq {M : ℕ} (s t : Fin M → ZMod 2)
    (h : FoldMiddle M) :
    (walshMiddleLayout M ((walshMiddleShift s).symm h.1,(walshMiddleShift t).symm h.2)).val =
      ((walshWordIndex M h.2).val ^^^ (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val) +
      2^M*((walshWordIndex M h.1).val ^^^ (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val) := by
  change (walshWordIndex M ((walshMiddleShift t).symm h.2)).val +
    2^M*(walshWordIndex M ((walshMiddleShift s).symm h.1)).val = _
  rw [walshMiddleShift_symm_xor_rank, walshMiddleShift_symm_xor_rank]

/-- The actual routed crop is a zero return unless the selected pair
owns the shifted address. On a hit the reference coefficient is exactly
the native full-table coefficient at the inverse-shifted address. -/
theorem walshGlobalRead_nativeShiftedCropped {x : Light.Filter2.OracleInst} [NeZero x.p]
    {index : ℕ} (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (right : Bool)
    (good : Finset (WalshBandBlock layout.middleBits layout.outerBits))
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (Ξ : Matrix (Fin layout.outerBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (normal : Fin (layout.middleBits+layout.outerBits) → Fin 4)
    (opposite : Fin (layout.middleBits+layout.outerBits) → Fin 3)
    (s t : Fin layout.middleBits → ZMod 2) (keep : FoldMiddle layout.middleBits → Bool)
    (hGood : walshGlobalGood good normal) :
    let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    let shifted := if right then h.swap else h
    let original := ((walshMiddleShift s).symm shifted.1, (walshMiddleShift t).symm shifted.2)
    let f := walshRawAddress Ξ opposite 1
    walshGlobalRead right good Γ Ξ
      (walshMaskBand (walshTranslatedBand (walshNativePhysicalBand layout source right) s t) keep)
      normal opposite =
      if keep shifted then
        ∑ a, binaryWalsh a f * (if right then layout.right source original a else layout.left source original a)
      else 0 := by
  obtain ⟨hc,hg⟩ := hGood
  exact walshGlobalRead_of_good right good Γ Ξ _ normal opposite hc hg

/-- Native descriptor authentication for actual shifted reads, including
the padded sentinel. Runtime can compute the rank by the two XORs above. -/
theorem walshShiftedNativeDescriptor_decode {x : Light.Filter2.OracleInst} [NeZero x.p]
    {index : ℕ} (layout : OraclePackedLayout x index)
    (s t : Fin layout.middleBits → ZMod 2) (h : FoldMiddle layout.middleBits)
    (f : Fin layout.outerBits → Bool) :
    let M := layout.middleBits
    let first := (walshWordIndex M h.1).val ^^^ (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val
    let second := (walshWordIndex M h.2).val ^^^ (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val
    let original := ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)
    walshNativeDescriptor x.n (walshMiddleBlockStart x index) (walshMiddleBlockVertices x index)
      x.p (second+2^M*first) (walshWordIndex layout.outerBits f).val =
      match layout.middleDecode original with
      | none => (x.n, 0, (walshWordIndex layout.outerBits f).val)
      | some j => (j.1.val, j.2.val, (walshWordIndex layout.outerBits f).val) := by
  intros
  rw [← walshShiftedMiddleRank_eq s t h]
  exact walshNativeDescriptor_decode layout _ f

end APSPResearch

end

/-! ### merged from `OracleWalshMiddleXorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Strip one high bit from a live remainder and toggle the Boolean
accumulator if that bit was set. The bit weight lives in slot seven. -/
def walshMiddleXorDropBody (arg : ℕ) : Stmt :=
  .ite (v arg <' v 7) .skip
    (.set arg (v arg -' v 7) ;; .set 5 (k 1 -' v 5))

theorem walshMiddleXorDrop_ends
    {lim : Limits} {P : Program} {d arg : ℕ} {loc : ℕ → ℤ} {μ : ℕ → ℤ}
    (lo power : ℕ) (bit parity : Bool)
    (ha5 : arg ≠ 5) (_ha7 : arg ≠ 7)
    (harg : loc arg = (lo : ℤ) + if bit then (power : ℤ) else 0)
    (hpow : loc 7 = (power : ℤ)) (hpar : loc 5 = walshLocatorBitWord parity)
    (hlo : lo < power) (hPower : (power : ℤ) ≤ lim.word)
    (_hVal : |loc arg| ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Ends lim P d (walshMiddleXorDropBody arg) ⟨loc,μ⟩ 20
      (fun σ => σ = ⟨Function.update (Function.update loc arg (lo : ℤ)) 5
        (walshLocatorBitWord (parity ^^ bit)),μ⟩) := by
  have hloZ : (lo : ℤ) < power := by exact_mod_cast hlo
  have hparFit : |walshLocatorBitWord parity| ≤ lim.word := by
    cases parity <;> simp [walshLocatorBitWord] <;> omega
  unfold walshMiddleXorDropBody
  refine Ends.iteLast ?_ ?_ (by exact ⟨trivial,trivial⟩) (by light_time)
  · intro hh
    have ht : (lo : ℤ) + (if bit then (power : ℤ) else 0) < power := by
      simpa [Cond.Holds,Expr.val,harg,hpow] using hh
    have hb : bit = false := by cases bit <;> simp_all ; try omega
    have he : loc arg = (lo : ℤ) := by simp [harg,hb]
    refine Ends.skip ?_
    simp [hb,← he,Function.update_eq_self,hpar]

  · intro hh
    have ht : ¬((lo : ℤ) + (if bit then (power : ℤ) else 0) < power) := by
      simpa [Cond.Holds,Expr.val,harg,hpow] using hh
    have hb : bit = true := by cases bit <;> simp_all ; try omega
    have hloEq : loc arg-(power : ℤ) = lo := by simp [harg,hb]
    refine Ends.pieceThen (T₁ := 5)
      (R := fun σ => σ = ⟨Function.update loc arg (lo : ℤ),μ⟩)
      ?_ ?_ (by light_time)
    · exact Ends.setLast (by simp [Expr.val,hpow,hloEq])
        (by light_side [hpow,hloEq]) (by light_time)
    · rintro _ rfl
      have hflip : (1 : ℤ)-walshLocatorBitWord parity = walshLocatorBitWord (parity ^^ true) := by
        cases parity <;> decide
      have hflipFit : |walshLocatorBitWord (parity ^^ true)| ≤ lim.word := by
        cases parity <;> simp [walshLocatorBitWord] <;> omega
      refine Ends.setLast ?_ (by cases parity <;> light_side [Ne.symm ha5,hpar,walshLocatorBitWord]) (by light_time)
      simp [Expr.val,Ne.symm ha5,hpar,hflip,hb]


def walshMiddleXorBody : Stmt :=
  .for 6 (v 3)
    (.set 7 (M (v 2 +' (v 3 -' k 1 -' v 6))) ;;
      .set 5 (k 0) ;;
      walshMiddleXorDropBody 0 ;;
      walshMiddleXorDropBody 1 ;;
      .set 4 (v 4 +' v 5 *' v 7)) ;;
  .set 0 (v 4)

private theorem walshXorPrefix_succ {bits : ℕ} (w : Fin bits → Bool) (j : Fin bits) :
    (walshFrequencyPrefix w (j.val+1) : ℤ) =
      (walshFrequencyPrefix w j.val : ℤ) + if w j then (2 : ℤ)^j.val else 0 := by
  have hh : walshFrequencyPrefix w (j.val+1) =
      walshFrequencyPrefix w j.val + if w j then 2^j.val else 0 := by
    unfold walshFrequencyPrefix
    rw [Finset.sum_range_succ, dif_pos j.isLt]
  rw [hh]
  cases w j <;> simp

private theorem walshXorPrefix_mono {bits : ℕ} (w : Fin bits → Bool) :
    Monotone (walshFrequencyPrefix w) := by
  unfold walshFrequencyPrefix
  exact fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem walshMiddleXor_meets
    {lim : Limits} {P : Program} {d entry powers bits : ℕ} {μ : ℕ → ℤ}
    (u v' : Fin bits → Bool)
    (he : P[entry]? = some walshMiddleXorBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits u).val,(walshWordIndex bits v').val,powers,bits] μ
      (80*bits+20) (fun ret out =>
        ret = ((walshWordIndex bits (fun i => u i ^^ v' i)).val : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let w := fun i : Fin bits => u i ^^ v' i
  let acc := fun j => (walshFrequencyPrefix w bits : ℤ)-walshFrequencyPrefix w (bits-j)
  let state := fun j (p : Bool) (weight : ℤ) => State.mk
    (frame [walshFrequencyPrefix u (bits-j),walshFrequencyPrefix v' (bits-j),powers,bits,
      acc j,walshLocatorBitWord p,j,weight]) μ
  let Inv := fun j σ => ∃ p weight, σ = state j p weight
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hLimit (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj :
      ((2^j : ℕ) : ℤ) ≤ ((2^bits : ℕ) : ℤ)).trans hBound
  have hPre (z : Fin bits → Bool) (j : ℕ) (hj : j ≤ bits) :
      (walshFrequencyPrefix z j : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshFrequencyPrefix_lt z j).le : _ ≤ ((2^j : ℕ) : ℤ)).trans (hLimit j hj)
  have hAcc (j : ℕ) : 0 ≤ acc j ∧ acc j ≤ lim.word := by
    have hn := walshXorPrefix_mono w (show bits-j ≤ bits by omega)
    have ht := hPre w bits le_rfl
    unfold acc
    omega
  unfold walshMiddleXorBody
  refine Ends.next (80*bits+10) (Ends.for Inv bits 67 ?_ ?_ ?_ ?_ hBits ?_) ?_
  · refine ⟨false,0,?_⟩
    simp [state,acc,update_frame_setLocal,setLocal,walshFrequencyPrefix_full,walshLocatorBitWord]
    exact (frame_append_zeros [↑↑((walshWordIndex bits) u),↑↑((walshWordIndex bits) v'),
      ↑powers,↑bits,0,0,0] 1).symm
  · rintro i σ hi _ ⟨p,weight,rfl⟩
    let j : Fin bits := ⟨bits-1-i, by omega⟩
    have hlen : bits-i = j.val+1 := by dsimp [j]; omega
    have hnext : bits-(i+1) = j.val := by dsimp [j]; omega
    let pw := (2 : ℕ)^j.val
    have hCell : μ (powers+j.val) = (pw : ℤ) := hPowers _ j.isLt
    have hIndex : (powers : ℤ)+((bits : ℤ)-1-i) = ((powers+j.val : ℕ) : ℤ) := by
      have hj : j.val = bits-1-i := rfl
      omega
    have hCellZ : μ ((powers : ℤ)+((bits : ℤ)-1-i)).toNat = (pw : ℤ) := by
      rw [hIndex, Int.toNat_natCast]
      exact hCell
    have hPower : (pw : ℤ) ≤ lim.word := hLimit _ j.isLt.le
    have hPow0 : 0 ≤ (pw : ℤ) := by positivity
    light_set (pw : ℤ) using state,hCellZ,hCell
    light_set 0 using state
    have hU := walshXorPrefix_succ u j
    have hV := walshXorPrefix_succ v' j
    have hW := walshXorPrefix_succ w j
    have hUz : (walshFrequencyPrefix u (bits-i) : ℤ) =
        walshFrequencyPrefix u j.val + if u j then (pw : ℤ) else 0 := by
      rw [hlen,hU]
      norm_cast
    have hVz : (walshFrequencyPrefix v' (bits-i) : ℤ) =
        walshFrequencyPrefix v' j.val + if v' j then (pw : ℤ) else 0 := by
      rw [hlen,hV]
      norm_cast
    let loc := frame [walshFrequencyPrefix u (bits-i),walshFrequencyPrefix v' (bits-i),powers,bits,
        acc i,0,i,(pw : ℤ)]
    change Ends _ _ _ _ ⟨loc,μ⟩ _ _
    have huFit := hPre u (bits-i) (Nat.sub_le _ _)
    have hvFit := hPre v' (bits-i) (Nat.sub_le _ _)
    have hDropU := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 0)
      (loc := loc) (μ := μ) (walshFrequencyPrefix u j.val) pw (u j) false
      (by decide) (by decide) (by simpa [loc] using hUz) rfl rfl
      (walshFrequencyPrefix_lt u j.val) hPower
      (by simpa [loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using huFit) hOne
    refine Ends.pieceThen hDropU ?_ (by light_time)
    rintro _ rfl
    let loc' := Function.update (Function.update loc 0 (walshFrequencyPrefix u j.val : ℤ)) 5
      (walshLocatorBitWord (false ^^ u j))
    have hDropV := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 1)
      (loc := loc') (μ := μ) (walshFrequencyPrefix v' j.val) pw (v' j) (false ^^ u j)
      (by decide) (by decide) (by simpa [loc',loc] using hVz) (by simp [loc',loc]) (by simp [loc',loc])
      (walshFrequencyPrefix_lt v' j.val) hPower
      (by simpa [loc',loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using hvFit) hOne
    refine Ends.pieceThen hDropV ?_ (by light_time)
    rintro _ rfl
    have hAccStep : acc (i+1) = acc i + walshLocatorBitWord (w j)*(pw : ℤ) := by
      unfold acc
      rw [hlen,hnext,hW]
      cases hw : w j <;> (simp [walshLocatorBitWord,pw]; try omega)
    have hStepFit := hAcc (i+1)
    have hOldFit := hAcc i
    have hBitFit : 0 ≤ walshLocatorBitWord (w j)*(pw : ℤ) ∧
        walshLocatorBitWord (w j)*(pw : ℤ) ≤ lim.word := by
      cases hw : w j <;> (simp [walshLocatorBitWord,hPower]; try omega)
    have hBitFitZ : 0 ≤ walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val ∧
        walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val ≤ lim.word := by
      simpa only [w,pw,Nat.cast_pow,Nat.cast_ofNat] using hBitFit
    have hAccStepZ : acc (i+1) = acc i + walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val := by
      simpa only [w,pw,Nat.cast_pow,Nat.cast_ofNat] using hAccStep
    refine Ends.setLast ?_ (by light_side [hAccStep,hAccStepZ,loc',loc,w,pw]) (by light_time)
    constructor
    · simp [loc',loc,Expr.val]
    · refine ⟨w j,pw,?_⟩
      simp [state,loc',loc,Expr.val,hnext,hAccStep,w,Nat.cast_add,update_frame_setLocal]
  · rintro _ _ ⟨p,weight,rfl⟩
    have hAccFinal : acc bits = (walshWordIndex bits w).val := by
      simp [acc,walshFrequencyPrefix, ← walshFrequencyPrefix_full]
    have := hAcc bits
    exact Ends.setTo (acc bits) ⟨by simp [setLocal,hAccFinal,w],rfl⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨p,weight,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- The XOR routine implements the native read's inverse translation,
using the stored binary rank of the physical shift. -/
theorem walshMiddleInverseShift_meets
    {lim : Limits} {P : Program} {d entry powers bits : ℕ} {μ : ℕ → ℤ}
    (word : Fin bits → Bool) (shift : Fin bits → ZMod 2)
    (he : P[entry]? = some walshMiddleXorBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits word).val,
      (walshWordIndex bits (fun i => walshBitEquiv.symm (shift i))).val,powers,bits] μ
      (80*bits+20) (fun ret out =>
        ret = ((walshWordIndex bits ((walshMiddleShift shift).symm word)).val : ℤ) ∧ out = μ) := by
  have hWord : (walshMiddleShift shift).symm word =
      fun i => word i ^^ walshBitEquiv.symm (shift i) := funext (walshMiddleShift_symm_xor_digit shift word)
  simpa only [hWord] using walshMiddleXor_meets word (fun i => walshBitEquiv.symm (shift i))
    he hPowers hRegion hSpace hOne hBound

end APSPResearch

end

/-! ### merged from `OracleWalshShiftedLookupRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Gate on the shifted middle address; a surviving read performs the two
inverse translations and sends the original address to the ranked sink. -/
def walshShiftedLookupBody (pXor pSink : ℕ) : Stmt :=
  .ite (M (v 7 +' (v 1 +' v 3 *' v 0)) =' k 1)
    (.call pXor [v 0,v 4,v 6,v 2] 10 ;;
      .call pXor [v 1,v 5,v 6,v 2] 11 ;;
      .call pSink [v 9,v 11 +' v 3 *' v 10,v 8] 0)
    (.set 0 (k 0))

theorem walshShiftedLookup_meets
    {lim : Limits} {P : Program} {d entry pXor pSink M powers keepTable freq ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (h : FoldMiddle M) (s t : Fin M → ZMod 2) (keep : FoldMiddle M → Bool)
    (he : P[entry]? = some (walshShiftedLookupBody pXor pSink))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hKeep : ∀ i : Fin (2^M*2^M), μ (keepTable+i.val) = walshLocatorBitWord (keep ((walshMiddleLayout M).symm i)))
    (hKeepRegion : keepTable+2^M*2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (_hFreq : (freq : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hMiss : keep h = false → Q 0 μ)
    (hSink : keep h = true →
      let orig := ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)
      Meets lim P pSink (d+1) [ctx,(walshMiddleLayout M orig).val,freq] μ fuel Q) :
    Meets lim P entry d [(walshWordIndex M h.1).val,(walshWordIndex M h.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val,
      powers,keepTable,freq,ctx] μ (2*(80*M+20)+fuel+85) Q := by
  apply Meets.of_body he
  let a := (walshWordIndex M h.1).val
  let b := (walshWordIndex M h.2).val
  let sa := (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val
  let sb := (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val
  let u := (walshWordIndex M ((walshMiddleShift s).symm h.1)).val
  let v' := (walshWordIndex M ((walshMiddleShift t).symm h.2)).val
  have hp : 0 < (2 : ℕ)^M := by positivity
  have hp' : ((2^M : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.le_mul_of_pos_right (2^M) hp :
      ((2^M : ℕ) : ℤ) ≤ ((2^M*2^M : ℕ) : ℤ)).trans hCap
  have hfit (i : Fin (2^M)) : (i.val : ℤ) ≤ lim.word :=
    (by exact_mod_cast i.isLt.le : _ ≤ ((2^M : ℕ) : ℤ)).trans hp'
  have ha := hfit (walshWordIndex M h.1)
  have hb := hfit (walshWordIndex M h.2)
  have hsa := hfit (walshWordIndex M (fun i => walshBitEquiv.symm (s i)))
  have hsb := hfit (walshWordIndex M (fun i => walshBitEquiv.symm (t i)))
  have hu := hfit (walshWordIndex M ((walshMiddleShift s).symm h.1))
  have hv := hfit (walshWordIndex M ((walshMiddleShift t).symm h.2))
  have hRank : b+2^M*a < 2^M*2^M := (walshMiddleLayout M h).isLt
  have hOrig : v'+2^M*u < 2^M*2^M :=
    (walshMiddleLayout M ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)).isLt
  have hc : μ (keepTable+(b+2^M*a)) = walshLocatorBitWord (keep h) := by
    have hh := hKeep (walshMiddleLayout M h)
    change μ (keepTable+(b+2^M*a)) = _ at hh
    rwa [Equiv.symm_apply_apply] at hh
  have hcZ : μ ((keepTable : ℤ)+((b : ℤ)+(2 : ℤ)^M*(a : ℤ))).toNat = walshLocatorBitWord (keep h) := by
    have hh : ((keepTable : ℤ)+((b : ℤ)+(2 : ℤ)^M*(a : ℤ))) = ((keepTable+(b+2^M*a) : ℕ) : ℤ) := by
      push_cast
      rfl
    rwa [hh,Int.toNat_natCast]
  have hRankZ : (b : ℤ)+(2 : ℤ)^M*(a : ℤ) < ((2^M*2^M : ℕ) : ℤ) := by exact_mod_cast hRank
  have hOrigZ : (v' : ℤ)+(2 : ℤ)^M*(u : ℤ) < ((2^M*2^M : ℕ) : ℤ) := by exact_mod_cast hOrig
  have hTableZ : (keepTable : ℤ)+((2^M*2^M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hKeepRegion
  have hmulA : 0 ≤ (2 : ℤ)^M*(a : ℤ) := by positivity
  have hmulU : 0 ≤ (2 : ℤ)^M*(u : ℤ) := by positivity
  change Ends lim P d _ ⟨frame [a,b,M,((2^M : ℕ) : ℤ),sa,sb,powers,keepTable,freq,ctx],μ⟩ _ _
  unfold walshShiftedLookupBody
  refine Ends.iteLast ?_ ?_ (by light_side [hcZ]) (by light_time)
  · intro hh
    have hHit : keep h = true := by
      have ht : walshLocatorBitWord (keep h) = 1 := by simpa [Cond.Holds,Expr.val,frame,hcZ] using hh
      cases hK : keep h <;> simp [hK,walshLocatorBitWord] at ht ⊢
    have hX := walshMiddleInverseShift_meets (d := d+1) h.1 s hx hPowers hPowersRegion hSpace hOne hp'
    have hY := walshMiddleInverseShift_meets (d := d+1) h.2 t hx hPowers hPowersRegion hSpace hOne hp'
    change Meets lim P pXor (d+1) [a,sa,powers,M] μ _ (fun ret out => ret = (u : ℤ) ∧ out = μ) at hX
    change Meets lim P pXor (d+1) [b,sb,powers,M] μ _ (fun ret out => ret = (v' : ℤ) ∧ out = μ) at hY
    light_call hX using a,sa with ret mem hpost
    obtain ⟨hRet,hMem⟩ := hpost
    subst mem ret
    light_call hY using b,sb with ret mem hpost
    obtain ⟨hRet,hMem⟩ := hpost
    subst mem ret
    have hh : Meets lim P pSink (d+1) [ctx,((v'+2^M*u : ℕ) : ℤ),freq] μ fuel Q := hSink hHit
    exact Ends.callTo hh (fun _ _ h => h) (by light_side [Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)
  · intro hh
    have hNo : keep h = false := by
      have ht : walshLocatorBitWord (keep h) ≠ 1 := by
        simpa [Cond.Holds,Expr.val,frame,hcZ] using hh
      cases hK : keep h <;> simp [hK,walshLocatorBitWord] at ht ⊢
    exact Ends.setTo 0 (hMiss hNo) (by light_side) (by light_time)


open Light.Filter2 in
/-- Complete shifted/cropped read from the actual native table. The keep
table represents the shift-pair route predicate at shifted addresses. -/
theorem walshShiftedUnitLookup_fromFlatTable_meets
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (s t : Fin (oracleUnitPackedLayout x index hp).middleBits → ZMod 2)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    (keep : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits → Bool)
    {lim : Limits} {P : Program} {d entry pXor pSink pRanked pMod pQuot pLookup
      shiftPowers keepTable rankedCtx base fr powers divisionBits : ℕ} {μ : ℕ → ℤ} :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := layout.outerBits
    let cap := 2^M*2^M
    let start := walshMiddleBlockStart x index
    let vertices := walshMiddleBlockVertices x index
    let original := ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)
    let rank := (walshMiddleLayout M original).val
    let freq := (walshWordIndex k f).val
    P[entry]? = some (walshShiftedLookupBody pXor pSink) →
    P[pXor]? = some walshMiddleXorBody →
    P[pSink]? = some (walshRankedLookupContextBody pRanked) →
    P[pRanked]? = some (walshRankedNativeLookupBody pMod pQuot pLookup) →
    P[pMod]? = some emodBody → P[pQuot]? = some exactQuotientBody → P[pLookup]? = some walshNativeLookupBody →
    d+2 < lim.depth →
    (∀ i < M, μ (shiftPowers+i) = ((2^i : ℕ) : ℤ)) →
    shiftPowers+M ≤ lim.space →
    (∀ i : Fin cap, μ (keepTable+i.val) = walshLocatorBitWord (keep ((walshMiddleLayout M).symm i))) →
    keepTable+cap ≤ lim.space → rankedCtx+9 ≤ lim.space →
    (∀ j : Fin 9, μ (rankedCtx+j.val) =
      ([base,x.n,x.p,2^k,start,vertices,fr,powers,divisionBits] : List ℤ).get j) →
    8 ≤ lim.word → (x.n : ℤ) ≤ lim.word → ((2^k : ℕ) : ℤ) ≤ lim.word →
    Emod.Pre lim x.p cap fr → start ≤ x.n → vertices ≤ 2^divisionBits →
    (x.p : ℤ)*(2 : ℤ)^divisionBits ≤ lim.word → Seg μ powers (powList 2 divisionBits) →
    powers+divisionBits ≤ fr → base+(x.n*x.p)*2^k ≤ fr →
    (∀ i < (x.n*x.p)*2^k, μ (base+i) = oracleWalshUnitFlatTable hs hp source right i) →
    Meets lim P entry d [(walshWordIndex M h.1).val,(walshWordIndex M h.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val,shiftPowers,keepTable,freq,rankedCtx] μ
      (2*(80*M+20)+(emodTime rank x.p+exactQuotientTime divisionBits+walshNativeLookupTime+90+50)+85)
      (fun ret out =>
        ret = (if keep h then ∑ a, binaryWalsh a f *
          (if right then layout.right source original a else layout.left source original a) else 0) ∧
        Kept μ out fr) := by
  intro layout M k cap start vertices original rank freq he hXor hSink hRanked hMod hQuot hLookup
    hDepth hShift hShiftRegion hKeep hKeepRegion hCtxRegion hFields hEight hn hwidth hmod hstart
    hvertices hmax hPow hPowRegion hTable hRead
  have hspace := hmod.space
  have hfree := hmod.free
  have hw := hmod.word
  have hpFit : (x.p : ℤ) ≤ lim.word := by omega
  have hcap : (cap : ℤ) ≤ lim.word := by omega
  have hRank : rank < cap := (walshMiddleLayout M original).isLt
  have hFreq : freq < 2^k := (walshWordIndex k f).isLt
  have hRankFit : (rank : ℤ) ≤ lim.word :=
    (by exact_mod_cast hRank.le : (rank : ℤ) ≤ (cap : ℤ)).trans hcap
  have hFreqFit : (freq : ℤ) ≤ lim.word :=
    (by exact_mod_cast hFreq.le : (freq : ℤ) ≤ ((2^k : ℕ) : ℤ)).trans hwidth
  have hRankLookup := walshRankedUnitLookup_fromFlatTable_meets (d := d+2)
    hs hp source right original f hRanked hMod hQuot hLookup (by omega) hmod hRank.le
    hstart hvertices hmax hPow hPowRegion hTable ⟨hn,hpFit,hwidth⟩ hRead
  have h0 : μ rankedCtx = (base : ℤ) := by simpa using hFields ⟨0,by decide⟩
  have h1 : μ (rankedCtx+1) = (x.n : ℤ) := hFields ⟨1,by decide⟩
  have h2 : μ (rankedCtx+2) = (x.p : ℤ) := hFields ⟨2,by decide⟩
  have h3 : μ (rankedCtx+3) = ((2^k : ℕ) : ℤ) := hFields ⟨3,by decide⟩
  have h4 : μ (rankedCtx+4) = (start : ℤ) := hFields ⟨4,by decide⟩
  have h5 : μ (rankedCtx+5) = (vertices : ℤ) := hFields ⟨5,by decide⟩
  have h6 : μ (rankedCtx+6) = (fr : ℤ) := hFields ⟨6,by decide⟩
  have h7 : μ (rankedCtx+7) = (powers : ℤ) := hFields ⟨7,by decide⟩
  have h8 : μ (rankedCtx+8) = (divisionBits : ℤ) := hFields ⟨8,by decide⟩
  have hAbs (z : ℕ) : |(z : ℤ)| = z := abs_of_nonneg (by positivity)
  have hVer : vertices ≤ x.n := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hCtxArgs : ∀ j < 9, |μ (rankedCtx+j)| ≤ lim.word := by
    intro j hj
    interval_cases j <;>
      simp only [Nat.add_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,hAbs] <;> omega
  have hContext := walshRankedLookupContext_meets (d := d+1) hSink (by omega) hCtxRegion
    hspace hEight hRankFit hFreqFit hCtxArgs
    (by simpa only [h0,h1,h2,h3,h4,h5,h6,h7,h8] using hRankLookup)
  apply walshShiftedLookup_meets h s t keep he hXor (by omega) hShift hShiftRegion
    hKeep hKeepRegion hspace (by omega) hcap hFreqFit (by omega)
  · intro hmiss
    exact ⟨by simp [hmiss], fun _ _ => rfl⟩
  · intro hhit
    exact hContext.mono le_rfl (fun _ _ ⟨hret,hkept⟩ => ⟨by simpa [hhit] using hret,hkept⟩)

end APSPResearch

end

/-! ### merged from `OracleWalshTranslationRoutesRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- An ordinal is represented directly, with the list length reserved for
a miss. This is the one-word value of a shift-routing table. -/
def walshTranslationOrdinal {T Q : Type*} (shifts : List T) (accept : Q → T → Bool) (q : Q) : ℕ :=
  shifts.findIdx (accept q)

theorem walshTranslationOrdinal_eq_iff {T Q : Type*} (shifts : List T)
    (accept : Q → T → Bool) (q : Q) (i : Fin shifts.length) :
    walshTranslationOrdinal shifts accept q = i.val ↔ routeTranslation shifts accept q = some i.val := by
  simp [routeTranslation, List.findIdx?_eq_some_iff_findIdx_eq, walshTranslationOrdinal, i.isLt]

/-- The pair keep predicate factors into two independent one-word
ordinals at original, inverse-shifted coordinates. -/
theorem walshKeepTranslation_ordinals {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : FoldMiddle M) :
    let qL := (walshMiddleShift (shiftsL.get i)).symm shifted.1
    let qR := (walshMiddleShift (shiftsR.get j)).symm shifted.2
    let testL := fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
      (walshVectorEquiv M q) capL shift
    let testR := fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
      (walshVectorEquiv M q) capR shift
    walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR shifted =
      decide (walshTranslationOrdinal shiftsL testL qL = i.val ∧
        walshTranslationOrdinal shiftsR testR qR = j.val) := by
  dsimp only
  simp only [walshKeepTranslation, walshTranslationOrdinal_eq_iff]

/-- Test each shift in the shared list until one accepts, returning the
first ordinal or the count on failure. The test receives the original
middle rank, the stored shift rank, and its locator-specific context. -/
def walshFindTranslationBody (pTest : ℕ) : Stmt :=
  .set 4 (v 0) ;;
  .for 5 (v 0)
    (.ite (v 4 =' v 0)
      (.call pTest [v 2,M (v 1 +' v 5),v 3] 6 ;;
        .ite (v 6 =' k 1) (.set 4 (v 5)) .skip)
      .skip) ;;
  .set 0 (v 4)

def walshFindTranslationTime (count testTime : ℕ) : ℕ := count*(testTime+55)+30

theorem walshFindTranslation_meets {T : Type*}
    {lim : Limits} {P : Program} {d entry pTest shiftTable source ctx testTime : ℕ}
    {μ : ℕ → ℤ}
    (shifts : List T) (shiftRank : T → ℕ) (accept : T → Bool)
    (he : P[entry]? = some (walshFindTranslationBody pTest))
    (hDepth : d < lim.depth)
    (hShifts : ∀ i : Fin shifts.length, μ (shiftTable+i.val) = (shiftRank (shifts.get i) : ℤ))
    (hFit : ∀ i : Fin shifts.length, (shiftRank (shifts.get i) : ℤ) ≤ lim.word)
    (hRegion : shiftTable+shifts.length ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSource : (source : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hTest : ∀ i : Fin shifts.length, Meets lim P pTest (d+1)
      [source,shiftRank (shifts.get i),ctx] μ testTime
      (fun ret mem => ret = walshLocatorBitWord (accept (shifts.get i)) ∧ mem = μ)) :
    Meets lim P entry d [shifts.length,shiftTable,source,ctx] μ
      (walshFindTranslationTime shifts.length testTime) (fun ret out =>
        ret = (shifts.findIdx accept : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let count := shifts.length
  let first := shifts.findIdx accept
  let acc := fun j => if first < j then first else count
  let state := fun (j : ℕ) (scratch : ℤ) =>
    State.mk (frame [count,shiftTable,source,ctx,acc j,j,scratch]) μ
  let inv := fun j σ => ∃ scratch, σ = state j scratch
  have hFirst : first ≤ count := List.findIdx_le_length
  have hAcc (j : ℕ) : acc j ≤ count := by unfold acc; split <;> omega
  have hCount : (count : ℤ) ≤ lim.word := by omega
  unfold walshFindTranslationBody walshFindTranslationTime
  change Ends lim P d _ _ (count*(testTime+55)+30) _
  light_set (count : ℤ)
  refine Ends.next (count*(testTime+55)+20) (Ends.for inv count (testTime+43) ?_ ?_ ?_ ?_ hCount ?_) ?_
  · refine ⟨0,?_⟩
    simp [state,acc,setLocal,update_frame_setLocal]
    exact (frame_append_zeros [↑count,↑shiftTable,↑source,↑ctx,↑count,0] 1).symm
  · rintro j σ hj _ ⟨scratch,rfl⟩
    have hj' : j < shifts.length := hj
    let ix : Fin shifts.length := ⟨j,hj'⟩
    have hSh := hShifts ix
    change μ (shiftTable+j) = (shiftRank (shifts.get ix) : ℤ) at hSh
    have hFi := hFit ix
    have hShZ : μ ((shiftTable : ℤ)+(j : ℤ)).toNat = (shiftRank (shifts.get ix) : ℤ) := by
      change μ ((shiftTable+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hSh
    have hFiZ : |μ ((shiftTable : ℤ)+(j : ℤ)).toNat| ≤ lim.word := by
      rw [hShZ, abs_of_nonneg (by positivity)]
      exact hFi
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hh
      have hac : acc j = count := by simpa [state,Cond.Holds,Expr.val,frame] using hh
      have hbefore : j ≤ first := by
        unfold acc at hac
        split at hac <;> omega
      have htest := hTest ix
      light_call htest using state,hShZ,hSh with ret mem hpost
      obtain ⟨hRet,hMem⟩ := hpost
      subst mem ret
      refine Ends.iteLast ?_ ?_ (by cases accept (shifts.get ix) <;> light_side [state,walshLocatorBitWord]) (by light_time)
      · intro hh'
        have hAccepted : accept (shifts.get ix) = true := by
          have he' : walshLocatorBitWord (accept (shifts.get ix)) = 1 := by
            simpa [state,Cond.Holds,Expr.val,frame,setLocal] using hh'
          change accept shifts[j] = true
          cases hh'' : accept shifts[j] <;> simp [ix,hh'',walshLocatorBitWord] at he' ⊢
        have he' : j = first := by
          by_contra hne
          have hf : accept (shifts.get ix) = false := List.not_of_lt_findIdx (by omega)
          rw [hf] at hAccepted
          contradiction
        refine Ends.setTo (j : ℤ) ?_ (by light_side) (by light_time)
        have hs : first < j+1 := by omega
        have ha' : accept shifts[j] = true := hAccepted
        refine ⟨?_,1,?_⟩ <;>
          simp [ix,state,acc,setLocal,update_frame_setLocal,ha',walshLocatorBitWord,← he',Nat.cast_add]
      · intro hh'
        have hRejected : accept (shifts.get ix) = false := by
          change accept shifts[j] = false
          cases hb : accept shifts[j] <;>
            simp [ix,Cond.Holds,Expr.val,frame,setLocal,hb,walshLocatorBitWord] at hh' ⊢
        have hnot : ¬ first < j+1 := by
          intro hh''
          have he' : first = j := by omega
          have hAccepted : accept (shifts.get ix) = true := by
            have hf := List.findIdx_getElem (p := accept) (w := show shifts.findIdx accept < shifts.length by omega)
            simpa [ix,← he'] using hf
          rw [hRejected] at hAccepted
          contradiction
        have hr' : accept shifts[j] = false := hRejected
        refine Ends.skip ⟨?_,0,?_⟩ <;>
          simp [ix,state,acc,hnot,hac,setLocal,update_frame_setLocal,hr',walshLocatorBitWord,Nat.cast_add]
    · intro hh
      have hac : acc j ≠ count := by simpa [state,Cond.Holds,Expr.val,frame] using hh
      have hbefore : first < j := by
        unfold acc at hac
        by_contra hn
        rw [if_neg hn] at hac
        exact hac rfl
      refine Ends.skip ⟨?_,scratch,?_⟩ <;>
        simp [state,acc,hbefore,show first < j+1 by omega,update_frame_setLocal,Nat.cast_add]
  · rintro _ _ ⟨scratch,rfl⟩
    have he : acc count = first := by unfold acc; split <;> omega
    have hfit := hAcc count
    exact Ends.setTo (first : ℤ) ⟨rfl,rfl⟩ (by light_side [state,he]) (by light_time)
  · rintro _ _ _ _ ⟨scratch,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- Publish ordinals in original rank order. There is one entry per
single middle coordinate, independent of the number of shift pairs. -/
def walshTranslationTableBody (pRoute : ℕ) : Stmt :=
  .for 5 (v 1)
    (.call pRoute [v 2,v 3,v 5,v 4] 6 ;;
      .store (v 0 +' v 5) (v 6)) ;;
  .set 0 (k 0)

theorem walshTranslationTable_meets
    {lim : Limits} {P : Program} {d entry pRoute dst count shifts shiftTable ctx fuel : ℕ}
    {μ : ℕ → ℤ}
    (ordinal : ℕ → ℕ)
    (he : P[entry]? = some (walshTranslationTableBody pRoute))
    (hDepth : d < lim.depth)
    (hRegion : dst+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hShifts : (shifts : ℤ) ≤ lim.word) (_hTable : (shiftTable : ℤ) ≤ lim.word)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hOrd : ∀ i < count, ordinal i ≤ shifts)
    (hRoute : ∀ i < count, ∀ mem, SameOutside μ mem dst count →
      Meets lim P pRoute (d+1) [shifts,shiftTable,i,ctx] mem fuel
        (fun ret out => ret = (ordinal i : ℤ) ∧ out = mem)) :
    Meets lim P entry d [dst,count,shifts,shiftTable,ctx] μ (count*(fuel+35)+25)
      (fun _ out => (∀ i < count, out (dst+i) = (ordinal i : ℤ)) ∧ SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold walshTranslationTableBody
  let v' : ℕ → ℤ := fun j => ordinal j
  let inv : ℕ → (ℕ → ℤ) → Prop := fun i mem => mem = wrote μ dst v' i
  refine Ends.next (count*(fuel+35)+15) (Ends.forScratch [6] inv count (fuel+25)
    (by simp [inv,wrote_zero]) ?_ ?_ (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hm
    have hFrame : SameOutside μ mem dst count := hm.symm ▸ sameOutside_wrote (j := i) hi.le
    have hCall := hRoute i hi mem hFrame
    have hfit : (ordinal i : ℤ) ≤ lim.word :=
      (by exact_mod_cast hOrd i hi : (ordinal i : ℤ) ≤ shifts).trans hShifts
    light_call hCall using v' with ret out hpost
    obtain ⟨hrt,hMem⟩ := hpost
    subst out ret
    light_store (dst+i) (v' i) using v'
    change Function.update mem (dst+i) (v' i) = wrote μ dst v' (i+1)
    rw [hm, wrote_succ]
  · intro loc mem hm
    change mem = _ at hm
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := v') hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := v') (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · light_time
  · light_time


/-- Gate a pair using two scalar ordinal loads. Its addresses are ranks
in the original single-axis tables, after inverse translation. -/
def walshTranslationPairGateBody (pSink : ℕ) : Stmt :=
  .ite (M (v 3 +' v 0) =' v 5)
    (.ite (M (v 4 +' v 1) =' v 6)
      (.call pSink [v 8,v 1 +' v 2 *' v 0,v 7] 0)
      (.set 0 (k 0)))
    (.set 0 (k 0))

theorem walshTranslationPairGate_meets
    {lim : Limits} {P : Program} {d entry pSink M leftTable rightTable freq ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (original : FoldMiddle M) (i j oL oR : ℕ)
    (he : P[entry]? = some (walshTranslationPairGateBody pSink))
    (hDepth : d < lim.depth)
    (hLeft : μ (leftTable+(walshWordIndex M original.1).val) = (oL : ℤ))
    (hRight : μ (rightTable+(walshWordIndex M original.2).val) = (oR : ℤ))
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hOne : 1 ≤ lim.word) (hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (_hi : (i : ℤ) ≤ lim.word) (_hj : (j : ℤ) ≤ lim.word)
    (_hLeftW : (oL : ℤ) ≤ lim.word) (_hRightW : (oR : ℤ) ≤ lim.word)
    (_hFreq : (freq : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hMiss : ¬ (oL = i ∧ oR = j) → Q 0 μ)
    (hSink : oL = i ∧ oR = j →
      Meets lim P pSink (d+1) [ctx,(walshMiddleLayout M original).val,freq] μ fuel Q) :
    Meets lim P entry d [(walshWordIndex M original.1).val,(walshWordIndex M original.2).val,
      ((2^M : ℕ) : ℤ),leftTable,rightTable,i,j,freq,ctx] μ (fuel+55) Q := by
  apply Meets.of_body he
  let a := (walshWordIndex M original.1).val
  let b := (walshWordIndex M original.2).val
  have ha : a < 2^M := (walshWordIndex M _).isLt
  have hb : b < 2^M := (walshWordIndex M _).isLt
  have hRank : b+2^M*a < 2^M*2^M := (walshMiddleLayout M original).isLt
  have hmul : 0 ≤ (2 : ℤ)^M*(a : ℤ) := by positivity
  have hRankZ : (b : ℤ)+(2 : ℤ)^M*(a : ℤ) < ((2^M*2^M : ℕ) : ℤ) := by exact_mod_cast hRank
  have hLa : μ (leftTable+a) = (oL : ℤ) := hLeft
  have hRb : μ (rightTable+b) = (oR : ℤ) := hRight
  have haZ : μ ((leftTable : ℤ)+(a : ℤ)).toNat = (oL : ℤ) := by
    change μ ((leftTable+a : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hLeft
  have hbZ : μ ((rightTable : ℤ)+(b : ℤ)).toNat = (oR : ℤ) := by
    change μ ((rightTable+b : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hRight
  change Ends lim P d _ ⟨frame [a,b,((2^M : ℕ) : ℤ),leftTable,rightTable,i,j,freq,ctx],μ⟩ _ _
  unfold walshTranslationPairGateBody
  refine Ends.iteLast ?_ ?_ (by light_side [haZ]) (by light_time)
  · intro hL
    have hLeft' : oL = i := by
      have hh : (oL : ℤ) = i := by simpa [Cond.Holds,Expr.val,frame,haZ,hLa] using hL
      exact_mod_cast hh
    refine Ends.iteLast ?_ ?_ (by light_side [hbZ]) (by light_time)
    · intro hR
      have hRight' : oR = j := by
        have hh : (oR : ℤ) = j := by simpa [Cond.Holds,Expr.val,frame,hbZ,hRb] using hR
        exact_mod_cast hh
      have hh : Meets lim P pSink (d+1) [ctx,((b+2^M*a : ℕ) : ℤ),freq] μ fuel Q :=
        hSink ⟨hLeft',hRight'⟩
      exact Ends.callTo hh (fun _ _ h => h) (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    · intro hR
      have hn : oR ≠ j := by
        have hh : (oR : ℤ) ≠ j := by simpa [Cond.Holds,Expr.val,frame,hbZ,hRb] using hR
        exact_mod_cast hh
      exact Ends.setTo 0 (hMiss (fun h => hn h.2)) (by light_side) (by light_time)
  · intro hL
    have hn : oL ≠ i := by
      have hh : (oL : ℤ) ≠ i := by simpa [Cond.Holds,Expr.val,frame,haZ,hLa] using hL
      exact_mod_cast hh
    exact Ends.setTo 0 (hMiss (fun h => hn h.1)) (by light_side) (by light_time)


/-- Shift back first, then consult the two original-address tables. This
replaces the dense pair keep table in the shifted lookup. -/
def walshRoutedShiftedLookupBody (pXor pGate : ℕ) : Stmt :=
  .call pXor [v 0,v 4,v 6,v 2] 13 ;;
  .call pXor [v 1,v 5,v 6,v 2] 14 ;;
  .call pGate [v 13,v 14,v 3,v 7,v 8,v 9,v 10,v 11,v 12] 0

theorem walshRoutedShiftedLookup_meets
    {lim : Limits} {P : Program} {d entry pXor pGate M powers leftTable rightTable freq ctx i j fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (shifted : FoldMiddle M) (s t : Fin M → ZMod 2)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (_hLeft : (leftTable : ℤ) ≤ lim.word) (_hRight : (rightTable : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (_hi : (i : ℤ) ≤ lim.word) (_hj : (j : ℤ) ≤ lim.word)
    (_hFreq : (freq : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hGate :
      let orig := ((walshMiddleShift s).symm shifted.1, (walshMiddleShift t).symm shifted.2)
      Meets lim P pGate (d+1) [(walshWordIndex M orig.1).val,(walshWordIndex M orig.2).val,
        ((2^M : ℕ) : ℤ),leftTable,rightTable,i,j,freq,ctx] μ fuel Q) :
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val,
      powers,leftTable,rightTable,i,j,freq,ctx] μ (2*(80*M+20)+fuel+45) Q := by
  apply Meets.of_body he
  let a := (walshWordIndex M shifted.1).val
  let b := (walshWordIndex M shifted.2).val
  let sa := (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val
  let sb := (walshWordIndex M (fun i => walshBitEquiv.symm (t i))).val
  let u := (walshWordIndex M ((walshMiddleShift s).symm shifted.1)).val
  let v' := (walshWordIndex M ((walshMiddleShift t).symm shifted.2)).val
  have hFit (ix : Fin (2^M)) : (ix.val : ℤ) ≤ lim.word :=
    (by exact_mod_cast ix.isLt.le : (ix.val : ℤ) ≤ ((2^M : ℕ) : ℤ)).trans hBound
  have ha := hFit (walshWordIndex M shifted.1)
  have hb := hFit (walshWordIndex M shifted.2)
  have hsa := hFit (walshWordIndex M (fun i => walshBitEquiv.symm (s i)))
  have hsb := hFit (walshWordIndex M (fun i => walshBitEquiv.symm (t i)))
  have hu := hFit (walshWordIndex M ((walshMiddleShift s).symm shifted.1))
  have hv := hFit (walshWordIndex M ((walshMiddleShift t).symm shifted.2))
  have hX := walshMiddleInverseShift_meets (d := d+1) shifted.1 s hx hPowers hPowersRegion hSpace hOne hBound
  have hY := walshMiddleInverseShift_meets (d := d+1) shifted.2 t hx hPowers hPowersRegion hSpace hOne hBound
  change Meets lim P pXor (d+1) [a,sa,powers,M] μ _ (fun ret out => ret = (u : ℤ) ∧ out = μ) at hX
  change Meets lim P pXor (d+1) [b,sb,powers,M] μ _ (fun ret out => ret = (v' : ℤ) ∧ out = μ) at hY
  change Meets lim P pGate (d+1) [u,v',((2^M : ℕ) : ℤ),leftTable,rightTable,i,j,freq,ctx] μ fuel Q at hGate
  change Ends lim P d _ ⟨frame [a,b,M,((2^M : ℕ) : ℤ),sa,sb,powers,leftTable,rightTable,i,j,freq,ctx],μ⟩ _ _
  unfold walshRoutedShiftedLookupBody
  light_call hX with ret mem hpost
  obtain ⟨hRet,hMem⟩ := hpost
  subst mem ret
  light_call hY with ret mem hpost
  obtain ⟨hRet,hMem⟩ := hpost
  subst mem ret
  exact Ends.callTo hGate (fun _ _ h => h) (by light_side) hDepth (by light_time)


/-- Stored ordinal tables are indexed by the original—not translated—rank. -/
def WalshTranslationTableLoaded {M : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (shifts : List (Fin M → ZMod 2))
    (accept : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) : Prop :=
  ∀ word, mem (base+(walshWordIndex M word).val) = (walshTranslationOrdinal shifts accept word : ℤ)

/-- The fixed table producer materializes exactly the ordinal table for
a locator block from an authenticated first-accept callback. -/
theorem walshTranslationTable_load_meets
    {lim : Limits} {P : Program} {d entry pRoute dst M shiftTable ctx fuel : ℕ}
    {μ : ℕ → ℤ}
    (shifts : List (Fin M → ZMod 2))
    (accept : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (he : P[entry]? = some (walshTranslationTableBody pRoute))
    (hDepth : d < lim.depth)
    (hRegion : dst+2^M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hShifts : (shifts.length : ℤ) ≤ lim.word) (hTable : (shiftTable : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRoute : ∀ (word : Fin M → Bool) mem, SameOutside μ mem dst (2^M) →
      Meets lim P pRoute (d+1) [shifts.length,shiftTable,(walshWordIndex M word).val,ctx] mem fuel
        (fun ret out => ret = (walshTranslationOrdinal shifts accept word : ℤ) ∧ out = mem)) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),shifts.length,shiftTable,ctx] μ
      (2^M*(fuel+35)+25) (fun _ out =>
        WalshTranslationTableLoaded out dst shifts accept ∧ SameOutside μ out dst (2^M)) := by
  let ordinal := fun j =>
    if hj : j < 2^M then walshTranslationOrdinal shifts accept ((walshWordIndex M).symm ⟨j,hj⟩)
    else shifts.length
  have hordinal (j : ℕ) (hj : j < 2^M) : ordinal j ≤ shifts.length := by
    rw [show ordinal j = walshTranslationOrdinal shifts accept ((walshWordIndex M).symm ⟨j,hj⟩) by
      simp [ordinal,hj]]
    exact List.findIdx_le_length
  refine (walshTranslationTable_meets ordinal he hDepth hRegion hSpace hShifts hTable hCtx hOne hordinal
    (fun i hi mem hfr => ?_)).mono le_rfl ?_
  · let word := (walshWordIndex M).symm ⟨i,hi⟩
    have hw : (walshWordIndex M word).val = i := congrArg Fin.val (Equiv.apply_symm_apply _ _)
    simpa only [hw,ordinal,dif_pos hi] using hRoute word mem hfr
  · intro _ out ⟨hvals,hframe⟩
    refine ⟨fun word => ?_,hframe⟩
    simpa only [ordinal,dif_pos (walshWordIndex M word).isLt,Fin.eta,Equiv.symm_apply_apply] using
      hvals (walshWordIndex M word).val (walshWordIndex M word).isLt

/-- With authenticated original-axis tables, the actual folded
shift-pair predicate decides whether the native sink runs. -/
theorem walshRoutedShiftedLookup_actualRoute_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers leftTable rightTable freq ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hFreq : (freq : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hMiss : walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR shifted = false → Q 0 μ)
    (hSink : walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR shifted = true →
      let orig := ((walshMiddleShift (shiftsL.get i)).symm shifted.1,
        (walshMiddleShift (shiftsR.get j)).symm shifted.2)
      Meets lim P pSink (d+2) [ctx,(walshMiddleLayout M orig).val,freq] μ fuel Q) :
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val,
      powers,leftTable,rightTable,i.val,j.val,freq,ctx] μ (2*(80*M+20)+(fuel+55)+45) Q := by
  let orig := ((walshMiddleShift (shiftsL.get i)).symm shifted.1,
    (walshMiddleShift (shiftsR.get j)).symm shifted.2)
  have hpow : ((2^M : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.le_mul_of_pos_right (2^M) (by positivity : 0 < (2 : ℕ)^M) :
      ((2^M : ℕ) : ℤ) ≤ ((2^M*2^M : ℕ) : ℤ)).trans hCap
  have hi : (i.val : ℤ) ≤ lim.word := (by exact_mod_cast i.isLt.le : _ ≤ (shiftsL.length : ℤ)).trans hLenL
  have hj : (j.val : ℤ) ≤ lim.word := (by exact_mod_cast j.isLt.le : _ ≤ (shiftsR.length : ℤ)).trans hLenR
  let oL := walshTranslationOrdinal shiftsL (fun q shift =>
    binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0 (walshVectorEquiv M q) capL shift) orig.1
  let oR := walshTranslationOrdinal shiftsR (fun q shift =>
    binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0 (walshVectorEquiv M q) capR shift) orig.2
  have hLo : (oL : ℤ) ≤ lim.word :=
    (by exact_mod_cast (List.findIdx_le_length : oL ≤ shiftsL.length) :
      (oL : ℤ) ≤ shiftsL.length).trans hLenL
  have hRo : (oR : ℤ) ≤ lim.word :=
    (by exact_mod_cast (List.findIdx_le_length : oR ≤ shiftsR.length) :
      (oR : ℤ) ≤ shiftsR.length).trans hLenR
  have hk : walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR shifted =
      decide (oL = i.val ∧ oR = j.val) :=
    walshKeepTranslation_ordinals Γ QL QR shiftsL shiftsR i j capL capR shifted
  have hGate := walshTranslationPairGate_meets (d := d+1) orig i.val j.val oL oR hg (by omega)
    (hLeft orig.1) (hRight orig.2) hLeftRegion hRightRegion hSpace hOne hCap hi hj hLo hRo hFreq hCtx
    (fun hn => hMiss (by rw [hk]; exact decide_eq_false hn))
    (fun hy => hSink (by rw [hk]; exact decide_eq_true hy))
  exact walshRoutedShiftedLookup_meets shifted (shiftsL.get i) (shiftsR.get j) he hx (by omega)
    hPowers hPowersRegion ((by exact_mod_cast (Nat.le_add_right leftTable (2^M)).trans hLeftRegion :
      (leftTable : ℤ) ≤ lim.space).trans hSpace)
    ((by exact_mod_cast (Nat.le_add_right rightTable (2^M)).trans hRightRegion :
      (rightTable : ℤ) ≤ lim.space).trans hSpace) hSpace hOne hpow hi hj hFreq hCtx hGate


/-- Given an authenticated inverse of the good restriction, the
translation test is just a weight bound on the decoded shifted address.
This weight can be reused across all shifts and crop thresholds. -/
theorem binaryTranslationGood_inverseWeight {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (hGood : goodRestriction (binaryLocatorIndex M k block) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ block) *ᵥ (B *ᵥ z) = z)
    (word : Fin M → Bool) (shift : Fin M → ZMod 2) (cap : ℕ) :
    binaryTranslationGood (binaryLocatorIndex M k block) Γ 0 (walshVectorEquiv M word) cap shift =
      decide (binaryWeight (B *ᵥ (walshVectorEquiv M word+shift)) ≤ cap) := by
  let e := binaryLocatorIndex M k block
  let z := walshVectorEquiv M word + shift
  let decoded := B *ᵥ z
  have htest := decodeBinaryAddress_correct e Γ hGood 0 decoded
  rw [binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero] at htest
  change decodeBinaryAddress e Γ 0 ((walshInnerRestriction Γ block) *ᵥ decoded) = some decoded at htest
  have hD : decodeBinaryAddress e Γ 0 z = some decoded := (hInverse z) ▸ htest
  unfold binaryTranslationGood
  rw [hD]
  rfl

/-- A single-axis decode/weight table is keyed by the binary rank of the
already shifted address. It stores a count rather than a keep bit so
different regions or thresholds can reuse the decoder separately. -/
def WalshTranslationWeightTableLoaded {M : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (B : Matrix (Fin M) (Fin M) (ZMod 2)) : Prop :=
  ∀ word, mem (base+(walshWordIndex M word).val) =
    (binaryWeight (B *ᵥ walshVectorEquiv M word) : ℤ)

/-- Form the shifted address with the verified XOR bit loop, then perform
one weight read and cutoff comparison. Its context is [M, powers,
weightTable, cap]. -/
def walshBinaryTranslationTestBody (pXor : ℕ) : Stmt :=
  .call pXor [v 0,v 1,M (v 2 +' k 1),M (v 2)] 3 ;;
  .ite (M (v 2 +' k 3) <' M (M (v 2 +' k 2) +' v 3))
    (.set 0 (k 0)) (.set 0 (k 1))

theorem walshBinaryTranslationTest_meets
    {lim : Limits} {P : Program} {d entry pXor M k powers table ctx cap : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (he : P[entry]? = some (walshBinaryTranslationTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d < lim.depth)
    (hGood : goodRestriction (binaryLocatorIndex M k block) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ block) *ᵥ (B *ᵥ z) = z)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hTable : WalshTranslationWeightTableLoaded μ table B)
    (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+4 ≤ lim.space)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ)) (hC : μ (ctx+3) = (cap : ℤ))
    (_hCap : (cap : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex M word).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx] μ
      (80*M+75) (fun ret out =>
        ret = walshLocatorBitWord (binaryTranslationGood (binaryLocatorIndex M k block) Γ 0
          (walshVectorEquiv M word) cap shift) ∧ out = μ) := by
  apply Meets.of_body he
  let w := (walshMiddleShift shift).symm word
  let r := (walshWordIndex M w).val
  let weight := binaryWeight (B *ᵥ walshVectorEquiv M w)
  have hPz : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by
    rw [show ((ctx : ℤ)+1).toNat = ctx+1 by omega,hP]
  have hTz : μ ((ctx : ℤ)+2).toNat = (table : ℤ) := by
    rw [show ((ctx : ℤ)+2).toNat = ctx+2 by omega,hT]
  have hCz : μ ((ctx : ℤ)+3).toNat = (cap : ℤ) := by
    rw [show ((ctx : ℤ)+3).toNat = ctx+3 by omega,hC]
  have hRank : r < 2^M := (walshWordIndex M w).isLt
  have hWeight : weight ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hMz : (M : ℤ) ≤ lim.word := by omega
  have hWeightW : (weight : ℤ) ≤ lim.word := by omega
  have hCell : μ (table+r) = (weight : ℤ) := hTable w
  have hCellZ : μ ((table : ℤ)+(r : ℤ)).toNat = (weight : ℤ) := by
    rw [show ((table : ℤ)+(r : ℤ)).toNat = table+r by omega,hCell]
  have hShift : walshVectorEquiv M w = walshVectorEquiv M word+shift := by
    have hh := walshMiddleShift_address shift w
    have hs (a : ZMod 2) : a+a = 0 := by fin_cases a <;> decide
    change walshVectorEquiv M w + shift = walshVectorEquiv M ((walshMiddleShift shift) w) at hh
    dsimp only [w] at hh
    rw [Equiv.apply_symm_apply] at hh
    have hss : shift+shift = 0 := funext (fun i => hs (shift i))
    rw [← hh, add_assoc,hss,add_zero]
  have hSpec : binaryTranslationGood (binaryLocatorIndex M k block) Γ 0
      (walshVectorEquiv M word) cap shift = decide (weight ≤ cap) := by
    rw [binaryTranslationGood_inverseWeight Γ block B hGood hInverse word shift cap]
    unfold weight
    rw [hShift]
  have hX := walshMiddleInverseShift_meets (d := d+1) word shift hx hPowers hPowersRegion
    hSpace (by omega) hPow
  change Meets lim P pXor (d+1) _ μ _ (fun ret out => ret = (r : ℤ) ∧ out = μ) at hX
  unfold walshBinaryTranslationTestBody
  light_call hX using hM,hP,hPz with ret mem hPost
  obtain ⟨hr,hmem⟩ := hPost
  subst mem ret
  refine Ends.iteLast ?_ ?_ (by light_side [hT,hTz,hC,hCz,hCell,hCellZ]) (by light_time)
  · intro hh
    have hlt : (cap : ℤ) < weight := by
      simpa [Cond.Holds,Expr.val,frame,setLocal,hC,hT,hCell,hCz,hTz,hCellZ] using hh
    have hn : ¬ weight ≤ cap := by omega
    exact Ends.setTo 0 ⟨by simp [setLocal,hSpec,hn,walshLocatorBitWord],rfl⟩ (by light_side) (by light_time)
  · intro hh
    have hn : ¬ (cap : ℤ) < weight := by
      simpa [Cond.Holds,Expr.val,frame,setLocal,hC,hT,hCell,hCz,hTz,hCellZ] using hh
    have hle : weight ≤ cap := by omega
    exact Ends.setTo 1 ⟨by simp [setLocal,hSpec,hle,walshLocatorBitWord],rfl⟩ (by light_side) (by light_time)


/-- Scan the actual packed shift list using the verified inverse-weight
decoder test. The returned ordinal is the recorded translation witness. -/
theorem walshFindBinaryTranslation_meets
    {lim : Limits} {P : Program} {d entry pTest pXor M k shiftTable powers table ctx cap : ℕ}
    {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (word : Fin M → Bool) (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (walshBinaryTranslationTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+1 < lim.depth)
    (hGood : goodRestriction (binaryLocatorIndex M k block) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ block) *ᵥ (B *ᵥ z) = z)
    (hShifts : ∀ i : Fin shifts.length, μ (shiftTable+i.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shifts.get i r))).val : ℤ))
    (hShiftRegion : shiftTable+shifts.length ≤ lim.space)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hTable : WalshTranslationWeightTableLoaded μ table B)
    (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+4 ≤ lim.space)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ)) (hC : μ (ctx+3) = (cap : ℤ))
    (hCap : (cap : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [shifts.length,shiftTable,(walshWordIndex M word).val,ctx] μ
      (walshFindTranslationTime shifts.length (80*M+75)) (fun ret out =>
      ret = (walshTranslationOrdinal shifts
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k block) Γ 0
          (walshVectorEquiv M q) cap shift) word : ℤ) ∧ out = μ) := by
  have hFit (w : Fin M → Bool) : ((walshWordIndex M w).val : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshWordIndex M w).isLt.le : _ ≤ ((2^M : ℕ) : ℤ)).trans hPow
  apply walshFindTranslation_meets shifts (fun shift => (walshWordIndex M
    (fun r => walshBitEquiv.symm (shift r))).val)
    (binaryTranslationGood (binaryLocatorIndex M k block) Γ 0 (walshVectorEquiv M word) cap)
    he (by omega) hShifts (fun _ => hFit _) hShiftRegion hSpace (hFit word) (by omega) (by omega)
  intro i
  exact walshBinaryTranslationTest_meets Γ block B word (shifts.get i) ht hx (by omega)
    hGood hInverse hPowers hPowersRegion hTable hTableRegion hCtx hM hP hT hC hCap hSpace hThree hPow

/-- Ordinal and decoder-weight tables have the same key inventory as the
deterministic cover requests, independent of the number of shift pairs. -/
theorem walshTranslationTableWords {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    2*(walshTranslationRequests good).card = 2*good.card*2^M := by
  rw [walshTranslationRequests_card, Nat.mul_assoc]

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalBandLookup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- Each middle rank stores one complete band in sorted suffix order.
The final frequency index is the contiguous digit written by the encoder. -/
noncomputable def walshPhysicalBandCell {M k : ℕ} (base : ℕ) (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) : ℕ :=
  base+(walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
    (selectorPhysicalSortedSuffixRank good (Q,normal,freq)).val

def WalshPhysicalBandTableLoaded {M k : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k) : Prop :=
  ∀ (Q : ↥good) normal freq middle,
    mem (walshPhysicalBandCell base good Q normal freq middle) = table Q.val normal freq middle

/-- Physical coefficient address in the supplied catalog order. -/
def walshPhysicalBandCellOf {M k : ℕ} (base : ℕ) {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) : ℕ :=
  base+(walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
    (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val

def WalshPhysicalBandTableLoadedOf {M k : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    {good : Finset (WalshBandBlock M k)} (order : ↥good ≃ Fin good.card)
    (table : WalshBandTransform ℤ M k) : Prop :=
  ∀ (Q : ↥good) normal freq middle,
    mem (walshPhysicalBandCellOf base order Q normal freq middle) = table Q.val normal freq middle

/-- The context selects the current band, good restriction and normal
word. The caller supplies only the original middle rank and frequency. -/
def walshPhysicalBandLookupBody : Stmt :=
  .set 0 (M (M (v 0) +' (v 1 *' M (v 0 +' k 1)) +' M (v 0 +' k 2) +' v 2))

def walshPhysicalBandLookupTime : ℕ := 30

theorem walshPhysicalBandLookupOf_meets {lim : Limits} {P : Program}
    {d entry ctx base M k : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M)
    (he : P[entry]? = some walshPhysicalBandLookupBody)
    (hCtx : ctx+3 ≤ lim.space) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((order Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (_hValue : |table Q.val normal freq middle| ≤ lim.word) :
    Meets lim P entry d [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val] μ
      walshPhysicalBandLookupTime (fun ret out => ret = table Q.val normal freq middle ∧ out = μ) := by
  apply Meets.of_body he
  let mid := (walshMiddleLayout M middle).val
  let f := (walshWordIndex k freq).val
  let W := selectorPhysicalBandWidth good
  let s := (order Q).val*4^k+(walshWordIndex k normal).val*2^k
  have hSuffix : (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val = s+f := by
    exact selectorPhysicalSuffixRankOf_val order (Q,normal,freq)
  have hSmall : s+f < W := by
    rw [← hSuffix]
    exact (selectorPhysicalSuffixRankOf order (Q,normal,freq)).isLt
  have hM : mid < 2^M*2^M := (walshMiddleLayout M middle).isLt
  have hW : 1 ≤ W := by omega
  have hMidW : mid ≤ mid*W := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left mid hW
  have hMap : mid*W+(s+f) < (2^M*2^M)*W := calc
    _ < mid*W+W := Nat.add_lt_add_left hSmall _
    _ = (mid+1)*W := by ring
    _ ≤ (2^M*2^M)*W := Nat.mul_le_mul_right _ hM
  have hWC : W ≤ (2^M*2^M)*W := by
    have hh : 1 ≤ (2^M*2^M : ℕ) := Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right W hh
  have hRegZ : (base : ℤ)+(((2^M*2^M)*W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRegion
  have hMapZ : ((mid : ℤ)*W+((s : ℤ)+f)) < (((2^M*2^M)*W : ℕ) : ℤ) := by exact_mod_cast hMap
  have hSmallZ : (s : ℤ)+f < W := by exact_mod_cast hSmall
  have hMidWZ : (mid : ℤ) ≤ (mid : ℤ)*W := by exact_mod_cast hMidW
  have hWCZ : (W : ℤ) ≤ (((2^M*2^M)*W : ℕ) : ℤ) := by exact_mod_cast hWC
  have hNonNeg : 0 ≤ (mid : ℤ)*W := by positivity
  have hAddr : μ (base+mid*W+s+f) = table Q.val normal freq middle := by
    have h := hLoaded Q normal freq middle
    unfold walshPhysicalBandCellOf at h
    rw [hSuffix] at h
    simpa [mid,W,Nat.add_assoc] using h
  have hAddrZ : μ ((base : ℤ)+(mid : ℤ)*W+s+f).toNat = table Q.val normal freq middle := by
    change μ ((base+mid*W+s+f : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hAddr
  have h1 : μ ((ctx : ℤ)+1).toNat = (W : ℤ) := by
    change μ ((ctx+1 : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hWidth
  have h2 : μ ((ctx : ℤ)+2).toNat = (s : ℤ) := by
    change μ ((ctx+2 : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hSlice
  change Ends lim P d _ ⟨frame [ctx,mid,f],μ⟩ _ _
  unfold walshPhysicalBandLookupBody walshPhysicalBandLookupTime
  dsimp only [W] at *
  light_set (table Q.val normal freq middle) using hBase,hWidth,hSlice,h1,h2,hAddrZ,hAddr
  exact ⟨rfl,rfl⟩

theorem walshPhysicalBandLookup_meets {lim : Limits} {P : Program}
    {d entry ctx base M k : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M)
    (he : P[entry]? = some walshPhysicalBandLookupBody)
    (hCtx : ctx+3 ≤ lim.space) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (_hValue : |table Q.val normal freq middle| ≤ lim.word) :
    Meets lim P entry d [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val] μ
      walshPhysicalBandLookupTime (fun ret out => ret = table Q.val normal freq middle ∧ out = μ) :=
  walshPhysicalBandLookupOf_meets good (selectorPhysicalGoodRank good) table Q normal freq middle
    he hCtx hTwo hSpace hRegion hBase hWidth hSlice hLoaded _hValue

theorem walshRoutedPhysicalBandLookupOf_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers leftTable rightTable ctx base : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (APSP.PriceCertificate.binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (APSP.PriceCertificate.binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hCtx : ctx+3 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((order Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ middle, |table Q.val normal freq middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val,
      powers,leftTable,rightTable,i.val,j.val,(walshWordIndex k freq).val,ctx] μ
      (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)
      (fun ret out =>
        ret = walshMaskBand (walshTranslatedBand table s t) keep Q.val normal freq shifted ∧ out = μ) := by
  intro s t keep
  have hWidthPos : 0 < selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    exact Nat.mul_pos (Finset.card_pos.mpr ⟨Q.val,Q.property⟩) (by positivity)
  have hCapNat : 2^M*2^M ≤ lim.space :=
    (Nat.le_mul_of_pos_right _ hWidthPos).trans (by omega)
  have hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hCapNat).trans hSpace
  have hFreqNat : (walshWordIndex k freq).val ≤ lim.space := by
    have ht : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
    have hw : 4^k ≤ selectorPhysicalBandWidth good := by
      unfold selectorPhysicalBandWidth
      have ht' := Nat.mul_le_mul_right (4^k)
        (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨Q.val,Q.property⟩))
      simpa only [Nat.one_mul] using ht'
    have hroom : selectorPhysicalBandWidth good ≤ lim.space :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2^M*2^M : ℕ))).trans (by omega)
    exact (walshWordIndex k freq).isLt.le.trans (ht.trans (hw.trans hroom))
  refine walshRoutedShiftedLookup_actualRoute_meets Γ QL QR shiftsL shiftsR i j capL capR shifted
    he hx hg hDepth hPowers hPowersRegion hLeftRegion hRightRegion hSpace (by omega)
    hCap hLenL hLenR ((Int.ofNat_le.mpr hFreqNat).trans hSpace) (by omega) hLeft hRight ?_ ?_
  · intro hmiss
    change keep shifted = false at hmiss
    simp [walshMaskBand,hmiss]
  · intro hhit orig
    have hh : keep shifted = true := hhit
    have hLookup := walshPhysicalBandLookupOf_meets (d := d+2) good order table Q normal freq orig hSink
      hCtx hTwo hSpace hRegion hBase hWidth hSlice hLoaded (hValue orig)
    refine hLookup.mono le_rfl ?_
    intro ret out hout
    simpa [walshMaskBand,walshTranslatedBand,hh,orig,s,t] using hout

/-- Read the exact cropped, translated coefficient using the two authenticated
one-axis route tables. The original physical table is reused on every hit. -/
theorem walshRoutedPhysicalBandLookup_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers leftTable rightTable ctx base : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (APSP.PriceCertificate.binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (APSP.PriceCertificate.binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hCtx : ctx+3 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ middle, |table Q.val normal freq middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val,
      powers,leftTable,rightTable,i.val,j.val,(walshWordIndex k freq).val,ctx] μ
      (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)
      (fun ret out =>
        ret = walshMaskBand (walshTranslatedBand table s t) keep Q.val normal freq shifted ∧ out = μ) :=
  walshRoutedPhysicalBandLookupOf_meets good (selectorPhysicalGoodRank good) table
    Q normal freq Γ QL QR shiftsL shiftsR i j capL capR shifted he hx hg hSink hDepth
    hPowers hPowersRegion hLeftRegion hRightRegion hSpace hTwo hLenL hLenR hLeft hRight
    hCtx hRegion hBase hWidth hSlice hLoaded hValue

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalSweepBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- One support vector for each side, live middle block, physical band,
good private restriction, normal word and padded middle address. -/
abbrev WalshPhysicalSweepVector {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (blocks bands : ℕ) :=
  Bool × Fin blocks × Fin bands × ↥good × (Fin k → Bool) × FoldMiddle M

theorem walshPhysicalSweepVolume_eq {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (blocks bands : ℕ) :
    Fintype.card (WalshPhysicalSweepVector good blocks bands)*2^k =
      2*blocks*bands*selectorPhysicalBandWidth good*(2^M*2^M) := by
  simp only [WalshPhysicalSweepVector, FoldMiddle, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_fun, selectorPhysicalBandWidth]
  rw [show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
  ring

/-- The final padded band costs less than one full band. Summing both
operands over the whole prime trial costs at most the displayed native volume. -/
theorem walshUnitPhysicalSweepVolume_le {x : OracleInst} {index k : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p) :
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    Fintype.card (WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands)*2^k ≤
      32*x.n^2*x.p^2 := by
  intro bands
  rw [walshPhysicalSweepVolume_eq]
  let M := (oracleUnitPackedLayout x index hp).middleBits
  let N := x.n*oracleUnitSide x.p
  have hPad : bands*selectorPhysicalBandWidth good ≤ 2*N := by
    have h := (selectorPhysicalBandCount_pad (N := N) hWidth).2
    change bands*selectorPhysicalBandWidth good < N+selectorPhysicalBandWidth good at h
    omega
  have hMid : 2^M*2^M ≤ 4*x.s*x.p :=
    (oracleUnitPackedLayout_volume (index := index) hn hs hp).2.le
  have hJ := walshNativeBlockCount_mul_cap_le hn hs
  rw [min_eq_left hsn] at hJ
  calc
    _ = 2*walshNativeBlockCount x.n x.s*(bands*selectorPhysicalBandWidth good)*(2^M*2^M) := by ring
    _ ≤ 2*walshNativeBlockCount x.n x.s*(2*N)*(4*x.s*x.p) := by gcongr
    _ = 16*(walshNativeBlockCount x.n x.s*x.s)*N*x.p := by ring
    _ ≤ 16*(2*x.n)*N*x.p := by gcongr
    _ ≤ _ := by
      have hSide := (oracleUnitSide_bounds hp).2.1
      unfold N
      calc
        _ ≤ 16*(2*x.n)*(x.n*x.p)*x.p := by gcongr
        _ = _ := by ring

/-- Exact fill, support scatter and the full butterfly setup. This bound
also permits the fixed per-vector dispatch overhead supplied by the caller. -/
theorem walshPhysicalSweepVectorFuel_le {len k dispatch : ℕ} (hLen : len ≤ 2^k) :
    walshEncodeSupportTime len k+dispatch ≤ (292+dispatch)*(k+1)*2^k := by
  have hB := walshButterflyInitTime_le_volume k
  have hPow : 1 ≤ (2 : ℕ)^k := Nat.succ_le_of_lt (by positivity)
  have hK : 1 ≤ k+1 := by omega
  have hWidth : 2^k ≤ (k+1)*2^k := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^k) hK
  have hOne := hPow.trans hWidth
  have hLen' := hLen.trans hWidth
  have h13 := Nat.mul_le_mul_left 13 hWidth
  have h27 := Nat.mul_le_mul_left 27 hLen'
  have hConst : 61+dispatch ≤ (61+dispatch)*((k+1)*2^k) := by
    simpa using Nat.mul_le_mul_left (61+dispatch) hOne
  unfold walshEncodeSupportTime walshSupportScatterTime fillTime
  calc
    _ ≤ 191*(k+1)*2^k+13*((k+1)*2^k)+27*((k+1)*2^k)+(61+dispatch)*((k+1)*2^k) := by
      omega
    _ = _ := by ring

/-- A band coefficient is zero or one before the transform. Thus the
support list can use the filtered opposite ranks, with no duplicate rank. -/
theorem OraclePackedLayout.physicalWalshBand_zero_or_one {x : OracleInst} [NeZero x.p]
    {index k : ℕ} (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (Q : WalshBandBlock layout.middleBits k) (normal a : Fin k → Bool)
    (h : FoldMiddle layout.middleBits) :
    layout.physicalWalshBand right μ good e band Q normal a h = 0 ∨
      layout.physicalWalshBand right μ good e band Q normal a h = 1 := by
  unfold OraclePackedLayout.physicalWalshBand
  split
  · unfold OraclePackedLayout.physicalBandSource
    cases right <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, fullFoldWalshRightOperand, fullFoldWalshLeftOperand]
    all_goals
      split <;> simp
    all_goals tauto
  · exact Or.inl rfl

theorem walshPhysicalSupport_card_le {k : ℕ} (source : (Fin k → Bool) → ℤ) :
    (Finset.univ.filter (fun a => source a = 1)).card ≤ 2^k := by
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    (Finset.card_le_univ (Finset.univ.filter (fun a => source a = 1)))

/-- Padded local slots pay initialization, scatter and butterfly work.
The extra raw producer is paid by its tested incidences plus one setup
per vector. The premise counts actual tests, including unsuccessful ones. -/
theorem walshPhysicalSweepFuel_le {V : Type*} [Fintype V]
    (len tests rawFuel : V → ℕ) (k dispatch rawUnit levels : ℕ)
    (hLen : ∀ v, len v ≤ 2^k)
    (hRaw : ∀ v, rawFuel v ≤ rawUnit*levels*(tests v+1)) :
    (∑ v, (rawFuel v+walshEncodeSupportTime (len v) k+dispatch)) ≤
      (292+dispatch)*(k+1)*(Fintype.card V*2^k) +
        rawUnit*levels*((∑ v, tests v)+Fintype.card V) := by
  calc
    _ ≤ ∑ v : V, ((292+dispatch)*(k+1)*2^k+rawUnit*levels*(tests v+1)) := by
      apply Finset.sum_le_sum
      intro v _
      have ht := walshPhysicalSweepVectorFuel_le (dispatch := dispatch) (hLen v)
      have hr := hRaw v
      omega
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id]
      ring

/-- The transform and a single tested-endpoint sweep per local slot
fit a native volume bound. This also covers sparse producers whose total
test count is no larger than that sweep. -/
theorem walshUnitPhysicalSweepFuel_log_le {x : OracleInst} {index k : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpn : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (dispatch rawUnit degree : ℕ) :
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    let V := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
    ∀ (len tests rawFuel : V → ℕ),
    (∀ v, len v ≤ 2^k) →
    (∀ v, rawFuel v ≤ rawUnit*(degree*(Nat.log 2 x.n+1))*(tests v+1)) →
    (∑ v, tests v) ≤ Fintype.card V*2^k →
    (∑ v, (rawFuel v+walshEncodeSupportTime (len v) k+dispatch)) ≤
      (4*(292+dispatch)+2*rawUnit*degree)*(Nat.log 2 x.n+1)*(32*x.n^2*x.p^2) := by
  intro bands V len tests rawFuel hLen hRaw hTests
  let L := Nat.log 2 x.n+1
  have hK : k+1 ≤ 4*L := by
    have hOuter := (walshUnitLocatorDim_le (index := index) hp hn hsn hpn).2
    have hGood : 0 < good.card := by
      by_contra hg
      have hz : good.card = 0 := by omega
      simp [selectorPhysicalBandWidth,hz] at hWidth
    by_cases hk : 0 < k
    · have hLt := (oracleUnitPackedLayout x index hp).physicalBand_outerBits_lt good hk hGood hFit
      omega
    · omega
  have hVol := walshUnitPhysicalSweepVolume_le hn hs hsn hp good hWidth hFit
  change Fintype.card V*2^k ≤ _ at hVol
  have hVectors : Fintype.card V ≤ Fintype.card V*2^k :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hInc : (∑ v, tests v)+Fintype.card V ≤ 2*(Fintype.card V*2^k) := by omega
  calc
    _ ≤ (292+dispatch)*(k+1)*(Fintype.card V*2^k) +
        rawUnit*(degree*L)*((∑ v, tests v)+Fintype.card V) :=
      walshPhysicalSweepFuel_le len tests rawFuel k dispatch rawUnit _ hLen hRaw
    _ ≤ (292+dispatch)*(4*L)*(32*x.n^2*x.p^2) +
        rawUnit*(degree*L)*(2*(32*x.n^2*x.p^2)) := by
      apply Nat.add_le_add
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hVol
      · exact Nat.mul_le_mul_left _ (hInc.trans (Nat.mul_le_mul_left _ hVol))
    _ = _ := by change _ = _*L*_; ring

/-- A logarithmic padded volume charge fits the high encoder slot,
including the per-phase prime enumeration allowance. -/
theorem walshWitnessPhysicalVolume_saved (cutoff gapBits D : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (factors : List ℕ),
      p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      ((D*(Nat.log 2 n+1)*(32*n^2*p^2) : ℕ) : ℝ) ≤ C*(n : ℝ)^rate := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let δ : ℝ := 1/100
  have hA : 0 ≤ A := by unfold A; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨(D : ℝ)*32*A^2*(2/Real.log 2), by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro p factors hpProd hlen hpool phase rate
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  obtain ⟨hPhase, hProd⟩ := oracleWalshWitnessModulus_fixedPrefactor hn1 hcut hgap factors hlen hpool
  have hpR : (p : ℝ) ≤ A*(n : ℝ)^phase := (by exact_mod_cast hpProd : (p : ℝ) ≤ factors.prod).trans hProd
  have hpSq : (p : ℝ)^2 ≤ A^2*(n : ℝ)^(2*phase) := by
    calc
      _ ≤ (A*(n : ℝ)^phase)^2 := pow_le_pow_left₀ (by positivity) hpR 2
      _ = _ := by
        rw [mul_pow, mul_comm (2 : ℝ) phase, Real.rpow_mul hpos.le, Real.rpow_two]
  have hlogSmall : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hsmall)
  have hLlog : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have hL := hLlog.trans (mul_le_mul_of_nonneg_left hlogSmall (by positivity : 0 ≤ 2/Real.log 2))
  have hphase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate : 2+2*phase+δ ≤ rate := by
    have hEnc := savedHighEncoder_volumeExponent hphase0
    change phase ≤ fullFoldWitnessBlockExponent at hPhase
    unfold rate
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds,δ] at hPhase hEnc ⊢
    linarith only [hPhase,hEnc]
  have hConst : 0 ≤ (D : ℝ)*32*A^2*(2/Real.log 2) := by positivity
  calc
    _ ≤ (D : ℝ)*((Nat.log 2 n+1 : ℕ) : ℝ)*(32*(n : ℝ)^2*(p : ℝ)^2) := by push_cast; rfl
    _ ≤ (D : ℝ)*(2/Real.log 2*(n : ℝ)^δ)*(32*(n : ℝ)^2*(A^2*(n : ℝ)^(2*phase))) := by
      gcongr
    _ = (D : ℝ)*32*A^2*(2/Real.log 2)*(n : ℝ)^(2+2*phase+δ) := by
      rw [Real.rpow_add hpos,Real.rpow_add hpos (2 : ℝ),Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) hConst

/-- Charge a complete uncropped band-local table sweep directly to the
high encoder slot, including support testing with the displayed incidence
bound. Shifted/cropped reads can reuse this table without another sweep. -/
theorem walshWitnessPhysicalSweepFuel_saved (cutoff gapBits dispatch rawUnit degree : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index k : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let V := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p →
      ∀ (len tests rawFuel : V → ℕ),
      (∀ v, len v ≤ 2^k) →
      (∀ v, rawFuel v ≤ rawUnit*(degree*(Nat.log 2 n+1))*(tests v+1)) →
      (∑ v, tests v) ≤ Fintype.card V*2^k →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (∑ v, ((rawFuel v+walshEncodeSupportTime (len v) k+dispatch : ℕ) : ℝ)) ≤ C*(n : ℝ)^rate := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let D : ℕ := 4*(292+dispatch)+2*rawUnit*degree
  obtain ⟨C,hC,hVolume⟩ := walshWitnessPhysicalVolume_saved cutoff gapBits D hcut hgap
  refine ⟨C,hC,?_⟩
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  filter_upwards [hVolume, hlarge, eventually_ge_atTop (2 : ℕ)] with n hVolume hAlarge hn
  intro x hp factors index k hx hs hpProd hlen hpool M good bands V hFit len tests rawFuel hlen' hraw htest phase rate
  have hn1 : 1 ≤ n := by omega
  have hsBound := fullFoldWitnessBlock_bounds hn1
  have hs' : 0 < x.s := by rw [hs]; exact hsBound.2.2.1
  have hsn : x.s ≤ x.n := by rw [hx,hs]; exact hsBound.2.2.2
  have hpN : x.p ≤ x.n^2 := by
    rw [hx]
    exact walshWitnessTrialModulus_le_sq hn1 hcut hgap hAlarge factors hpProd hlen hpool
  have hWidth : 0 < selectorPhysicalBandWidth good :=
    selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  have hFuel := walshUnitPhysicalSweepFuel_log_le (index := index) (by omega) hs' hsn hp hpN good hWidth hFit
    dispatch rawUnit degree len tests rawFuel hlen'
    (by simpa only [hx] using hraw) htest
  change (∑ v, (rawFuel v+walshEncodeSupportTime (len v) k+dispatch)) ≤
    D*(Nat.log 2 x.n+1)*(32*x.n^2*x.p^2) at hFuel
  have eqFuel : D*(Nat.log 2 x.n+1)*(32*x.n^2*x.p^2) =
      D*(Nat.log 2 n+1)*(32*n^2*x.p^2) := by rw [hx]
  have hFuelN := hFuel.trans_eq eqFuel
  exact (by exact_mod_cast hFuelN :
    (∑ v, ((rawFuel v+walshEncodeSupportTime (len v) k+dispatch : ℕ) : ℝ)) ≤
      ((D*(Nat.log 2 n+1)*(32*n^2*x.p^2) : ℕ) : ℝ)).trans
      (hVolume x.p factors hpProd hlen hpool)

/-- Each live outer suffix and middle vertex determines the unique required
middle residue. Padding produces no sparse support entry. -/
def OraclePackedLayout.physicalBandSupportAddress {x : OracleInst} [NeZero x.p]
    {index M k : ℕ} (layout : OraclePackedLayout x index) (right : Bool)
    (μ : ℕ → ℤ) (good : Finset (WalshBandBlock M k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good)
    (z : FullFoldWalshRequest.blockIndices x index) : Option (FoldMiddle layout.middleBits) :=
  (layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val).map fun a =>
    layout.middleEmbed (z, if right then
      -(oraclePackedRight x μ z a.1 : ZMod x.p) - ((layout.side*a.2.val : ℕ) : ZMod x.p)
    else (oraclePackedLeft x μ a.1 z : ZMod x.p) + (a.2.val : ZMod x.p))

theorem OraclePackedLayout.physicalBandSource_support_iff {x : OracleInst} [NeZero x.p]
    {index M k : ℕ} (layout : OraclePackedLayout x index) (right : Bool)
    (μ : ℕ → ℤ) (good : Finset (WalshBandBlock M k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits) :
    layout.physicalBandSource right μ good e band suffix h = 1 ↔
      ∃ z, layout.physicalBandSupportAddress right μ good e band suffix z = some h := by
  let outer := layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val
  let mid := layout.middleDecode h
  have hDecode (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p) :
      mid = some t ↔ layout.middleEmbed t = h :=
    decodeWalshAddress_correct _ _ layout.middleFits t h
  cases ho : outer with
  | none =>
    unfold OraclePackedLayout.physicalBandSupportAddress OraclePackedLayout.physicalBandSource
    change _ ↔ ∃ z, outer.map _ = _
    have ho' : layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val = none := ho
    cases right <;> cases hm : layout.middleDecode h <;>
      simp [ho,ho',hm,fullFoldWalshRightOperand,fullFoldWalshLeftOperand]
  | some a =>
    cases ht : mid with
    | none =>
      have ho' : layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val = some a := ho
      have ht' : layout.middleDecode h = none := ht
      have hn : ∀ t, layout.middleEmbed t ≠ h := by
        intro t heq
        have hc := (hDecode t).mpr heq
        rw [ht] at hc
        contradiction
      cases right <;> simp [OraclePackedLayout.physicalBandSupportAddress,
        OraclePackedLayout.physicalBandSource,fullFoldWalshRightOperand,fullFoldWalshLeftOperand,ho',ht',hn]
    | some t =>
      have ho' : layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val = some a := ho
      have ht' : layout.middleDecode h = some t := ht
      have heq (r : FullFoldWalshRequest.blockIndices x index → ZMod x.p) :
          (∃ z, layout.middleEmbed (z,r z) = h) ↔ t.2 = r t.1 := by
        constructor
        · rintro ⟨z,hz⟩
          have hc := (hDecode (z,r z)).mpr hz
          rw [ht] at hc
          have hh := Option.some.inj hc
          have hz' : t.1 = z := congrArg Prod.fst hh
          have hr' : t.2 = r z := congrArg Prod.snd hh
          rwa [hz']
        · intro hr
          refine ⟨t.1,(hDecode _).mp ?_⟩
          rw [ht]
          exact congrArg some (Prod.ext rfl hr)
      have hbit (P : Prop) [Decidable P] : (if P then (1 : ℤ) else 0) = 1 ↔ P := by
        by_cases hP : P <;> simp [hP]
      cases right <;>
        simp only [OraclePackedLayout.physicalBandSupportAddress,
          OraclePackedLayout.physicalBandSource,fullFoldWalshRightOperand,fullFoldWalshLeftOperand,
          ho',ht',Bool.false_eq_true,ite_false,ite_true,Option.map_some,Option.some.injEq,
          hbit]
      · exact (heq (fun z => (oraclePackedLeft x μ a.1 z : ZMod x.p)+(a.2.val : ZMod x.p))).symm
      · exact (heq (fun z => -(oraclePackedRight x μ z a.1 : ZMod x.p)-
          ((layout.side*a.2.val : ℕ) : ZMod x.p))).symm

/-- The actual sparse support inventory of one band is bounded by the
physical suffixes times the live middle vertices, with no modulus factor. -/
theorem OraclePackedLayout.physicalBandSupport_card_le {x : OracleInst} [NeZero x.p]
    {index M k : ℕ} (layout : OraclePackedLayout x index) (right : Bool)
    (μ : ℕ → ℤ) (good : Finset (WalshBandBlock M k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) :
    (Finset.univ.filter (fun u : SelectorPhysicalSuffix good × FoldMiddle layout.middleBits =>
      layout.physicalBandSource right μ good e band u.1 u.2 = 1)).card ≤
      selectorPhysicalBandWidth good*x.s := by
  classical
  let S := Finset.univ.filter (fun u : SelectorPhysicalSuffix good × FoldMiddle layout.middleBits =>
      layout.physicalBandSource right μ good e band u.1 u.2 = 1)
  have ex (u : S) : ∃ z, layout.physicalBandSupportAddress right μ good e band u.val.1 z = some u.val.2 :=
    (layout.physicalBandSource_support_iff right μ good e band _ _).mp ((Finset.mem_filter.mp u.property).2)
  let f (u : S) : SelectorPhysicalSuffix good × FullFoldWalshRequest.blockIndices x index :=
    (u.val.1,Classical.choose (ex u))
  have hi : Function.Injective f := by
    intro u v heq
    have h1 := congrArg Prod.fst heq
    have hu := Classical.choose_spec (ex u)
    change layout.physicalBandSupportAddress right μ good e band (f u).1 (f u).2 = some u.val.2 at hu
    rw [heq] at hu
    have hv := Classical.choose_spec (ex v)
    change layout.physicalBandSupportAddress right μ good e band (f v).1 (f v).2 = some v.val.2 at hv
    rw [hv] at hu
    exact Subtype.ext (Prod.ext h1 (Option.some.inj hu).symm)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, Fintype.card_prod,selectorPhysicalSuffix_card] at hc
  have hb := Fintype.card_congr (blockMajorMiddleRank x.n x.s (index/(x.n*x.n)))
  have hblock : Fintype.card (FullFoldWalshRequest.blockIndices x index) ≤ x.s := by
    rw [Fintype.card_fin] at hb
    exact hb.trans_le (min_le_left _ _)
  exact hc.trans (Nat.mul_le_mul_left _ hblock)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Dense vectors are stored in side, block, band, middle-rank, then
mask/normal-slice order. Frequency occupies the contiguous inner axis. -/
def walshDenseSweepRank (blocks bands middleCap slices side block band middle slice : ℕ) : ℕ :=
  (((side*blocks+block)*bands+band)*middleCap+middle)*slices+slice

def walshDenseSweepBandBase (base blocks bands middleCap slices width side block band : ℕ) : ℕ :=
  base+((side*blocks+block)*bands+band)*middleCap*slices*width

def walshDenseSweepCoordinates (blocks bands middleCap slices : ℕ) :
    (Fin 2 × Fin blocks × Fin bands × Fin middleCap × Fin slices) ≃
      Fin (2*(blocks*(bands*(middleCap*slices)))) :=
  let inner : Fin middleCap × Fin slices ≃ Fin (middleCap*slices) := finProdFinEquiv
  let middle := (Equiv.prodCongr (Equiv.refl (Fin bands)) inner).trans finProdFinEquiv
  let outer := (Equiv.prodCongr (Equiv.refl (Fin blocks)) middle).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin 2)) outer).trans finProdFinEquiv

theorem walshDenseSweepCoordinates_val {blocks bands middleCap slices : ℕ}
    (side : Fin 2) (block : Fin blocks) (band : Fin bands) (middle : Fin middleCap) (slice : Fin slices) :
    (walshDenseSweepCoordinates blocks bands middleCap slices (side,block,band,middle,slice)).val =
      walshDenseSweepRank blocks bands middleCap slices side.val block.val band.val middle.val slice.val := by
  change (((slice.val+slices*middle.val)+(middleCap*slices)*band.val)+
      (bands*(middleCap*slices))*block.val)+(blocks*(bands*(middleCap*slices)))*side.val = _
  unfold walshDenseSweepRank
  ring

/-- The contiguous sweep writes the same addresses that the per-band
lookup reads. In particular, no transpose of the middle axis is needed. -/
theorem walshDenseSweep_cell {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (base blocks bands : ℕ) (side : Fin 2) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let slice := (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
    let rank := walshDenseSweepRank blocks bands middleCap slices side.val block.val band.val
      (walshMiddleLayout M middle).val slice
    let bandBase := walshDenseSweepBandBase base blocks bands middleCap slices (2^k)
      side.val block.val band.val
    base+rank*2^k+(walshWordIndex k freq).val =
      walshPhysicalBandCell bandBase good Q normal freq middle := by
  intro slices middleCap slice rank bandBase
  unfold walshPhysicalBandCell
  rw [selectorPhysicalSortedSuffixRank_val, ← selectorPhysicalGoodRank_val,
    show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
  dsimp [rank,walshDenseSweepRank,bandBase,walshDenseSweepBandBase,slice,slices,selectorPhysicalBandWidth]
  rw [show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
  ring

/-- Enumerate the actual native sweep volume in its physical storage
order, including every padded middle address. -/
noncomputable def walshDenseSweepNativeCoordinates {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (blocks bands : ℕ) :
    WalshPhysicalSweepVector good blocks bands ≃
      Fin (2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))) := by
  let labels : (↥good) × (Fin k → Bool) ≃ Fin (good.card*2^k) :=
    (Equiv.prodCongr (selectorPhysicalGoodRank good) (walshWordIndex k)).trans finProdFinEquiv
  let axis : WalshPhysicalSweepVector good blocks bands ≃
      Fin 2 × Fin blocks × Fin bands × Fin (2^M*2^M) × Fin (good.card*2^k) :=
    { toFun := fun ⟨side,block,band,Q,normal,middle⟩ =>
        (finTwoEquiv.symm side,block,band,walshMiddleLayout M middle,labels (Q,normal))
      invFun := fun ⟨side,block,band,middle,label⟩ =>
        (finTwoEquiv side,block,band,(labels.symm label).1,(labels.symm label).2,(walshMiddleLayout M).symm middle)
      left_inv := by rintro ⟨side,block,band,Q,normal,middle⟩; simp
      right_inv := by rintro ⟨side,block,band,middle,label⟩; simp }
  exact axis.trans (walshDenseSweepCoordinates blocks bands (2^M*2^M) (good.card*2^k))

theorem walshDenseSweepNativeCoordinates_val {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (blocks bands : ℕ)
    (side : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal : Fin k → Bool) (middle : FoldMiddle M) :
    (walshDenseSweepNativeCoordinates good blocks bands (side,block,band,Q,normal,middle)).val =
      walshDenseSweepRank blocks bands (2^M*2^M) (good.card*2^k)
        (finTwoEquiv.symm side).val block.val band.val (walshMiddleLayout M middle).val
        ((selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val) := by
  let slice : Fin (good.card*2^k) := finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)
  change (walshDenseSweepCoordinates blocks bands (2^M*2^M) (good.card*2^k)
    (finTwoEquiv.symm side,block,band,walshMiddleLayout M middle,slice)).val = _
  rw [walshDenseSweepCoordinates_val]
  change walshDenseSweepRank _ _ _ _ _ _ _ _
    ((walshWordIndex k normal).val+2^k*(selectorPhysicalGoodRank good Q).val) = _
  rw [Nat.add_comm,Nat.mul_comm (2^k)]

/-- An established vector-level output invariant is sufficient for the
ordinary per-band lookup invariant. -/
theorem walshDenseSweep_loaded {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (base blocks bands : ℕ) (mem : ℕ → ℤ)
    (table : Bool → Fin blocks → Fin bands → WalshBandTransform ℤ M k)
    (hVectors : ∀ (v : WalshPhysicalSweepVector good blocks bands) (freq : Fin k → Bool),
      mem (base+(walshDenseSweepNativeCoordinates good blocks bands v).val*2^k+
        (walshWordIndex k freq).val) = table v.1 v.2.1 v.2.2.1 v.2.2.2.1.val
          v.2.2.2.2.1 freq v.2.2.2.2.2) :
    ∀ (side : Bool) (block : Fin blocks) (band : Fin bands),
      WalshPhysicalBandTableLoaded mem
        (walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k) (2^k)
          (finTwoEquiv.symm side).val block.val band.val) good (table side block band) := by
  intro side block band Q normal freq middle
  have h := hVectors (side,block,band,Q,normal,middle) freq
  rw [walshDenseSweepNativeCoordinates_val, walshDenseSweep_cell good base blocks bands
    (finTwoEquiv.symm side) block band Q normal freq middle] at h
  exact h

/-- Launch every vector at its final physical table address. The callback
receives context, the flat vector number, and the contiguous output base. -/
def walshDenseSweepBody (pJob : ℕ) : Stmt :=
  .for 4 (v 0) (.call pJob [v 3,v 4,v 1 +' (v 4 *' v 2)] 5) ;;
  .set 0 (v 0)

def walshDenseSweepTime (count tick : ℕ) : ℕ := count*(tick+40)+25

theorem walshDenseSweep_meets {lim : Limits} {P : Program}
    {d entry pJob count base width ctx fr tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr ≤ lim.space) (hTable : base+count*width ≤ fr)
    (hWidth : 0 < width) (_hCtx : ctx ≤ fr)
    (hKeepTable : ∀ z < fr, ¬ Outside base (count*width) z → keep z)
    (hJob : ∀ i < count, ∀ mem,
      (∀ z < fr, Outside base (count*width) z → keep z → mem z = μ z) →
      Meets lim P pJob (d+1) [ctx,i,((base+i*width : ℕ) : ℤ)] mem tick (fun _ out =>
        (∀ f < width, out (base+i*width+f) = value i f) ∧
        ∀ z < fr, Outside (base+i*width) width z → keep z → out z = mem z)) :
    Meets lim P entry d [count,base,width,ctx] μ (walshDenseSweepTime count tick) (fun ret out =>
      ret = (count : ℤ) ∧
      (∀ i < count, ∀ f < width, out (base+i*width+f) = value i f) ∧
      (∀ z < fr, Outside base (count*width) z → keep z → out z = μ z)) := by
  have hCountLe : count ≤ count*width := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left count (show 1 ≤ width by omega)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame [count,base,width,ctx,i,scratch],mem⟩ ∧
      (∀ j < i, ∀ f < width, mem (base+j*width+f) = value j f) ∧
      (∀ z < fr, Outside base (count*width) z → keep z → mem z = μ z)
  have hLoop : Ends lim P d
      (.for 4 (v 0) (.call pJob [v 3,v 4,v 1 +' (v 4 *' v 2)] 5))
      ⟨frame [count,base,width,ctx],μ⟩ (count*(tick+40)+10) (Inv count) := by
    refine Ends.for Inv count (tick+30) ?_ ?_ ?_ ?_ hCount ?_
    · refine ⟨0,μ,?_,by simp,fun _ _ _ _ => rfl⟩
      simp only [update_frame_setLocal,setLocal]
      exact congrArg (fun loc => State.mk loc μ) (frame_append_zeros [↑count,↑base,↑width,↑ctx,0] 1).symm
    · intro i σ hi _ hInv
      obtain ⟨scratch,mem,rfl,hDone,hFrame⟩ := hInv
      have hMul := Nat.mul_le_mul_right width hi.le
      have hWidthLe : width ≤ count*width := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right width (show 1 ≤ count by omega)
      have hiW : (i : ℤ) ≤ lim.word := by omega
      have hMulW : ((i*width : ℕ) : ℤ) ≤ lim.word := by omega
      have hAddrW : ((base+i*width : ℕ) : ℤ) ≤ lim.word := by omega
      have hCall := hJob i hi mem hFrame
      light_call hCall using Nat.cast_add,Nat.cast_mul with ret out hPost
      obtain ⟨hOutput,hKeep⟩ := hPost
      refine ⟨rfl,ret,out,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · intro j hj f hf
        by_cases hEq : j=i
        · subst j
          exact hOutput f hf
        · have hPrev := Nat.mul_le_mul_right width (show j+1 ≤ i by omega)
          have hCap := Nat.mul_le_mul_right width (show j+1 ≤ count by omega)
          rw [Nat.add_mul,Nat.one_mul] at hPrev hCap
          have hIn : ¬ Outside base (count*width) (base+j*width+f) := by unfold Outside; omega
          have hAddress : base+j*width+f < fr := by omega
          rw [hKeep _ hAddress (by unfold Outside; omega) (hKeepTable _ hAddress hIn)]
          exact hDone j (by omega) f hf
      · intro z hz ho hk
        rw [hKeep z hz (by
          unfold Outside at *
          have hSpan := Nat.mul_le_mul_right width (show i+1 ≤ count by omega)
          rw [Nat.add_mul,Nat.one_mul] at hSpan
          omega) hk]
        exact hFrame z hz ho hk
    · exact fun _ _ h => h
    · rintro i _ _ _ ⟨scratch,mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      have h := Nat.mul_le_mul_left count (show 1+(tick+30)+7 ≤ tick+40 by omega)
      omega
  apply Meets.of_body he
  unfold walshDenseSweepBody walshDenseSweepTime
  refine Ends.pieceThen hLoop ?_ (by light_time)
  rintro _ ⟨scratch,mem,rfl,hResult,hFrame⟩
  exact Ends.setTo (count : ℤ) ⟨rfl,hResult,hFrame⟩ (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `OracleWalshBandIndicatorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Test one padded pretransform entry in a physical band. Left rows
use scale 1 for the digit shift; right rows use the negative side.
The native cache stores BC and negated AC residues respectively. -/
def walshBandIndicatorBody (pDiv pMod : ℕ) : Stmt :=
  .ite (v 0 <' v 2 *' v 1)
    (.call pDiv [v 0,v 1,v 8,v 9,v 10,v 11] 12 ;;
      .call pMod [M (v 5 +' v 2 *' v 12 +' v 3) +' v 7 *' M (v 11),v 6,v 8] 13 ;;
      .ite (v 13 =' v 4) (.set 0 (k 1)) (.set 0 (k 0)))
    (.set 0 (k 0))

def walshBandIndicatorTime (rank side bits limit : ℕ) : ℕ :=
  selectorNatDivmodTime rank side bits + (43*(Nat.log 2 (limit+1)+1)+34)+80

theorem walshBandIndicator_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rank side n vertex residue cache p fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ} (shift : ℤ)
    (he : P[entry]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hSide : Emod.Pre lim side V fr) (hMod : Emod.Pre lim p V fr)
    (hRank : rank ≤ V) (hN : n ≤ 2^bits) (hMax : (side : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hTableEnd : powers+bits ≤ fr)
    (hVertex : vertex < n) (hTemp : tmp < fr) (hCache : cache+n*n ≤ fr)
    (hSep : Outside cache (n*n) tmp)
    (hShift : |shift| *(side : ℤ) ≤ lim.word)
    (hValue : ∀ row < n, |μ (cache+n*row+vertex)+shift*((rank%side : ℕ) : ℤ)| ≤ V) :
    Meets lim P entry d [rank,side,n,vertex,residue,cache,p,shift,fr,powers,bits,tmp] μ
      (walshBandIndicatorTime rank side bits V) (fun ret out =>
        ret = (if rank < n*side then
          if (μ (cache+n*(rank/side)+vertex)+shift*((rank%side : ℕ) : ℤ)) % (p : ℤ) = residue
          then 1 else 0 else 0) ∧ ∀ i < fr, i ≠ tmp → out i = μ i) := by
  apply Meets.of_body he
  have hSP := hSide.mod_pos
  have hspace := hSide.space
  have hword := hSide.word
  have hfree := hSide.free
  have hwordM := hMod.word
  have hSpan : ((n : ℤ)*side) ≤ lim.word := by
    have hn : (n : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hN
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hn (show (0 : ℤ) ≤ side by positivity)).trans hMax
  have hSpan0 : (0 : ℤ) ≤ n*side := by positivity
  unfold walshBandIndicatorBody walshBandIndicatorTime
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hLive
    have hLiveZ : (rank : ℤ) < (n : ℤ)*side := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using hLive
    have hLiveN : rank < n*side := by exact_mod_cast hLiveZ
    have hRow : rank/side < n := (Nat.div_lt_iff_lt_mul hSP).mpr hLiveN
    have hRem : rank%side < side := Nat.mod_lt _ hSP
    have hFirst := selectorNatDivmod_meets (d := d+1) (μ := μ) hDiv hm hq (by omega)
      hSide hRank (hRow.trans_le hN) hMax hTable hTableEnd hTemp
    light_call hFirst with row mem hPost
    obtain ⟨rfl,hRemLoad,hKeep⟩ := hPost
    let address := cache+n*(rank/side)+vertex
    have hAddrIn : n*(rank/side)+vertex < n*n := by
      calc
        _ < n*(rank/side)+n := Nat.add_lt_add_left hVertex _
        _ = n*(rank/side+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hAddr : address < fr := by omega
    have hTempNe : address ≠ tmp := by
      unfold Outside at hSep
      dsimp [address]
      omega
    have hWordRead := hKeep address hAddr hTempNe
    have hShiftValue : |shift*((rank%side : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ (rank%side : ℕ))]
      have hr : ((rank%side : ℕ) : ℤ) ≤ side := by exact_mod_cast hRem.le
      exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans hShift
    have hShiftBound := abs_le.mp hShiftValue
    let z := μ address+shift*((rank%side : ℕ) : ℤ)
    have hz : |z| ≤ (V : ℤ) := hValue _ hRow
    have hzBound := abs_le.mp hz
    have hAddrZ : (cache : ℤ)+(n : ℤ)*((rank/side : ℕ) : ℤ)+(vertex : ℤ) = address := by
      push_cast [address]
      rfl
    have hAddrWord : (address : ℤ) ≤ lim.word := by omega
    have hMulWord : ((n : ℕ) : ℤ)*((rank/side : ℕ) : ℤ) ≤ lim.word := by
      have h : (n : ℤ)*((rank/side : ℕ) : ℤ) ≤ address := by
        push_cast [address]
        omega
      exact h.trans hAddrWord
    have hReadZ : mem ((cache : ℤ)+(n : ℤ)*((rank/side : ℕ) : ℤ)+(vertex : ℤ)).toNat = μ address := by
      rw [hAddrZ,Int.toNat_natCast,hWordRead]
    have hMul0 : 0 ≤ (n : ℤ)*((rank : ℤ)/(side : ℤ)) := by positivity
    have hAddrSpace : (address : ℤ) < lim.space := by omega
    simp only [Int.natCast_ediv] at hAddrZ hReadZ hMulWord
    simp only [Int.natCast_emod] at hRemLoad hShiftBound
    have hZraw :
        |mem ((cache : ℤ)+(n : ℤ)*((rank : ℤ)/(side : ℤ))+(vertex : ℤ)).toNat +
          shift*((rank : ℤ)%(side : ℤ))| ≤ lim.word := by
      rw [hReadZ,← Int.natCast_emod]
      exact hz.trans (by omega)
    have hZrawBounds := abs_le.mp hZraw
    have hM := emod_meets (d := d+1) (μ := mem) hm hMod hz
    have hRound := emodRounds_le (M := p) (show z.natAbs ≤ V by
      exact_mod_cast (Int.natCast_natAbs _).trans_le hz)
    have hTime : emodTime z.natAbs p ≤ 43*(Nat.log 2 (V+1)+1)+34 := by
      unfold emodTime
      omega
    light_call (hM.mono_time hTime) using hReadZ,hRemLoad,z,hAddrZ,Int.natCast_emod with result out hPost
    obtain ⟨rfl,hModKeep⟩ := hPost
    have hKeepOut : ∀ i < fr, i ≠ tmp → out i = μ i :=
      fun i hi hne => (hModKeep i hi).trans (hKeep i hi hne)
    rw [if_pos hLiveN]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hTrue
      have hh : z % (p : ℤ) = residue := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hTrue
      rw [if_pos hh]
      exact Ends.setTo 1 ⟨rfl,hKeepOut⟩ (by light_side) (by light_time)
    · intro hFalse
      have hh : z % (p : ℤ) ≠ residue := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hFalse
      rw [if_neg hh]
      exact Ends.setTo 0 ⟨rfl,hKeepOut⟩ (by light_side) (by light_time)
  · intro hDead
    have hDeadZ : ¬ (rank : ℤ) < (n : ℤ)*side := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using hDead
    have hDeadN : ¬ rank < n*side := by exact_mod_cast hDeadZ
    rw [if_neg hDeadN]
    exact Ends.setTo 0 ⟨rfl,fun _ _ _ => rfl⟩ (by light_side) (by light_time)

/-- The scalar test's arithmetic is exactly the mathematical physical
operand. It uses native residues and produces zero at a padded rank. -/
theorem walshBandIndicator_eq_source {x : OracleInst} {index cache : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool)
    (original mem : ℕ → ℤ) {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (middle : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hMiddle : layout.middleDecode middle = some t)
    (hCache : ∀ j < x.n*x.n, mem (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let rank := band*selectorPhysicalBandWidth good+(e suffix).val
    let shift : ℤ := if right then -(layout.side : ℤ) else 1
    (if rank < x.n*layout.side then
      if (mem (cache+x.n*(rank/layout.side)+t.1.val)+shift*((rank%layout.side : ℕ) : ℤ)) %
          (x.p : ℤ) = (t.2.val : ℤ) then (1 : ℤ) else 0 else 0) =
    layout.physicalBandSource right original good e band suffix middle := by
  intro rank shift
  have hEval (z : ℤ) : z % (x.p : ℤ) = (t.2.val : ℤ) ↔ t.2 = (z : ZMod x.p) := by
    have hrem : ((t.2.val : ℕ) : ℤ) % x.p = t.2.val :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt t.2)
    rw [← hrem,← ZMod.intCast_eq_intCast_iff']
    simp [eq_comm]
  by_cases hLive : rank < x.n*layout.side
  · rw [if_pos hLive,layout.physicalBandSource_native right original good e band suffix middle hLive]
    simp only [hEval]
    let a := (walshWordIndex layout.outerBits).symm ⟨rank,hLive.trans_le layout.outerFits⟩
    change _ = if right then layout.right original middle a else layout.left original middle a
    have hOuter : layout.outerDecode a =
        some (finProdFinEquiv.symm ⟨rank,hLive⟩) := by
      rw [← layout.physicalBandDecode_native _ _ _ hLive]
      simp [OraclePackedLayout.physicalBandDecode,selectorPhysicalBandDecode,rank,hLive]
    have hRemCast : (( (rank : ℤ) % (layout.side : ℤ)) : ZMod x.p) =
        ((rank % layout.side : ℕ) : ZMod x.p) := by
      rw [← Int.natCast_emod, Int.cast_natCast]
    cases right
    · have hc (j : ℕ) (hj : j < x.n*x.n) : mem (cache+j) = original (x.bc+j) % (x.p : ℤ) := by
        simpa using hCache j hj
      simp only [Bool.false_eq_true,ite_false]
      rw [oraclePackedLeft_readResidues layout hc middle a,hMiddle,hOuter]
      simp only [finProdFinEquiv_symm_apply,Fin.divNat,Fin.modNat,Fin.val_mk]
      simp [shift,Int.cast_add,Nat.mul_comm x.n,-Int.natCast_mod,hRemCast]
    · have hc (j : ℕ) (hj : j < x.n*x.n) : mem (cache+j) = (-original (x.ac+j)) % (x.p : ℤ) := by
        simpa using hCache j hj
      simp only [ite_true]
      rw [oraclePackedRight_readResidues layout hc middle a,hMiddle,hOuter]
      simp only [finProdFinEquiv_symm_apply,Fin.divNat,Fin.modNat,Fin.val_mk]
      simp [shift,Int.cast_add,Int.cast_mul,Int.cast_neg,sub_eq_add_neg,Nat.mul_comm x.n,-Int.natCast_mod,hRemCast]
  · rw [if_neg hLive,layout.physicalBandSource_padding right original good e band suffix middle
      (Nat.le_of_not_gt hLive)]

end APSPResearch

end

/-! ### merged from `OracleWalshDenseBandMiddle` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one packed middle coordinate. Writes [live, vertex, residue].
A padded middle produces the sentinel vertex n and does no division. -/
def walshBandMiddlePrepareBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 <' v 2 *' v 3)
    (.call pDiv [v 0,v 2,v 5,v 6,v 7,v 8 +' k 2] 9 ;;
      .store (v 8) (k 1) ;;
      .store (v 8 +' k 1) (v 1 +' v 9) ;;
      .set 0 (k 0))
    (.store (v 8) (k 0) ;;
      .store (v 8 +' k 1) (v 4) ;;
      .store (v 8 +' k 2) (k 0) ;;
      .set 0 (k 0))

def walshBandMiddlePrepareTime (rank p bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank p bits+70

theorem walshBandMiddlePrepare_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rank start p vertices n fr powers bits dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshBandMiddlePrepareBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hPre : Emod.Pre lim p V fr)
    (hRank : rank ≤ V) (hSpan : start+vertices ≤ n) (hVertices : vertices ≤ 2^bits)
    (hN : (n : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hMax : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hTableEnd : powers+bits ≤ fr)
    (hDst : dst+3 ≤ fr) :
    let desc := walshNativeDescriptor n start vertices p rank 0
    Meets lim P entry d [rank,start,p,vertices,n,fr,powers,bits,dst] μ
      (walshBandMiddlePrepareTime rank p bits) (fun ret out =>
        ret = 0 ∧ out dst = (if rank < vertices*p then 1 else 0) ∧
        out (dst+1) = (desc.1 : ℤ) ∧ out (dst+2) = (desc.2.1 : ℤ) ∧
        ∀ i < fr, Outside dst 3 i → out i = μ i) := by
  dsimp only
  have hWord := hPre.word
  have hSpace := hPre.space
  have hFree := hPre.free
  have hp := hPre.mod_pos
  have hPow : (vertices : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hVertices
  have hProduct : (p : ℤ)*(vertices : ℤ) ≤ lim.word :=
    (mul_le_mul_of_nonneg_left hPow (by positivity)).trans hMax
  have hProduct0 : 0 ≤ (p : ℤ)*(vertices : ℤ) := by positivity
  apply Meets.of_body he
  unfold walshBandMiddlePrepareBody walshBandMiddlePrepareTime
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hv
    have hLiveZ : (rank : ℤ) < (p : ℤ)*(vertices : ℤ) := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using hv
    have hLive : rank < vertices*p := by rw [Nat.mul_comm]; exact_mod_cast hLiveZ
    have hQ : rank/p < vertices := (Nat.div_lt_iff_lt_mul hp).mpr hLive
    have hRun := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega) hPre hRank
      (hQ.trans_le hVertices) hMax hTable hTableEnd (by omega : dst+2 < fr)
    light_call hRun using Nat.cast_add with rt mem hPost
    obtain ⟨rfl,hRem,hKeep⟩ := hPost
    light_store dst (1 : ℤ)
    have hQ0 : 0 ≤ (rank : ℤ)/(p : ℤ) := by rw [← Int.natCast_ediv]; positivity
    have hQWord : (start : ℤ)+((rank : ℤ)/(p : ℤ)) ≤ lim.word := by
      rw [← Int.natCast_ediv]
      exact (by exact_mod_cast (show start+rank/p ≤ n by omega) :
        (start : ℤ)+((rank/p : ℕ) : ℤ) ≤ (n : ℤ)).trans hN
    light_store (dst+1) ((start+rank/p : ℕ) : ℤ) using Nat.cast_add
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [hLive]
    · simp [walshNativeDescriptor,hLive]
    · simp [walshNativeDescriptor,hLive,hRem]
    · intro i hi ho
      unfold Outside at ho
      change Function.update (Function.update mem dst 1) (dst+1) ((start+rank/p : ℕ) : ℤ) i = μ i
      rw [Function.update_of_ne (by omega : i ≠ dst+1),
        Function.update_of_ne (by omega : i ≠ dst),hKeep i hi (by omega)]
  · intro hv
    have hDeadZ : ¬ (rank : ℤ) < (p : ℤ)*(vertices : ℤ) := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using hv
    have hDead : ¬ rank < vertices*p := by
      rw [Nat.mul_comm]
      exact_mod_cast hDeadZ
    light_store dst (0 : ℤ)
    light_store (dst+1) (n : ℤ)
    light_store (dst+2) (0 : ℤ)
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [hDead]
    · simp [walshNativeDescriptor,hDead]
    · simp [walshNativeDescriptor,hDead]
    · intro i hi ho
      unfold Outside at ho
      change Function.update (Function.update (Function.update μ dst 0) (dst+1) (n : ℤ))
        (dst+2) 0 i = μ i
      rw [Function.update_of_ne (by omega : i ≠ dst+2),
        Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne (by omega : i ≠ dst)]

end APSPResearch

end

/-! ### merged from `OracleWalshDenseBandRanked` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Replace the caller-supplied middle coordinates in the dense encoder ABI.
The final arguments carry the middle rank, live block span, and descriptor
scratch. Padding writes the whole local vector as zero without transforming. -/
def walshDenseBandRankedBody (pPrepare pDense : ℕ) : Stmt :=
  .call pPrepare [v 14,v 15,v 4,v 16,v 2,v 6,v 7,v 8,v 17] 18 ;;
  .ite (M (v 17) =' k 1)
    (.call pDense [v 0,v 1,v 2,M (v 17 +' k 1),M (v 17 +' k 2),v 3,v 4,v 5,v 6,v 7,v 8,
      v 9,v 10,v 11,v 12,v 13] 0)
    (.for 19 (v 11) (.store (v 10 +' v 19) (k 0)) ;;
      .set 0 (v 11))

def walshDenseBandRankedTime (rank p bits count denseTime : ℕ) : ℕ :=
  walshBandMiddlePrepareTime rank p bits+denseTime+25*count+120

theorem walshDenseBandRanked_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pDense pDiv pMod pQuot first side n cache p fr powers bits tmp
      arena count k walshPowers rank start vertices dst V denseTime : ℕ}
    {μ : ℕ → ℤ} (shift : ℤ) (value : ℕ → ℤ)
    (he : P[entry]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hPre : Emod.Pre lim p V fr)
    (hRank : rank ≤ V) (hSpan : start+vertices ≤ n) (hVertices : vertices ≤ 2^bits)
    (hN : (n : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hMax : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hTableEnd : powers+bits ≤ fr)
    (hDst : dst+3 ≤ fr) (hArena : arena+count ≤ fr)
    (hArgs : ∀ a ∈ ([first,side,n,cache,p,shift,fr,powers,bits,tmp,arena,count,k,walshPowers,
        rank,start,vertices,dst] : List ℤ), |a| ≤ lim.word)
    (hLiveRun : ∀ mid, rank < vertices*p →
      (∀ i < fr, Outside dst 3 i → mid i = μ i) →
      Meets lim P pDense (d+1)
        [first,side,n,((start+rank/p : ℕ) : ℤ),((rank%p : ℕ) : ℤ),cache,p,shift,fr,
          powers,bits,tmp,arena,count,k,walshPowers] mid denseTime
        (fun ret out => ret = (count : ℤ) ∧
          (∀ j < count, out (arena+j) = value j) ∧
          (∀ i < fr, Outside arena count i → Outside walshPowers k i → i ≠ tmp → out i = mid i))) :
    Meets lim P entry d [first,side,n,cache,p,shift,fr,powers,bits,tmp,arena,count,k,walshPowers,
      rank,start,vertices,dst] μ (walshDenseBandRankedTime rank p bits count denseTime)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ j < count, out (arena+j) = if rank < vertices*p then value j else 0) ∧
        (∀ i < fr, Outside arena count i → Outside walshPowers k i → Outside dst 3 i →
          i ≠ tmp → out i = μ i)) := by
  let args : List ℤ := [first,side,n,cache,p,shift,fr,powers,bits,tmp,arena,count,k,walshPowers,
    rank,start,vertices,dst]
  have hSpace := hPre.space
  have hFree := hPre.free
  have hBound (a : ℤ) (ha : a ∈ args) := abs_le.mp (hArgs a ha)
  have hShift := hBound shift (by simp [args])
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hRankWord : (rank : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hSideWord : (side : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hFirstWord : (first : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hCacheWord : (cache : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hTmpWord : (tmp : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hKW : (k : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hPW : (walshPowers : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hPWord : (p : ℤ) ≤ lim.word := (hBound _ (by simp [args])).2
  have hPrep := walshBandMiddlePrepare_meets (d := d+1) hPrepare hDiv hMod hQuot (by omega)
    hPre hRank hSpan hVertices hN hTwo hMax hTable hTableEnd hDst
  apply Meets.of_body he
  unfold walshDenseBandRankedBody walshDenseBandRankedTime
  refine Ends.callToThen hPrep ?_ (by light_side [args]) (by omega) (by light_time)
  rintro _ mid ⟨rfl,hLive,hVertex,hResidue,hKeep⟩
  refine Ends.iteLast ?_ ?_ (by light_side [hLive]) (by light_time)
  · intro hTest
    have heq : mid dst = 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Op.eval] using hTest
    have hl : rank < vertices*p := by by_contra hn; simp [hn] at hLive; omega
    simp [walshNativeDescriptor,hl] at hVertex hResidue
    have hVi : (start : ℤ)+(rank : ℤ)/(p : ℤ) ≤ lim.word := by
      rw [← Int.natCast_ediv]
      have hq := (Nat.div_lt_iff_lt_mul hPre.mod_pos).mpr hl
      exact (by exact_mod_cast (show start+rank/p ≤ n by omega) :
        (start : ℤ)+((rank/p : ℕ) : ℤ) ≤ (n : ℤ)).trans hN
    have hV0 : 0 ≤ (start : ℤ)+(rank : ℤ)/(p : ℤ) := by rw [← Int.natCast_ediv]; positivity
    have hRi : (rank : ℤ)%(p : ℤ) ≤ lim.word := by
      rw [← Int.natCast_emod]
      have hr := Nat.mod_lt rank hPre.mod_pos
      omega
    have hR0 : 0 ≤ (rank : ℤ)%(p : ℤ) := by rw [← Int.natCast_emod]; positivity
    have hA1 : ((dst : ℤ)+1).toNat = dst+1 := by omega
    have hA2 : ((dst : ℤ)+2).toNat = dst+2 := by omega
    refine Ends.callTo (hLiveRun mid hl hKeep) ?_
      (by light_side [hA1,hA2,hVertex,hResidue,Nat.cast_add]) (by omega) (by light_time)
    rintro _ out ⟨hRet,hData,hFrame⟩
    exact ⟨hRet,fun j hj => by simpa [hl] using hData j hj,
      fun i hi ha hp hd ht => (hFrame i hi ha hp ht).trans (hKeep i hi hd)⟩
  · intro hTest
    have hne : mid dst ≠ 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Op.eval] using hTest
    have hn : ¬ rank < vertices*p := by intro hh; exact hne (by simpa [hh] using hLive)
    refine Ends.next (25*count+10) (Ends.forScratch []
      (fun j mem => mem = wrote mid arena (fun _ => 0) j) count 14 wrote_zero.symm ?_ ?_ ?_
      (by simp) (by simp) hCount ?_) ?_
    · intro i loc mem hi hm
      subst mem
      refine Ends.storeTo (arena+i) 0 ?_ (by light_side) (by light_time)
      exact wrote_succ (μ := mid) (dst := arena) (f := fun _ => 0) (j := i)
    · intro loc out hh
      subst out
      refine Ends.setTo (count : ℤ) ?_ (by light_side) (by light_time)
      exact ⟨rfl,fun j hj => by simpa [hn] using (wrote_done (μ := mid) (dst := arena)
        (f := fun _ => 0) hj),
        fun i hi ha hp hd ht => (wrote_rest (μ := mid) (f := fun _ => 0) ha).trans (hKeep i hi hd)⟩
    · intro
      light_side
    · simp only [Expr.cost]
      omega
    · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshDenseBandCached` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def walshDenseBandIndicatorBudget (divBits V : ℕ) : ℕ :=
  2*(43*(Nat.log 2 (V+1)+1)+34)+exactQuotientTime divBits+115

theorem walshDenseBandIndicatorTime_le {rank side divBits V : ℕ} (h : rank ≤ V) :
    walshBandIndicatorTime rank side divBits V ≤ walshDenseBandIndicatorBudget divBits V := by
  unfold walshBandIndicatorTime walshDenseBandIndicatorBudget selectorNatDivmodTime emodTime
  have hh := emodRounds_le (M := side) h
  omega

theorem walshDenseBandCachedTime_le (k divBits V : ℕ) :
    walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V) ≤
      2^k*(86*Nat.log 2 (V+1)+29*divBits+191*k+500) := by
  have hPow : 1 ≤ (2 : ℕ)^k := Nat.succ_le_of_lt (by positivity)
  have hExact : walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V) =
      2^k*(86*Nat.log 2 (V+1)+29*divBits+64*k+337)+(127*k+83) := by
    unfold walshDenseBandTime walshDenseBandIndicatorBudget walshButterflyInitTime
      walshButterflyLoopTime exactQuotientTime powTableTime
    ring
  rw [hExact]
  calc
    _ ≤ 2^k*(86*Nat.log 2 (V+1)+29*divBits+64*k+337)+2^k*(127*k+83) := by
      apply Nat.add_le_add_left
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (127*k+83) hPow
    _ = 2^k*(86*Nat.log 2 (V+1)+29*divBits+191*k+420) := by ring
    _ ≤ _ := by gcongr <;> decide

/-- Dense fill uses the genuine cached BC/AC indicator and writes one
local Walsh vector in the sorted good-mask layout. The initial digit
index points to the selected normal-label slice. -/
theorem walshDenseBandCached_meets
    {lim : Limits} {P : Program}
    {d entry pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock
      cache fr divPowers divBits tmp arena k walshPowers V : ℕ}
    {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k)) (Q : ↥good)
    (band : ℕ) (normal : Fin k → Bool)
    (middle : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hMiddle : layout.middleDecode middle = some t)
    (he : P[entry]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+3 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim layout.side V fr) (hMod : Emod.Pre lim x.p V fr)
    (hN : x.n ≤ 2^divBits) (hMax : (layout.side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hVertex : t.1.val < x.n) (hTemp : tmp < fr) (hCache : cache+x.n*x.n ≤ fr)
    (hTmpCache : Outside cache (x.n*x.n) tmp)
    (hTmpPowers : Outside divPowers divBits tmp)
    (hArena : arena+2^k ≤ fr) (hWalshPowers : walshPowers+k ≤ fr)
    (hSep : Apart arena (2^k) walshPowers k) (hTmpSep : Outside arena (2^k) tmp)
    (hArenaCache : Apart arena (2^k) cache (x.n*x.n))
    (hArenaPowers : Apart arena (2^k) divPowers divBits)
    (hCacheData : ∀ j < x.n*x.n, μ (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let first := band*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    let shift : ℤ := if right then -(layout.side : ℤ) else 1
    first+2^k ≤ V →
    |shift| *(layout.side : ℤ) ≤ lim.word →
    (∀ i < 2^k, ∀ row < x.n,
      |μ (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V) →
    Meets lim P entry d
      [first,layout.side,x.n,t.1.val,t.2.val,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,((2^k : ℕ) : ℤ),k,walshPowers]
      μ (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V)) (fun ret mem =>
        ret = ((2^k : ℕ) : ℤ) ∧
        (∀ f : Fin k → Bool, mem (arena+(walshWordIndex k f).val) =
          ∑ a, binaryWalsh a f * layout.physicalWalshBand right original good
            (selectorPhysicalSortedSuffixRank good) band Q.val normal a middle) ∧
        Seg mem walshPowers (powList 2 k) ∧
        (∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → z ≠ tmp → mem z = μ z)) := by
  intro first shift hFirst hShift hValue
  let value (i : ℕ) : ℤ :=
    if first+i < x.n*layout.side then
      if (μ (cache+x.n*((first+i)/layout.side)+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)) %
        (x.p : ℤ) = (t.2.val : ℤ) then 1 else 0 else 0
  have hOne (i : ℕ) (_ : i < 2^k) : |value i| ≤ (1 : ℤ) := by
    unfold value
    split <;> (try split) <;> norm_num
  have hFree : fr ≤ lim.space := by have := hSide.free; omega
  have hSpace := hSide.space
  have hWord : ((2^k*1 : ℕ) : ℤ) ≤ lim.word := by rw [Nat.mul_one]; omega
  have hSideWord := hSide.word
  have hModWord := hMod.word
  have hFirstWord : ((first+2^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hCacheIndex (row : ℕ) (hr : row < x.n) : x.n*row+t.1.val < x.n*x.n := by
    calc
      _ < x.n*row+x.n := Nat.add_lt_add_left hVertex _
      _ = x.n*(row+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hCall (i : ℕ) (hi : i < 2^k) (mem : ℕ → ℤ)
      (hKeep : ∀ z < fr, Outside arena (2^k) z → z ≠ tmp → mem z = μ z) :
      Meets lim P pIndicator (d+1)
        [((first+i : ℕ) : ℤ),layout.side,x.n,t.1.val,t.2.val,cache,x.p,shift,fr,divPowers,divBits,tmp]
        mem (walshDenseBandIndicatorBudget divBits V) (fun ret out =>
          ret = value i ∧ ∀ z < fr, z ≠ tmp → out z = mem z) := by
    have hPower' : Seg mem divPowers (powList 2 divBits) := by
      refine hTable.congr ?_
      intro j hj
      rw [length_powList] at hj
      unfold Apart Outside at *
      exact hKeep _ (by omega) (by omega) (by omega)
    have hCacheRead (row : ℕ) (hrow : row < x.n) :
        mem (cache+x.n*row+t.1.val) = μ (cache+x.n*row+t.1.val) := by
      have hAddr := hCacheIndex row hrow
      unfold Apart Outside at *
      exact hKeep _ (by omega) (by omega) (by omega)
    have hLocal (row : ℕ) (hrow : row < x.n) :
        |mem (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V := by
      rw [hCacheRead row hrow]
      exact hValue i hi row hrow
    have hRank : first+i ≤ V := by omega
    refine (walshBandIndicator_meets shift hInd hDiv hModCode hQuot (by omega) hSide hMod
      hRank hN hMax hPower' hTableEnd hVertex hTemp hCache hTmpCache hShift hLocal).mono
      (walshDenseBandIndicatorTime_le hRank) ?_
    rintro ret out ⟨hRet,hFrame⟩
    refine ⟨hRet.trans ?_,hFrame⟩
    by_cases hLive : first+i < x.n*layout.side
    · dsimp only [value]
      rw [if_pos hLive,if_pos hLive,
        hCacheRead _ ((Nat.div_lt_iff_lt_mul hSide.mod_pos).mpr hLive)]
    · simp [value,hLive]
  have hArgs : ∀ a ∈ ([layout.side,x.n,t.1.val,t.2.val,cache,x.p,shift,fr,divPowers,divBits,tmp] : List ℤ),
      |a| ≤ lim.word := by
    have hResidue := ZMod.val_lt t.2
    have hNWord : (x.n : ℤ) ≤ lim.word := by
      have hLocal : (x.n : ℤ) ≤ (2 : ℤ)^divBits := by exact_mod_cast hN
      have hSP : (1 : ℤ) ≤ layout.side := by exact_mod_cast hSide.mod_pos
      exact hLocal.trans ((le_mul_of_one_le_left (by positivity) hSP).trans hMax)
    have hAbsShift : |shift| ≤ lim.word := by
      have hSP : (1 : ℤ) ≤ layout.side := by exact_mod_cast hSide.mod_pos
      exact (le_mul_of_one_le_right (abs_nonneg _) hSP).trans hShift
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hAbsShift | rw [abs_of_nonneg (by positivity)]; omega
  refine (walshDenseBand_meets shift value he hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace hFree
    hFirstWord hArena hWalshPowers hSep hTmpSep hWord hOne hCall hArgs).mono le_rfl ?_
  rintro ret out ⟨hRet,hResult,hPowers,hFrame⟩
  refine ⟨hRet,?_,hPowers,hFrame⟩
  intro f
  rw [hResult (walshWordIndex k f)]
  simp only [walshAddressValue,walshButterfly_get]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have hRank := selectorPhysicalSortedSuffixRank_val good (Q,normal,a)
  rw [← selectorPhysicalGoodRank_val] at hRank
  have hSource := walshBandIndicator_eq_source layout right original μ good
    (selectorPhysicalSortedSuffixRank good) band (Q,normal,a) middle t hMiddle hCacheData
  dsimp only at hSource
  rw [hRank] at hSource
  simpa only [value,first,shift,Nat.add_assoc,OraclePackedLayout.physicalWalshBand,dif_pos Q.property] using hSource

end APSPResearch

end

/-! ### merged from `OracleWalshDenseBandRankedCached` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1800000 in
theorem walshDenseBandRankedCached_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pDense pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock
      cache fr divPowers divBits tmp arena k walshPowers descriptor V : ℕ}
    {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k)) (Q : ↥good)
    (band : ℕ) (normal : Fin k → Bool)
    (middle : FoldMiddle layout.middleBits)
    (he : P[entry]? = some (walshDenseBandRankedBody pPrepare pDense))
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
    (hDepth : d+4 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim layout.side V fr) (hMod : Emod.Pre lim x.p V fr)
    (hN : x.n ≤ 2^divBits) (hMax : (layout.side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hTemp : tmp < fr) (hCache : cache+x.n*x.n ≤ fr)
    (hTmpCache : Outside cache (x.n*x.n) tmp)
    (hTmpPowers : Outside divPowers divBits tmp)
    (hArena : arena+2^k ≤ fr) (hWalshPowers : walshPowers+k ≤ fr)
    (hSep : Apart arena (2^k) walshPowers k) (hTmpSep : Outside arena (2^k) tmp)
    (hArenaCache : Apart arena (2^k) cache (x.n*x.n))
    (hArenaPowers : Apart arena (2^k) divPowers divBits)
    (hCacheData : ∀ j < x.n*x.n, μ (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let first := band*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    let shift : ℤ := if right then -(layout.side : ℤ) else 1
    let rank := (walshMiddleLayout _ middle).val
    let start := walshMiddleBlockStart x index
    let vertices := walshMiddleBlockVertices x index
    rank ≤ V → start+vertices ≤ x.n → vertices ≤ 2^divBits →
    (x.p : ℤ)*(2 : ℤ)^divBits ≤ lim.word →
    (x.n : ℤ) ≤ lim.word →
    descriptor+3 ≤ fr →
    Apart descriptor 3 cache (x.n*x.n) →
    Apart descriptor 3 divPowers divBits →
    first+2^k ≤ V →
    |shift| *(layout.side : ℤ) ≤ lim.word →
    (∀ t, layout.middleDecode middle = some t → ∀ i < 2^k, ∀ row < x.n,
      |μ (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V) →
    (∀ a ∈ ([first,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,descriptor] : List ℤ), |a| ≤ lim.word) →
    Meets lim P entry d [first,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,descriptor] μ
      (walshDenseBandRankedTime rank x.p divBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))) (fun ret out =>
      ret = ((2^k : ℕ) : ℤ) ∧
      (∀ f : Fin k → Bool, out (arena+(walshWordIndex k f).val) =
        ∑ a, binaryWalsh a f * layout.physicalWalshBand right original good
          (selectorPhysicalSortedSuffixRank good) band Q.val normal a middle) ∧
      (∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → Outside descriptor 3 z →
        z ≠ tmp → out z = μ z)) := by
  intro first shift rank start vertices hRank hSpan hVertices hMaxMiddle hNWord hDst
    hDstCache hDstPowers hFirst hShift hValue hArgs
  let value (i : ℕ) : ℤ := if hi : i < 2^k then
    ∑ a, binaryWalsh a ((walshWordIndex k).symm ⟨i,hi⟩) *
      layout.physicalWalshBand right original good (selectorPhysicalSortedSuffixRank good)
        band Q.val normal a middle else 0
  have hDesc := walshNativeDescriptor_decode layout middle (fun _ => false)
  have hDecodedLive (hl : rank < vertices*x.p) :
      ∃ t, layout.middleDecode middle = some t ∧ t.1.val = start+rank/x.p ∧ t.2.val = rank%x.p := by
    rw [walshNativeDescriptor,if_pos hl] at hDesc
    cases hm : layout.middleDecode middle with
    | none =>
        rw [hm] at hDesc
        have hq := (Nat.div_lt_iff_lt_mul hMod.mod_pos).mpr hl
        have he := congrArg Prod.fst hDesc
        change start+rank/x.p = x.n at he
        omega
    | some t =>
        rw [hm] at hDesc
        have h1 := congrArg Prod.fst hDesc
        have h2 := congrArg (fun a => a.2.1) hDesc
        exact ⟨t,rfl,h1.symm,h2.symm⟩
  have hDecodedPad (hp : ¬ rank < vertices*x.p) : layout.middleDecode middle = none := by
    rw [walshNativeDescriptor,if_neg hp] at hDesc
    cases hm : layout.middleDecode middle with
    | none => rfl
    | some t =>
        rw [hm] at hDesc
        have h1 := congrArg Prod.fst hDesc
        have h2 := (Finset.mem_filter.mp t.1.property).1
        have h3 := Finset.mem_range.mp h2
        simp at h1
        omega
  refine (walshDenseBandRanked_meets shift value he hPrepare hDiv hModCode hQuot (by omega)
    hMod hRank hSpan hVertices hNWord hTwo hMaxMiddle hTable hTableEnd hDst hArena hArgs ?_).mono le_rfl ?_
  · intro mid hl hKeep
    obtain ⟨t,ht,hVertex,hResidue⟩ := hDecodedLive hl
    have hOutside (base span i : ℕ) (hSep : Apart descriptor 3 base span) (hi : i < span) :
        Outside descriptor 3 (base+i) := by
      unfold Outside Apart at *
      omega
    have hTable' : Seg mid divPowers (powList 2 divBits) := by
      apply hTable.congr
      intro i hi
      rw [length_powList] at hi
      exact hKeep (divPowers+i) (by omega) (hOutside divPowers divBits i hDstPowers hi)
    have hCacheKeep (i : ℕ) (hi : i < x.n*x.n) : mid (cache+i) = μ (cache+i) :=
      hKeep (cache+i) (by omega) (hOutside cache (x.n*x.n) i hDstCache hi)
    have hCached (i : ℕ) (hi : i < x.n*x.n) :
        mid (cache+i) = (if right then -original (x.ac+i) else original (x.bc+i)) % (x.p : ℤ) :=
      (hCacheKeep i hi).trans (hCacheData i hi)
    have hV := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
    have hVal (i : ℕ) (hi : i < 2^k) (row : ℕ) (hr : row < x.n) :
        |mid (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V := by
      have hb : x.n*row+t.1.val < x.n*x.n := calc
        _ < x.n*row+x.n := Nat.add_lt_add_left hV _
        _ = x.n*(row+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_assoc,hCacheKeep _ hb,← Nat.add_assoc]
      exact hValue t ht i hi row hr
    have hr := walshDenseBandCached_meets (d := d+1) layout right original mid good Q band normal middle t ht
      hDense hInd hDiv hModCode hQuot hTransform hPow hLoop hStage hBlock (by omega) hTwo
      hSide hMod hN hMax hTable' hTableEnd hV hTemp hCache hTmpCache hTmpPowers hArena hWalshPowers
      hSep hTmpSep hArenaCache hArenaPowers hCached hFirst hShift hVal
    rw [hVertex,hResidue] at hr
    refine hr.mono le_rfl ?_
    intro ret out h
    refine ⟨h.1,?_,h.2.2.2⟩
    intro j hj
    have hv := h.2.1 ((walshWordIndex k).symm ⟨j,hj⟩)
    simpa [value,hj] using hv
  · intro ret out h
    refine ⟨h.1,?_,h.2.2⟩
    intro f
    have hv := h.2.1 _ (walshWordIndex k f).isLt
    by_cases hl : rank < vertices*x.p
    · simpa [hl,value,(walshWordIndex k f).isLt] using hv
    · rw [if_neg hl] at hv
      rw [hv]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro u _
      unfold OraclePackedLayout.physicalWalshBand OraclePackedLayout.physicalBandSource
      rw [dif_pos Q.property]
      cases right <;> simp [fullFoldWalshLeftOperand,fullFoldWalshRightOperand,hDecodedPad hl]

end APSPResearch

end

/-! ### merged from `SelectorSubsetCatalogEmission` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

theorem selectorEmitSubsetCatalogTag_meets {lim : Limits} {P : Program}
    {d entry pVisit pSink cursor dst capacity pRoute ctx pKey pFind pLookup pStep pMask pRank pCopy pApply pEdit radices
      levels count catalog powers payload originalPtr remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (hVisit : P[pVisit]? = some (selectorSubsetMaskVisitBody pRoute))
    (hSink : P[pSink]? = some selectorAppendMaskTagBody)
    (hRoute : P[pRoute]? = some (selectorRouteMaskCatalogBody pKey pFind))
    (hKey : P[pKey]? = some (selectorMaterializeOwnerMaskKeyBody pMask pRank))
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hMask : P[pMask]? = some (selectorMaterializeOwnerMaskBody pCopy pApply))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hRadices : ∀ i < size, μ (radices+i) = 2)
    (hRadicesSpace : radices+size ≤ lim.space)
    (hRadicesApart : Apart mask size radices size)
    (hCapacity : ((2^size : ℕ) : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word)
    (hcopy : P[pCopy]? = some copyBody)
    (happly : P[pApply]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (originalPtr+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space) (hos : originalPtr+size ≤ lim.space)
    (hom : Apart originalPtr size mask size)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+5 < lim.depth)
    (hmono : ∀ i j, i ≤ j → j < count → μ (catalog+i) ≤ μ (catalog+j))
    (hbits : count < 2^levels) (hlevelFit : (levels : ℤ) ≤ lim.word)
    (hlookupFit : (count+2^levels : ℕ) ≤ lim.word)
    (hcat : catalog+count ≤ lim.space) (hpay : payload+count ≤ lim.space)
    (hpow : powers+levels ≤ lim.space)
    (hcatApart : Apart mask size catalog count)
    (hpayApart : Apart mask size payload count)
    (hpowApart : Apart mask size powers levels)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hcatWord : ∀ j < count, |μ (catalog+j)| ≤ lim.word)
    (hpayWord : ∀ j < count, |μ (payload+j)| ≤ lim.word)
    (hCtx : ctx+18 ≤ lim.space) (hOffsets : 17 ≤ lim.word)
    (hContext : ∀ j, 3 ≤ j → j ≤ 15 →
      μ (ctx+j) = ([remove, delCoords, delSites, insSites, mask, originalPtr,
        size, radices, levels, count, catalog, powers, payload] : List ℕ)[j-3]!)
    (hContextFit : ∀ j, 3 ≤ j → j ≤ 15 → |μ (ctx+j)| ≤ lim.word)
    (catalogMasks : ℕ → Finset (Fin size)) (routed : Finset (Fin size)) (tag : ℤ)
    (hRows : ∀ j < count, μ (catalog+j) = selectorFiniteMaskKey (catalogMasks j))
    (hRouted : ∀ x : Fin size, x ∈ routed ↔
      (original x.val ∧ ¬ ∃ i < remove, x.val = delSite (delCoord i)) ∨
        (∃ i < add, x.val = insSite (insCoord i)))
    (hPositive : ∀ j < count, 0 < μ (payload+j))
    (hTags : ∀ j < count, catalogMasks j = routed → μ (payload+j) = tag)
    (hConsistent : ∀ i < count, ∀ j < count, catalogMasks i = catalogMasks j →
      μ (payload+i) = μ (payload+j))
    (hMiss : (∀ j < count, catalogMasks j ≠ routed) → tag = 0)
    (tags : List ℤ) (hTag : |tag| ≤ lim.word)
    (hCursor : cursor < lim.space) (hDst : dst+capacity ≤ lim.space)
    (hUsed : 0 < tag → tags.length < capacity)
    (hSep : Apart cursor 1 dst capacity)
    (hCursorScratch : Apart cursor 1 mask size)
    (hDstScratch : Apart dst tags.length mask size)
    (hCtxScratch : Apart ctx 18 mask size)
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ))
    (hDestPtr : μ (ctx+17) = (dst : ℤ))
    (hStream : SelectorTagStream cursor dst tags μ) :
    Meets lim P entry d [add,insCoords,ctx] μ
      (35*(remove+add)+copyTime size+40*size+70*levels+424) fun ret out =>
      ret = 0 ∧ SelectorTagStream cursor dst
        (tags ++ (if 0 < tag then [tag] else [])) out ∧
      ∀ x, (x < mask ∨ mask+size ≤ x) →
        (0 < tag → x ≠ cursor ∧ x ≠ dst+tags.length) → out x = μ x := by
  have hCtx16 : ctx+16 ≤ lim.space := (Nat.add_le_add_left (by decide : 16 ≤ 18) ctx).trans hCtx
  have hOffsets15 : (15 : ℤ) ≤ lim.word := (by decide : (15 : ℤ) ≤ 17).trans hOffsets
  have hAddWord : (add : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_add_left add insCoords).trans hics)).trans hw
  have hPtrWord : (insCoords : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_add_right insCoords add).trans hics)).trans hw
  have hInnerDepth : (d+1)+4 < lim.depth := hdepth
  have hOuterDepth : d < lim.depth := lt_of_le_of_lt (Nat.le_add_right d 5) hdepth
  have hLookupRun : Meets lim P pVisit (d+1) [add,insCoords,ctx] μ
      (35*(remove+add)+copyTime size+40*size+70*levels+280+64)
      (fun ret out => ret = tag ∧ SameOutside μ out mask size) :=
    selectorSubsetCatalogVisit_meets delCoord delSite insCoord insSite original
      hVisit hRoute hKey hFind hLookup hStep hMask hRank hRadices hRadicesSpace hRadicesApart
      hCapacity hTwo hcopy happly hcode hOrig hDelCoord hDelSites hInsCoord hInsSites
      hdc hds hic his hdcs hdss hics hiss hms hos hom hmdc hmds hmic hmis hw hone
      hInnerDepth hmono hbits hlevelFit hlookupFit hcat hpay hpow hcatApart hpayApart
      hpowApart hPow hcatWord hpayWord hCtx16 hOffsets15 hContext hContextFit
      catalogMasks routed tag hRows hRouted hPositive hTags hConsistent hMiss
  simpa only [Nat.add_assoc] using
    (selectorEmitMaskTag_stream tags tag hentry hSink hCtx hCursor hDst hUsed hSep
      hCursorScratch hDstScratch hCtxScratch hCursorPtr hDestPtr hStream
      hAddWord hPtrWord hw hOffsets hTag hOuterDepth hLookupRun)

/-- Closed form for the nested visitor when the callback has a uniform bound. -/
theorem selectorSubsetPair_uniformFuel (k l rows cols work : ℕ) :
    16*k + (∑ _i ∈ Finset.range rows,
      ((16*l+(∑ _j ∈ Finset.range cols, (work+(60*l+95)+40))+65+25)+(60*k+95)+40)) + 65 =
    16*k + 65 + rows*(16*l+60*k+225+cols*(work+60*l+135)) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  ring

/-- Charge any heterogeneous cycle of visits by its uniform per-pair cap. -/
theorem selectorSubsetPair_fuel_le (k l rows cols cap : ℕ) (work : ℕ → ℕ → ℕ)
    (hwork : ∀ i < rows, ∀ j < cols, work i j ≤ cap) :
    16*k + (∑ i ∈ Finset.range rows,
      ((16*l+(∑ j ∈ Finset.range cols, (work i j+(60*l+95)+40))+65+25)+(60*k+95)+40)) + 65 ≤
    16*k + 65 + rows*(16*l+60*k+225+cols*(cap+60*l+135)) := by
  rw [← selectorSubsetPair_uniformFuel]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i hi
  have hrow : (∑ j ∈ Finset.range cols, (work i j+(60*l+95)+40)) ≤
      ∑ _j ∈ Finset.range cols, (cap+(60*l+95)+40) := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (hwork i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)) _) _
  omega

/-- The catalog emitter preserves every address outside its three writable
regions. State the frame against the whole stream allocation so the same
address certificate works at every point of the traversal. -/
theorem selectorCatalogEmission_frame {scratch span cursor dst capacity used : ℕ}
    {tag : ℤ} {mem out : ℕ → ℤ}
    (hRoom : 0 < tag → used < capacity)
    (hframe : ∀ x, (x < scratch ∨ scratch+span ≤ x) →
      (0 < tag → x ≠ cursor ∧ x ≠ dst+used) → out x = mem x)
    {base len : ℕ}
    (hScratch : Apart base len scratch span) (hCursor : Apart base len cursor 1)
    (hDst : Apart base len dst capacity) :
    ∀ i < len, out (base+i) = mem (base+i) := by
  intro i hi
  apply hframe (base+i)
  · unfold Apart at hScratch
    omega
  · intro hp
    have hu := hRoom hp
    unfold Apart at hCursor hDst
    omega

/-- An emitted prefix and its frame supply the Cartesian visitor's next
invariant. Both coordinate arrays can be reused for the next subset step. -/
theorem selectorCatalogVisit_next {cols i j k l outerPtr innerPtr cursor dst capacity
    scratch span : ℕ} {mem out : ℕ → ℤ} (tag : ℕ → ℕ → ℤ)
    (outer inner : ℕ → ℤ) (stable : (ℕ → ℤ) → Prop)
    (hStable : stable out)
    (hOuter : ∀ x < k, mem (outerPtr+x) = outer x)
    (hInner : ∀ x < l, mem (innerPtr+x) = inner x)
    (hRoom : 0 < tag i j → (selectorTagPrefix cols tag i j).length < capacity)
    (hStream : SelectorTagStream cursor dst
      (selectorTagPrefix cols tag i j ++ (if 0 < tag i j then [tag i j] else [])) out)
    (hFrame : ∀ x, (x < scratch ∨ scratch+span ≤ x) →
      (0 < tag i j → x ≠ cursor ∧ x ≠ dst+(selectorTagPrefix cols tag i j).length) →
      out x = mem x)
    (hOuterScratch : Apart outerPtr k scratch span)
    (hOuterCursor : Apart outerPtr k cursor 1)
    (hOuterDst : Apart outerPtr k dst capacity)
    (hInnerScratch : Apart innerPtr l scratch span)
    (hInnerCursor : Apart innerPtr l cursor 1)
    (hInnerDst : Apart innerPtr l dst capacity) :
    (stable out ∧ SelectorTagStream cursor dst (selectorTagPrefix cols tag i (j+1)) out) ∧
      (∀ x < k, out (outerPtr+x) = outer x) ∧
      (∀ x < l, out (innerPtr+x) = inner x) := by
  rw [selectorTagPrefix_next]
  exact ⟨⟨hStable,hStream⟩,
    fun x hx => (selectorCatalogEmission_frame hRoom hFrame
      hOuterScratch hOuterCursor hOuterDst x hx).trans (hOuter x hx),
    fun x hx => (selectorCatalogEmission_frame hRoom hFrame
      hInnerScratch hInnerCursor hInnerDst x hx).trans (hInner x hx)⟩

/-- Full tag traversal with frame-preserving emission and a single fuel cap. -/
theorem selectorVisitAllCatalogTags_meets {lim : Limits} {P : Program}
    {d entry pInit pOuterLoop pNested pStep pPivot pSuffix pInner pInnerLoop pEmit
      k n outerPtr l m innerPtr ctx cursor dst capacity scratch span cap : ℕ} {μ : ℕ → ℤ}
    (hk : k ≤ n) (hl : l ≤ m)
    (tag : ℕ → ℕ → ℤ) (stable : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pOuterLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hOuterLoop : P[pOuterLoop]? = some (selectorVisitSubsetsBody pNested pStep))
    (hNested : P[pNested]? = some (selectorVisitNestedSubsetsBody pInner))
    (hInner : P[pInner]? = some (selectorInitVisitSubsetsBody pInit pInnerLoop))
    (hInnerLoop : P[pInnerLoop]? = some (selectorVisitSubsetsBody pEmit pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hOuterSpace : outerPtr+k ≤ lim.space) (hInnerSpace : innerPtr+l ≤ lim.space)
    (hCtxSpace : ctx+3 ≤ lim.space) (hApart : Apart outerPtr k innerPtr l)
    (hn : (n : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word) (hdepth : d+5 < lim.depth)
    (hInitCursor : μ cursor = 0) (hInitial : stable μ)
    (hContext : ∀ mem, stable mem →
      mem ctx = (l : ℤ) ∧ mem (ctx+1) = (m : ℤ) ∧ mem (ctx+2) = (innerPtr : ℤ))
    (hOuterStable : ∀ mem out, stable mem → SameOutside mem out outerPtr k → stable out)
    (hInnerStable : ∀ mem out, stable mem → SameOutside mem out innerPtr l → stable out)
    (hOuterCursor : cursor < outerPtr ∨ outerPtr+k ≤ cursor)
    (hInnerCursor : cursor < innerPtr ∨ innerPtr+l ≤ cursor)
    (hOuterPrefix : ∀ i ≤ n.choose k,
      Apart dst (selectorTagPrefix (m.choose l) tag i 0).length outerPtr k)
    (hInnerPrefix : ∀ i < n.choose k, ∀ j ≤ m.choose l,
      Apart dst (selectorTagPrefix (m.choose l) tag i j).length innerPtr l)
    (hOuterScratch : Apart outerPtr k scratch span)
    (hOuterCursorSep : Apart outerPtr k cursor 1)
    (hOuterDst : Apart outerPtr k dst capacity)
    (hInnerScratch : Apart innerPtr l scratch span)
    (hInnerCursorSep : Apart innerPtr l cursor 1)
    (hInnerDst : Apart innerPtr l dst capacity)
    (hCapacity : (selectorTagPrefix (m.choose l) tag (n.choose k) 0).length ≤ capacity)
    (hStableEmit : ∀ i j mem out, stable mem →
      (∀ x, (x < scratch ∨ scratch+span ≤ x) →
        (0 < tag i j → x ≠ cursor ∧ x ≠ dst+(selectorTagPrefix (m.choose l) tag i j).length) →
        out x = mem x) → stable out)
    (hEmit : ∀ i < n.choose k, ∀ j < m.choose l, ∀ mem, stable mem →
      SelectorTagStream cursor dst (selectorTagPrefix (m.choose l) tag i j) mem →
      (∀ x < k, mem (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)) →
      (∀ x < l, mem (innerPtr+x) = ((selectorSubsetSequence hl j).coords x : ℤ)) →
      (0 < tag i j → (selectorTagPrefix (m.choose l) tag i j).length < capacity) →
      Meets lim P pEmit (d+5) [l,innerPtr,ctx] mem cap fun _ out =>
        SelectorTagStream cursor dst
          (selectorTagPrefix (m.choose l) tag i j ++
            (if 0 < tag i j then [tag i j] else [])) out ∧
        ∀ x, (x < scratch ∨ scratch+span ≤ x) →
          (0 < tag i j → x ≠ cursor ∧ x ≠ dst+(selectorTagPrefix (m.choose l) tag i j).length) →
          out x = mem x) :
    Meets lim P entry d [k,n,outerPtr,ctx] μ
      (16*k + 65 + (n.choose k)*(16*l+60*k+225+(m.choose l)*(cap+60*l+135)))
      (fun _ out => stable out ∧
        SelectorTagStream cursor dst (selectorTagPrefix (m.choose l) tag (n.choose k) 0) out) := by
  refine (selectorVisitAllSubsetPairTags_meets hk hl (fun _ _ => cap) tag stable
    hentry hInit hOuterLoop hNested hInner hInnerLoop hStep hPivot hSuffix
    hOuterSpace hInnerSpace hCtxSpace hApart hn hm hw htwo hdepth
    hInitCursor hInitial hContext hOuterStable hInnerStable hOuterCursor hInnerCursor
    hOuterPrefix hInnerPrefix ?_).mono (selectorSubsetPair_fuel_le _ _ _ _ _ _ (fun _ _ _ _ => le_rfl))
    (fun _ _ h => h)
  intro i hi j hj mem hs hstream ho hn
  have hRoom hp := (selectorTagPrefix_length_add (m.choose l) tag hi hj hp).trans_le hCapacity
  exact (hEmit i hi j hj mem hs hstream ho hn hRoom).mono le_rfl fun _ out h => by
    rw [← selectorTagPrefix_next]
    exact selectorCatalogVisit_next tag _ _ stable (hStableEmit i j mem out hs h.2) ho hn
      hRoom h.1 h.2 hOuterScratch hOuterCursorSep hOuterDst hInnerScratch hInnerCursorSep hInnerDst

/-- Every emitted tag is positive, including prefixes ending partway through a
row. This discharges the padded tile packer's live-tag premise. -/
theorem selectorTagPrefix_pos (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ)
    {value : ℤ} (h : value ∈ selectorTagPrefix cols tag i j) : 0 < value := by
  unfold selectorTagPrefix at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, hrow⟩ := List.mem_flatMap.mp h
    simpa using (List.mem_filter.mp hrow).2
  · simpa using (List.mem_filter.mp h).2

theorem selectorTagPrefix_packerInputs {cursor dst : ℕ} {mem : ℕ → ℤ}
    (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ)
    (h : SelectorTagStream cursor dst (selectorTagPrefix cols tag i j) mem) :
    let tags := selectorTagPrefix cols tag i j
    mem cursor = (tags.length : ℤ) ∧
      (∀ x (hx : x < tags.length), mem (dst+x) = tags[x]) ∧
      (∀ x (hx : x < tags.length), 0 < tags[x]) := by
  exact ⟨h.1, h.2, fun x hx => selectorTagPrefix_pos cols tag i j (List.getElem_mem hx)⟩

/-- Pack the two catalog traversal outputs with the existing compact tile routine. -/
theorem selectorPackCatalogTagPrefixes_meets {lim : Limits} {P : Program}
    {d entry pPad pCompact pExpand pRow pMaterialize pMap pPack rows cols
      rowCursor colCursor rowSrc colSrc rowDst colDst table dst : ℕ}
    {μ : ℕ → ℤ}
    (rColumns cColumns rRows cRows : ℕ) (rowTag colTag : ℕ → ℕ → ℤ)
    (hentry : P[entry]? = some (selectorPackTagStreamsBody pPad pCompact))
    (hpad : P[pPad]? = some selectorPadTagStreamBody)
    (hcompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hexpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hrowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hmat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (hRowStream : SelectorTagStream rowCursor rowSrc
      (selectorTagPrefix rColumns rowTag rRows 0) μ)
    (hColStream : SelectorTagStream colCursor colSrc
      (selectorTagPrefix cColumns colTag cRows 0) μ)
    (hrcap : (selectorTagPrefix rColumns rowTag rRows 0).length ≤ rows) (hccap : (selectorTagPrefix cColumns colTag cRows 0).length ≤ cols)
    (hrcursor : rowCursor < lim.space) (hccursor : colCursor < lim.space)
    (hccKeep : colCursor < rowSrc+(selectorTagPrefix rColumns rowTag rRows 0).length ∨ rowSrc+rows ≤ colCursor)
    (hTagAxes : Apart rowSrc rows colSrc cols)
    (hrword : ∀ i < rows, (selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i : ℤ) ≤ lim.word)
    (hcword : ∀ j < cols, (selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j : ℤ) ≤ lim.word)
    (hrs : rowSrc+rows ≤ lim.space) (hcs : colSrc+cols ≤ lim.space)
    (hr : rowDst+rows*cols ≤ lim.space) (hc : colDst+rows*cols ≤ lim.space)
    (ht : table+rows*cols ≤ lim.space) (hd : dst+rows*cols ≤ lim.space)
    (hrc : Apart rowDst (rows*cols) colDst (rows*cols))
    (hrr : Apart rowDst (rows*cols) rowSrc rows) (hrcS : Apart rowDst (rows*cols) colSrc cols)
    (hcrS : Apart colDst (rows*cols) rowSrc rows) (hcc : Apart colDst (rows*cols) colSrc cols)
    (htr : Apart table (rows*cols) rowDst (rows*cols)) (htc : Apart table (rows*cols) colDst (rows*cols))
    (hdt : Apart dst (rows*cols) table (rows*cols))
    (hcap : ∀ i < rows, ∀ j < cols, selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j ≤ lim.space)
    (hvalue : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      |μ (selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2)| ≤ lim.word)
    (hsrc : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      let x := selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2
      (x < rowDst ∨ rowDst+rows*cols ≤ x) ∧ (x < colDst ∨ colDst+rows*cols ≤ x) ∧
      (x < table ∨ table+rows*cols ≤ x) ∧ (x < dst ∨ dst+rows*cols ≤ x))
    (hsrcTags : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      let x := selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2
      (x < rowSrc+(selectorTagPrefix rColumns rowTag rRows 0).length ∨ rowSrc+rows ≤ x) ∧ (x < colSrc+(selectorTagPrefix cColumns colTag cRows 0).length ∨ colSrc+cols ≤ x))
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [rows,cols,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,table,dst] μ
      (13*(rows-(selectorTagPrefix rColumns rowTag rRows 0).length)+13*(cols-(selectorTagPrefix cColumns colTag cRows 0).length)+rows*(34*cols+70)+110*(rows*cols)+260) fun _ out =>
      (∀ i < rows, ∀ j < cols, out (dst+(i*cols+j)) =
        if i < (selectorTagPrefix rColumns rowTag rRows 0).length ∧ j < (selectorTagPrefix cColumns colTag cRows 0).length then
          μ (selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2) else 0) ∧
      (∀ x, (x < rowSrc+(selectorTagPrefix rColumns rowTag rRows 0).length ∨ rowSrc+rows ≤ x) → (x < colSrc+(selectorTagPrefix cColumns colTag cRows 0).length ∨ colSrc+cols ≤ x) →
        (x < rowDst ∨ rowDst+rows*cols ≤ x) → (x < colDst ∨ colDst+rows*cols ≤ x) →
        (x < table ∨ table+rows*cols ≤ x) → (x < dst ∨ dst+rows*cols ≤ x) → out x = μ x) := by
  obtain ⟨hRowCount,hRow,hRowPos⟩ := selectorTagPrefix_packerInputs
    rColumns rowTag rRows 0 hRowStream
  obtain ⟨hColCount,hCol,hColPos⟩ := selectorTagPrefix_packerInputs
    cColumns colTag cRows 0 hColStream
  exact selectorPackTagStreams_meets _ _ hentry hpad hcompact hexpand hrowCode hmat hmap hpack
    hRowCount hColCount hRow hCol hRowPos hColPos hrcap hccap hrcursor hccursor hccKeep
    hTagAxes hrword hcword hrs hcs hr hc ht hd hrc hrr hrcS hcrS hcc htr htc hdt
    hcap hvalue hsrc hsrcTags hw hone hdepth

/-- Packing charges at most the whole padded rectangle plus linear axis work.
This bound applies even when either axis is empty. -/
theorem selectorPackTagStreams_fuel_le (rows cols liveRows liveCols : ℕ) :
    13*(rows-liveRows)+13*(cols-liveCols)+rows*(34*cols+70)+110*(rows*cols)+260 ≤
      144*(rows*cols)+83*rows+13*cols+260 := by
  have hRow := Nat.mul_le_mul_left 13 (Nat.sub_le rows liveRows)
  have hCol := Nat.mul_le_mul_left 13 (Nat.sub_le cols liveCols)
  calc
    _ ≤ 13*rows+13*cols+rows*(34*cols+70)+110*(rows*cols)+260 := by omega
    _ = _ := by ring

/-- For positive padded axes the entire packing charge is linear in the
number of padded tensor entries, independent of the number of misses. -/
theorem selectorPackTagStreams_fuel_le_rectangle {rows cols : ℕ}
    (hrows : 0 < rows) (hcols : 0 < cols) (liveRows liveCols : ℕ) :
    13*(rows-liveRows)+13*(cols-liveCols)+rows*(34*cols+70)+110*(rows*cols)+260 ≤
      240*(rows*cols)+260 := by
  have hr : rows ≤ rows*cols := by
    simpa using Nat.mul_le_mul_left rows hcols
  have hc : cols ≤ rows*cols := by
    simpa using Nat.mul_le_mul_right cols hrows
  have h := selectorPackTagStreams_fuel_le rows cols liveRows liveCols
  omega

/-- Both compact packing and the paired-radix copy fit within a single
linear volume charge for a family of positive padded rectangles. -/
theorem selectorCatalogTiles_packingFuel_le {ι : Type*} (tiles : Finset ι)
    (rows cols liveRows liveCols : ι → ℕ)
    (hrows : ∀ t ∈ tiles, 0 < rows t) (hcols : ∀ t ∈ tiles, 0 < cols t) :
    (∑ t ∈ tiles,
      (13*(rows t-liveRows t)+13*(cols t-liveCols t)+rows t*(34*cols t+70)
        +110*(rows t*cols t)+260+(45*(rows t*cols t)+20))) ≤
      565*(∑ t ∈ tiles, rows t*cols t) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have h := selectorPackTagStreams_fuel_le_rectangle (hrows t ht) (hcols t ht)
    (liveRows t) (liveCols t)
  have hvolume : 0 < rows t*cols t := Nat.mul_pos (hrows t ht) (hcols t ht)
  omega

/-- The packing and paired-radix copy for both operands can be absorbed into
the tensor rank charge. The two volumes are the actual powered tensor shapes. -/
theorem selectorTensorOperands_volumeFuel_le {i k j rank : ℕ}
    (depth : ℕ) (hik : i*k ≤ rank) (hkj : k*j ≤ rank) :
    565*(i^depth*k^depth)+565*(k^depth*j^depth) ≤ 1130*rank^depth := by
  have hLeft : i^depth*k^depth ≤ rank^depth := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hik depth
  have hRight : k^depth*j^depth ≤ rank^depth := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hkj depth
  omega

/-- Adding both operands' packing and layout copy to the decoded scalar work
preserves the tensor rank rate at logarithmic depth. -/
theorem selectorPackedOperandScalarWork_log (i k j r inner : ℕ) (W : ℝ)
    (hk : 1 < k) (hinner : 0 < inner)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let depth := (Nat.log k inner).succ
    ((alignedIntegerPowerScalarWork i k j r depth
        + 565*(i^depth*k^depth)+565*(k^depth*j^depth) : ℕ) : ℝ) ≤
      ((2*(i*k+k*j+r)+1)*depth+1132 : ℕ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  let depth := (Nat.log k inner).succ
  change ((_ + 565*(i^depth*k^depth)+565*(k^depth*j^depth) : ℕ) : ℝ) ≤
    ((2*(i*k+k*j+r)+1)*depth+1132 : ℕ) * (k : ℝ)^W * (inner : ℝ)^W
  have hwork := alignedIntegerPowerScalarWork_le i k j r depth hik hkj hij hr
  have hpacking := selectorTensorOperands_volumeFuel_le depth hik hkj
  have hsum : alignedIntegerPowerScalarWork i k j r depth
      + 565*(i^depth*k^depth)+565*(k^depth*j^depth) ≤
        ((2*(i*k+k*j+r)+1)*depth+1132)*r^depth := by
    calc
      _ ≤ ((2*(i*k+k*j+r)+1)*depth+2)*r^depth+1130*r^depth := by omega
      _ = _ := by ring
  have hpad : k^depth ≤ k*inner := by
    change k^(Nat.log k inner).succ ≤ k*inner
    rw [pow_succ']
    exact Nat.mul_le_mul_left k (Nat.pow_log_le_self _ hinner.ne')
  calc
    _ ≤ ((2*(i*k+k*j+r)+1)*depth+1132 : ℕ) * (r : ℝ)^depth := by exact_mod_cast hsum
    _ ≤ ((2*(i*k+k*j+r)+1)*depth+1132 : ℕ) * ((k : ℝ)^W * (inner : ℝ)^W) :=
      mul_le_mul_of_nonneg_left
        (alignedRankPower_le_rate k r depth inner W hW (Nat.cast_nonneg _)
          hrank (by exact_mod_cast hpad)) (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Rectangular batch accounting with both padded operands charged in every
tile. Here the scalar evaluator, the compact packer and the layout copies
are charged together. -/
theorem selectorTiledPackedOperandScalarWork_le (i k j r requests jobs inner : ℕ)
    (a b W : ℝ) (hk : 1 < k) (hinner : 0 < inner)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hrank : (r : ℝ) ≤ (k : ℝ)^W) (hjobs : (inner : ℝ)^b ≤ jobs) :
    let depth := (Nat.log k inner).succ
    let fuel := alignedIntegerPowerScalarWork i k j r depth +
      565*(i^depth*k^depth)+565*(k^depth*j^depth)
    let C : ℝ := ((2*(i*k+k*j+r)+1)*depth+1132 : ℕ) * (k : ℝ)^W
    (((requests ⌈/⌉ ⌊(inner : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner : ℝ)^b⌋₊)*fuel : ℕ) : ℝ) ≤
      8*C*(jobs : ℝ)*((inner : ℝ)^(W-b)+(requests : ℝ)*(inner : ℝ)^(W-b-a)) := by
  dsimp only
  exact selectorTiledMachineRate requests jobs inner _ a b W _ hinner ha hb
    (by positivity) hjobs
    (selectorPackedOperandScalarWork_log i k j r inner W hk hinner hik hkj hij hr hW hrank)

end APSPResearch

end

/-! ### merged from `SelectorTensorMapRates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Address-map generation is linear in the tensor volume times its depth.
The bound includes the zero-depth table containing one source address. -/
theorem selectorTensorMapGenerateTime_le (a b depth : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    selectorTensorMapGenerateTime a b depth ≤
      (depth*(94*a*b+60*a+105)+50)*(a*b)^depth := by
  let volume := (a*b)^depth
  have hvol : 1 ≤ volume := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos ha hb) depth)
  have hconst := Nat.mul_le_mul_left (depth*(75*a*b+60*a+105)+50) hvol
  calc
    _ = depth*(19*a*b)*volume + (depth*(75*a*b+60*a+105)+50) := by
      unfold selectorTensorMapGenerateTime selectorTensorMapStageTime volume
      ring
    _ ≤ depth*(19*a*b)*volume + (depth*(75*a*b+60*a+105)+50)*volume := by
      simpa using Nat.add_le_add_left hconst (depth*(19*a*b)*volume)
    _ = _ := by dsimp [volume]; ring

/-- Both runtime address maps and both packing/copy passes stay within a
depth-linear multiple of the same tensor rank bound. -/
theorem selectorTensorOperands_withMapsFuel_le {i k j rank : ℕ}
    (depth : ℕ) (hi : 0 < i) (hk : 0 < k) (hj : 0 < j)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) :
    selectorTensorMapGenerateTime i k depth + selectorTensorMapGenerateTime k j depth +
        (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280) ≤
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)*rank^depth := by
  let cLeft := depth*(94*i*k+60*i+105)+50
  let cRight := depth*(94*k*j+60*k+105)+50
  have hLeft := (selectorTensorMapGenerateTime_le i k depth hi hk).trans
    (Nat.mul_le_mul_left cLeft (Nat.pow_le_pow_left hik depth))
  have hRight := (selectorTensorMapGenerateTime_le k j depth hk hj).trans
    (Nat.mul_le_mul_left cRight (Nat.pow_le_pow_left hkj depth))
  have hr : 0 < rank := (Nat.mul_pos hi hk).trans_le hik
  have hExtra := Nat.mul_le_mul_left 280 (Nat.succ_le_of_lt (pow_pos hr depth))
  have hPack := selectorTensorOperands_volumeFuel_le depth hik hkj
  calc
    _ ≤ cLeft*rank^depth+cRight*rank^depth+(1130*rank^depth+280*rank^depth) := by
      apply Nat.add_le_add (Nat.add_le_add hLeft hRight)
      exact Nat.add_le_add hPack (by simpa using hExtra)
    _ = _ := by dsimp [cLeft,cRight]; ring

/-- Per-tile charged work after runtime address generation, operand packing,
paired-radix copies and scalar evaluation. -/
def selectorTensorPreparedScalarWork (i k j rank depth : ℕ) : ℕ :=
  alignedIntegerPowerScalarWork i k j rank depth +
    (selectorTensorMapGenerateTime i k depth + selectorTensorMapGenerateTime k j depth +
      (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280))

/-- Uniform rank coefficient for the prepared scalar evaluator. -/
def selectorTensorPreparedScalarCoeff (i k j rank depth : ℕ) : ℕ :=
  (2*(i*k+k*j+rank)+1)*depth+2 +
    (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)

theorem selectorTensorPreparedScalarWork_log (i k j r inner : ℕ) (W : ℝ)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hinner : 0 < inner)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let depth := (Nat.log k inner).succ
    (selectorTensorPreparedScalarWork i k j r depth : ℝ) ≤
      (selectorTensorPreparedScalarCoeff i k j r depth : ℝ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  let depth := (Nat.log k inner).succ
  have hwork : selectorTensorPreparedScalarWork i k j r depth ≤
      selectorTensorPreparedScalarCoeff i k j r depth*r^depth := by
    unfold selectorTensorPreparedScalarWork selectorTensorPreparedScalarCoeff
    rw [Nat.add_mul]
    exact Nat.add_le_add (alignedIntegerPowerScalarWork_le i k j r depth hik hkj hij hr)
      (selectorTensorOperands_withMapsFuel_le depth hi hk hj hik hkj)
  have hpad : k^depth ≤ k*inner := by
    change k^(Nat.log k inner).succ ≤ k*inner
    rw [pow_succ']
    exact Nat.mul_le_mul_left k (Nat.pow_log_le_self _ hinner.ne')
  have hrate := alignedRankPower_le_rate k r depth inner W hW (Nat.cast_nonneg inner) hrank
    (by exact_mod_cast hpad)
  calc
    _ ≤ (selectorTensorPreparedScalarCoeff i k j r depth : ℝ) * (r : ℝ)^depth := by
      exact_mod_cast hwork
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg _)

/-- Runtime map generation leaves the two rectangular tiling rates unchanged. -/
theorem selectorTensorPreparedScalarWork_tiled (i k j r requests jobs inner : ℕ)
    (a b W : ℝ) (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hinner : 0 < inner)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hrank : (r : ℝ) ≤ (k : ℝ)^W) (hjobs : (inner : ℝ)^b ≤ jobs) :
    let depth := (Nat.log k inner).succ
    let fuel := selectorTensorPreparedScalarWork i k j r depth
    let C := (selectorTensorPreparedScalarCoeff i k j r depth : ℝ) * (k : ℝ)^W
    (((requests ⌈/⌉ ⌊(inner : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner : ℝ)^b⌋₊)*fuel : ℕ) : ℝ) ≤
      8*C*(jobs : ℝ)*((inner : ℝ)^(W-b)+(requests : ℝ)*(inner : ℝ)^(W-b-a)) := by
  dsimp only
  exact selectorTiledMachineRate requests jobs inner _ a b W _ hinner ha hb
    (by positivity) hjobs
    (selectorTensorPreparedScalarWork_log i k j r inner W hi hk hj hinner hik hkj hij hr hW hrank)

/-- Charge runtime operand preparation and scalar evaluation across all
occupied groups against one exponent budget. The depth coefficient is fixed
by a common upper bound on the inner dimension. -/
theorem selectorTensorPreparedGroupedWork_le_budget {ι : Type}
    (groups : Finset ι) (rows inner : ι → ℕ) (jobs i k j rank maxInner : ℕ)
    (a b W D Z B R J budget : ℝ)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hRank : 0 < rank)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) (hij : i*j ≤ rank)
    (hW : 0 ≤ W) (hrank : (rank : ℝ) ≤ (k : ℝ)^W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 1 ≤ D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hinner : ∀ g ∈ groups, 0 < inner g) (hmax : ∀ g ∈ groups, inner g ≤ maxInner)
    (hsize : ∀ g ∈ groups, (inner g : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^J)
    (hbases : (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B)
    (hrequests : (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R)
    (hstartup : J+B+Z*(W-b-1) ≤ budget) (hread : J+R+Z*(W-b-a) ≤ budget) :
    let fuel := fun g => selectorTensorPreparedScalarWork i k j rank (Nat.log k (inner g)).succ
    let C := (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ : ℝ) *
      (k : ℝ)^W
    (∑ g ∈ groups,
      (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  dsimp only
  refine selectorGroupedTileWork_le_budget groups rows inner _ jobs a b W _ D Z B R J budget
    ha hb (by positivity) hD hs hr hinner hsize hjobs hjobsUpper ?_ hbases hrequests hstartup hread
  intro g hg
  have hDepth : (Nat.log k (inner g)).succ ≤ (Nat.log k maxInner).succ :=
    Nat.succ_le_succ (Nat.log_mono_right (hmax g hg))
  have hCoeff : selectorTensorPreparedScalarCoeff i k j rank (Nat.log k (inner g)).succ ≤
      selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ := by
    unfold selectorTensorPreparedScalarCoeff
    gcongr
  exact (selectorTensorPreparedScalarWork_log i k j rank (inner g) W hi hk hj (hinner g hg)
    hik hkj hij hRank hW hrank).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCoeff) (by positivity))
        (by positivity)

/-- The fixed-code evaluator can charge operand preparation as additional
fuel at the same rank power. The caller supplies the evaluation charge. -/
theorem selectorPreparedMachineFuel_le {i k j rank depth fuel coefficient : ℕ}
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hik : i*k ≤ rank) (hkj : k*j ≤ rank)
    (hfuel : fuel ≤ coefficient*rank^depth) :
    fuel + (selectorTensorMapGenerateTime i k depth + selectorTensorMapGenerateTime k j depth +
      (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280)) ≤
      (coefficient + (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510))*rank^depth := by
  rw [Nat.add_mul]
  exact Nat.add_le_add hfuel (selectorTensorOperands_withMapsFuel_le depth hi hk hj hik hkj)

/-- Account for runtime preparation in the three executable transforms. -/
theorem selectorPreparedBilinearMachineFuel_logRate {w i k j r inner : ℕ}
    (cL : SelectorGeneratorConfig w r (i*k)) (cR : SelectorGeneratorConfig w r (k*j))
    (cO : SelectorGeneratorConfig w (i*j) r)
    (left : Fin r → Fin (i*k) → ℤ) (right : Fin r → Fin (k*j) → ℤ)
    (output : Fin (i*j) → Fin r → ℤ)
    (lBase lInput lStride rBase rInput rStride oBase oInput oStride extra extraRate : ℕ)
    (W : ℝ)
    (hL : cL.depth = (Nat.log k inner).succ) (hR : cR.depth = cL.depth) (hO : cO.depth = cL.depth)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j)
    (hinner : 0 < inner) (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hr : 0 < r) (hw : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hextra : extra ≤ extraRate * r^cL.depth) :
    let n := cL.depth
    let lCost := cL.generatorFuel left lBase lInput lStride +
      26*SelectorGeneratorConfig.recordCount r (i*k) n+5
    let rCost := cR.generatorFuel right rBase rInput rStride +
      26*SelectorGeneratorConfig.recordCount r (k*j) n+5
    let oCost := cO.generatorFuel output oBase oInput oStride +
      26*SelectorGeneratorConfig.recordCount (i*j) r n+5
    let prep := selectorTensorMapGenerateTime i k n + selectorTensorMapGenerateTime k j n +
      (565*(i^n*k^n)+565*(k^n*j^n)+280)
    let prepRate := n*(94*i*k+60*i+105)+n*(94*k*j+60*k+105)+1510
    ((lCost+rCost+oCost+(extra+prep) : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient i k j r n+(extraRate+prepRate) : ℕ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  exact selectorBilinearMachineFuel_logRate cL cR cO left right output
    lBase lInput lStride rBase rInput rStride oBase oInput oStride _ _ W
    hL hR hO hinner hik hkj hij hr hw hrank
    (selectorPreparedMachineFuel_le hi hk hj hik hkj hextra)

open Light ThreeSumApsp

/-- Materialize the compact row-major operand, then generate and apply its
paired-radix address map. Both calls share the row-major operand pointer. -/
def selectorPackAndLayOutOperandBody (pCompact pLayout : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 17 ;;
  .call pLayout [v 10,v 11,v 12,v 13,v 9,v 14,v 15,v 16] 0

theorem selectorPackAndLayOutOperand_meets {lim : Limits} {P : Program}
    {d entry pCompact pLayout pGenerate pStage pRow pCopy pPack
      rowCursor colCursor rowSrc colSrc rowDst colDst compactTable
      a b n src table dst T : ℕ} {μ : ℕ → ℤ}
    (logical : ℕ → ℤ) (R : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorPackAndLayOutOperandBody pCompact pLayout))
    (hlayout : P[pLayout]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ j < (a*b)^n, |logical j| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+4 < lim.depth)
    (_hcompactArgs : ∀ x ∈ ([a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,
      rowDst,colDst,compactTable,src] : List ℕ), (x : ℤ) ≤ lim.word)
    (hcompact : Meets lim P pCompact (d+1)
      [a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,compactTable,src] μ T
      (fun _ mid => R mid ∧ ∀ j < (a*b)^n, mid (src+j) = logical j)) :
    Meets lim P entry d
      [a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,compactTable,src,
        n,a,b,b^n,table,(a*b)^n,dst] μ
      (T+selectorTensorMapGenerateTime a b n+45*((a*b)^n)+160) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        logical (selectorTensorRowMajor word)) ∧
      ∃ mid, R mid ∧ ∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = mid z := by
  apply Meets.of_body hentry
  unfold selectorPackAndLayOutOperandBody
  have hstride : b^n ≤ (a*b)^n :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b ha) n
  refine Ends.callToThen hcompact ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hR,hmem⟩
    refine Ends.callTo (selectorGenerateAndPackTensorOperand_meets hlayout hgenerate hstage hrow
      hcopy hpack ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc
      (fun j hj => by rw [hmem j hj]; exact hWord j hj) hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hval,hframe⟩
      exact ⟨fun word => (hval word).trans (hmem _ (selectorTensorRowMajor_lt word)),
        mid,hR,hframe⟩
    · light_side
    · light_time
  · have hArg (x : ℕ) (hx : x ∈ ([a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,
        rowDst,colDst,compactTable,src] : List ℕ)) : (x : ℤ) ≤ lim.word := _hcompactArgs x hx
    have ha0 := hArg (a^n) (by simp)
    have ha1 := hArg (b^n) (by simp)
    have ha2 := hArg rowCursor (by simp)
    have ha3 := hArg colCursor (by simp)
    have ha4 := hArg rowSrc (by simp)
    have ha5 := hArg colSrc (by simp)
    have ha6 := hArg rowDst (by simp)
    have ha7 := hArg colDst (by simp)
    have ha8 := hArg compactTable (by simp)
    have ha9 := hArg src (by simp)
    light_side
  · light_time

/-- Turn the packer's row/column postcondition into the linear postcondition
used by the layout wrapper. The packed operand's frame is carried through. -/
theorem selectorCompactOperand_linear_meets {lim : Limits} {P : Program}
    {d entry rows cols src fuel : ℕ} {μ : ℕ → ℤ} {args : List ℤ}
    (value : ℕ → ℕ → ℤ) (R : (ℕ → ℤ) → Prop) (hcols : 0 < cols)
    (hpack : Meets lim P entry d args μ fuel fun _ mid =>
      (∀ row < rows, ∀ col < cols, mid (src+(row*cols+col)) = value row col) ∧ R mid) :
    Meets lim P entry d args μ fuel fun _ mid =>
      R mid ∧ ∀ j < rows*cols, mid (src+j) = value (j/cols) (j%cols) := by
  refine hpack.mono le_rfl ?_
  rintro _ mid ⟨hval,hframe⟩
  refine ⟨hframe,fun j hj => ?_⟩
  have hrow := (Nat.div_lt_iff_lt_mul hcols).2 hj
  have hcol := Nat.mod_lt j hcols
  have hcoord : j/cols*cols+j%cols = j := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div j cols
  simpa only [hcoord] using hval (j/cols) hrow (j%cols) hcol

/-- Prepare the arena operand from the native row/column packer contract. -/
theorem selectorPackAndLayOutOperand_rowMajor_meets {lim : Limits} {P : Program}
    {d entry pCompact pLayout pGenerate pStage pRow pCopy pPack
      rowCursor colCursor rowSrc colSrc rowDst colDst compactTable
      a b n src table dst T : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (R : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorPackAndLayOutOperandBody pCompact pLayout))
    (hlayout : P[pLayout]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ i < a^n, ∀ j < b^n, |value i j| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+4 < lim.depth)
    (_hcompactArgs : ∀ x ∈ ([a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,
      rowDst,colDst,compactTable,src] : List ℕ), (x : ℤ) ≤ lim.word)
    (hcompact : Meets lim P pCompact (d+1)
      [a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,compactTable,src] μ T
      (fun _ mid => (∀ i < a^n, ∀ j < b^n, mid (src+(i*b^n+j)) = value i j) ∧ R mid)) :
    Meets lim P entry d
      [a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,compactTable,src,
        n,a,b,b^n,table,(a*b)^n,dst] μ
      (T+selectorTensorMapGenerateTime a b n+45*((a*b)^n)+160) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        value (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val
          (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val) ∧
      ∃ mid, R mid ∧ ∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = mid z := by
  have hcols : 0 < b^n := pow_pos hb _
  let logical := fun j => value (j/b^n) (j%b^n)
  have hlinearWord (j : ℕ) (hj : j < (a*b)^n) : |logical j| ≤ lim.word := by
    rw [mul_pow] at hj
    exact hWord _ ((Nat.div_lt_iff_lt_mul hcols).2 hj) _ (Nat.mod_lt _ hcols)
  have hpacked := selectorCompactOperand_linear_meets value R hcols hcompact
  rw [← mul_pow] at hpacked
  refine (selectorPackAndLayOutOperand_meets logical R hentry hlayout hgenerate hstage hrow hcopy
    hpack ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc hlinearWord hw hdepth
    _hcompactArgs hpacked).mono le_rfl ?_
  rintro _ out ⟨hval,hframe⟩
  refine ⟨fun word => ?_, hframe⟩
  let row : Fin (a^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let col : Fin (b^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change out (dst+(finFunctionFinEquiv word).val) = value row.val col.val
  rw [hval word]
  change value ((row.val*b^n+col.val)/b^n) ((row.val*b^n+col.val)%b^n) = _
  rw [Nat.mul_comm row.val, Nat.mul_add_div hcols, Nat.div_eq_of_lt col.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]

/-- Fuel of the actual compact-pack/arena-layout wrapper, including cursor
padding, runtime map generation, the copy and both nested-call charges. -/
theorem selectorPackAndLayOutOperand_fuel_le (a b depth liveRows liveCols : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    let rows := a^depth
    let cols := b^depth
    let compact := 13*(rows-liveRows)+13*(cols-liveCols)+
      rows*(34*cols+70)+110*(rows*cols)+260
    compact+selectorTensorMapGenerateTime a b depth+45*((a*b)^depth)+160 ≤
      selectorTensorMapGenerateTime a b depth+565*(rows*cols)+140 := by
  dsimp only
  have hpack := selectorPackTagStreams_fuel_le_rectangle (pow_pos ha depth) (pow_pos hb depth)
    liveRows liveCols
  have hsize : 1 ≤ a^depth*b^depth :=
    Nat.succ_le_of_lt (Nat.mul_pos (pow_pos ha depth) (pow_pos hb depth))
  rw [mul_pow]
  omega

/-- Sum the two executable wrapper charges at the same tensor-rank power. -/
theorem selectorPackBothAndLayOut_fuel_le {i k j rank depth leftFuel rightFuel : ℕ}
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hik : i*k ≤ rank) (hkj : k*j ≤ rank)
    (left : leftFuel ≤ selectorTensorMapGenerateTime i k depth+565*(i^depth*k^depth)+140)
    (right : rightFuel ≤ selectorTensorMapGenerateTime k j depth+565*(k^depth*j^depth)+140) :
    leftFuel + rightFuel ≤
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)*rank^depth := by
  refine (Nat.add_le_add left right).trans ?_
  have heq : (selectorTensorMapGenerateTime i k depth+565*(i^depth*k^depth)+140) +
      (selectorTensorMapGenerateTime k j depth+565*(k^depth*j^depth)+140) =
      selectorTensorMapGenerateTime i k depth+selectorTensorMapGenerateTime k j depth+
        (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280) := by ring
  rw [heq]
  exact selectorTensorOperands_withMapsFuel_le depth hi hk hj hik hkj

/-- Run the concrete catalog packer and the generated address map as one
arena preparation procedure. -/
theorem selectorPrepareCatalogOperand_meets {lim : Limits} {P : Program}
    {d entry pStreams pPad pCompactTile pExpand pExpandRow pMaterialize pMap pPack
      pLayout pGenerate pStage pRow pCopy rowCursor colCursor rowSrc colSrc rowDst colDst
      compactTable a b n src table dst : ℕ} {μ : ℕ → ℤ}
    (rColumns cColumns rRows cRows : ℕ) (rowTag colTag : ℕ → ℕ → ℤ)
    (hStreams : P[pStreams]? = some (selectorPackTagStreamsBody pPad pCompactTile))
    (hpad : P[pPad]? = some selectorPadTagStreamBody)
    (hcompact : P[pCompactTile]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hexpand : P[pExpand]? = some (selectorExpandTileTagsBody pExpandRow))
    (hrowCode : P[pExpandRow]? = some selectorExpandTileTagRowBody)
    (hmat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (hRowStream : SelectorTagStream rowCursor rowSrc
      (selectorTagPrefix rColumns rowTag rRows 0) μ)
    (hColStream : SelectorTagStream colCursor colSrc
      (selectorTagPrefix cColumns colTag cRows 0) μ)
    (hrcap : (selectorTagPrefix rColumns rowTag rRows 0).length ≤ (a^n)) (hccap : (selectorTagPrefix cColumns colTag cRows 0).length ≤ (b^n))
    (hrcursor : rowCursor < lim.space) (hccursor : colCursor < lim.space)
    (hccKeep : colCursor < rowSrc+(selectorTagPrefix rColumns rowTag rRows 0).length ∨ rowSrc+(a^n) ≤ colCursor)
    (hTagAxes : Apart rowSrc (a^n) colSrc (b^n))
    (hrword : ∀ i < (a^n), (selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i : ℤ) ≤ lim.word)
    (hcword : ∀ j < (b^n), (selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j : ℤ) ≤ lim.word)
    (hrs : rowSrc+(a^n) ≤ lim.space) (hcs : colSrc+(b^n) ≤ lim.space)
    (hr : rowDst+(a^n)*(b^n) ≤ lim.space) (hc : colDst+(a^n)*(b^n) ≤ lim.space)
    (ht : compactTable+(a^n)*(b^n) ≤ lim.space) (hd : src+(a^n)*(b^n) ≤ lim.space)
    (hrc : Apart rowDst ((a^n)*(b^n)) colDst ((a^n)*(b^n)))
    (hrr : Apart rowDst ((a^n)*(b^n)) rowSrc (a^n)) (hrcS : Apart rowDst ((a^n)*(b^n)) colSrc (b^n))
    (hcrS : Apart colDst ((a^n)*(b^n)) rowSrc (a^n)) (hcc : Apart colDst ((a^n)*(b^n)) colSrc (b^n))
    (htr : Apart compactTable ((a^n)*(b^n)) rowDst ((a^n)*(b^n))) (htc : Apart compactTable ((a^n)*(b^n)) colDst ((a^n)*(b^n)))
    (hdt : Apart src ((a^n)*(b^n)) compactTable ((a^n)*(b^n)))
    (hcap : ∀ i < (a^n), ∀ j < (b^n), selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j ≤ lim.space)
    (hvalue : ∀ i < (a^n), ∀ j < (b^n), 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      |μ (selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2)| ≤ lim.word)
    (hsrc : ∀ i < (a^n), ∀ j < (b^n), 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      let x := selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2
      (x < rowDst ∨ rowDst+(a^n)*(b^n) ≤ x) ∧ (x < colDst ∨ colDst+(a^n)*(b^n) ≤ x) ∧
      (x < compactTable ∨ compactTable+(a^n)*(b^n) ≤ x) ∧ (x < src ∨ src+(a^n)*(b^n) ≤ x))
    (hsrcTags : ∀ i < (a^n), ∀ j < (b^n), 0 < selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i → 0 < selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j →
      let x := selectorPaddedTag (selectorTagPrefix rColumns rowTag rRows 0) i+selectorPaddedTag (selectorTagPrefix cColumns colTag cRows 0) j-2
      (x < rowSrc+(selectorTagPrefix rColumns rowTag rRows 0).length ∨ rowSrc+(a^n) ≤ x) ∧ (x < colSrc+(selectorTagPrefix cColumns colTag cRows 0).length ∨ colSrc+(b^n) ≤ x))
    (hentry : P[entry]? = some (selectorPackAndLayOutOperandBody pStreams pLayout))
    (hlayout : P[pLayout]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+4 < lim.depth)
    (_hcompactArgs : ∀ x ∈ ([a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,
      rowDst,colDst,compactTable,src] : List ℕ), (x : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) :
    let rt := (selectorTagPrefix rColumns rowTag rRows 0)
    let ct := (selectorTagPrefix cColumns colTag cRows 0)
    let value := fun i j => if i < rt.length ∧ j < ct.length then
      μ (selectorPaddedTag rt i+selectorPaddedTag ct j-2) else 0
    let T := (13*(a^n-(selectorTagPrefix rColumns rowTag rRows 0).length)+13*(b^n-(selectorTagPrefix cColumns colTag cRows 0).length)+a^n*(34*b^n+70)+110*(a^n*b^n)+260)
    Meets lim P entry d
      [a^n,b^n,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,compactTable,src,
        n,a,b,b^n,table,(a*b)^n,dst] μ
      (T+selectorTensorMapGenerateTime a b n+45*((a*b)^n)+160) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        value (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val
          (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val) ∧
      (∀ x, (x < rowSrc+rt.length ∨ rowSrc+a^n ≤ x) →
        (x < colSrc+ct.length ∨ colSrc+b^n ≤ x) →
        (x < rowDst ∨ rowDst+a^n*b^n ≤ x) →
        (x < colDst ∨ colDst+a^n*b^n ≤ x) →
        (x < compactTable ∨ compactTable+a^n*b^n ≤ x) →
        (x < src ∨ src+a^n*b^n ≤ x) →
        Outside table ((a*b)^n) x → Outside dst ((a*b)^n) x → out x = μ x) := by
  dsimp only
  let rt := (selectorTagPrefix rColumns rowTag rRows 0)
  let ct := (selectorTagPrefix cColumns colTag cRows 0)
  let value := fun i j => if i < rt.length ∧ j < ct.length then
    μ (selectorPaddedTag rt i+selectorPaddedTag ct j-2) else 0
  have hWord (i : ℕ) (hi : i < a^n) (j : ℕ) (hj : j < b^n) : |value i j| ≤ lim.word := by
    unfold value
    split
    · rename_i h
      have hpos : 0 < rt[i] := selectorTagPrefix_pos _ _ _ _ (List.getElem_mem h.1)
      have hcpos : 0 < ct[j] := selectorTagPrefix_pos _ _ _ _ (List.getElem_mem h.2)
      have hpt : 0 < selectorPaddedTag rt i := by
        exact_mod_cast (selectorPaddedTag_cast_pos
          (fun x hx => selectorTagPrefix_pos _ _ _ _ (List.getElem_mem hx)) h.1).symm ▸ hpos
      have hqt : 0 < selectorPaddedTag ct j := by
        exact_mod_cast (selectorPaddedTag_cast_pos
          (fun x hx => selectorTagPrefix_pos _ _ _ _ (List.getElem_mem hx)) h.2).symm ▸ hcpos
      exact hvalue i hi j hj hpt hqt
    · rw [abs_zero]
      exact le_trans (by decide : (0 : ℤ) ≤ 1) hone
  have hrun := selectorPackCatalogTagPrefixes_meets (d := d+1) rColumns cColumns rRows cRows
    rowTag colTag hStreams hpad hcompact hexpand hrowCode hmat hmap hpack hRowStream hColStream
    hrcap hccap hrcursor hccursor hccKeep hTagAxes hrword hcword hrs hcs hr hc ht hd hrc
    hrr hrcS hcrS hcc htr htc hdt hcap hvalue hsrc hsrcTags hw hone (by omega)
  refine (selectorPackAndLayOutOperand_rowMajor_meets value _ hentry hlayout hgenerate hstage
    hrow hcopy hpack ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc
    hWord hw hdepth _hcompactArgs hrun).mono le_rfl ?_
  rintro _ out ⟨hValues,mid,hCompact,hLayout⟩
  exact ⟨hValues,fun x hx1 hx2 hx3 hx4 hx5 hx6 ht hd =>
    (hLayout x ht hd).trans (hCompact x hx1 hx2 hx3 hx4 hx5 hx6)⟩

/-- Use copy totals and the exact hidden-label multiplicity to charge prepared tiles. -/
theorem selectorTensorPreparedCompressedWork_le_budget {ι : Type}
    (groups : Finset ι) (rows inner : ι → ℕ) (jobs i k j rank maxInner : ℕ)
    (a b W D Z B R J budget : ℝ)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hRank : 0 < rank)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) (hij : i*j ≤ rank)
    (hW : 0 ≤ W) (hrank : (rank : ℝ) ≤ (k : ℝ)^W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 1 ≤ D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hinner : ∀ g ∈ groups, 0 < inner g) (hmax : ∀ g ∈ groups, inner g ≤ maxInner)
    (hsize : ∀ g ∈ groups, (inner g : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^J)
    (baseCopies rowCopies hidden : ℕ) (hhidden : 0 < hidden)
    (hbaseCount : (∑ g ∈ groups, inner g)*hidden ≤ baseCopies)
    (hrowCount : (∑ g ∈ groups, rows g) ≤ rowCopies)
    (hbaseRate : (baseCopies : ℝ) ≤ D^B*(hidden : ℝ))
    (hrowRate : (rowCopies : ℝ) ≤ D^R)
    (hstartup : J+B+Z*(W-b-1) ≤ budget) (hread : J+R+Z*(W-b-a) ≤ budget) :
    let fuel := fun g => selectorTensorPreparedScalarWork i k j rank (Nat.log k (inner g)).succ
    let C := (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ : ℝ) *
      (k : ℝ)^W
    (∑ g ∈ groups,
      (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  have hbaseReal : (∑ g ∈ groups, (inner g : ℝ))*(hidden : ℝ) ≤ (baseCopies : ℝ) := by
    exact_mod_cast hbaseCount
  have hbase : (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B :=
    le_of_mul_le_mul_right (hbaseReal.trans hbaseRate) (by exact_mod_cast hhidden)
  have hrowsReal : (∑ g ∈ groups, (rows g : ℝ)) ≤ (rowCopies : ℝ) := by
    exact_mod_cast hrowCount
  exact selectorTensorPreparedGroupedWork_le_budget groups rows inner jobs i k j rank maxInner
    a b W D Z B R J budget hi hk hj hRank hik hkj hij hW hrank ha hb hD hs hr hinner hmax
    hsize hjobs hjobsUpper hbase (hrowsReal.trans hrowRate) hstartup hread

/-- A common polynomial inner-dimension cap lets any positive exponent
allowance absorb the depth-dependent preparation coefficient. -/
theorem selectorTensorPreparedCoeff_le_rpow (i k j rank : ℕ) (Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ : ℝ) ≤ C*D^δ := by
  let slope : ℝ := ((2*(i*k+k*j+rank)+1)+(94*i*k+60*i+105)+(94*k*j+60*k+105) : ℕ)
  let X := Z/(Real.log k*δ)+1
  have hkReal : (1 : ℝ) < k := by exact_mod_cast hk
  have hkLog : 0 < Real.log (k : ℝ) := Real.log_pos hkReal
  have hslope : 0 ≤ slope := by positivity
  refine ⟨slope*X+1512, by positivity, ?_⟩
  intro D inner hD hi hcap
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hpow : (k : ℝ)^(Nat.log k inner) ≤ D^Z :=
    (by exact_mod_cast Nat.pow_log_le_self k hi.ne' : (k : ℝ)^(Nat.log k inner) ≤ inner).trans hcap
  have hlog := Real.log_le_log (by positivity : 0 < (k : ℝ)^(Nat.log k inner)) hpow
  rw [Real.log_pow, Real.log_rpow hDpos] at hlog
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDpos δ)
  rw [Real.log_rpow hDpos] at hx
  have hscale : 1 ≤ D^δ := Real.one_le_rpow hD hδ.le
  have hdepth : ((Nat.log k inner).succ : ℝ) ≤ X*D^δ := by
    have hdiv : Real.log D ≤ D^δ/δ := (le_div_iff₀ hδ).2 (by linarith)
    have hlogD : (Nat.log k inner : ℝ) ≤ Z*Real.log D/Real.log k :=
      (le_div_iff₀ hkLog).2 hlog
    have hmono := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hZ) hkLog.le
    have hidentity : Z*(D^δ/δ)/Real.log k = (Z/(Real.log k*δ))*D^δ := by
      field_simp
    rw [hidentity] at hmono
    push_cast
    unfold X
    rw [add_mul,one_mul]
    exact add_le_add (hlogD.trans hmono) hscale
  have hrewrite : (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k inner).succ : ℝ) =
      slope*((Nat.log k inner).succ : ℝ)+1512 := by
    unfold selectorTensorPreparedScalarCoeff slope
    push_cast
    ring
  rw [hrewrite, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hdepth hslope)
    (by simpa using mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 1512 by norm_num))

/-- Absorb the common tensor-depth coefficient into the exponent budget. -/
theorem selectorTensorPreparedGroupedWork_le_withSlack {ι : Type}
    (groups : Finset ι) (rows inner : ι → ℕ) (jobs i k j rank maxInner : ℕ)
    (a b W Z δ : ℝ)
    (hi : 0 < i) (hk : 1 < k) (hj : 0 < j) (hRank : 0 < rank)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) (hij : i*j ≤ rank)
    (hW : 0 ≤ W) (hrank : (rank : ℝ) ≤ (k : ℝ)^W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D B R J budget : ℝ), 1 ≤ D →
      (∀ g ∈ groups, 0 < inner g) → (∀ g ∈ groups, inner g ≤ maxInner) →
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^J →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R →
      J+B+Z*(W-b-1) ≤ budget → J+R+Z*(W-b-a) ≤ budget →
      let fuel := fun g => selectorTensorPreparedScalarWork i k j rank (Nat.log k (inner g)).succ
      (∑ g ∈ groups,
        (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
        C*D^(budget+δ) := by
  obtain ⟨C,hC,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow i k j rank Z δ hk hZ hδ
  refine ⟨16*C*(k : ℝ)^W, by positivity, ?_⟩
  intro D B R J budget hD hinner hmax hmaxPos hcap hjobs hjobsUpper hbases hrequests hstartup hread
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hsize (g : ι) (hg : g ∈ groups) : (inner g : ℝ) ≤ D^Z :=
    (by exact_mod_cast hmax g hg : (inner g : ℝ) ≤ maxInner).trans hcap
  have hgroup := selectorTensorPreparedGroupedWork_le_budget groups rows inner jobs i k j rank
    maxInner a b W D Z B R J budget hi (zero_lt_one.trans hk) hj hRank hik hkj hij hW hrank
    ha hb hD hs hr hinner hmax hsize hjobs hjobsUpper hbases hrequests hstartup hread
  dsimp only at hgroup ⊢
  refine hgroup.trans ?_
  calc
    _ ≤ 16*(C*D^δ*(k : ℝ)^W)*D^budget := by
      gcongr
      exact hCoeff D maxInner hD hmaxPos hcap
    _ = _ := by rw [Real.rpow_add hDpos]; ring

open Classical in
/-- Apply the prepared tile rate to coefficient-partitioned owner groups.
The coefficient exponent is charged to startup; the read side uses the
unpartitioned route cap for each request. -/
theorem selectorCoefficientPreparedWork_le_budget {G : Type} {Q : Type*}
    (owners : Finset G) (requests : Finset Q) (q : ℕ)
    (active : Finset (G × Fin q)) (coeff : Q → Fin q)
    (size : G → ℕ) (routes : Q → G → Prop) (routeCap : ℕ)
    (jobs i k j rank maxInner : ℕ) (a b W D Z B R J E budget : ℝ)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hRank : 0 < rank)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) (hij : i*j ≤ rank)
    (hW : 0 ≤ W) (hrank : (rank : ℝ) ≤ (k : ℝ)^W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 1 ≤ D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hactive : active ⊆ owners ×ˢ Finset.univ)
    (hrows : ∀ request ∈ requests, (owners.filter (routes request)).card ≤ routeCap)
    (hinner : ∀ g ∈ owners, 0 < size g)
    (hmax : ∀ g ∈ owners, size g ≤ maxInner)
    (hsize : (maxInner : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^J)
    (hbase : (∑ g ∈ owners, (size g : ℝ)) ≤ D^B)
    (hcoeff : (q : ℝ) ≤ D^E)
    (hrequest : (requests.card : ℝ)*routeCap ≤ D^R)
    (hstartup : J+(E+B)+Z*(W-b-1) ≤ budget) (hread : J+R+Z*(W-b-a) ≤ budget) :
    let rows := fun group : G × Fin q =>
      (requests.filter (fun request => routes request group.1 ∧ coeff request = group.2)).card
    let inner := fun group : G × Fin q => size group.1
    let fuel := fun group => selectorTensorPreparedScalarWork i k j rank (Nat.log k (inner group)).succ
    let C := (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ : ℝ) *
      (k : ℝ)^W
    (∑ g ∈ active,
      (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  intro rows inner fuel C
  have howner {g : G × Fin q} (hg : g ∈ active) : g.1 ∈ owners :=
    (Finset.mem_product.mp (hactive hg)).1
  obtain ⟨hbaseCount,hrowCount⟩ :=
    selectorCoefficientGroupCounts owners requests q active coeff size routes routeCap hactive hrows
  have hbReal : (∑ g ∈ active, (inner g : ℝ)) ≤ (q : ℝ)*(∑ g ∈ owners, (size g : ℝ)) := by
    dsimp only [inner]
    exact_mod_cast hbaseCount
  have hrReal : (∑ g ∈ active, (rows g : ℝ)) ≤ (requests.card : ℝ)*routeCap := by
    dsimp only [rows]
    exact_mod_cast hrowCount
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hbTotal : (∑ g ∈ active, (inner g : ℝ)) ≤ D^(E+B) := by
    rw [Real.rpow_add hDpos]
    exact hbReal.trans (mul_le_mul hcoeff hbase (by positivity) (by positivity))
  exact selectorTensorPreparedGroupedWork_le_budget active rows inner jobs i k j rank maxInner
    a b W D Z (E+B) R J budget hi hk hj hRank hik hkj hij hW hrank ha hb hD hs hr
    (fun g hg => hinner g.1 (howner hg)) (fun g hg => hmax g.1 (howner hg))
    (fun g hg => (by exact_mod_cast hmax g.1 (howner hg) : (inner g : ℝ) ≤ maxInner).trans hsize)
    hjobs hjobsUpper hbTotal (hrReal.trans hrequest) hstartup hread

open Classical in
/-- Apply the prepared tile ledger directly to the local block capacities. -/
theorem selectorCartesianPreparedWork_le {J : Type} {Q : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type} [∀ j, DecidableEq (G j)]
    (localGroups : ∀ j, Finset (G j)) (requests : Finset Q) (q : ℕ)
    (active : Finset ((∀ j, G j) × Fin q)) (coeff : Q → Fin q)
    (size : ∀ j, G j → ℕ) (routes : Q → (∀ j, G j) → Prop)
    (localRoutes : Q → ∀ j, G j → Prop) (pointwise total routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hsize : ∀ j g, g ∈ localGroups j → 0 < size j g ∧ size j g ≤ pointwise j)
    (htotal : ∀ j, (∑ g ∈ localGroups j, size j g) ≤ total j)
    (hroute : ∀ r ∈ requests, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ requests, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j)
    (D coeffRate requestRate : ℝ) (Z B R : J → ℝ) (hD : 1 ≤ D)
    (hpointwise : ∀ j, (pointwise j : ℝ) ≤ D^(Z j))
    (htotalRate : ∀ j, (total j : ℝ) ≤ D^(B j))
    (hrouteRate : ∀ j, (routeCap j : ℝ) ≤ D^(R j))
    (hcoeff : (q : ℝ) ≤ D^coeffRate) (hrequests : (requests.card : ℝ) ≤ D^requestRate)
    (jobs i k j rank : ℕ) (a b W jobRate budget : ℝ)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hRank : 0 < rank)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) (hij : i*j ≤ rank)
    (hW : 0 ≤ W) (hrank : (rank : ℝ) ≤ (k : ℝ)^W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hjobs : D^((∑ t, Z t)*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^jobRate)
    (hstartup : jobRate+(coeffRate+∑ t, B t)+(∑ t, Z t)*(W-b-1) ≤ budget)
    (hread : jobRate+(requestRate+∑ t, R t)+(∑ t, Z t)*(W-b-a) ≤ budget) :
    let inner := fun group : (∀ t, G t) × Fin q => ∏ t, size t (group.1 t)
    let rows := fun group : (∀ t, G t) × Fin q =>
      (requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)).card
    let fuel := fun group => selectorTensorPreparedScalarWork i k j rank (Nat.log k (inner group)).succ
    let C := (selectorTensorPreparedScalarCoeff i k j rank
      (Nat.log k (∏ t, pointwise t)).succ : ℝ)*(k : ℝ)^W
    (∑ g ∈ active,
      (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  intro inner rows fuel C
  obtain ⟨hgroups,hbases,hreads⟩ := selectorCartesianCoefficientRates localGroups requests q
    active coeff size routes localRoutes pointwise total routeCap hactive hsize htotal hroute hcap
    D coeffRate requestRate Z B R (zero_lt_one.trans_le hD) hpointwise htotalRate
    hrouteRate hcoeff hrequests
  obtain ⟨hfinite,_,_⟩ := selectorCartesianCoefficientCounts localGroups requests q active coeff
    size routes localRoutes pointwise total routeCap hactive hsize htotal hroute hcap
  exact selectorTensorPreparedGroupedWork_le_budget active rows inner jobs i k j rank
    (∏ t, pointwise t) a b W D (∑ t, Z t) (coeffRate+∑ t, B t) (requestRate+∑ t, R t)
    jobRate budget hi hk hj hRank hik hkj hij hW hrank ha hb hD hs hr
    (fun g hg => (hgroups g hg).1) (fun g hg => (hfinite g hg).2) (fun g hg => (hgroups g hg).2)
    hjobs hjobsUpper hbases hreads hstartup hread

/-- Exact upper charge used by the executable arena metadata generator. -/
def selectorArenaRuntimeMetadataFuel (depth : ℕ) : ℕ :=
  3*selectorArenaShapeTime depth+selectorArenaMetadataTime+460

/-- The descriptor and its scratch geometry add only a linear depth
coefficient to the same tensor-rank budget. -/
theorem selectorArenaRuntimeMetadataFuel_le {rank : ℕ} (hrank : 0 < rank) (depth : ℕ) :
    selectorArenaRuntimeMetadataFuel depth ≤ selectorArenaRuntimeMetadataFuel depth*rank^depth := by
  simpa using Nat.mul_le_mul_left (selectorArenaRuntimeMetadataFuel depth)
    (Nat.succ_le_of_lt (pow_pos hrank depth))

/-- Charge arena generation, operand preparation, and all three runtime transforms together. -/
theorem selectorArenaPreparedMachineFuel_logRate {w i k j r inner : ℕ}
    (cL : SelectorGeneratorConfig w r (i*k)) (cR : SelectorGeneratorConfig w r (k*j))
    (cO : SelectorGeneratorConfig w (i*j) r)
    (left : Fin r → Fin (i*k) → ℤ) (right : Fin r → Fin (k*j) → ℤ)
    (output : Fin (i*j) → Fin r → ℤ)
    (lBase lInput lStride rBase rInput rStride oBase oInput oStride extra extraRate : ℕ)
    (W : ℝ)
    (hL : cL.depth = (Nat.log k inner).succ) (hR : cR.depth = cL.depth) (hO : cO.depth = cL.depth)
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j)
    (hinner : 0 < inner) (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hr : 0 < r) (hw : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hextra : extra ≤ extraRate * r^cL.depth) :
    let n := cL.depth
    let lCost := cL.generatorFuel left lBase lInput lStride +
      26*SelectorGeneratorConfig.recordCount r (i*k) n+5
    let rCost := cR.generatorFuel right rBase rInput rStride +
      26*SelectorGeneratorConfig.recordCount r (k*j) n+5
    let oCost := cO.generatorFuel output oBase oInput oStride +
      26*SelectorGeneratorConfig.recordCount (i*j) r n+5
    let prep := selectorTensorMapGenerateTime i k n + selectorTensorMapGenerateTime k j n +
      (565*(i^n*k^n)+565*(k^n*j^n)+280)
    let prepRate := n*(94*i*k+60*i+105)+n*(94*k*j+60*k+105)+1510
    ((lCost+rCost+oCost+((extra+selectorArenaRuntimeMetadataFuel n)+prep) : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient i k j r n+((extraRate+selectorArenaRuntimeMetadataFuel n)+prepRate) : ℕ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  have hExtra : extra+selectorArenaRuntimeMetadataFuel cL.depth ≤
      (extraRate+selectorArenaRuntimeMetadataFuel cL.depth)*r^cL.depth := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hextra (selectorArenaRuntimeMetadataFuel_le hr cL.depth)
  exact selectorPreparedBilinearMachineFuel_logRate cL cR cO left right output
    lBase lInput lStride rBase rInput rStride oBase oInput oStride _ _ W
    hL hR hO hi hk hj hinner hik hkj hij hr hw hrank hExtra

/-- Coefficient of the prepared machine rate, with the pointwise/decoding
coefficient supplied separately. -/
def selectorArenaPreparedMachineCoeff (i k j rank extra depth : ℕ) : ℕ :=
  selectorBilinearMachineCoefficient i k j rank depth +
    ((extra+selectorArenaRuntimeMetadataFuel depth) +
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510))

theorem selectorArenaPreparedMachineCoeff_mono (i k j rank extra : ℕ) :
    Monotone (selectorArenaPreparedMachineCoeff i k j rank extra) := by
  intro depth depth' hd
  unfold selectorArenaPreparedMachineCoeff selectorBilinearMachineCoefficient
    SelectorGeneratorConfig.machineCoefficient selectorArenaRuntimeMetadataFuel selectorArenaShapeTime
  gcongr

/-- Close both grouped schedule charges for the actual preparation and
three-transform machine coefficient. -/
theorem selectorArenaPreparedGroupedFuel_le_budget {ι : Type}
    (groups : Finset ι) (rows inner fuel : ι → ℕ)
    (jobs i k j rank extra maxInner : ℕ) (a b W D Z B R J budget : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 1 ≤ D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hinner : ∀ g ∈ groups, 0 < inner g) (hmax : ∀ g ∈ groups, inner g ≤ maxInner)
    (hsize : ∀ g ∈ groups, (inner g : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^J)
    (hbases : (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B)
    (hrequests : (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R)
    (hstartup : J+B+Z*(W-b-1) ≤ budget) (hread : J+R+Z*(W-b-a) ≤ budget)
    (hFuel : ∀ g ∈ groups, (fuel g : ℝ) ≤
      (selectorArenaPreparedMachineCoeff i k j rank extra (Nat.log k (inner g)).succ : ℝ) *
        (k : ℝ)^W * (inner g : ℝ)^W) :
    let C := (selectorArenaPreparedMachineCoeff i k j rank extra (Nat.log k maxInner).succ : ℝ) *
      (k : ℝ)^W
    (∑ g ∈ groups,
      (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  dsimp only
  refine selectorGroupedTileWork_le_budget groups rows inner fuel jobs a b W _ D Z B R J budget
    ha hb (by positivity) hD hs hr hinner hsize hjobs hjobsUpper ?_ hbases hrequests hstartup hread
  intro g hg
  have hDepth : (Nat.log k (inner g)).succ ≤ (Nat.log k maxInner).succ :=
    Nat.succ_le_succ (Nat.log_mono_right (hmax g hg))
  have hCoeff := selectorArenaPreparedMachineCoeff_mono i k j rank extra hDepth
  exact (hFuel g hg).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCoeff) (by positivity))
      (by positivity)

/-- All parts of the executable machine coefficient are affine in depth.
Its value at depth one bounds both the slope and the constant term. -/
theorem selectorArenaPreparedMachineCoeff_le_depth (i k j rank extra depth : ℕ) :
    selectorArenaPreparedMachineCoeff i k j rank extra depth ≤
      selectorArenaPreparedMachineCoeff i k j rank extra 1*(depth+1) := by
  let F := selectorArenaPreparedMachineCoeff i k j rank extra
  have hAffine : F depth+F 0*depth = F 1*depth+F 0 := by
    unfold F selectorArenaPreparedMachineCoeff selectorBilinearMachineCoefficient
      SelectorGeneratorConfig.machineCoefficient selectorArenaRuntimeMetadataFuel selectorArenaShapeTime
    ring
  have h0 : F 0 ≤ F 1 := selectorArenaPreparedMachineCoeff_mono i k j rank extra (by decide)
  change F depth ≤ F 1*(depth+1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The whole machine coefficient, including descriptor generation, can
use any positive exponent allowance under the polynomial inner-size cap. -/
theorem selectorArenaPreparedMachineCoeff_le_rpow (i k j rank extra : ℕ) (Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (selectorArenaPreparedMachineCoeff i k j rank extra (Nat.log k maxInner).succ : ℝ) ≤ C*D^δ := by
  obtain ⟨C,hC,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow i k j rank Z δ hk hZ hδ
  let K := selectorArenaPreparedMachineCoeff i k j rank extra 1
  refine ⟨(K : ℝ)*C, mul_nonneg (Nat.cast_nonneg K) hC, ?_⟩
  intro D inner hD hInner hCap
  let depth := (Nat.log k inner).succ
  have hSize : depth+1 ≤ selectorTensorPreparedScalarCoeff i k j rank depth := by
    unfold selectorTensorPreparedScalarCoeff
    have h := Nat.mul_le_mul_right depth (show 1 ≤ 2*(i*k+k*j+rank)+1 by omega)
    simp only [one_mul] at h
    omega
  have hMachine : selectorArenaPreparedMachineCoeff i k j rank extra depth ≤
      K*selectorTensorPreparedScalarCoeff i k j rank depth :=
    (selectorArenaPreparedMachineCoeff_le_depth i k j rank extra depth).trans
      (Nat.mul_le_mul_left K hSize)
  calc
    _ ≤ (K : ℝ)*(selectorTensorPreparedScalarCoeff i k j rank depth : ℝ) := by
      exact_mod_cast hMachine
    _ ≤ (K : ℝ)*(C*D^δ) := mul_le_mul_of_nonneg_left (hCoeff D inner hD hInner hCap) (Nat.cast_nonneg K)
    _ = _ := (mul_assoc _ _ _).symm

/-- The full grouped machine charge satisfies a fixed-coefficient power
bound once the logarithmic tensor depth is assigned its allowance. -/
theorem selectorArenaPreparedGroupedFuel_le_withSlack {ι : Type}
    (groups : Finset ι) (rows inner fuel : ι → ℕ) (jobs i k j rank extra maxInner : ℕ)
    (a b W Z δ : ℝ) (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hinner : ∀ g ∈ groups, 0 < inner g) (hmax : ∀ g ∈ groups, inner g ≤ maxInner)
    (hmaxPos : 0 < maxInner)
    (hFuel : ∀ g ∈ groups, (fuel g : ℝ) ≤
      (selectorArenaPreparedMachineCoeff i k j rank extra (Nat.log k (inner g)).succ : ℝ) *
        (k : ℝ)^W * (inner g : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D B R J budget : ℝ), 1 ≤ D →
      (maxInner : ℝ) ≤ D^Z →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^J →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R →
      J+B+Z*(W-b-1) ≤ budget → J+R+Z*(W-b-a) ≤ budget →
      (∑ g ∈ groups,
        (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ)) ≤
        C*D^(budget+δ) := by
  obtain ⟨C,hC,hCoeff⟩ := selectorArenaPreparedMachineCoeff_le_rpow i k j rank extra Z δ hk hZ hδ
  refine ⟨16*C*(k : ℝ)^W, by positivity, ?_⟩
  intro D B R J budget hD hcap hjobs hjobsUpper hbases hrequests hstartup hread
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hsize (g : ι) (hg : g ∈ groups) : (inner g : ℝ) ≤ D^Z :=
    (by exact_mod_cast hmax g hg : (inner g : ℝ) ≤ maxInner).trans hcap
  have hgroup := selectorArenaPreparedGroupedFuel_le_budget groups rows inner fuel jobs i k j rank
    extra maxInner a b W D Z B R J budget ha hb hD hs hr hinner hmax hsize hjobs hjobsUpper
    hbases hrequests hstartup hread hFuel
  dsimp only at hgroup
  refine hgroup.trans ?_
  calc
    _ ≤ 16*(C*D^δ*(k : ℝ)^W)*D^budget := by
      gcongr
      exact hCoeff D maxInner hD hmaxPos hcap
    _ = _ := by rw [Real.rpow_add hDpos]; ring

end APSPResearch

end

/-! ### merged from `SelectorHighProductFuel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

namespace SelectorTileScheduledJob

variable {w : ℕ}

/-- Exact preparation allowance in the arena-job theorem. -/
def descriptorFuel (J : SelectorTileScheduledJob w) : ℕ :=
  3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
    selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
    selectorJobDispatchRowTime+selectorJobScatterTime+640

/-- Includes descriptor preparation, the two packed input operands, and the
actual runtime-dispatch charge. The caller records operand costs separately. -/
def productFuel (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ) : ℕ :=
  J.descriptorFuel+leftFuel+rightFuel+selectorBatchDispatchCharge J.b.count J.fuel

theorem productFuel_nonempty (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (h : 0 < J.b.count) :
    J.productFuel leftFuel rightFuel =
      J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+
        (16*J.d.bits+52)*J.b.count+101 := by
  simp only [productFuel,selectorBatchDispatchCharge,if_neg (Nat.ne_of_gt h),fuel]
  ring

theorem productFuel_le (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ) :
    J.productFuel leftFuel rightFuel ≤
      J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+
        (16*J.d.bits+52)*J.b.count+101 := by
  by_cases h : 0 < J.b.count
  · exact (J.productFuel_nonempty leftFuel rightFuel h).le
  · have hz : J.b.count = 0 := by omega
    simp only [productFuel, hz, selectorBatchDispatchCharge, ite_true, Nat.mul_zero, Nat.add_zero]
    omega

end SelectorTileScheduledJob

/-- A finite-formula coefficient that includes the fixed descriptor cells
and a depth-linear per-request quotient allowance. -/
def selectorHighProductExtra (i k j rank bitSlope : ℕ) : ℕ :=
  600+9*(rank*(i*k)+rank*(k*j)+(i*j)*rank)+
    selectorJobDispatchRowTime+selectorJobScatterTime+16*bitSlope+52

set_option maxRecDepth 4096 in
private theorem productFuel_corePlus_logRate {w inner : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel bitSlope extraReads : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank) (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hRead : extraReads ≤ (16*bitSlope*J.p.depth+16*bitSlope+52)*J.p.rank^J.p.depth)
    (hPackL : leftFuel ≤ selectorTensorMapGenerateTime J.p.rows J.p.inner J.p.depth+
      565*(J.p.rows^J.p.depth*J.p.inner^J.p.depth)+140)
    (hPackR : rightFuel ≤ selectorTensorMapGenerateTime J.p.inner J.p.cols J.p.depth+
      565*(J.p.inner^J.p.depth*J.p.cols^J.p.depth)+140) :
    ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+extraReads+101 : ℕ) : ℝ) ≤
      (46+16*(bitSlope : ℝ))*
      (selectorArenaPreparedMachineCoeff J.p.rows J.p.inner J.p.cols J.p.rank
        (selectorHighProductExtra J.p.rows J.p.inner J.p.cols J.p.rank bitSlope) J.p.depth : ℝ) *
        (J.p.inner : ℝ)^W * (inner : ℝ)^W := by
  let p := J.p
  let n := p.depth
  let K := selectorHighProductExtra p.rows p.inner p.cols p.rank bitSlope
  let C := selectorArenaPreparedMachineCoeff p.rows p.inner p.cols p.rank K n
  let V := (p.inner : ℝ)^W*(inner : ℝ)^W
  let prep := n*(94*p.rows*p.inner+60*p.rows+105)+n*(94*p.inner*p.cols+60*p.inner+105)+1510
  let X := 9*(p.rank*(p.rows*p.inner)+p.rank*(p.inner*p.cols)+(p.rows*p.cols)*p.rank)+2+
    selectorJobDispatchRowTime+selectorJobScatterTime+180
  have hlen : (p.coefficientWords J.F).length =
      p.rank*(p.rows*p.inner)+p.rank*(p.inner*p.cols)+(p.rows*p.cols)*p.rank := by
    simp [SelectorTileArena.coefficientWords, SelectorTileArena.leftWidth,
      SelectorTileArena.rightWidth, SelectorTileArena.outWidth, Nat.add_assoc]
  have hc := selectorArenaInstallCoefficientsTime_le (p.coefficientWords J.F)
  rw [hlen] at hc
  have hPrepare : J.descriptorFuel ≤ selectorArenaRuntimeMetadataFuel n+X := by
    change 3*selectorArenaShapeTime n+selectorArenaMetadataTime+
      selectorArenaInstallCoefficientsTime (p.coefficientWords J.F)+
      selectorJobDispatchRowTime+selectorJobScatterTime+640 ≤ _
    unfold selectorArenaRuntimeMetadataFuel X
    omega
  have hpack : leftFuel+rightFuel ≤ prep*p.rank^n :=
    selectorPackBothAndLayOut_fuel_le J.h.rows J.h.inner J.h.cols hLeft hRight hPackL hPackR
  have hRankPow : 1 ≤ p.rank^n := Nat.succ_le_of_lt (pow_pos J.h.rank n)
  have hp : p.inner^n ≤ p.inner*inner := by
    change p.inner^p.depth ≤ _
    rw [hDepth,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hInner.ne')
  have hRankV : ((p.rank^n : ℕ) : ℝ) ≤ V := by
    push_cast
    exact alignedRankPower_le_rate p.inner p.rank n inner W hW (by positivity) hRank (by exact_mod_cast hp)
  have hcore := p.runtimeBatchScatterFuel_logRate J.h J.F W 0 0 hDepth hInner
    hLeft hRight hOut J.h.rank hW hRank
  simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_add, Nat.cast_ofNat,
    add_zero, add_le_add_iff_right] at hcore
  convert_to ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+extraReads+101 : ℕ) : ℝ) ≤
    ((46+16*bitSlope)*C : ℕ)*V using 1
  · push_cast
    change _ = _ * ((J.p.inner : ℝ)^W*(inner : ℝ)^W)
    ring
  let Y := 16*bitSlope*n+16*bitSlope+52
  have hextra : J.descriptorFuel+leftFuel+rightFuel+extraReads+101 ≤
      (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101)*p.rank^n := by
    have hm : J.descriptorFuel ≤ (selectorArenaRuntimeMetadataFuel n+X)*p.rank^n :=
      hPrepare.trans (by simpa using Nat.mul_le_mul_left _ hRankPow)
    have h101 : 101 ≤ 101*p.rank^n := by simpa using Nat.mul_le_mul_left 101 hRankPow
    calc
      _ = J.descriptorFuel+(leftFuel+rightFuel)+extraReads+101 := by ring
      _ ≤ (selectorArenaRuntimeMetadataFuel n+X)*p.rank^n+prep*p.rank^n+Y*p.rank^n+101*p.rank^n :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm hpack) hRead) h101
      _ = _ := by ring
  have hCge : n ≤ C := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ 94*p.rows*p.inner+60*p.rows+105 by omega)
    simp only [Nat.mul_one] at h
    unfold C selectorArenaPreparedMachineCoeff
    omega
  have hCmul := Nat.mul_le_mul_left (45+16*bitSlope) hCge
  have hsum : selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232+
      (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101) ≤ (46+16*bitSlope)*C := by
    have e : selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232+
        (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101)+85 =
        C+(45+16*bitSlope)*n := by
      unfold C selectorArenaPreparedMachineCoeff K selectorHighProductExtra X prep Y
      ring
    have h := Nat.add_le_add_left hCmul C
    calc
      _ ≤ C+(45+16*bitSlope)*n := by omega
      _ ≤ C+(45+16*bitSlope)*C := h
      _ = _ := by ring
  calc
    _ = (p.runtimeCoreFuel J.h J.F : ℝ)+
        ((J.descriptorFuel+leftFuel+rightFuel+extraReads+101 : ℕ) : ℝ) := by
      push_cast
      change _ = (J.p.runtimeCoreFuel J.h J.F : ℝ)+_
      ring
    _ ≤ (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232 : ℕ)*V+
        (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101 : ℕ)*V := by
      apply add_le_add
      · simpa only [V, n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcore
      · refine (Nat.cast_le.mpr hextra).trans ?_
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hRankV (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum) (by unfold V; positivity)

/-- The real tile job, with materialization, signed division and scatter,
has the tensor rank rate when its reads and quotient width fit the tile. -/
theorem SelectorTileScheduledJob.productFuel_logRate {w inner : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel bitSlope : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank) (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hBits : J.d.bits ≤ bitSlope*(J.p.depth+1))
    (hCount : J.b.count ≤ J.p.rank^J.p.depth)
    (hPackL : leftFuel ≤ selectorTensorMapGenerateTime J.p.rows J.p.inner J.p.depth+
      565*(J.p.rows^J.p.depth*J.p.inner^J.p.depth)+140)
    (hPackR : rightFuel ≤ selectorTensorMapGenerateTime J.p.inner J.p.cols J.p.depth+
      565*(J.p.inner^J.p.depth*J.p.cols^J.p.depth)+140) :
    (J.productFuel leftFuel rightFuel : ℝ) ≤
      (46+16*(bitSlope : ℝ))*
      (selectorArenaPreparedMachineCoeff J.p.rows J.p.inner J.p.cols J.p.rank
        (selectorHighProductExtra J.p.rows J.p.inner J.p.cols J.p.rank bitSlope) J.p.depth : ℝ) *
        (J.p.inner : ℝ)^W * (inner : ℝ)^W := by
  have hRead : (16*J.d.bits+52)*J.b.count ≤
      (16*bitSlope*J.p.depth+16*bitSlope+52)*J.p.rank^J.p.depth := by
    refine Nat.mul_le_mul ?_ hCount
    rw [show 16*bitSlope*J.p.depth+16*bitSlope+52 = 16*(bitSlope*(J.p.depth+1))+52 by ring]
    gcongr
  exact (Nat.cast_le.mpr (J.productFuel_le leftFuel rightFuel)).trans
    (productFuel_corePlus_logRate J leftFuel rightFuel bitSlope _ W hDepth hInner hLeft
      hRight hOut hW hRank hRead hPackL hPackR)

/-- The rank-powered portion has no premise about the quotient width or
whether several routed rows share an output location. -/
theorem SelectorTileScheduledJob.productCoreFuel_logRate {w inner : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank) (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hPackL : leftFuel ≤ selectorTensorMapGenerateTime J.p.rows J.p.inner J.p.depth+
      565*(J.p.rows^J.p.depth*J.p.inner^J.p.depth)+140)
    (hPackR : rightFuel ≤ selectorTensorMapGenerateTime J.p.inner J.p.cols J.p.depth+
      565*(J.p.inner^J.p.depth*J.p.cols^J.p.depth)+140) :
    ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ) ≤
      46*(selectorArenaPreparedMachineCoeff J.p.rows J.p.inner J.p.cols J.p.rank
        (selectorHighProductExtra J.p.rows J.p.inner J.p.cols J.p.rank 0) J.p.depth : ℝ) *
        (J.p.inner : ℝ)^W * (inner : ℝ)^W := by
  simpa only [Nat.cast_zero, mul_zero, add_zero, Nat.add_zero] using
    (productFuel_corePlus_logRate J leftFuel rightFuel 0 0 W hDepth hInner hLeft hRight hOut
      hW hRank (Nat.zero_le _) hPackL hPackR)

/-- If the physical request list is injective into the tile outputs, its
quotient and gather work can be charged to the tile's padded rank power. -/
theorem SelectorTileScheduledJob.count_le_rankPower_of_injective {w : ℕ}
    (J : SelectorTileScheduledJob w) (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hDistinct : Function.Injective (fun a : Fin J.b.count =>
      (J.rows a.val,J.cols a.val))) :
    J.b.count ≤ J.p.rank^J.p.depth := by
  have hc := Fintype.card_le_of_injective _ hDistinct
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, ← mul_pow] at hc
  exact hc.trans (Nat.pow_le_pow_left hOut _)

/-- Enumerate the actual jobs by group and rectangular tile. Provided the
tile count and contribution inventories certify this enumeration, its
descriptor, operands, transforms, exact division and scatter are paid
by two separate power-law charges. -/
theorem selectorHighProductGroupedFuel_le {w : ℕ} {G : Type} {T : Type*}
    (i k j rank bitSlope : ℕ) (a b W Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (groups : Finset G) (tiles : G → Finset T)
      (rows inner : G → ℕ) (jobs maxInner : ℕ) (D B R U : ℝ),
      1 ≤ D → 0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (∀ g ∈ groups, 0 < inner g ∧ inner g ≤ maxInner) →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^U →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R →
      (∀ g ∈ groups, (tiles g).card ≤
        (rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)) →
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        J.d.bits ≤ bitSlope*(J.p.depth+1) ∧
        Function.Injective (fun a : Fin J.b.count => (J.rows a.val,J.cols a.val)) ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, ((job g t).productFuel (leftFuel g t) (rightFuel g t) : ℝ)) ≤
        C*(D^(U+B+Z*(W-b-1)+δ)+D^(U+R+Z*(W-b-a)+δ)) := by
  let K := selectorHighProductExtra i k j rank bitSlope
  obtain ⟨A,hA,hCoeff⟩ := selectorArenaPreparedMachineCoeff_le_rpow i k j rank K Z δ hk hZ hδ
  let F := (46+16*(bitSlope : ℝ))*A*(k : ℝ)^W
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨8*F,by positivity,?_⟩
  intro groups tiles rows inner jobs maxInner D B R U hD hmaxPos hmaxCap hInner
    hjobs hJobsUpper hBases hRequests hTiles job leftFuel rightFuel hJob
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let fuel (g : G) : ℕ := ⌊F*D^δ*(inner g : ℝ)^W⌋₊
  have hRealF (g : G) : 0 ≤ F*D^δ*(inner g : ℝ)^W := by positivity
  have hFuel (g : G) : (fuel g : ℝ) ≤ (F*D^δ)*(inner g : ℝ)^W :=
    Nat.floor_le (hRealF g)
  have hSize (g : G) (hg : g ∈ groups) : (inner g : ℝ) ≤ D^Z :=
    (by exact_mod_cast (hInner g hg).2 : (inner g : ℝ) ≤ maxInner).trans hmaxCap
  have hCap (g : G) (hg : g ∈ groups) (t : T) (ht : t ∈ tiles g) :
      (job g t).productFuel (leftFuel g t) (rightFuel g t) ≤ fuel g := by
    let J := job g t
    obtain ⟨hi,hk',hj,hRank',hDepth,hBits,hDistinct,hPackL,hPackR⟩ := hJob g hg t ht
    change J.p.rows = i at hi
    change J.p.inner = k at hk'
    change J.p.cols = j at hj
    change J.p.rank = rank at hRank'
    change J.p.depth = (Nat.log k (inner g)).succ at hDepth
    have hLeft' : J.p.rows*J.p.inner ≤ J.p.rank := by simpa only [hi,hk',hRank'] using hLeft
    have hRight' : J.p.inner*J.p.cols ≤ J.p.rank := by simpa only [hk',hj,hRank'] using hRight
    have hOut' : J.p.rows*J.p.cols ≤ J.p.rank := by simpa only [hi,hj,hRank'] using hOut
    have hRankRate : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W := by simpa only [hRank',hk'] using hRank
    have hBound := J.productFuel_logRate (leftFuel g t) (rightFuel g t) bitSlope W
      (by simpa only [hk'] using hDepth) (hInner g hg).1 hLeft' hRight' hOut' hW hRankRate
      hBits (J.count_le_rankPower_of_injective hOut' hDistinct)
      (by simpa only [hi,hk'] using hPackL) (by simpa only [hk',hj] using hPackR)
    rw [hi,hk',hj,hRank',hDepth] at hBound
    have hMono := selectorArenaPreparedMachineCoeff_mono i k j rank K
      (Nat.succ_le_succ (Nat.log_mono_right (b := k) (hInner g hg).2))
    have hOne := hCoeff D maxInner hD hmaxPos hmaxCap
    have hRate : (J.productFuel (leftFuel g t) (rightFuel g t) : ℝ) ≤
        F*D^δ*(inner g : ℝ)^W := calc
      _ ≤ _ := hBound
      _ ≤ (46+16*(bitSlope : ℝ))*(A*D^δ)*(k : ℝ)^W*(inner g : ℝ)^W := by
        gcongr
        exact (Nat.cast_le.mpr hMono).trans hOne
      _ = _ := by unfold F; ring
    exact (Nat.le_floor_iff (hRealF g)).mpr hRate
  have hsum : (∑ g ∈ groups, ∑ t ∈ tiles g, ((job g t).productFuel (leftFuel g t) (rightFuel g t) : ℝ)) ≤
      ∑ g ∈ groups, (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*
        (jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro g hg
    calc
      _ ≤ ∑ _t ∈ tiles g, (fuel g : ℝ) :=
        Finset.sum_le_sum fun t ht => by exact_mod_cast hCap g hg t ht
      _ = ((tiles g).card : ℝ)*(fuel g : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (fuel g) (hTiles g hg)
  have hwork := selectorGroupedTileWork_le_schedule groups rows inner fuel jobs a b W
    (F*D^δ) D Z B R ha hb (by positivity) hDpos hs hr
    (fun g hg => (hInner g hg).1) hSize hjobs (fun g _ => hFuel g) hBases hRequests
  calc
    _ ≤ _ := hsum.trans hwork
    _ ≤ 8*(F*D^δ)*D^U*(D^(B+Z*(W-b-1))+D^(R+Z*(W-b-a))) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hDpos (U+B+Z*(W-b-1)) δ,
        Real.rpow_add hDpos (U+R+Z*(W-b-a)) δ]
      rw [show U+B+Z*(W-b-1) = U+(B+Z*(W-b-1)) by ring,
        show U+R+Z*(W-b-a) = U+(R+Z*(W-b-a)) by ring]
      rw [Real.rpow_add hDpos U,Real.rpow_add hDpos U]
      ring

end APSPResearch

end

/-! ### merged from `SelectorLightJobPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The runtime call uses the fixed ABI projection from the current
preparation frame. The result of each of the first two calls is discarded. -/
def selectorLightJobPipelineBody (pMeta pLeft pRight discard : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : Stmt :=
  .call pMeta (metaArgs.map v) discard ;;
  .call pLeft (leftArgs.map v) discard ;;
  .call pRight (rightArgs.map v) 0

def selectorLightJobPipelineTime (metaFuel leftFuel rightFuel : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : ℕ :=
  metaFuel+leftFuel+rightFuel+metaArgs.length+leftArgs.length+rightArgs.length+6

private theorem selectorJobCallArgs {lim : Limits} (loc : ℕ → ℤ) (mem : ℕ → ℤ)
    (slots : List ℕ) :
    (∀ e ∈ slots.map v, e.Safe lim ⟨loc,mem⟩) ∧
    (slots.map v).map (·.val ⟨loc,mem⟩) = slots.map loc := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    trivial
  · simp [List.map_map,Function.comp_def,Expr.val]

private theorem selectorJobCall_cost (slots : List ℕ) :
    ((slots.map v).map Expr.cost).sum = slots.length := by
  induction slots with
  | nil => rfl
  | cons i slots ih =>
    simp only [List.map_cons,List.sum_cons,Expr.cost,List.length_cons,ih]
    omega

/-- Pack both tensor operands after emitting the metadata and scatter
descriptors. Each successive operation receives the actual memory from
the previous call. -/
theorem selectorLightJobPipeline_meets {lim : Limits} {P : Program}
    {d entry pMeta pLeft pRight discard metaFuel leftFuel rightFuel : ℕ}
    {μ : ℕ → ℤ} (args : List ℤ)
    (metaArgs leftArgs rightArgs : List ℕ) (Meta PackedL Result : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLightJobPipelineBody pMeta pLeft pRight discard
      metaArgs leftArgs rightArgs))
    (hDepth : d < lim.depth)
    (hDiscardL : discard ∉ leftArgs) (hDiscardR : discard ∉ rightArgs)
    (hMeta : Meets lim P pMeta (d+1) (metaArgs.map (frame args)) μ metaFuel (fun _ out => Meta out))
    (hLeft : ∀ mem, Meta mem →
      Meets lim P pLeft (d+1) (leftArgs.map (frame args)) mem leftFuel (fun _ out => PackedL out))
    (hRight : ∀ mem, PackedL mem →
      Meets lim P pRight (d+1) (rightArgs.map (frame args)) mem rightFuel
        (fun _ out => Result out)) :
    Meets lim P entry d args μ (selectorLightJobPipelineTime metaFuel leftFuel rightFuel
      metaArgs leftArgs rightArgs) (fun _ out => Result out) := by
  have hbL (r : ℤ) : leftArgs.map (frame (setLocal args discard r)) = leftArgs.map (frame args) := by
    apply List.map_congr_left
    intro i hi
    have hn : i ≠ discard := fun h => hDiscardL (h ▸ hi)
    rw [frame_setLocal,if_neg hn]
  have hbR (r s : ℤ) : rightArgs.map (frame (setLocal (setLocal args discard r) discard s)) =
      rightArgs.map (frame args) := by
    apply List.map_congr_left
    intro i hi
    have hn : i ≠ discard := fun h => hDiscardR (h ▸ hi)
    simp only [frame_setLocal,if_neg hn]
  apply Meets.of_body he
  unfold selectorLightJobPipelineBody selectorLightJobPipelineTime
  refine Ends.callToThen hMeta ?_ (selectorJobCallArgs _ _ _)
    hDepth (by rw [selectorJobCall_cost]; omega)
  intro r mem hM
  refine Ends.callToThen (hLeft mem hM) ?_ ?_ hDepth ?_
  · intro s mid hL
    refine Ends.callTo (hRight mid hL) (fun _ _ h => h) ?_ hDepth ?_
    · simpa only [hbR] using
        (selectorJobCallArgs (lim := lim) (frame (setLocal (setLocal args discard r) discard s)) mid rightArgs)
    · rw [selectorJobCall_cost,selectorJobCall_cost,selectorJobCall_cost]
      omega
  · simpa only [hbL] using
      (selectorJobCallArgs (lim := lim) (frame (setLocal args discard r)) mem leftArgs)
  · rw [selectorJobCall_cost,selectorJobCall_cost]
    omega

/-- Cells already supplied by the descriptor and router stages. The
operand materializers only need to keep these cells. -/
def SelectorTileScheduledJob.LightDescriptorCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (row z : ℕ) : Prop :=
  (row ≤ z ∧ z < row+J.rowWords.length) ∨
  (J.p.metadata.start ≤ z ∧ z < J.p.metadata.start+(J.p.packedMetadata J.h).length) ∨
  (J.p.leftCoef ≤ z ∧ z < J.p.leftCoef+(J.p.coefficientWords J.F).length) ∨
  (J.scatter.desc.toNat ≤ z ∧ z < J.scatter.desc.toNat+J.scatterWords.length) ∨
  (∃ j < J.b.count, z = (J.ids+j).toNat) ∨
  (∃ j < J.b.count, z = (J.offsets+J.request j).toNat)

structure SelectorTileScheduledJob.LightDescriptorData {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j

theorem SelectorTileScheduledJob.LightDescriptorData.transport {w : ℕ}
    {J : SelectorTileScheduledJob w} {lim : Limits} {μ out : ℕ → ℤ} {row : ℕ}
    (h : J.LightDescriptorData lim μ row) (hkeep : ∀ z, J.LightDescriptorCell row z → out z = μ z) :
    J.LightDescriptorData lim out row := by
  refine ⟨h.rowData.congr (fun j hj => hkeep _ (Or.inl ⟨by omega,by omega⟩)),
    h.metadata.congr (fun j hj => hkeep _ (Or.inr (Or.inl ⟨by omega,by omega⟩))),
    h.coefficients.congr (fun j hj => hkeep _ (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))),
    h.scatter.congr (fun j hj => hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))),
    ?_,?_⟩
  · intro j hj
    obtain ⟨ha,hr⟩ := h.ids j hj
    exact ⟨ha,(hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))))).trans hr⟩
  · intro j hj
    obtain ⟨ha,hr⟩ := h.offsets j hj
    exact ⟨ha,(hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))))).trans hr⟩

/-- The existing metadata writer authenticates every descriptor field.
Router-produced ID and offset cells are carried across its write footprint. -/
theorem selectorArenaPrepareJob_descriptorData_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pFormula pGenerate pShapes pShape pPlace pEmit pCoef pRow pScatter scratch row : ℕ}
    {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some (selectorArenaPrepareJobBody pFormula pRow pScatter))
    (hFormula : P[pFormula]? = some (selectorArenaPrepareFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F)))
    (hRow : P[pRow]? = some selectorJobDispatchRowBody)
    (hScatter : P[pScatter]? = some selectorJobScatterBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : J.p.endAddress ≤ lim.space)
    (hRowPlace : row+11 ≤ J.p.start)
    (hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start)
    (hApart : Apart row 11 J.scatter.desc.toNat 6)
    (hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word)
    (hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth)
    (saved : Set ℕ)
    (hSavedClear : ∀ z ∈ saved,
      Outside scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z)
    (hIds : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j)
    (hOffsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
      μ (J.offsets+J.request j).toNat = J.offset j)
    (hRouteClear : ∀ j < J.b.count, ∀ z,
      z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat →
      Outside scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z) :
    Meets lim P entry d (J.prepareArgs scratch row) μ
      (3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
        selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
        selectorJobDispatchRowTime+selectorJobScatterTime+640)
      (fun _ out => J.LightDescriptorData lim out row ∧ ∀ z ∈ saved, out z = μ z) := by
  refine (selectorArenaPrepareJob_meets J hentry hFormula hGen hShapes hShape hPlace hEmit hCoef
    hRow hScatter hScratch hArena hRowPlace hScatterPlace hApart hCoefficient hAbi hBase hw hDepth).mono
    le_rfl ?_
  rintro _ out ⟨⟨hMeta,hCoeff,hRowData,hScatterData⟩,hKeep⟩
  refine ⟨⟨hRowData,hMeta,hCoeff,hScatterData,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨hAddr,hVal⟩ := hIds j hj
    obtain ⟨hs,hm,hc,hr,hd⟩ := hRouteClear j hj _ (Or.inl rfl)
    exact ⟨hAddr,(hKeep _ hs hm hc hr hd).trans hVal⟩
  · intro j hj
    obtain ⟨hAddr,hVal⟩ := hOffsets j hj
    obtain ⟨hs,hm,hc,hr,hd⟩ := hRouteClear j hj _ (Or.inr rfl)
    exact ⟨hAddr,(hKeep _ hs hm hc hr hd).trans hVal⟩
  · intro z hz
    obtain ⟨hs,hm,hc,hr,hd⟩ := hSavedClear z hz
    exact hKeep z hs hm hc hr hd

/-- The descriptor writer's concrete ABI, ingredient postconditions, and
the two framed operand packers produce the dispatcher's entire heap
requirement in one preparation call. -/
theorem selectorLightJobPipeline_prepared_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pMeta pLeft pRight discard row metaFuel leftFuel rightFuel : ℕ}
    {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w) (args : List ℤ)
    (metaArgs leftArgs rightArgs : List ℕ) (saved : Set ℕ)
    (he : P[entry]? = some (selectorLightJobPipelineBody pMeta pLeft pRight discard
      metaArgs leftArgs rightArgs))
    (hDepth : d < lim.depth)
    (hDiscardL : discard ∉ leftArgs) (hDiscardR : discard ∉ rightArgs)
    (hRowEnd : row+11 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hEndL : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hEndR : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hMeta : Meets lim P pMeta (d+1) (metaArgs.map (frame args)) μ metaFuel
      (fun _ out => J.LightDescriptorData lim out row ∧ ∀ z ∈ saved, out z = μ z))
    (hLeft : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P pLeft (d+1) (leftArgs.map (frame args)) mem leftFuel fun _ out =>
        (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
          out (J.p.leftInput+(finFunctionFinEquiv word).val) =
            selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
        (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧
        (∀ z ∈ saved, out z = mem z))
    (hRight : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P pRight (d+1) (rightArgs.map (frame args)) mem rightFuel fun _ out =>
        (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
          out (J.p.rightInput+(finFunctionFinEquiv word).val) =
            selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
        (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧
        (∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → out z = mem z) ∧
        (∀ z ∈ saved, out z = mem z)) :
    Meets lim P entry d args μ (selectorLightJobPipelineTime metaFuel leftFuel rightFuel
      metaArgs leftArgs rightArgs) (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = μ z) := by
  let LeftPacked (mem : ℕ → ℤ) := J.LightDescriptorData lim mem row ∧
    (∀ z ∈ saved, mem z = μ z) ∧
    ∀ word : Fin J.p.depth → Fin J.p.leftWidth, mem (J.p.leftInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inl word)
  refine selectorLightJobPipeline_meets args metaArgs leftArgs rightArgs _ LeftPacked _
    he hDepth hDiscardL hDiscardR hMeta ?_ ?_
  · rintro mem ⟨hM,hSaved⟩
    exact (hLeft mem hM).mono le_rfl (fun _ _ h =>
      ⟨hM.transport h.2.1, fun z hz => (h.2.2 z hz).trans (hSaved z hz), h.1⟩)
  · rintro mem ⟨hM,hSaved,hL⟩
    refine (hRight mem hM).mono le_rfl ?_
    rintro _ out ⟨hR,hKeep,hLeftKeep,hSavedKeep⟩
    have hFinal := hM.transport hKeep
    refine ⟨⟨hFinal.rowData,hRowEnd,hFinal.metadata,hMetaEnd,hFinal.coefficients,
      hFinal.scatter,hScatterEnd,hEndL,hEndR,?_,hR,hFinal.ids,hFinal.offsets⟩,
      fun z hz => (hSavedKeep z hz).trans (hSaved z hz)⟩
    intro word
    have hIdx : (finFunctionFinEquiv word).val < J.p.leftWidth^J.p.depth :=
      (finFunctionFinEquiv word).isLt
    rw [hLeftKeep _ (by omega) (by omega),hL word]

def SelectorTileScheduledJob.LightPreparedCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (row z : ℕ) : Prop :=
  J.LightDescriptorCell row z ∨
    (J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth) ∨
    (J.p.rightInput ≤ z ∧ z < J.p.rightInput+J.p.rightWidth^J.p.depth)

theorem SelectorTileScheduledJob.LightPrepared.transport {w : ℕ} {lim : Limits}
    {J : SelectorTileScheduledJob w} {μ out : ℕ → ℤ} {row : ℕ}
    (h : J.LightPrepared lim μ row) (hKeep : ∀ z, J.LightPreparedCell row z → out z = μ z) :
    J.LightPrepared lim out row := by
  let data : J.LightDescriptorData lim μ row :=
    ⟨h.rowData,h.metadata,h.coefficients,h.scatter,h.ids,h.offsets⟩
  have newData := data.transport (fun z hz => hKeep z (Or.inl hz))
  refine ⟨newData.rowData,h.rowEnd,newData.metadata,h.metadataEnd,newData.coefficients,
    newData.scatter,h.scatterEnd,h.leftEnd,h.rightEnd,?_,?_,newData.ids,newData.offsets⟩
  · intro word
    have hIdx : (finFunctionFinEquiv word).val < J.p.leftWidth^J.p.depth :=
      (finFunctionFinEquiv word).isLt
    rw [hKeep _ (Or.inr (Or.inl ⟨by omega,by omega⟩)),h.left word]
  · intro word
    have hIdx : (finFunctionFinEquiv word).val < J.p.rightWidth^J.p.depth :=
      (finFunctionFinEquiv word).isLt
    rw [hKeep _ (Or.inr (Or.inr ⟨by omega,by omega⟩)),h.right word]

/-- Reuse the checked bucket visitor to prepare a table of jobs. One
descriptor index per bucket lets the exact varying per-job fuel enter
the bound, and each job preserves the prepared cells of earlier jobs. -/
theorem selectorLightJobPipeline_visit_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pJob total ptr ids ctx : ℕ} {μ : ℕ → ℤ}
    (jobs : ℕ → SelectorTileScheduledJob w) (row work : ℕ → ℕ)
    (Stable : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorVisitBucketsBody pJob))
    (hInit : Stable μ)
    (hPtr : ∀ mem, Stable mem → ∀ j ≤ total, mem (ptr+j) = (j : ℤ))
    (hPtrEnd : ptr+total+1 ≤ lim.space) (hIdsEnd : ids+total ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth)
    (hStep : ∀ j < total, ∀ mem, Stable mem →
      Meets lim P pJob (d+1) [ctx,j,((ids+j : ℕ) : ℤ),1] mem (work j) (fun _ out =>
        Stable out ∧ (jobs j).LightPrepared lim out (row j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (row i) z → out z = mem z)) :
    Meets lim P entry d [total,ptr,ids,ctx] μ ((∑ j ∈ Finset.range total, (work j+80))+10)
      (fun _ out => Stable out ∧ ∀ j < total, (jobs j).LightPrepared lim out (row j)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) := Stable mem ∧ ∀ i < j, (jobs i).LightPrepared lim mem (row i)
  have hSweep := selectorVisitBuckets_meets (ctx := ctx) (start := id) work inv he
    (by exact ⟨hInit, by simp⟩) (fun _ _ mem hm => hPtr mem hm.1) monotone_id
    (show id total ≤ total from le_rfl) hPtrEnd hIdsEnd hSpace hDepth
    (fun i hi mem hm hEq => by change i = i+1 at hEq; omega) ?_
  · simpa [selectorVisitBucketsTime,inv] using hSweep
  · intro j hj mem hm _
    have hn : id (j+1)-id j = 1 := by simp
    rw [hn]
    refine (hStep j hj mem hm.1).mono le_rfl ?_
    rintro _ out ⟨hStable,hJob,hKeep⟩
    refine ⟨hStable,?_⟩
    intro i hi
    by_cases h : i < j
    · exact (hm.2 i h).transport (hKeep i h)
    · obtain rfl : i = j := by omega
      exact hJob

end APSPResearch

end

/-! ### merged from `SelectorSparseTagAuthentication` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp

def selectorOwnerRouteKey {rows groups : ℕ} (p : Fin rows × Fin groups) : ℕ :=
  p.1.val*(groups+1)+(p.2.val+1)

private theorem selectorOwnerRouteKeys_sorted {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    ((ownerRouteIncidences route).map selectorOwnerRouteKey).Pairwise (· ≤ ·) := by
  rw [ownerRouteIncidences, List.map_flatMap, List.pairwise_flatMap]
  constructor
  · intro r _
    rw [List.map_map, List.pairwise_map]
    exact (Finset.pairwise_sort _ _).imp (fun {a b} hab => by
      exact Nat.add_le_add_left (Nat.succ_le_succ hab) _)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a ha b hb
    simp only [List.getElem_finRange, List.map_map, List.mem_map, Function.comp_apply] at ha hb
    obtain ⟨a', _, rfl⟩ := ha
    obtain ⟨b', _, rfl⟩ := hb
    unfold selectorOwnerRouteKey
    dsimp
    have hNext : (i+1)*(groups+1) ≤ j*(groups+1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hExpand : (i+1)*(groups+1) = i*(groups+1)+(groups+1) := by simp [Nat.add_mul]
    have hA := a'.isLt
    omega

/-- A sorted permutation of exact sparse positive-tag occurrences matches
the canonical owner route, including every positional group in its CSR slices. -/
theorem selectorSparseTag_authenticate_ids {rows groups n : ℕ}
    (route : Fin rows → Finset (Fin groups)) (row tag : ℕ → ℕ) (π : List ℕ)
    (hExact : ((List.range n).map (fun i => row i*(groups+1)+tag i)).Perm
      ((ownerRouteIncidences route).map selectorOwnerRouteKey))
    (hPerm : π.Perm (List.range n))
    (hLex : (π.map fun i => row i*(groups+1)+tag i).Pairwise (· ≤ ·))
    (hTag : ∀ i < n, tag i < groups+1)
    (r : Fin rows) (j : Fin (route r).card) :
    ∃ hi : selectorIncidenceCSRStart route r.val+j.val < π.length,
      tag π[selectorIncidenceCSRStart route r.val+j.val]-1 =
        ((route r).sort[j.val]'(by simp [j.isLt])).val := by
  let i := selectorIncidenceCSRStart route r.val+j.val
  let g := (route r).sort[j.val]'(by simp [j.isLt])
  have hCanon : ((ownerRouteIncidences route).map selectorOwnerRouteKey)[i]? =
      some (selectorOwnerRouteKey (r,g)) := by
    rw [List.getElem?_map,selectorIncidenceCSR_get]
    rfl
  have h := ((hPerm.map _).trans hExact).eq_of_pairwise' hLex
    (selectorOwnerRouteKeys_sorted route)
  rw [← h,List.getElem?_map] at hCanon
  cases hGet : π[i]? with
  | none => simp [hGet] at hCanon
  | some k =>
    have hi : i < π.length := (List.getElem?_eq_some_iff.mp hGet).choose
    have hk : π[i] = k := (List.getElem?_eq_some_iff.mp hGet).choose_spec
    simp only [hGet,Option.map_some,Option.some.injEq] at hCanon
    have hkn : k < n := by
      apply List.mem_range.mp
      exact hPerm.mem_iff.mp (hk ▸ List.getElem_mem hi)
    have hMod := congrArg (· % (groups+1)) hCanon
    change (row k*(groups+1)+tag k) % (groups+1) =
      (r.val*(groups+1)+(g.val+1)) % (groups+1) at hMod
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hTag k hkn),
      Nat.mod_eq_of_lt (Nat.succ_lt_succ g.isLt)] at hMod
    refine ⟨hi,?_⟩
    change tag π[i]-1 = g.val
    rw [hk,hMod]
    omega

private theorem selectorOwnerRoute_countP {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) (hj : j ≤ rows) :
    (ownerRouteIncidences route).countP (fun p => p.1.val < j) =
      selectorIncidenceCSRStart route j := by
  let xs := List.finRange rows
  let rf := fun (r : Fin rows) => (route r).sort.map (fun g => (r,g))
  have hLen (k : ℕ) (hk : k ≤ rows) :
      ((xs.take k).flatMap rf).length = selectorIncidenceCSRStart route k := by
    induction k with
    | zero => simp [selectorIncidenceCSRStart]
    | succ k ih =>
        let r : Fin rows := ⟨k,by omega⟩
        have hK : k < xs.length := by simpa only [xs,List.length_finRange,r] using r.isLt
        rw [List.take_succ_eq_append_getElem hK,List.flatMap_append,List.length_append,
          ih (by omega)]
        change _ = selectorIncidenceCSRStart route (r.val+1)
        rw [selectorIncidenceCSRStart_step]
        simp [rf,xs,r]
  have hSplit : ownerRouteIncidences route = ((xs.take j).flatMap rf) ++ ((xs.drop j).flatMap rf) := by
    rw [← List.flatMap_append,List.take_append_drop]
    rfl
  have hBefore (p : Fin rows × Fin groups) (hp : p ∈ (xs.take j).flatMap rf) :
      p.1.val < j := by
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,hri⟩ := List.mem_take_iff_getElem.mp hr
    have hVal := congrArg Fin.val hri
    simp only [xs,List.getElem_finRange,Fin.val_cast] at hVal
    change r.val < j
    omega
  have hAfter (p : Fin rows × Fin groups) (hp : p ∈ (xs.drop j).flatMap rf) :
      ¬ p.1.val < j := by
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,hri⟩ := List.mem_iff_getElem.mp hr
    have hVal := congrArg Fin.val hri
    simp only [List.getElem_drop,xs,List.getElem_finRange,Fin.val_cast] at hVal
    change ¬ r.val < j
    omega
  rw [hSplit,List.countP_append,List.countP_eq_length_filter,List.countP_eq_length_filter,
    List.filter_eq_self.mpr (fun p hp => decide_eq_true_eq.mpr (hBefore p hp)),
    List.filter_eq_nil_iff.mpr (fun p hp => fun h => hAfter p hp (decide_eq_true_eq.mp h))]
  simpa using hLen j hj

/-- The bucket starts of an authentic sparse stream are the canonical CSR
prefix sums. The input association preserves the full multiplicity. -/
theorem selectorSparseTag_authenticate_ptr {rows groups n : ℕ}
    (route : Fin rows → Finset (Fin groups)) (row tag : ℕ → ℕ)
    (hExact : ((List.range n).map (fun i => row i*(groups+1)+tag i)).Perm
      ((ownerRouteIncidences route).map selectorOwnerRouteKey))
    (hTag : ∀ i < n, tag i < groups+1) (j : ℕ) (hj : j ≤ rows) :
    cntLt row j n = selectorIncidenceCSRStart route j := by
  let decode (k : ℕ) := decide (k/(groups+1) < j)
  have hDec (r t : ℕ) (ht : t < groups+1) : (r*(groups+1)+t)/(groups+1) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega),Nat.div_eq_of_lt ht,Nat.add_zero]
  have hCount := hExact.countP_eq (p := decode)
  rw [List.countP_map,List.countP_map] at hCount
  have hCanon : (decode ∘ selectorOwnerRouteKey) =
      (fun p : Fin rows × Fin groups => decide (p.1.val < j)) := by
    funext p
    simp only [Function.comp_apply,decode,selectorOwnerRouteKey,
      hDec _ _ (Nat.succ_lt_succ p.2.isLt)]
  rw [hCanon,selectorOwnerRoute_countP route j hj] at hCount
  rw [← hCount]
  have hn : (List.range n).length = n := by simp
  have heq : cntLt (keyAt row (List.range n)) j (List.range n).length = cntLt row j n := by
    rw [hn]
    apply cntLt_congr
    intro i hi
    rw [keyAt_eq row (by simpa using hi : i < (List.range n).length),List.getElem_range]
  rw [← heq,cntLt_keyAt]
  apply List.countP_congr
  intro i hi
  simp only [Function.comp_apply,decode,hDec _ _ (hTag i (List.mem_range.mp hi))]

/-- Convert the sort's exact bucket and gather postconditions into the loaded
canonical CSR arrays accepted by the existing routing entry. -/
theorem selectorSparseTag_authenticate_CSR {rows groups n ptr dst : ℕ}
    (route : Fin rows → Finset (Fin groups)) (row tag : ℕ → ℕ) (out : ℕ → ℤ)
    (hExact : ((List.range n).map (fun i => row i*(groups+1)+tag i)).Perm
      ((ownerRouteIncidences route).map selectorOwnerRouteKey))
    (hTag : ∀ i < n, tag i < groups+1)
    (hSorted : ∃ π : List ℕ, π.Perm (List.range n) ∧
      (π.map fun i => row i*(groups+1)+tag i).Pairwise (· ≤ ·) ∧
      (∀ j ≤ rows, out (ptr+j) = (cntLt row j n : ℤ)) ∧
      (∀ i (hi : i < π.length), out (dst+i) = ((tag π[i]-1 : ℕ) : ℤ))) :
    (∀ j ≤ rows, out (ptr+j) = (selectorIncidenceCSRStart route j : ℤ)) ∧
    (∀ (r : Fin rows) (j : Fin (route r).card),
      out (dst+(selectorIncidenceCSRStart route r.val+j.val)) =
        (((route r).sort[j.val]'(by simp [j.isLt])).val : ℤ)) := by
  obtain ⟨π,hPerm,hLex,hPtr,hIDs⟩ := hSorted
  refine ⟨?_,?_⟩
  · intro j hj
    rw [hPtr j hj,selectorSparseTag_authenticate_ptr route row tag hExact hTag j hj]
  · intro r j
    obtain ⟨hi, hID⟩ := selectorSparseTag_authenticate_ids route row tag π
      hExact hPerm hLex hTag r j
    rw [hIDs _ hi,hID]

end APSPResearch

end

/-! ### merged from `SelectorRoutedLookupBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter

/-- Each routed row contains a fixed number of coefficient lookup slots.
The group remains part of the record so a request routed to two groups
contributes two rows, while coefficient partitioning decides its owner. -/
def selectorRoutedLookupRecords {G Q : Type*} (active : Finset G) (rows : G → Finset Q)
    (slots : ℕ) : Finset ((Σ _ : G, Q) × Fin slots) :=
  (active.sigma rows) ×ˢ Finset.univ

theorem selectorRoutedLookupRecords_card {G Q : Type*} (active : Finset G) (rows : G → Finset Q)
    (slots : ℕ) : (selectorRoutedLookupRecords active rows slots).card =
      (∑ g ∈ active, (rows g).card)*slots := by
  simp [selectorRoutedLookupRecords, Finset.card_sigma]

open Classical in
/-- The authenticated coefficient class is part of each route record.
The lookup schedule is charged by the request count and route cap. -/
theorem selectorCoefficientLookupRecords_card_le {G Q : Type*}
    (owners : Finset G) (requests : Finset Q) (q slots routeCap : ℕ)
    (active : Finset (G × Fin q)) (coeff : Q → Fin q) (routes : Q → G → Prop)
    (hactive : active ⊆ owners ×ˢ Finset.univ)
    (hroute : ∀ r ∈ requests, (owners.filter (routes r)).card ≤ routeCap) :
    (selectorRoutedLookupRecords active
      (fun group => requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)) slots).card ≤
        requests.card*routeCap*slots := by
  rw [selectorRoutedLookupRecords_card]
  exact Nat.mul_le_mul_right slots
    (selectorCoefficientGroupCounts owners requests q active coeff (fun _ => 0) routes routeCap hactive hroute).2

open Classical in
/-- Local route-cap exponents add across the Cartesian group product.
The coefficient classes and lookup slots are already part of each record. -/
theorem selectorCartesianLookupRecords_rate_le {J Q : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, DecidableEq (G j)] (localGroups : ∀ j, Finset (G j))
    (requests : Finset Q) (q slots : ℕ) (active : Finset ((∀ j, G j) × Fin q))
    (coeff : Q → Fin q) (routes : Q → (∀ j, G j) → Prop)
    (localRoutes : Q → ∀ j, G j → Prop) (routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hroute : ∀ r ∈ requests, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ requests, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j)
    (D requestRate : ℝ) (R : J → ℝ) (hD : 0 < D)
    (hrequests : (requests.card : ℝ) ≤ D^requestRate)
    (hrates : ∀ j, (routeCap j : ℝ) ≤ D^(R j)) :
    ((selectorRoutedLookupRecords active
      (fun group => requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)) slots).card : ℝ) ≤
        (slots : ℝ)*D^(requestRate+∑ j, R j) := by
  have hrows (r : Q) (hr : r ∈ requests) :
      ((Fintype.piFinset localGroups).filter (routes r)).card ≤ ∏ j, routeCap j :=
    selectorCartesianRequestRoutes_card_le localGroups (routes r) (localRoutes r) routeCap
      (hroute r hr) (hcap r hr)
  have hcount := selectorCoefficientLookupRecords_card_le (Fintype.piFinset localGroups) requests q slots
    (∏ j, routeCap j) active coeff routes hactive hrows
  have hprod := selectorProdCounts_le_rpow Finset.univ routeCap R hD (fun j _ => hrates j)
  calc
    _ ≤ (requests.card : ℝ)*((↑(∏ j, routeCap j) : ℝ))*(slots : ℝ) := by exact_mod_cast hcount
    _ ≤ D^requestRate*D^(∑ j, R j)*(slots : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hrequests hprod (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [Real.rpow_add hD, mul_comm _ (slots : ℝ)]

/-- Transfer the routed-row phase budget to the complete executable
locator and lookup fuel. The only multiplicity is the fixed slots per row. -/
theorem selectorRoutedLookupFuel_le {G Q : Type*} (slots : ℕ) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p),
      x.n = n → 0 < x.s → x.s ≤ n → x.p ≤ n^2 →
      ∀ (active : Finset G) (rows : G → Finset Q)
        (index : (Σ _ : G, Q) × Fin slots → ℕ)
        (middle : ∀ j, FoldMiddle (oracleUnitPackedLayout x (index j) hp).middleBits) (rate : ℝ),
        (∑ g ∈ active, ((rows g).card : ℝ)) ≤ C*(n : ℝ)^rate →
        (∑ j ∈ selectorRoutedLookupRecords active rows slots, (walshBandLookupFuel
          (oracleUnitPackedLayout x (index j) hp).middleBits (oracleUnitPackedLayout x (index j) hp).outerBits
          (walshMiddleLayout _ (middle j)).val x.p (Nat.size n) : ℝ)) ≤
          (C*slots*(4586*(2/Real.log 2)^2))*(n : ℝ)^(rate+δ) := by
  have hC' : 0 ≤ C*(slots : ℝ) := by positivity
  filter_upwards [walshUnitBandLookupScheduleFuel_le (Job := (Σ _ : G, Q) × Fin slots)
    (C*slots) δ hC' hδ] with n hfuel
  intro x hp hn hs hsn hpn active rows index middle rate hrows
  refine hfuel x hp hn hs hsn hpn _ index middle rate ?_
  rw [selectorRoutedLookupRecords_card, Nat.cast_mul, Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_right hrows (by positivity : (0 : ℝ) ≤ slots)).trans_eq (by ring)

end APSPResearch

end

-- ported by pkg/scripts/port.py

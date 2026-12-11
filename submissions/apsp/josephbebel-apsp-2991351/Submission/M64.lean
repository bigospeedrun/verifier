import Submission.M33
import Submission.M36
import Submission.M37
import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M45
import Submission.M62
import Submission.M63
import Submission.M65
import Submission.M66

set_option autoImplicit true
set_option maxHeartbeats 800000

/-
The statement simulation follows Submission.ThreeSumApsp.Lang.Compiler.Simulation
(Copyright (c) 2026 Anthropic, PBC, Apache-2.0). The additional invariant
tracks initialized raw addresses and connects them to native heap reads.
-/

/-! ### merged from `OracleLightCompilerTrackedSimulation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

def OracleCompilerTrackedSimulates {W : ℕ} (S : Setting W)
    (d : ℕ) (s : Stmt) (σ σ' : State) (t : ℕ) (native native' : Set ℤ) : Prop :=
  ∀ (pos q : ℕ) (m : ℤ → BitVec W) (ready : Set ℤ),
    Start S d s σ pos q m →
    OracleCompilerFrameInitialized S.toSizes q ready →
    cZERO ∈ ready → cNEG ∈ ready → native ⊆ ready →
    ∃ (out : ℤ → BitVec W) (n : ℕ) (final : Set ℤ),
      Finished S s σ' t pos q m out n ∧
      OracleWordInitializationTrace S.code n ⟨pos,m⟩ ready final ∧
      ready ⊆ final ∧ native' ⊆ final

private theorem oracleTrackedStart_sub {W : ℕ} {S : Setting W} {d q pc pos : ℕ}
    {s t : Stmt} {σ σ' : State} {m m' : ℤ → BitVec W}
    (B : Start S d s σ pc q m) (hcode : CodeAt S.code pos (compileStmt S.toCodeLayout t pos))
    (hpos : pos+t.size S.F ≤ S.disp) (hw : t.width ≤ S.F) (hσ : σ'.Bounded S.lim)
    (R : Rel S.toSizes σ' q m') : Start S d t σ' pos q m' :=
  ⟨⟨R,B.low,B.high⟩,hcode,hpos,hw,hσ,B.room⟩

private theorem oracleTrackedFuel {a c n : ℕ} (h : a ≤ n) (hc : 1 ≤ c) :
    a ≤ stepsPerStep n*c :=
  calc
    a ≤ stepsPerStep n := by unfold stepsPerStep; omega
    _ ≤ stepsPerStep n*c := by simpa using Nat.mul_le_mul_left (stepsPerStep n) hc

private theorem oracleTrackedPrefixFuel {a b c k n : ℕ} (h : a ≤ n) (hc : 1 ≤ c)
    (hb : b ≤ stepsPerStep n*k) : a+b ≤ stepsPerStep n*(c+k) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (oracleTrackedFuel h hc) hb

private theorem oracleTrackedJump {W : ℕ} {raw : List Instr} {pos target : ℕ}
    {m : ℤ → BitVec W} {r : Set ℤ}
    (hCode : CodeAt raw pos [.bltz cNEG target]) (hRead : cNEG ∈ r) :
    OracleWordInitializationTrace raw 1 ⟨pos,m⟩ r r := by
  change OracleWordReadsInitialized m r (raw.getD pos .reject) ∧ _
  rw [hCode.head]
  exact ⟨hRead,fun _ _ => rfl⟩

variable {W : ℕ} {S : Setting W} {d : ℕ} {σ σ' σ₁ σ₂ : State}

private theorem tracked_skip {r : Set ℤ} :
    OracleCompilerTrackedSimulates S d .skip σ σ 0 r r := by
  intro pos q m ready B _ _ _ hReady
  exact ⟨m,0,ready,⟨Steps.refl _,by simp,B.rel,AgreeOutside.refl _ _⟩,
    rfl,Set.Subset.rfl,hReady⟩

private theorem tracked_set {x : ℕ} {e : Expr} {r : Set ℤ}
    (hs : e.Safe S.lim σ) (hr : OracleNativeExpressionReads σ r e) :
    OracleCompilerTrackedSimulates S d (.set x e) σ
      {σ with loc := Function.update σ.loc x (e.val σ)} (e.cost+1) r r := by
  intro pos q m ready B hFrame _ _ hReady
  obtain ⟨hx,hw⟩ := Stmt.width_set_le_iff.mp B.width
  have hpos : pos+(e.size+2) ≤ S.disp := B.below
  have hCode : CodeAt S.code pos
      (compileExpr e 0 ++ [.sub cADDR cFP (cPool (2*x)),.store cADDR (cT 0)]) := B.codeAt
  have hStore := hCode.right.cast_pos (by rw [length_compileExpr])
  obtain ⟨hR,hT⟩ := oracleCompilerExpr_initialized B.toFramed hFrame e 0 hw hs
    (by have := (Expr.width_le_iff.mp hw).2; omega) (hr.mono hReady)
  have hA := effects_compileExpr_of_width B.toFramed e 0 hw hs (by omega)
  have hA' := hA.2.mono temps_subset_scratch
  have hRun := steps_straight (compileExpr e 0) pos m hCode.left (straight_compileExpr _ _)
  have hTrace := oracleWordStraight_initialization hCode.left (straight_compileExpr _ _) hR
  rw [length_compileExpr] at hRun hTrace
  let r₁ := oracleWordStraightInitialized (compileExpr e 0) m ready
  have hKeep : ready ⊆ r₁ := oracleWordStraightInitialized_mono _ _ _
  have hFrame' := hFrame.mono hKeep
  have I' := B.toFramed.same hA'
  obtain ⟨out,run₂,R₂,A₂⟩ := steps_setVar I' hx hStore hA.1 (by cells)
  obtain ⟨hStoreReads,hAfter⟩ := oracleCompilerSaveLocal_initialized I' hFrame' hx hT
  have trace₂ := oracleWordStraight_initialization hStore (by simp [Straight]) hStoreReads
  change OracleWordInitializationTrace S.code 2
    ⟨pos+e.size,effects (compileExpr e 0) m⟩ r₁ _ at trace₂
  rw [hAfter] at trace₂
  have hExtend : ready ⊆ insert cADDR r₁ := hKeep.trans (Set.subset_insert ..)
  exact ⟨out,_,insert cADDR r₁,⟨(hRun.trans run₂).cast_pos (by rw [Stmt.size,Nat.add_assoc]),
    oracleTrackedFuel (by omega) (by omega),R₂,(hA'.mono scratch_subset_writable).trans A₂⟩,
    hTrace.trans hRun trace₂,hExtend,hReady.trans hExtend⟩

private theorem tracked_store {a e : Expr} {r : Set ℤ}
    (ha : a.Safe S.lim σ) (he : e.Safe S.lim σ) (hAddr : S.lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e) :
    OracleCompilerTrackedSimulates S d (.store a e) σ
      {σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ)}
      (a.cost+e.cost+1) r (insert (a.val σ) r) := by
  intro pos q m ready B hFrame _ _ hReady
  obtain ⟨hwa,hwe⟩ := Stmt.width_store_le_iff.mp B.width
  have hpos : pos+(a.size+e.size+1) ≤ S.disp := B.below
  obtain ⟨m₁,r₁,run₁,trace₁,va,ve,A₁,hKeep,hTa,hTe⟩ :=
    oracleCompilerPair_initialized B.toFramed hFrame B.codeAt hwa hwe ha he
      (hra.mono hReady) (hre.mono hReady)
  have hCode := codeAt_after_pair B.codeAt
  have run₂ := run₁.trans (steps_store hCode va (S.inRange_addr hAddr))
  rw [ve] at run₂
  have trace₂ : OracleWordInitializationTrace S.code 1 ⟨pos+(a.size+e.size),m₁⟩ r₁
      (insert (a.val σ) r₁) := by
    change OracleWordReadsInitialized m₁ r₁
      (S.code.getD (pos+(a.size+e.size)) .reject) ∧ _
    rw [hCode.head]
    have hv : (m₁ (cT 0)).toInt = a.val σ := va ▸ toInt_wd (S.inRange_addr hAddr)
    refine ⟨⟨hTa,hTe⟩,fun _ _ => ?_⟩
    simp only [oracleWordInitializedAfter,hv]
    rfl
  have hExtend : ready ⊆ insert (a.val σ) r₁ := hKeep.trans (Set.subset_insert ..)
  refine ⟨_,_,_,⟨run₂.cast_pos (by rw [Stmt.size,Nat.add_assoc]),
    oracleTrackedFuel (by omega) (by omega),(B.rel.same A₁).setMem B.low hAddr _,
    (A₁.mono scratch_subset_writable).update (mem_writable_of_addr hAddr) _⟩,
    trace₁.trans run₁ trace₂,hExtend,?_⟩
  exact Set.insert_subset (Set.mem_insert _ _) (hReady.trans hExtend)

private theorem tracked_seq {s₁ s₂ : Stmt} {t₁ t₂ : ℕ} {r r₁ r₂ : Set ℤ}
    (h₁ : Exec S.lim S.P d s₁ σ σ₁ t₁)
    (ih₁ : OracleCompilerTrackedSimulates S d s₁ σ σ₁ t₁ r r₁)
    (ih₂ : OracleCompilerTrackedSimulates S d s₂ σ₁ σ₂ t₂ r₁ r₂) :
    OracleCompilerTrackedSimulates S d (.seq s₁ s₂) σ σ₂ (t₁+t₂) r r₂ := by
  intro pos q m ready B hFrame hZero hNeg hReady
  obtain ⟨hw₁,hw₂⟩ := Stmt.width_seq_le_iff.mp B.width
  have hpos : pos+(s₁.size S.F+s₂.size S.F) ≤ S.disp := B.below
  have hFirst := B.codeAt.left
  have hSecond := B.codeAt.right.cast_pos (by rw [length_compileStmt])
  obtain ⟨m₁,n₁,ready₁,run₁,trace₁,keep₁,mem₁⟩ :=
    ih₁ _ _ _ _ (oracleTrackedStart_sub B hFirst (by omega) hw₁ B.bounded B.rel)
      hFrame hZero hNeg hReady
  obtain ⟨m₂,n₂,ready₂,run₂,trace₂,keep₂,mem₂⟩ :=
    ih₂ _ _ _ _ (oracleTrackedStart_sub B hSecond (by omega) hw₂
      (h₁.bounded B.bounded) run₁.rel) (hFrame.mono keep₁) (keep₁ hZero) (keep₁ hNeg) mem₁
  exact ⟨m₂,n₁+n₂,ready₂,
    ⟨(run₁.run.trans run₂.run).cast_pos (by rw [Stmt.size,Nat.add_assoc]),
      Nat.mul_add _ t₁ t₂ ▸ Nat.add_le_add run₁.le run₂.le,run₂.rel,run₁.agree.trans run₂.agree⟩,
    trace₁.trans run₁.run trace₂,keep₁.trans keep₂,mem₂⟩

private theorem oracleTrackedIteCode {raw : List Instr} {G : CodeLayout} {pos : ℕ}
    {c : Cond} {s t : Stmt} (h : CodeAt raw pos (compileStmt G (.ite c s t) pos)) :
    CodeAt raw pos (compileCond c (pos+c.size+s.size G.F+1)) ∧
    CodeAt raw (pos+c.size) (compileStmt G s (pos+c.size)) ∧
    CodeAt raw (pos+c.size+s.size G.F) [.bltz cNEG (pos+c.size+s.size G.F+1+t.size G.F)] ∧
    CodeAt raw (pos+c.size+s.size G.F+1) (compileStmt G t (pos+c.size+s.size G.F+1)) := by
  rw [compileStmt] at h
  refine ⟨h.left.left.left,h.left.left.right.cast_pos ?_,h.left.right.cast_pos ?_,
    h.right.cast_pos ?_⟩ <;> simp +arith [length_compileCond,length_compileStmt]

private theorem tracked_iteTrue {c : Cond} {s₁ s₂ : Stmt} {t : ℕ} {r r' : Set ℤ}
    (hs : c.Safe S.lim σ) (hTrue : c.Holds σ) (hr : OracleNativeConditionReads σ r c)
    (ih : OracleCompilerTrackedSimulates S d s₁ σ σ' t r r') :
    OracleCompilerTrackedSimulates S d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r' := by
  intro pos q m ready B hFrame hZero hNeg hReady
  obtain ⟨hwc,hw₁,_⟩ := Stmt.width_ite_le_iff.mp B.width
  obtain ⟨testCode,thenCode,jumpCode,_⟩ := oracleTrackedIteCode B.codeAt
  have hpos : pos+(c.size+s₁.size S.F+1+s₂.size S.F) ≤ S.disp := B.below
  have hRead : OracleNativeConditionReads σ ready c := by
    cases c <;> exact ⟨hr.1.mono hReady,hr.2.mono hReady⟩
  obtain ⟨m₀,r₀,n₀,le₀,keep₀,A₀,trace₀,run₀,_⟩ :=
    oracleCompilerCondition_initialized c B.toFramed hFrame B.bounded hZero testCode hwc hs hRead
  obtain ⟨m₁,n₁,r₁,R₁,trace₁,keep₁,mem₁⟩ :=
    ih _ _ _ _ (oracleTrackedStart_sub B thenCode (by omega) hw₁ B.bounded (B.rel.same A₀))
      (hFrame.mono keep₀) (keep₀ hZero) (keep₀ hNeg) (hReady.trans keep₀)
  have run₀' := run₀ hTrue
  have run₁ := run₀'.trans R₁.run
  have run₂ := run₁.trans (steps_jump jumpCode R₁.rel.neg S.inRange_neg_one)
  have keep := keep₀.trans keep₁
  have trace₂ := (trace₀.trans run₀' trace₁).trans run₁ (oracleTrackedJump jumpCode (keep hNeg))
  refine ⟨m₁,_,r₁,⟨run₂.cast_pos (by rw [Stmt.size]; omega),?_,R₁.rel,
    (A₀.mono scratch_subset_writable).trans R₁.agree⟩,trace₂,keep,mem₁⟩
  have hFuel := oracleTrackedPrefixFuel (by omega : n₀+1 ≤ S.disp)
    (by omega : 1 ≤ c.cost+1) R₁.le
  exact le_trans (by omega) hFuel

private theorem tracked_iteFalse {c : Cond} {s₁ s₂ : Stmt} {t : ℕ} {r r' : Set ℤ}
    (hs : c.Safe S.lim σ) (hFalse : ¬ c.Holds σ) (hr : OracleNativeConditionReads σ r c)
    (ih : OracleCompilerTrackedSimulates S d s₂ σ σ' t r r') :
    OracleCompilerTrackedSimulates S d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r' := by
  intro pos q m ready B hFrame hZero hNeg hReady
  obtain ⟨hwc,_,hw₂⟩ := Stmt.width_ite_le_iff.mp B.width
  obtain ⟨testCode,_,_,elseCode⟩ := oracleTrackedIteCode B.codeAt
  have hpos : pos+(c.size+s₁.size S.F+1+s₂.size S.F) ≤ S.disp := B.below
  have hRead : OracleNativeConditionReads σ ready c := by
    cases c <;> exact ⟨hr.1.mono hReady,hr.2.mono hReady⟩
  obtain ⟨m₀,r₀,n₀,le₀,keep₀,A₀,trace₀,_,run₀⟩ :=
    oracleCompilerCondition_initialized c B.toFramed hFrame B.bounded hZero testCode hwc hs hRead
  obtain ⟨m₁,n₁,r₁,R₁,trace₁,keep₁,mem₁⟩ :=
    ih _ _ _ _ (oracleTrackedStart_sub B elseCode (by omega) hw₂ B.bounded (B.rel.same A₀))
      (hFrame.mono keep₀) (keep₀ hZero) (keep₀ hNeg) (hReady.trans keep₀)
  have run₀' := run₀ hFalse
  exact ⟨m₁,_,r₁,⟨(run₀'.trans R₁.run).cast_pos (by rw [Stmt.size]; omega),
    oracleTrackedPrefixFuel (by omega) (by omega) R₁.le,R₁.rel,
    (A₀.mono scratch_subset_writable).trans R₁.agree⟩,trace₀.trans run₀' trace₁,keep₀.trans keep₁,mem₁⟩

private theorem tracked_whileFalse {c : Cond} {s : Stmt} {r : Set ℤ}
    (hs : c.Safe S.lim σ) (hFalse : ¬ c.Holds σ) (hr : OracleNativeConditionReads σ r c) :
    OracleCompilerTrackedSimulates S d (.while c s) σ σ (c.cost+1) r r := by
  intro pos q m ready B hFrame hZero _ hReady
  obtain ⟨hwc,_⟩ := Stmt.width_while_le_iff.mp B.width
  have hRead : OracleNativeConditionReads σ ready c := by
    cases c <;> exact ⟨hr.1.mono hReady,hr.2.mono hReady⟩
  have hCode := B.codeAt
  simp only [compileStmt] at hCode
  obtain ⟨m₁,r₁,n₁,hTime,hKeep,hAgree,hTrace,_,hRun⟩ :=
    oracleCompilerCondition_initialized c B.toFramed hFrame B.bounded hZero
      hCode.left.left hwc hs hRead
  have hpos : pos+(c.size+s.size S.F+1) ≤ S.disp := B.below
  exact ⟨m₁,n₁,r₁,⟨(hRun hFalse).cast_pos (by rw [Stmt.size]; omega),
    oracleTrackedFuel (by omega) (by omega),(B.rel.same hAgree),
    hAgree.mono scratch_subset_writable⟩,hTrace,hKeep,hReady.trans hKeep⟩

private theorem tracked_whileTrue {c : Cond} {s : Stmt} {t₁ t₂ : ℕ} {r r₁ r₂ : Set ℤ}
    (hs : c.Safe S.lim σ) (hTrue : c.Holds σ) (hr : OracleNativeConditionReads σ r c)
    (hBody : Exec S.lim S.P d s σ σ₁ t₁)
    (ih₁ : OracleCompilerTrackedSimulates S d s σ σ₁ t₁ r r₁)
    (ih₂ : OracleCompilerTrackedSimulates S d (.while c s) σ₁ σ₂ t₂ r₁ r₂) :
    OracleCompilerTrackedSimulates S d (.while c s) σ σ₂ (c.cost+1+t₁+t₂) r r₂ := by
  intro pos q m ready B hFrame hZero hNeg hReady
  obtain ⟨hwc,hws⟩ := Stmt.width_while_le_iff.mp B.width
  have hRead : OracleNativeConditionReads σ ready c := by
    cases c <;> exact ⟨hr.1.mono hReady,hr.2.mono hReady⟩
  have code := B.codeAt
  simp only [compileStmt] at code
  obtain ⟨m₀,ready₀,n₀,le₀,keep₀,hScratch,trace₀,runTest,_⟩ :=
    oracleCompilerCondition_initialized c B.toFramed hFrame B.bounded hZero
      code.left.left hwc hs hRead
  have run₀ := runTest hTrue
  have bodyCode : CodeAt S.code (pos+c.size) (compileStmt S.toCodeLayout s (pos+c.size)) :=
    code.left.right.cast_pos (by rw [length_compileCond])
  have jumpCode : CodeAt S.code (pos+c.size+s.size S.F) [.bltz cNEG pos] :=
    code.right.cast_pos (by rw [List.length_append,length_compileCond,length_compileStmt]; omega)
  have hpos : pos+(c.size+s.size S.F+1) ≤ S.disp := B.below
  obtain ⟨m₁,n₁,ready₁,R₁,trace₁,keep₁,mem₁⟩ :=
    ih₁ _ _ _ _ (oracleTrackedStart_sub B bodyCode (by omega) hws B.bounded (B.rel.same hScratch))
      (hFrame.mono keep₀) (keep₀ hZero) (keep₀ hNeg) (hReady.trans keep₀)
  have keep := keep₀.trans keep₁
  have run₁ := run₀.trans R₁.run
  have run₂ := run₁.trans (steps_jump jumpCode R₁.rel.neg S.inRange_neg_one)
  have trace₂ := (trace₀.trans run₀ trace₁).trans run₁ (oracleTrackedJump jumpCode (keep hNeg))
  obtain ⟨m₃,n₃,ready₃,R₃,trace₃,keep₃,mem₃⟩ :=
    ih₂ _ _ _ _ (oracleTrackedStart_sub B B.codeAt B.below B.width
      (hBody.bounded B.bounded) R₁.rel) (hFrame.mono keep) (keep hZero) (keep hNeg) mem₁
  refine ⟨m₃,_,ready₃,⟨run₂.trans R₃.run,?_,R₃.rel,
    ((hScratch.mono scratch_subset_writable).trans R₁.agree).trans R₃.agree⟩,
    trace₂.trans run₂ trace₃,keep.trans keep₃,mem₃⟩
  have hFuel := oracleTrackedPrefixFuel (by omega : n₀+1 ≤ S.disp)
    (by omega : 1 ≤ c.cost+1) R₁.le
  rw [Nat.mul_add]
  exact Nat.add_le_add (le_trans (by omega) hFuel) R₃.le

private theorem oracleTrackedCallCode {raw : List Instr} {G : CodeLayout} {pos p x : ℕ}
    {args : List Expr} (h : CodeAt raw pos (compileStmt G (.call p args x) pos)) :
    CodeAt raw pos (callCode G p args (pos+callSize G.F args)) ∧
    CodeAt raw pos (argsCode args 0 ++ newFrame G.F args.length (pos+callSize G.F args)) ∧
    CodeAt raw (pos+(argsSize args+(2*G.F+4))) [.bltz cNEG (G.entry.getD p 0)] ∧
    CodeAt raw (pos+callSize G.F args) [.sub cADDR cFP (cPool (2*x)),.store cADDR cRET] := by
  have hCall := h.left
  rw [compileStmt,callCode] at h
  exact ⟨hCall,h.left.left,h.left.right.cast_pos (by
    simp +arith [length_argsCode,length_newFrame,callSize]),h.right.cast_pos (by
    simp +arith [length_argsCode,length_newFrame,callSize])⟩

private theorem oracleTrackedRoom_succ {pos q : ℕ} {s : Stmt} {m : ℤ → BitVec W}
    (B : Start S d s σ pos q m) (hd : d < S.lim.depth) :
    q+S.F+1+S.F+(S.F+1)*(S.lim.depth-(d+1)) ≤ S.Q := by
  have h := B.room
  rw [show S.lim.depth-d = S.lim.depth-(d+1)+1 by omega,Nat.mul_succ] at h
  omega

private theorem oracleTrackedEnter {pos q p x entry : ℕ} {args : List Expr}
    {m : ℤ → BitVec W} {ready r : Set ℤ}
    (B : Start S d (.call p args x) σ pos q m) (hFrame : OracleCompilerFrameInitialized S.toSizes q ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : r ⊆ ready)
    (hs : ∀ e ∈ args, e.Safe S.lim σ) (hr : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hHeight : ∀ i (hi : i < args.length), i+(args[i]).height ≤ S.F+2)
    (hd : d < S.lim.depth) (he : S.entry[p]? = some entry) :
    ∃ (out : ℤ → BitVec W) (next : Set ℤ),
      Steps S.code (callSize S.F args) ⟨pos,m⟩ ⟨entry,out⟩ ∧
      Rel S.toSizes ⟨frame (args.map (·.val σ)),σ.mem⟩ (q+S.F+1) out ∧
      out (cStack (q+S.F)) = wd W ((pos+callSize S.F args : ℕ) : ℤ) ∧
      AgreeOutside (Writable S.toSizes (q+S.F)) m out ∧
      OracleWordInitializationTrace S.code (callSize S.F args) ⟨pos,m⟩ ready next ∧
      OracleCompilerFrameInitialized S.toSizes (q+S.F+1) next ∧
      cStack (q+S.F) ∈ next ∧ ready ⊆ next := by
  obtain ⟨_,hCount,hw⟩ := Stmt.width_call_le_iff.mp B.width
  obtain ⟨callCodeAt,frameCode,jumpCode,_⟩ := oracleTrackedCallCode B.codeAt
  have hpos : pos+(callSize S.F args+2) ≤ S.disp := B.below
  have hQ : q+S.F+1+S.F ≤ S.Q :=
    (Nat.le_add_right _ _).trans (oracleTrackedRoom_succ B hd)
  rw [List.getD_eq_getElem?_getD,he,Option.getD_some] at jumpCode
  obtain ⟨vals,A⟩ := effects_argsCode B.toFramed args 0 hw hs (by omega)
  have A₁ := A.mono temps_subset_scratch
  obtain ⟨R,hRet,A₂⟩ := effects_newFrame (B.toFramed.same A₁) hQ args (by simpa using vals)
    (ret := pos+callSize S.F args) (by omega)
  let head := argsCode args 0 ++ newFrame S.F args.length (pos+callSize S.F args)
  have hRun := steps_straight head pos m frameCode
    (List.forall_mem_append.mpr ⟨straight_argsCode _ _,straight_newFrame _ _ _⟩)
  rw [show head.length = argsSize args+(2*S.F+4) by
    simp [head,length_argsCode,length_newFrame],show effects head m =
      effects (newFrame S.F args.length (pos+callSize S.F args)) (effects (argsCode args 0) m) by
    simp [head,effects_append]] at hRun
  have hJump := steps_jump jumpCode R.neg S.inRange_neg_one
  obtain ⟨hTrace,hCallee,hSlot⟩ :=
    oracleCompilerCall_initialization B.toFramed hFrame hZero hNeg args hw hs
      (fun e hm => (hr e hm).mono hReady) hHeight hCount (by omega) hQ callCodeAt
  have hLen : (callCode S.toCodeLayout p args (pos+callSize S.F args)).length = callSize S.F args := by
    simp [callCode,length_argsCode,length_newFrame,callSize,Nat.add_assoc] <;> omega
  rw [hLen] at hTrace
  exact ⟨_,_,(hRun.trans hJump).cast_count (by simp [callSize,Nat.add_assoc] <;> omega),R,hRet,
    (A₁.mono scratch_subset_writable).trans A₂,hTrace,hCallee,hSlot,
    oracleWordStraightInitialized_mono head m ready⟩

private theorem oracleTrackedLeave {pos q ret : ℕ} {m : ℤ → BitVec W} {ready : Set ℤ}
    (I : Framed S.toSizes σ (q+S.F+1) m)
    (hFrame : OracleCompilerFrameInitialized S.toSizes (q+S.F+1) ready)
    (hCode : CodeAt S.code pos (epilogue S.toCodeLayout))
    (hRet : m (cStack (q+S.F)) = wd W ret) (hRetReady : cStack (q+S.F) ∈ ready)
    (hlt : ret < S.disp) (hF : 0 < S.F) (hNeg : cNEG ∈ ready) :
    ∃ (out : ℤ → BitVec W) (final : Set ℤ),
      Steps S.code (epilogueSize+2*(ret+1)) ⟨pos,m⟩ ⟨ret,out⟩ ∧
      out cFP = wd W (cStack q) ∧ out cRET = wd W (σ.loc 0) ∧
      AgreeOutside (insert cFP (Scratch S.F)) m out ∧
      OracleWordInitializationTrace S.code (epilogueSize+2*(ret+1)) ⟨pos,m⟩ ready final ∧
      ready ⊆ final ∧ cRET ∈ final := by
  let R := I.rel
  have hQ := I.high
  have hN := S.offsets_le
  have run₁ := steps_load (i := cRET) hCode R.fp (S.inRange_stack (by omega))
  rw [R.loc_zero hF] at run₁
  have A₁ := (AgreeOutside.refl (Scratch S.F) m).update (a := cRET) (by cells) (wd W (σ.loc 0))
  have run₂ := run₁.trans (steps_add hCode.tail (R.same A₁).fp ((R.same A₁).pool 2 (by omega)))
  rw [cStack_succ_add] at run₂
  have A₂ := A₁.update (a := cADDR) (by cells) (wd W (cStack (q+S.F)))
  have run₃ := run₂.trans (steps_load hCode.tail.tail (Function.update_self _ _ _)
    (S.inRange_stack (by omega)))
  rw [A₂.read (by cells) hRet] at run₃
  have A₃ := A₂.update (a := cRR) (by cells) (wd W ret)
  have run₄ := run₃.trans (steps_add hCode.tail.tail.tail (R.same A₃).fp ((R.same A₃).pool _ hN))
  rw [Nat.add_assoc q,cStack_add] at run₄
  have run₅ := run₄.trans (steps_jump hCode.tail.tail.tail.tail
    (by cell_read using (R.same A₃).neg) S.inRange_neg_one)
  have run₆ := run₅.trans (steps_dispatcher S.dispatcherAt hlt S.fits.pool_lt _
    (by cell_read using (R.same A₃).one) (by cell_read))
  obtain ⟨trace₅,hResult,hAddress⟩ := oracleCompilerEpilogue_initialization I hFrame
    hRetReady hF hNeg hCode
  let head : List Instr := [.load cRET cFP,.add cADDR cFP (cPool 2),.load cRR cADDR,
      .add cFP cFP (cPool (2*(S.F+1)))]
  have kept := oracleWordStraightInitialized_mono head m ready
  have trace₆ := trace₅.trans run₅ (oracleCompilerDispatcher_initialization S.dispatcherAt
    hlt S.fits.pool_lt (by cell_read using (R.same A₃).one)
    (by cell_read) (kept hFrame.one) hAddress)
  exact ⟨_,_,run₆,by cell_read,by cell_read,
    ((A₃.mono (by cells)).update (by cells) _).update (by cells) _,trace₆,kept,hResult⟩

private theorem tracked_call {p x t : ℕ} {args : List Expr} {body : Stmt}
    {r r' : Set ℤ} (hs : ∀ e ∈ args, e.Safe S.lim σ)
    (hr : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hp : S.P[p]? = some body) (hd : d < S.lim.depth)
    (hHeight : ∀ i (hi : i < args.length), i+(args[i]).height ≤ S.F+2)
    (ih : OracleCompilerTrackedSimulates S (d+1) body
      ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t r r') :
    OracleCompilerTrackedSimulates S d (.call p args x) σ
      ⟨Function.update σ.loc x (σ'.loc 0),σ'.mem⟩ ((args.map Expr.cost).sum+2+t) r r' := by
  intro pos q m ready B hFrame hZero hNeg hReady
  obtain ⟨hx,_,_⟩ := Stmt.width_call_le_iff.mp B.width
  obtain ⟨entry,hEntry,procCode,hEnd⟩ := S.bodyAt p body hp
  obtain ⟨_,_,_,resultCode⟩ := oracleTrackedCallCode B.codeAt
  have hpos : pos+(callSize S.F args+2) ≤ S.disp := B.below
  have hq := B.low
  have hroom := oracleTrackedRoom_succ B hd
  obtain ⟨m₁,ready₁,run₁,R₁,hRet,A₁,trace₁,frame₁,slot₁,keep₁⟩ :=
    oracleTrackedEnter B hFrame hZero hNeg hReady hs hr hHeight hd hEntry
  obtain ⟨m₂,n₂,ready₂,R₂,trace₂,keep₂,mem₂⟩ := ih entry (q+S.F+1) m₁ ready₁
    ⟨⟨R₁,by omega,by omega⟩,procCode.left,by omega,S.width body (List.mem_of_getElem? hp),
      bounded_callFrame B.bounded args hs,hroom⟩
    frame₁ (keep₁ hZero) (keep₁ hNeg) (hReady.trans keep₁)
  have hRet₂ := R₂.agree.read (a := cStack (q+S.F)) (by cells) hRet
  have keep₁₂ := keep₁.trans keep₂
  obtain ⟨m₃,ready₃,run₃,hFP,hResult,A₃,trace₃,keep₃,hRET⟩ :=
    oracleTrackedLeave ⟨R₂.rel,by omega,by omega⟩ (frame₁.mono keep₂)
      (procCode.right.cast_pos (by rw [length_compileStmt])) hRet₂ (keep₂ slot₁)
      (by omega) (Nat.zero_lt_of_lt hx) (keep₁₂ hNeg)
  have A : AgreeOutside (Writable S.toSizes (q+S.F)) m m₃ :=
    (A₁.trans (R₂.agree.mono (writable_subset_writable (by omega)))).trans
      (A₃.mono (Set.insert_subset (by cells) scratch_subset_writable))
  have I₃ : Framed S.toSizes ⟨σ.loc,σ'.mem⟩ q m₃ := ⟨R₂.rel.of_agreeOutside A₃ (by cells) hFP
    (fun y hy => A.read (by cells) (B.rel.loc y hy))
    (fun a ha => A₃.read (by cells) (R₂.rel.mem a ha)),hq,B.high⟩
  have keep₁₃ := keep₁₂.trans keep₃
  obtain ⟨hSave,hSaveFinal⟩ :=
    oracleCompilerSaveLocal_initialized I₃ (hFrame.mono keep₁₃) hx hRET
  obtain ⟨out,run₄,R₄,A₄⟩ := steps_setVar I₃ hx resultCode hResult (by cells)
  have trace₄ := oracleWordStraight_initialization resultCode (by simp [Straight]) hSave
  change OracleWordInitializationTrace S.code 2 ⟨pos+callSize S.F args,m₃⟩ ready₃ _ at trace₄
  rw [hSaveFinal] at trace₄
  have keep₄ : ready₃ ⊆ insert cADDR ready₃ := Set.subset_insert ..
  have run₁₂ := run₁.trans R₂.run
  have run₁₃ := run₁₂.trans run₃
  have hTrace := (((trace₁.trans run₁ trace₂).trans run₁₂ trace₃).trans run₁₃ trace₄)
  refine ⟨out,_,_,⟨(run₁₃.trans run₄).cast_pos (by rw [Stmt.size,Nat.add_assoc]),?_,R₄,
      (A.mono (writable_subset_writable (by omega))).trans A₄⟩,hTrace,keep₁₃.trans keep₄,
    mem₂.trans (keep₃.trans keep₄)⟩
  rw [Nat.mul_add (stepsPerStep S.disp),Nat.mul_add (stepsPerStep S.disp)]
  have hFuel : stepsPerStep S.disp*2 = 4*S.disp := by unfold stepsPerStep; omega
  have hBodyFuel := R₂.le
  omega

/-- Check placement of arguments in the compiler's temporary cells along
with the set of linked procedures for which this check will be reused. -/
def oracleCompilerCallsFit (F : ℕ) (allowed : ℕ → Bool) : Stmt → Bool
  | .seq a b | .ite _ a b => oracleCompilerCallsFit F allowed a && oracleCompilerCallsFit F allowed b
  | .while _ body => oracleCompilerCallsFit F allowed body
  | .call p args _ => allowed p &&
      (List.finRange args.length).all (fun i => decide (i.val+args[i.val].height ≤ F+2))
  | _ => true

/-- The existing compiler simulation with a checked initialization trace.
The procedure-body syntax checks only constrain argument temporary placement. -/
theorem oracleCompilerTracked_sim {W : ℕ} (S : Setting W) {d t : ℕ}
    {s : Stmt} {σ σ' : State} {r r' : Set ℤ} {allowed : ℕ → Bool}
    (h : OracleNativeInitializedExec S.lim S.P d s σ σ' t r r')
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hFit : oracleCompilerCallsFit S.F allowed s = true) :
    OracleCompilerTrackedSimulates S d s σ σ' t r r' := by
  induction h with
  | skip => exact tracked_skip
  | set hs hr => exact tracked_set hs hr
  | store ha he hAddr hra hre => exact tracked_store ha he hAddr hra hre
  | seq h₁ _ ih₁ ih₂ =>
    obtain ⟨fit₁,fit₂⟩ := Bool.and_eq_true_iff.mp hFit
    exact tracked_seq h₁.exec (ih₁ fit₁) (ih₂ fit₂)
  | iteTrue hs hTrue hr _ ih =>
    exact tracked_iteTrue hs hTrue hr (ih (Bool.and_eq_true_iff.mp hFit).1)
  | iteFalse hs hFalse hr _ ih =>
    exact tracked_iteFalse hs hFalse hr (ih (Bool.and_eq_true_iff.mp hFit).2)
  | whileFalse hs hFalse hr => exact tracked_whileFalse hs hFalse hr
  | whileTrue hs hTrue hr h₁ _ ih₁ ih₂ =>
    exact tracked_whileTrue hs hTrue hr h₁.exec (ih₁ hFit) (ih₂ hFit)
  | call hs hr hp hd _ ih =>
    obtain ⟨hAllowed,hArgs⟩ := Bool.and_eq_true_iff.mp hFit
    refine tracked_call hs hr hp hd ?_ (ih (hProc _ _ hAllowed hp))
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hArgs ⟨i,hi⟩ (List.mem_finRange ⟨i,hi⟩))

/-- Every linked coefficient procedure fits the same argument frame.
Only a native initialized execution is needed to obtain its machine trace. -/
theorem oracleLightCoefficientNative_tracked {W : ℕ} (S : Setting W)
    (hProgram : S.P = oracleLightCoefficientProcedures) (hWidth : S.F = 19)
    {d t : ℕ} {body : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (hFit : oracleCompilerCallsFit 19 (fun _ => true) body = true)
    (hInit : OracleNativeInitializedExec S.lim S.P d body σ σ' t r r') :
    OracleCompilerTrackedSimulates S d body σ σ' t r r' := by
  have hBodies : oracleLightCoefficientProcedures.all
      (oracleCompilerCallsFit 19 (fun _ => true)) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := fun _ => true) hInit ?_ ?_
  · intro p b _ hb
    rw [hWidth]
    exact List.all_eq_true.mp hBodies b (hProgram ▸ List.mem_of_getElem? hb)
  · rwa [hWidth]

/-- The linked packing bodies have initialized native and compiled
executions using the existing 19-word compiler frame. -/
theorem oracleLightPackingBody_tracked {W : ℕ} (S : Setting W)
    (hProgram : S.P = oracleLightCoefficientProcedures)
    (hWidth : S.F = 19) {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (hRun : Exec S.lim S.P d (walshRuntimeTrialPackingBody 1 2) σ σ' t) :
    ∃ r', OracleCompilerTrackedSimulates S d (walshRuntimeTrialPackingBody 1 2) σ σ' t r r' := by
  have hRun' : Exec S.lim (oracleLightCoefficientProcedures ++ []) d
      (walshRuntimeTrialPackingBody 1 2) σ σ' t := by
    simpa only [hProgram,List.append_nil] using hRun
  obtain ⟨r',hInit⟩ := oracleLightPackingBody_initialized (r := r) hRun'
  exact ⟨r',oracleLightCoefficientNative_tracked S hProgram hWidth (by decide)
    (by simpa only [hProgram,List.append_nil] using hInit)⟩

/-- The first main statement includes the actual packing call and its
return to the main frame. It needs only the two live heap header cells. -/
theorem oracleLightPackingStmt_tracked {W : ℕ} (S : Setting W)
    (hProgram : S.P = oracleLightCoefficientProcedures) (hWidth : S.F = 19)
    {d t : ℕ} {σ σ' : State} {r : Set ℤ} (h85 : (85 : ℤ) ∈ r) (h93 : (93 : ℤ) ∈ r)
    (hRun : Exec S.lim S.P d (oracleLightPackingStmt 3) σ σ' t) :
    ∃ r', OracleCompilerTrackedSimulates S d (oracleLightPackingStmt 3) σ σ' t r r' := by
  unfold oracleLightPackingStmt at hRun ⊢
  cases hRun with
  | call hs hp hd hBody =>
    have hEntry : S.P[3]? = some (walshRuntimeTrialPackingBody 1 2) := by
      rw [hProgram]
      rfl
    rw [hEntry,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hCallee⟩ := oracleLightPackingBody_tracked S hProgram hWidth (r := r) hBody
    refine ⟨r',tracked_call hs ?_ hEntry hd ?_ hCallee⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      all_goals simp [OracleNativeExpressionReads,Expr.val,h85,h93]
    · intro i hi
      change i < 4 at hi
      rw [hWidth]
      interval_cases i <;> decide +revert

private theorem oracleTrackedPackingReady {W : ℕ} (x : OracleInst) (mem : ℤ → BitVec W)
    (F N : ℕ) :
    let boot := effects oracleLightKernelBootstrap mem
    let ready := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    ({cZERO,cNEG,85,93} : Set ℤ) ⊆
      oracleWordStraightInitialized (oracleLightCompilerStart F N) boot ready := by
  intro boot ready i hi
  have h85 : (85 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨2,by change 2 < 6; decide,by norm_num⟩))
  apply oracleWordStraightInitialized_mono (oracleLightCompilerStart F N) boot ready
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl|rfl
  all_goals simp [ready,oracleLightKernelBootstrap,headStraight,
    oracleWordStraightInitialized,oracleWordInitializedAfter,h85]

/-- Reuse the verified startup frame and live addresses to run a tracked
native stage at the compiler's main entry. -/
theorem oracleCompilerTracked_afterBoot {W : ℕ} (S : Setting W)
    {x : OracleInst} {mem : ℤ → BitVec W} {d t : ℕ} {s : Stmt} {σ' : State}
    {native native' : Set ℤ}
    (hComp : OracleCompilerTrackedSimulates S d s
      ⟨frame [0,x.n,x.p],fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt⟩
      σ' t native native')
    (hReady : native ⊆ oracleWordStraightInitialized oracleLightKernelBootstrap mem
      (oracleLightInputCells x)) :
    let boot := effects oracleLightKernelBootstrap mem
    let m := effects (oracleLightCompilerStart S.F S.disp) boot
    let ready₀ := oracleWordStraightInitialized (oracleLightCompilerStart S.F S.disp) boot
      (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
    Start S d s ⟨frame [0,x.n,x.p],fun i : ℕ => (boot i).toInt⟩ 16 mainFrame m →
    ∃ out n ready, Finished S s σ' t 16 mainFrame m out n ∧
      OracleWordInitializationTrace S.code n ⟨16,m⟩ ready₀ ready ∧ native' ⊆ ready := by
  intro boot m ready₀ B
  have hBoot : ({cZERO,cNEG,85,93} : Set ℤ) ⊆ ready₀ :=
    oracleTrackedPackingReady x mem S.F S.disp
  have hFrame := oracleLightCompilerStart_frameInitialized S.toSizes
    (effects oracleLightKernelBootstrap mem)
    (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
  have hKeep := oracleWordStraightInitialized_mono (oracleLightCompilerStart S.F S.disp) boot
    (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
  obtain ⟨out,n,ready,F,hTrace,_,hLive⟩ := hComp _ _ _ ready₀ B hFrame
    (@hBoot cZERO (by simp)) (@hBoot cNEG (by simp)) (hReady.trans hKeep)
  exact ⟨out,n,ready,F,hTrace,hLive⟩

private theorem oracleTrackedPackingAfterBoot
    {W : ℕ} (S : Setting W) {x : OracleInst} {mem : ℤ → BitVec W}
    {d t : ℕ} {σ' : State} {native' : Set ℤ}
    (hComp : OracleCompilerTrackedSimulates S d (oracleLightPackingStmt 3)
      ⟨frame [0,x.n,x.p],fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt⟩
      σ' t ({85,93} : Set ℤ) native') :
    let boot := effects oracleLightKernelBootstrap mem
    let m := effects (oracleLightCompilerStart S.F S.disp) boot
    let ready₀ := oracleWordStraightInitialized (oracleLightCompilerStart S.F S.disp) boot
      (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
    Start S d (oracleLightPackingStmt 3)
      ⟨frame [0,x.n,x.p],fun i : ℕ => (boot i).toInt⟩ 16 mainFrame m →
    ∃ out n ready, Finished S (oracleLightPackingStmt 3) σ' t 16 mainFrame m out n ∧
      OracleWordInitializationTrace S.code n ⟨16,m⟩ ready₀ ready := by
  intro boot m ready₀ B
  have hBoot : ({cZERO,cNEG,85,93} : Set ℤ) ⊆ ready₀ :=
    oracleTrackedPackingReady x mem S.F S.disp
  have hFrame := oracleLightCompilerStart_frameInitialized S.toSizes
    (effects oracleLightKernelBootstrap mem)
    (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
  have hSubset : ({85,93} : Set ℤ) ⊆ {cZERO,cNEG,85,93} :=
    fun _ hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hi)
  obtain ⟨out,n,ready,F,hTrace,_,_⟩ := hComp _ _ _ ready₀ B hFrame
    (@hBoot cZERO (by simp)) (@hBoot cNEG (by simp)) (hSubset.trans hBoot)
  exact ⟨out,n,ready,F,hTrace⟩

/-- Execute startup and the entire packing stage of the fixed coefficient
program. The trace starts at the host's input cells and ends after the actual
packing call returns to main. -/
theorem oracleLightCoefficientRaw_packingStage
    {W : ℕ} {x : OracleInst} {mem : ℤ → BitVec W}
    {lim : Limits} {d Q : ℕ}
    (hp : 0 < x.p) (hw : 0 < W) (hInput : OracleLightRawInput x mem)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(W-1))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : 128+3*(x.n*x.n)+x.len+10 ≤ lim.space)
    (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hFit : Fits W lim (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp Q)
    (hRoom : mainFrame+19+20*(lim.depth-d) ≤ Q)
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim) :
    let S := oracleCompilerSetting oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
      lim Q hFit oracleLightCoefficientDispatcherRoom oracleLightCoefficientFrameWidths.2
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    let stop := 16+(oracleLightPackingStmt 3).size 19
    ∃ (out : ℤ → BitVec W) (n : ℕ) (ready : Set ℤ) (σ' : State),
      n ≤ 16+(S.disp+19+9)+1+stepsPerStep S.disp*oracleLightPackingEntryTime x ∧
      Steps oracleLightCoefficientRaw n ⟨0,mem⟩ ⟨stop,out⟩ ∧
      OracleWordInitializationTrace oracleLightCoefficientRaw n ⟨0,mem⟩ (oracleLightInputCells x) ready ∧
      Rel S.toSizes σ' mainFrame out ∧
      OracleLightPackingResult x hp μ (128+3*(x.n*x.n)+x.len) σ' := by
  intro S μ stop
  have hPool : 2*mainFrame ≤ S.disp := by
    have hDisp : 40 ≤ S.disp := oracleLightCoefficientDispatcherRoom
    unfold mainFrame
    omega
  have hPos := oracleCompilerCode_positions oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
  have hMain : CodeAt S.code 16 (compileStmt S.toCodeLayout (oracleLightPackingStmt 3) 16) :=
    hPos.mainAt.left.left
  have hBelow : 16+(oracleLightPackingStmt 3).size 19 ≤ S.disp := by
    have h := oracleCompilerDisp_lower oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
    change oracleCompilerBodiesPos 19 oracleLightCoefficientEntry ≤ S.disp at h
    simp only [oracleCompilerBodiesPos,oracleLightCoefficientEntry,Stmt.size] at h
    omega
  have hWidth : (oracleLightPackingStmt 3).width ≤ S.F := by change _ ≤ 19; decide
  have hWidth₀ : 3 ≤ S.F := by change 3 ≤ 19; decide
  obtain ⟨startRun,startTrace,B⟩ :=
    oracleLightCompilerBootstrap_main S d _ (oracleLightPackingStmt 3) hInput
      hWidth₀ hPool S.inRange_neg_one hPos.bootstrap hPos.enter hPos.startup hPos.startReturn
      hMain hBelow hWidth hBounded hRoom
  have hNative := oracleLightPackingEntry_ends (suffix :=
    oracleLightCoefficientProcedures.drop oracleLightPackingProcedures.length)
    hp hw hInput hSigned hDepth hSpace hDst hs hsn hpn hWord
  have hProgram : oracleLightPackingProcedures ++
      oracleLightCoefficientProcedures.drop oracleLightPackingProcedures.length = S.P := rfl
  rw [hProgram] at hNative
  obtain ⟨σ',t,hExec,hTime,hResult⟩ := hNative
  obtain ⟨_,hComp⟩ := oracleLightPackingStmt_tracked S rfl rfl
    (r := ({85,93} : Set ℤ)) (by simp) (by simp) hExec
  obtain ⟨out,n,ready,F,hTrace⟩ := oracleTrackedPackingAfterBoot S hComp B
  exact ⟨out,_,ready,σ',Nat.add_le_add_left
    (F.le.trans (Nat.mul_le_mul_left _ hTime)) _,startRun.trans F.run,
    startTrace.trans startRun hTrace,F.rel,hResult⟩

end APSPResearch

end

/-! ### merged from `OracleLightResidueInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam

private def oracleResidueRound (pMod : ℕ) : Stmt :=
  (.call pMod [v 4 *' M (v 0 +' v 6),v 3,v 5] 7 ;;
   .store (v 1 +' v 6) (v 7)) ;;
  .set 6 (v 6 +' k 1)

private def oracleResidueScan (pMod : ℕ) : Stmt :=
  .while (v 6 <' v 2) (oracleResidueRound pMod)

private def oracleInitializedRange (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r

private theorem oracleInitializedRange.mono {r s : Set ℤ} {base len : ℤ}
    (h : oracleInitializedRange r base len) (hKeep : r ⊆ s) :
    oracleInitializedRange s base len :=
  fun i hi hlo => hKeep (h i hi hlo)

private theorem oracleResidueRound_initialized
    {lim : Limits} {P : Program} {d t pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody) (h : Exec lim P d (oracleResidueRound pMod) σ σ' t)
    (hj : 0 ≤ σ.loc 6) (hRun : σ.loc 6 < σ.loc 2)
    (hSource : oracleInitializedRange r (σ.loc 0) (σ.loc 2))
    (hDst : oracleInitializedRange r (σ.loc 1) (σ.loc 6)) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleResidueRound pMod) σ σ' t r r' ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2 ∧
      σ'.loc 6 = σ.loc 6+1 ∧ oracleInitializedRange r' (σ.loc 1) (σ.loc 6+1) := by
  unfold oracleResidueRound at h ⊢
  cases h with
  | seq hStep hInc =>
    cases hStep with
    | seq hCall hStore =>
      cases hCall with
      | call hs hBody hd hModRun =>
        rw [hMod,Option.some.injEq] at hBody
        cases hBody
        obtain ⟨r₁,hMod'⟩ := oracleLightEmod_initialized (r := r) hModRun
        have hKeep := hMod'.keeps
        have hCell := hSource _ hj hRun
        have hReads : ∀ e ∈ [v 4 *' M (v 0 +' v 6), v 3, v 5],
            OracleNativeExpressionReads σ r e := by
          intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,hCell]
        cases hStore with
        | store ha hv hAddr =>
          cases hInc with
          | set hIncSafe =>
            let r₂ := insert (σ.loc 1+σ.loc 6) r₁
            refine ⟨r₂,.seq (.seq (.call hs hReads hMod hd hMod')
              (.store ha hv hAddr (by trivial) (by trivial))) (.set hIncSafe (by trivial)),?_⟩
            refine ⟨by simp,by simp,by simp,by simp [Expr.val,Op.eval],?_⟩
            intro i hi hlt
            rcases eq_or_ne i (σ.loc 6) with rfl | hne
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (hKeep (hDst i hi (by omega)))

private theorem oracleResidueScan_initialized
    {lim : Limits} {P : Program} {d t pMod : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody)
    (h : Exec lim P d s σ σ' t) (hCode : s = oracleResidueScan pMod)
    (hj : 0 ≤ σ.loc 6) (hSource : oracleInitializedRange r (σ.loc 0) (σ.loc 2))
    (hDst : oracleInitializedRange r (σ.loc 1) (σ.loc 6)) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' ∧
      oracleInitializedRange r' (σ.loc 1) (σ.loc 2) := by
  unfold oracleResidueScan at hCode
  induction h generalizing r with
  | whileFalse hs hFalse =>
    cases hCode
    refine ⟨r,.whileFalse hs hFalse (by trivial),?_⟩
    intro i hi hlt
    exact hDst i hi (by
      simp only [Cond.Holds,Expr.val] at hFalse
      omega)
  | whileTrue hs hTrue hRound _ _ ihTail =>
    cases hCode
    obtain ⟨r₁,hr,h0,h1,h2,h6,hD₁⟩ :=
      oracleResidueRound_initialized hMod hRound hj (by exact hTrue) hSource hDst
    have hS₁ := hSource.mono hr.keeps
    obtain ⟨r₂,ht,hD₂⟩ := ihTail rfl (by omega) (by rwa [h0,h2])
      (by rwa [h1,h6])
    exact ⟨r₂,.whileTrue hs hTrue (by trivial) hr ht,by rwa [h1,h2] at hD₂⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The residue scan initializes every destination word and reads only
the live source entries and the remainder routine's own temporary table. -/
theorem oracleOperandResidues_initialized
    {lim : Limits} {P : Program} {d t pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleOperandResiduesBody pMod) σ σ' t)
    (hSource : ∀ i : ℤ, 0 ≤ i → i < σ.loc 2 → σ.loc 0+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleOperandResiduesBody pMod) σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 2 → σ.loc 1+i ∈ r' := by
  change Exec lim P d (.seq (.seq (.set 6 (k 0)) (oracleResidueScan pMod)) (.set 0 (k 0))) σ σ' t at h
  cases h with
  | seq hScan hExit =>
    cases hScan with
    | seq hZero hLoop =>
      cases hZero with
      | set hInit =>
        obtain ⟨r',hLoop',hDst⟩ := oracleResidueScan_initialized hMod hLoop rfl
          (by change (0 : ℤ) ≤ 0; decide) (by simpa [oracleInitializedRange] using hSource)
          (fun i hi hlt => by change i < 0 at hlt; omega)
        cases hExit with
        | set hs =>
          refine ⟨r',.seq (.seq (.set hInit (by trivial)) hLoop') (.set hs (by trivial)),?_⟩
          simpa [oracleInitializedRange] using hDst

/-- The linked two-sided cache has initialized outputs for both operand scans. -/
theorem walshTrialCache_initialized
    {lim : Limits} {P : Program} {d t pResidues pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody)
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (h : Exec lim P d (walshTrialCacheBody pResidues) σ σ' t)
    (hBC : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4*σ.loc 4 → σ.loc 0+i ∈ r)
    (hAC : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4*σ.loc 4 → σ.loc 1+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTrialCacheBody pResidues) σ σ' t r r' ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 4*σ.loc 4 → σ.loc 2+i ∈ r') ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 4*σ.loc 4 → σ.loc 3+i ∈ r') := by
  unfold walshTrialCacheBody at h ⊢
  cases h with
  | seq hSize hTail =>
    cases hSize with
    | set hSizeSafe =>
      cases hTail with
      | seq hLeft hRight =>
        cases hLeft with
        | call hs hb hd hbRun =>
          rw [hResidues,Option.some.injEq] at hb
          cases hb
          have hSrc := hBC
          obtain ⟨r₁,hbRun',hbDest⟩ := oracleOperandResidues_initialized hMod hbRun (r := r)
            (by simpa [frame,Expr.val,Op.eval] using hSrc)
          cases hRight with
          | call hsa ha hda haRun =>
            rw [hResidues,Option.some.injEq] at ha
            cases ha
            have hAC' (i : ℤ) (hi : 0 ≤ i) (hEnd : i < σ.loc 4*σ.loc 4) : σ.loc 1+i ∈ r₁ :=
              hbRun'.keeps (hAC i hi hEnd)
            obtain ⟨r₂,haRun',haDest⟩ := oracleOperandResidues_initialized hMod haRun
              (by simpa [frame,Expr.val,Op.eval] using hAC')
            have hBC' : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4*σ.loc 4 → σ.loc 2+i ∈ r₁ := by
              simpa [frame,Expr.val,Op.eval] using hbDest
            refine ⟨r₂,.seq (.set hSizeSafe (by trivial)) (.seq
              (.call hs ?_ hResidues hd hbRun') (.call hsa ?_ hResidues hda haRun')),
              fun i hi hj => haRun'.keeps (hBC' i hi hj),?_⟩
            · intro e he
              simp only [List.mem_cons,List.not_mem_nil,or_false] at he
              rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
            · intro e he
              simp only [List.mem_cons,List.not_mem_nil,or_false] at he
              rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
            · simpa [frame,Expr.val,Op.eval] using haDest

/-- The main cache statement consumes the bootstrapped header and the
two loaded matrix intervals, and initializes the two adjacent caches. -/
theorem oracleLightCacheStmt_initialized
    {lim : Limits} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim oracleLightCoefficientProcedures d (oracleLightCacheStmt 6) σ σ' t)
    (hHeader : ({83,86,87,90,91,93} : Set ℤ) ⊆ r)
    (hArea : σ.mem 87 = σ.mem 83*σ.mem 83)
    (hBC : ∀ i : ℤ, 0 ≤ i → i < σ.mem 87 → σ.mem 90+i ∈ r)
    (hAC : ∀ i : ℤ, 0 ≤ i → i < σ.mem 87 → σ.mem 91+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (oracleLightCacheStmt 6) σ σ' t r r' ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.mem 87 → σ.mem 93+10+i ∈ r') ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.mem 87 → σ.mem 93+10+σ.mem 87+i ∈ r') := by
  have h83 : (83 : ℤ) ∈ r := hHeader (by simp)
  have h86 : (86 : ℤ) ∈ r := hHeader (by simp)
  have h87 : (87 : ℤ) ∈ r := hHeader (by simp)
  have h90 : (90 : ℤ) ∈ r := hHeader (by simp)
  have h91 : (91 : ℤ) ∈ r := hHeader (by simp)
  have h93 : (93 : ℤ) ∈ r := hHeader (by simp)
  unfold oracleLightCacheStmt at h ⊢
  cases h with
  | seq hN hTail =>
    cases hN with
    | set hSize =>
      cases hTail with
      | seq hL hTail =>
        cases hL with
        | set hLeft =>
          cases hTail with
          | seq hR hTail =>
            cases hR with
            | set hRight =>
              cases hTail with
              | seq hFr hCall =>
                cases hFr with
                | set hFree =>
                  cases hCall with
                  | call hs hp hd hCache =>
                    have hEntry : oracleLightCoefficientProcedures[6]? = some (walshTrialCacheBody 5) := rfl
                    rw [hEntry,Option.some.injEq] at hp
                    cases hp
                    obtain ⟨r',hCache',hL',hR'⟩ := walshTrialCache_initialized
                      (pMod := 4) rfl rfl hCache (r := r)
                      (by simpa [frame,Expr.val,Op.eval,← hArea] using hBC)
                      (by simpa [frame,Expr.val,Op.eval,← hArea] using hAC)
                    refine ⟨r',.seq (.set hSize ?_) (.seq (.set hLeft ?_) (.seq
                      (.set hRight (by trivial)) (.seq (.set hFree (by trivial))
                      (.call hs ?_ hEntry hd hCache')))),?_,?_⟩
                    · exact ⟨trivial,h87⟩
                    · exact ⟨⟨trivial,h93⟩,trivial⟩
                    · intro e he
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        simp [OracleNativeExpressionReads,Expr.val,h83,h86,h90,h91]
                    · simpa [frame,Expr.val,Op.eval,← hArea] using hL'
                    · simpa [frame,Expr.val,Op.eval,← hArea] using hR'

private theorem oracleLightPackingStmt_native_initialized
    {lim : Limits} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim oracleLightCoefficientProcedures d (oracleLightPackingStmt 3) σ σ' t)
    (hHeader : ({83,85,86,87,90,91,93} : Set ℤ) ⊆ r) :
    ∃ r', OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (oracleLightPackingStmt 3) σ σ' t r r' ∧
        ∀ i : ℕ, i < 10 → σ.mem 93+i ∈ r' := by
  unfold oracleLightPackingStmt at h ⊢
  cases h with
  | call hs hp hd hc =>
    have hEntry : oracleLightCoefficientProcedures[3]? = some (walshRuntimeTrialPackingBody 1 2) := rfl
    rw [hEntry,Option.some.injEq] at hp
    cases hp
    have hEq : oracleLightCoefficientProcedures = oracleLightCoefficientProcedures ++ [] :=
      (List.append_nil _).symm
    have hc' := hEq ▸ hc
    obtain ⟨r',hBody⟩ := oracleLightPackingBody_initialized (r := r) hc'
    refine ⟨r',.call hs ?_ hEntry hd (by simpa using hBody),?_⟩
    · have h85 : (85 : ℤ) ∈ r := hHeader (by simp)
      have h93 : (93 : ℤ) ∈ r := hHeader (by simp)
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,h85,h93]
    · intro i hi
      simpa [frame,Expr.val] using oraclePackingBody_written
        (pLog := 0) rfl rfl hBody i hi

set_option maxHeartbeats 1200000 in
/-- The full native prefix initializes both caches starting from the live
bootstrapped header and the input matrix cells. -/
theorem oracleLightCachePrefix_initialized
    {W : ℕ} {x : Light.Filter2.OracleInst} {mem : ℤ → BitVec W}
    {lim : Limits} {d : ℕ} {r : Set ℤ}
    (hp : 0 < x.p) (hw : 0 < W) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(W-1))
    (hDepth : d+2 < lim.depth) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hMod : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)))
    (hHeader : ({83,85,86,87,90,91,93} : Set ℤ) ⊆ r)
    (hBC : ∀ i < x.n*x.n, ((128+x.n*x.n+i : ℕ) : ℤ) ∈ r)
    (hAC : ∀ i < x.n*x.n, ((128+2*(x.n*x.n)+i : ℕ) : ℤ) ∈ r) :
    let μ : ℕ → ℤ := fun i =>
      (ThreeSumApsp.WordRam.effects oracleLightKernelBootstrap mem i).toInt
    let n := x.n*x.n
    let left := 128+3*n+x.len+10
    let right := left+n
    ∃ (out : State) (t : ℕ) (r' : Set ℤ), t ≤ oracleLightCacheEntryTime x ∧
      OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
        (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6) ⟨frame [0,x.n,x.p],μ⟩ out t r r' ∧
      OracleLightCacheResult x hp μ out ∧
      (∀ i < 10, ((128+3*n+x.len+i : ℕ) : ℤ) ∈ r') ∧
      (∀ i < n, ((left+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < n, ((right+i : ℕ) : ℤ) ∈ r') := by
  intro μ n left right
  let tail := oracleLightCoefficientProcedures.drop oracleLightCacheProcedures.length
  have hP : oracleLightCacheProcedures ++ tail = oracleLightCoefficientProcedures := rfl
  have hRun := oracleLightCacheEntry_ends (suffix := tail)
    hp hw hInput hData hSigned hDepth hs hsn hpn hWord hMod
  rw [hP] at hRun
  obtain ⟨out,t,hExec,hTime,hResult⟩ := hRun
  have hSpace := hMod.space
  have hRoom : 128+3*(x.n*x.n)+x.len+10 ≤ lim.space := by have := hMod.free; omega
  have hPack := oracleLightPackingEntry_ends (suffix :=
    oracleLightCoefficientProcedures.drop oracleLightPackingProcedures.length)
    hp hw hInput hSigned hDepth hSpace hRoom hs hsn hpn hWord
  have hQ : oracleLightPackingProcedures ++
      oracleLightCoefficientProcedures.drop oracleLightPackingProcedures.length =
        oracleLightCoefficientProcedures := rfl
  rw [hQ] at hPack
  obtain ⟨packed,tPack,hPackRun,_,hPackResult⟩ := hPack
  -- The native cache result follows the same packing execution.
  cases hExec with
  | seq hFirst hCache =>
    obtain ⟨he,_⟩ := oracleNativeExec_unique hFirst hPackRun
    cases he
    -- Use the syntactic no-heap-read theorem for the callee; the entry's
    -- only additional read addresses are the two live header cells.
    have hFirst' := oracleLightPackingStmt_native_initialized hFirst hHeader
    obtain ⟨r₁,hFirst',hPackReady⟩ := hFirst'
    have hKeep : SameOutside μ _ (128+3*(x.n*x.n)+x.len) 10 :=
      hPackResult.2.2.2.2.2.2.2.1
    have hAddr := oracleLightKernelBootstrap_addresses hw hInput hSigned
    have hInput' := oracleLightKernelBootstrap_preserves x mem hInput
    have hHeader' : ({83,86,87,90,91,93} : Set ℤ) ⊆ r₁ := by
      intro i hi
      apply hFirst'.keeps
      apply hHeader
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi ⊢
      tauto
    have hBCAddr := (hKeep 90 (by unfold Outside; omega)).trans hAddr.2.1
    have hACAddr := (hKeep 91 (by unfold Outside; omega)).trans hAddr.2.2.1
    have hDstAddr := (hKeep 93 (by unfold Outside; omega)).trans hAddr.2.2.2.2
    have hN : μ 83 = (x.n : ℤ) := hInput'.1 0 (by change 0 < 6; decide)
    have hArea : μ 87 = (n : ℤ) := hInput'.1 4 (by change 4 < 6; decide)
    have hN' := (hKeep 83 (by unfold Outside; omega)).trans hN
    have hArea' := (hKeep 87 (by unfold Outside; omega)).trans hArea
    have hb (i : ℤ) (hi : 0 ≤ i) (hlt : i < packed.mem 87) : packed.mem 90+i ∈ r₁ := by
      rw [hBCAddr]
      rw [hArea'] at hlt
      have hin : i.toNat < n := by omega
      have h := hFirst'.keeps (hBC _ hin)
      simpa [Nat.cast_add,Int.toNat_of_nonneg hi] using h
    have ha (i : ℤ) (hi : 0 ≤ i) (hlt : i < packed.mem 87) : packed.mem 91+i ∈ r₁ := by
      rw [hACAddr]
      rw [hArea'] at hlt
      have hin : i.toNat < n := by omega
      have h := hFirst'.keeps (hAC _ hin)
      simpa [Nat.cast_add,Int.toNat_of_nonneg hi] using h
    obtain ⟨r₂,hCache',hL,hR⟩ := oracleLightCacheStmt_initialized hCache hHeader'
      (by rw [hN',hArea']; push_cast [n]; rfl) hb ha
    refine ⟨out,_,r₂,hTime,.seq hFirst' hCache',hResult,?_,?_,?_⟩
    · intro i hi
      have hh := hPackReady i hi
      change μ 93+(i : ℤ) ∈ r₁ at hh
      have hd : μ 93 = ((128+3*n+x.len : ℕ) : ℤ) := hAddr.2.2.2.2
      rw [hd] at hh
      exact hCache'.keeps (by simpa only [Nat.cast_add] using hh)
    · intro i hi
      have hh := hL i (by positivity) (by rw [hArea']; exact_mod_cast hi)
      rw [hDstAddr] at hh
      simpa [left,n,Nat.cast_add] using hh
    · intro i hi
      have hh := hR i (by positivity) (by rw [hArea']; exact_mod_cast hi)
      rw [hDstAddr,hArea'] at hh
      simpa [right,left,n,Nat.cast_add] using hh

theorem oracleLightCacheBootstrapReady {W : ℕ} (x : OracleInst) (mem : ℤ → BitVec W) :
    ({83,85,86,87,90,91,93} : Set ℤ) ⊆
      oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x) := by
  have h83 : (83 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨0,by change 0 < 6; decide,by norm_num⟩))
  have h85 : (85 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨2,by change 2 < 6; decide,by norm_num⟩))
  have h86 : (86 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨3,by change 3 < 6; decide,by norm_num⟩))
  have h87 : (87 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨4,by change 4 < 6; decide,by norm_num⟩))
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [oracleLightKernelBootstrap,headStraight,oracleWordStraightInitialized,
      oracleWordInitializedAfter,h83,h85,h86,h87]

/-- Startup, packing, and both signed residue scans produce one initialized
raw prefix. Every cache cell is available to the coefficient builders. -/
theorem oracleLightCoefficientRaw_cacheStage
    {W : ℕ} {x : OracleInst} {mem : ℤ → BitVec W} {lim : Limits} {d Q : ℕ}
    (hp : 0 < x.p) (hw : 0 < W) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(W-1))
    (hDepth : d+2 < lim.depth) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hMod : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)))
    (hFit : Fits W lim (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp Q)
    (hRoom : mainFrame+19+20*(lim.depth-d) ≤ Q)
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim) :
    let S := oracleCompilerSetting oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
      lim Q hFit oracleLightCoefficientDispatcherRoom oracleLightCoefficientFrameWidths.2
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    let body := oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6
    let n := x.n*x.n
    let left := 128+3*n+x.len+10
    let right := left+n
    ∃ (out : ℤ → BitVec W) (t : ℕ) (ready : Set ℤ) (σ' : State),
      t ≤ 16+(S.disp+19+9)+1+stepsPerStep S.disp*oracleLightCacheEntryTime x ∧
      Steps oracleLightCoefficientRaw t ⟨0,mem⟩ ⟨16+body.size 19,out⟩ ∧
      OracleWordInitializationTrace oracleLightCoefficientRaw t ⟨0,mem⟩ (oracleLightInputCells x) ready ∧
      Rel S.toSizes σ' mainFrame out ∧ OracleLightCacheResult x hp μ σ' ∧
      (∀ i < 10, ((128+3*n+x.len+i : ℕ) : ℤ) ∈ ready) ∧
      (∀ i < n, ((left+i : ℕ) : ℤ) ∈ ready) ∧ (∀ i < n, ((right+i : ℕ) : ℤ) ∈ ready) := by
  intro S μ body n left right
  let r := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
  have hKeep : oracleLightInputCells x ⊆ r := oracleWordStraightInitialized_mono _ _ _
  have hBC (i : ℕ) (hi : i < n) : ((128+n+i : ℕ) : ℤ) ∈ r := by
    apply hKeep
    refine Or.inl (Or.inr ⟨i,by rwa [hData.lenBC],?_⟩)
    push_cast
    rfl
  have hAC (i : ℕ) (hi : i < n) : ((128+2*n+i : ℕ) : ℤ) ∈ r := by
    apply hKeep
    refine Or.inr ⟨i,by rwa [hData.lenAC],?_⟩
    push_cast
    rfl
  obtain ⟨σ',t,native',hTime,hInit,hResult,hPack,hL,hR⟩ := oracleLightCachePrefix_initialized
    hp hw hInput hData hSigned hDepth hs hsn hpn hWord hMod (oracleLightCacheBootstrapReady x mem) hBC hAC
  have hComp := oracleLightCoefficientNative_tracked S rfl rfl (by decide) hInit
  have hPool : 2*mainFrame ≤ S.disp := by
    have hDisp : 40 ≤ S.disp := oracleLightCoefficientDispatcherRoom
    unfold mainFrame
    omega
  have hPos := oracleCompilerCode_positions oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
  have hMain : CodeAt S.code 16 (compileStmt S.toCodeLayout body 16) := hPos.mainAt.left
  have hBelow : 16+body.size 19 ≤ S.disp := by
    have h := oracleCompilerDisp_lower oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
    change oracleCompilerBodiesPos 19 oracleLightCoefficientEntry ≤ S.disp at h
    simp only [oracleCompilerBodiesPos,oracleLightCoefficientEntry,Stmt.size] at h
    dsimp only [body,Stmt.size]
    omega
  have hWidth : body.width ≤ S.F := by change _ ≤ 19; decide
  have hWidth₀ : 3 ≤ S.F := by change 3 ≤ 19; decide
  obtain ⟨startRun,startTrace,B⟩ :=
    oracleLightCompilerBootstrap_main S d _ body hInput
      hWidth₀ hPool S.inRange_neg_one hPos.bootstrap hPos.enter hPos.startup hPos.startReturn
      hMain hBelow hWidth hBounded hRoom
  obtain ⟨out,nSteps,ready,F,hTrace,hLive⟩ :=
    oracleCompilerTracked_afterBoot S hComp Set.Subset.rfl B
  exact ⟨out,_,ready,σ',Nat.add_le_add_left
    (F.le.trans (Nat.mul_le_mul_left _ hTime)) _,startRun.trans F.run,
    startTrace.trans startRun hTrace,F.rel,hResult,fun i hi => hLive (hPack i hi),
    fun i hi => hLive (hL i hi),fun i hi => hLive (hR i hi)⟩

end APSPResearch

end

/-! ### merged from `OracleLightSupportInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run a native counting loop with an invariant on its actual register,
memory, and initialized state. The bound expression is register-only. -/
theorem oracleNativeFor_initialized
    {lim : Limits} {P : Program} {d t m idx : ℕ} {before after : State} {r : Set ℤ}
    (bound : Expr) (body : Stmt)
    (Inv : ℕ → State → Set ℤ → Prop)
    (h : Exec lim P d (.for idx bound body) before after t)
    (hInitial : Inv 0 ⟨Function.update before.loc idx 0,before.mem⟩ r)
    (hShape : ∀ i state live, Inv i state live → state.loc idx = (i : ℤ) ∧
      bound.val state = (m : ℤ) ∧ OracleNativeExpressionReads state live bound)
    (hNext : ∀ j < m, ∀ a b work live, Inv j a live →
      Exec lim P d body a b work →
      ∃ ready, OracleNativeInitializedExec lim P d body a b work live ready ∧
        Inv (j+1) ⟨Function.update b.loc idx ((v idx +' k 1).val b),b.mem⟩ ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (.for idx bound body) before after t r ready ∧
      Inv m after ready := by
  have loop {dep work : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b work) (hDep : dep = d)
      (heq : code = .while (v idx <' bound) (body ;; .set idx (v idx +' k 1)))
      (j : ℕ) (hj : j ≤ m) (live : Set ℤ) (hInv : Inv j a live) :
      ∃ ready, OracleNativeInitializedExec lim P dep code a b work live ready ∧ Inv m b ready := by
    clear h hInitial
    induction he generalizing live j with
    | @whileFalse dep a c step hs hc =>
      cases heq
      obtain ⟨hi,hm,hRead⟩ := hShape j a live hInv
      have hc' : ¬ a.loc idx < bound.val a := hc
      have hjEq : j = m := by omega
      exact ⟨live,.whileFalse hs hc ⟨trivial,hRead⟩,hjEq ▸ hInv⟩
    | @whileTrue dep a mid b c step t₁ t₂ hs hc hStep _ _ ih =>
      cases heq
      obtain ⟨hi,hm,hRead⟩ := hShape j a live hInv
      have hc' : a.loc idx < bound.val a := hc
      have hj' : j < m := by omega
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      subst dep
      obtain ⟨ready,hStep,hNextInv⟩ := hNext j hj' a _ _ live hInv hBody
      obtain ⟨final,hRest,hPost⟩ := ih rfl rfl (j+1) (by omega) ready hNextInv
      exact ⟨final,.whileTrue hs hc ⟨trivial,hRead⟩
        (.seq hStep (.set hInc (by trivial))) hRest,hPost⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases heq
  cases h with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hTrack,hPost⟩ := loop hLoop rfl rfl 0 (by omega) r hInitial
  exact ⟨ready,.seq (.set hInit (by trivial)) hTrack,hPost⟩

private def oracleStoreLoop (idx len : ℕ) (a e : Expr) : Stmt :=
  .while (v idx <' v len) (.store a e ;; .set idx (v idx +' k 1))

private theorem oracleStoreLoop_initialized
    {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr}
    {s : Stmt} {origin σ σ' : State} {known ready : Set ℤ}
    (hx : idx ≠ len) (want : ℤ → Set ℤ)
    (h : Exec lim P d s σ σ' t) (hCode : s = oracleStoreLoop idx len a e)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = origin.loc j) → known ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < origin.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e ∧
      want (τ.loc idx) ⊆ insert (a.val τ) live)
    (hLoc : ∀ j ≠ idx, σ.loc j = origin.loc j)
    (hKnown : known ⊆ ready) (hStart : 0 ≤ σ.loc idx)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < σ.loc idx → want i ⊆ ready) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < origin.loc len → want i ⊆ final := by
  unfold oracleStoreLoop at hCode
  induction h generalizing ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    refine ⟨ready,.whileFalse hSafe hFalse (by trivial),?_⟩
    intro i hi hlo
    simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hx)] at hFalse
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body k₁ k₂ hSafe hTrue hRound _ _ ih =>
    cases hCode
    cases hRound with
    | seq hStore hInc =>
      cases hStore with
      | store ha he haAddr =>
        cases hInc with
        | set hInc =>
          have hi : _ := hTrue
          simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hx)] at hi
          obtain ⟨hra,hre,hWant⟩ := hReads _ ready hLoc hKnown hStart hi
          have hStep := OracleNativeInitializedExec.seq
            (OracleNativeInitializedExec.store (P := P) (r := ready) (d := dep) ha he haAddr hra hre)
            (OracleNativeInitializedExec.set (x := idx) (by exact hInc) (by trivial))
          obtain ⟨live,hTail,hResult⟩ := ih rfl
            (fun j hj => by simpa only [Function.update_of_ne hj] using hLoc j hj)
            (hKnown.trans (Set.subset_insert ..)) (by simp [Expr.val,Op.eval]; omega) (by
              intro i hI hBefore
              simp only [Expr.val,Op.eval,Function.update_self] at hBefore
              by_cases hNow : i = before.loc idx
              · rw [hNow]
                exact hWant
              · exact (hPrefix i hI (by omega)).trans (Set.subset_insert ..))
          exact ⟨live,.whileTrue hSafe hTrue (by trivial) hStep hTail,hResult⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- A single-store counting loop checks each address at the iteration
where it is used. Its postcondition retains every requested write. -/
theorem oracleTrackedStoreFor_initialized
    {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr}
    {σ σ' : State} {ready : Set ℤ} (hNe : idx ≠ len) (want : ℤ → Set ℤ)
    (h : Exec lim P d (.for idx (v len) (.store a e)) σ σ' t)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = σ.loc j) → ready ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e ∧
      want (τ.loc idx) ⊆ insert (a.val τ) live) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.store a e)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  cases h with
  | seq hInit hLoop =>
    cases hInit with
    | set hSet =>
      obtain ⟨final,hLoop',hWrites⟩ := oracleStoreLoop_initialized hNe want hLoop rfl hReads
        (fun j hj => by simp only [Function.update_of_ne hj]) Set.Subset.rfl
        (by simp [Expr.val])
        (fun i hi hlt => by simp [Expr.val] at hlt; omega)
      exact ⟨final,.seq (.set hSet (by trivial)) hLoop',hWrites⟩

/-- The zero-fill used by the encoder initializes its entire contiguous
Walsh arena without reading any prior heap value. -/
theorem oracleLightFill_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d fillBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d fillBody σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r' := by
  change Exec lim P d (.for 3 (v 1) (.store (v 0 +' v 3) (v 2))) σ σ' t at h
  obtain ⟨r',hInit,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({σ.loc 0+i} : Set ℤ)) h (ready := r) (by
      intro τ live hLoc _ _ _
      refine ⟨by trivial,by trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc 0 (by decide)]
      exact Set.mem_insert _ _)
  exact ⟨r',hInit,fun i hi hlt => hWrites i hi hlt (Set.mem_singleton _)⟩

/-- The support scatter reads only the initialized list of live ranks.
Its stores leave the initialized Walsh arena available to the transform. -/
theorem oracleLightSupportScatter_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshSupportScatterBody σ σ' t)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d walshSupportScatterBody σ σ' t r r' := by
  unfold walshSupportScatterBody at h ⊢
  cases h with
  | seq hLoop hExit =>
    obtain ⟨r',hInit,_⟩ := oracleTrackedStoreFor_initialized (by decide) (fun _ => ∅)
      hLoop (ready := r) (by
        intro τ live hLoc hKeep hi hlo
        have he := hKeep (hSupport _ hi hlo)
        exact ⟨by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc 0 (by decide)]
          using he,by trivial,Set.empty_subset _⟩)
    cases hExit with
    | set hs => exact ⟨r',.seq hInit (.set hs (by trivial))⟩

theorem oracleLightFillCall_initialized
    {lim : Limits} {P : Program} {d t pFill target : ℕ} {args : List Expr}
    {σ σ' : State} {r : Set ℤ} (hFill : P[pFill]? = some fillBody)
    (h : Exec lim P d (.call pFill args target) σ σ' t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads σ r e) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pFill args target) σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < frame (args.map (·.val σ)) 1 →
        frame (args.map (·.val σ)) 0+i ∈ r' := by
  cases h with
  | call hs hp hd hBody =>
    rw [hFill,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hRun,hWrite⟩ := oracleLightFill_initialized (r := r) hBody
    exact ⟨r',.call hs hArgs hFill hd hRun,hWrite⟩

theorem oracleLightScatterCall_initialized
    {lim : Limits} {P : Program} {d t pScatter target : ℕ} {args : List Expr}
    {σ σ' : State} {r : Set ℤ} (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (h : Exec lim P d (.call pScatter args target) σ σ' t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hLive : ∀ i : ℤ, 0 ≤ i → i < frame (args.map (·.val σ)) 1 →
      frame (args.map (·.val σ)) 0+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pScatter args target) σ σ' t r r' := by
  cases h with
  | call hs hp hd hBody =>
    rw [hScatter,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hRun⟩ := oracleLightSupportScatter_initialized hBody hLive
    exact ⟨r',.call hs hArgs hScatter hd hRun⟩

/-- Fill creates the contiguous arena and scatter writes the support
indicator into that same live arena. At the transform call all its input
coefficients are initialized. -/
theorem oracleLightEncodeSupport_initialized
    {lim : Limits} {P : Program} {d t pFill pScatter pTransform : ℕ} {σ σ' : State} {r : Set ℤ}
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (h : Exec lim P d (walshEncodeSupportBody pFill pScatter pTransform) σ σ' t)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r)
    (hTransform : ∀ {mid after : State} {t : ℕ} {ready : Set ℤ},
      mid.loc 2 = σ.loc 2 → mid.loc 3 = σ.loc 3 →
      mid.loc 4 = σ.loc 4 → mid.loc 5 = σ.loc 5 →
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 5 → σ.loc 2+i ∈ ready) →
      Exec lim P d (.call pTransform [v 2,v 3,v 4] 0) mid after t →
      ∃ final, OracleNativeInitializedExec lim P d
        (.call pTransform [v 2,v 3,v 4] 0) mid after t ready final) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshEncodeSupportBody pFill pScatter pTransform) σ σ' t r final := by
  unfold walshEncodeSupportBody at h ⊢
  cases h with
  | seq hf hTail =>
    have hOld (i : ℕ) (hi : i ≠ 6) := hf.loc_eq_of_notMem_assigns (y := i)
      (by simpa [Stmt.assigns] using hi)
    obtain ⟨r₁,hf',hFillLive⟩ := oracleLightFillCall_initialized (r := r) hFill hf (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> trivial)
    cases hTail with
    | seq hs ht =>
      have hLater (i : ℕ) (hi : i ≠ 6) := (hs.loc_eq_of_notMem_assigns (y := i)
        (by simpa [Stmt.assigns] using hi)).trans (hOld i hi)
      obtain ⟨r₂,hs'⟩ := oracleLightScatterCall_initialized (r := r₁) hScatter hs (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial) (by
        intro i hi hlo
        simp only [frame,Expr.val,List.map_cons,List.map_nil,List.getD_cons_succ,List.getD_cons_zero,
          hOld 0 (by decide),hOld 1 (by decide)] at hlo ⊢
        exact hf'.keeps (hSupport i hi hlo))
      have hLive (i : ℤ) (hi : 0 ≤ i) (hlo : i < σ.loc 5) : σ.loc 2+i ∈ r₂ :=
        hs'.keeps (by simpa [frame,Expr.val] using hFillLive i hi hlo)
      obtain ⟨r₃,ht'⟩ := hTransform (hLater 2 (by decide)) (hLater 3 (by decide))
        (hLater 4 (by decide)) (hLater 5 (by decide)) hLive ht
      exact ⟨r₃,.seq hf' (.seq hs' ht')⟩

/-- The left sparse seed reads its one cached residue, then normalizes
using only locals. -/
theorem oracleLightSparseLeftSeed_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d oracleSparseLeftSeedBody σ σ' t) (hCache : σ.loc 0 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d oracleSparseLeftSeedBody σ σ' t r r' := by
  unfold oracleSparseLeftSeedBody at h ⊢
  cases h with
  | seq hSeed hBranch =>
    obtain ⟨r',hTail⟩ := oracleNativeInitializedExec_of_noHeapReads
      (allowed := fun _ => false) hBranch (fun _ _ ha _ => Bool.noConfusion ha) (by decide) r
    cases hSeed with
    | set hs => exact ⟨r',.seq (.set hs ⟨trivial,⟨trivial,hCache⟩⟩) hTail⟩

/-- The right sparse seed takes one cached residue and uses the verified
initialization trace for its remainder call. -/
theorem oracleLightSparseRightSeed_initialized
    {lim : Limits} {P : Program} {d t pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleSparseRightSeedBody pMod) σ σ' t) (hCache : σ.loc 0 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleSparseRightSeedBody pMod) σ σ' t r r' := by
  unfold oracleSparseRightSeedBody at h ⊢
  cases h with
  | call hs hp hd hBody =>
    rw [hMod,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hInit⟩ := oracleLightEmod_initialized (r := r) hBody
    refine ⟨r',.call hs ?_ hMod hd hInit⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨trivial,⟨⟨trivial,hCache⟩,trivial⟩⟩
    · trivial
    · trivial

end APSPResearch

end

/-! ### merged from `OracleLightSparseInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def sparseWritten (r : Set ℤ) (base count : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < count → base+i ∈ r

private theorem sparseEmitStep_written
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d oracleSparseDigitEmitStep σ σ' t r r')
    (hn : 0 ≤ σ.loc 6) (hw : sparseWritten r (σ.loc 0) (σ.loc 6)) :
    σ'.loc 0 = σ.loc 0 ∧ 0 ≤ σ'.loc 6 ∧ sparseWritten r' (σ'.loc 0) (σ'.loc 6) := by
  unfold oracleSparseDigitEmitStep at h
  cases h with
  | seq hStore hTail =>
    cases hStore
    cases hTail with
    | seq hAdvance hCount =>
      cases hAdvance
      cases hCount
      simp [Expr.val,Op.eval,Function.update_of_ne]
      refine ⟨by omega,?_⟩
      intro i hi hlo
      by_cases he : i = σ.loc 6
      · subst i
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hw i hi (by omega))

private theorem sparseEmitLoop_written
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = .while (v 5 <' v 4) oracleSparseDigitEmitStep)
    (hn : 0 ≤ σ.loc 6) (hw : sparseWritten r (σ.loc 0) (σ.loc 6)) :
    σ'.loc 0 = σ.loc 0 ∧ 0 ≤ σ'.loc 6 ∧ sparseWritten r' (σ'.loc 0) (σ'.loc 6) := by
  induction h with
  | whileFalse => exact ⟨rfl,hn,hw⟩
  | whileTrue _ _ _ hStep _ _ ih =>
    cases hCode
    obtain ⟨hb,hc,hp⟩ := sparseEmitStep_written hStep hn hw
    obtain ⟨he,hf,hg⟩ := ih rfl hc hp
    exact ⟨he.trans hb,hf,hg⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The sparse emitter writes exactly the occupied prefix represented by
its returned count, including the empty-support case. -/
theorem oracleLightSparseDigitEmit_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d oracleSparseDigitEmitBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d oracleSparseDigitEmitBody σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 → σ.loc 0+i ∈ r' := by
  obtain ⟨r',hRun⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    h (fun _ _ ha _ => Bool.noConfusion ha) (by decide) r
  refine ⟨r',hRun,?_⟩
  unfold oracleSparseDigitEmitBody at hRun
  cases hRun with
  | seq hSeed hTail =>
    have hBase₁ := hSeed.exec.loc_eq_of_notMem_assigns (y := 0) (by decide)
    cases hTail with
    | seq hZero hTail =>
      have hBase₂ := hZero.exec.loc_eq_of_notMem_assigns (y := 0) (by decide)
      cases hZero
      cases hTail with
      | seq hLoop hExit =>
        obtain ⟨hBase,hCount,hWritten⟩ := sparseEmitLoop_written hLoop rfl
          (by simp [Expr.val]) (by intro i hi hlo; simp [Expr.val] at hlo; omega)
        cases hExit
        refine ⟨hCount,?_⟩
        intro i hi hlt
        have hh := hWritten i hi hlt
        rw [hBase,hBase₂,hBase₁] at hh
        exact hh

private theorem sparseEmitCall_initialized
    {lim : Limits} {P : Program} {d t pEmit : ℕ} {args : List Expr}
    {σ σ' : State} {r : Set ℤ}
    (he : P[pEmit]? = some oracleSparseDigitEmitBody)
    (h : Exec lim P d (.call pEmit args 0) σ σ' t)
    (hRead : ∀ e ∈ args, OracleNativeExpressionReads σ r e) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pEmit args 0) σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 →
        frame (args.map (·.val σ)) 0+i ∈ r' := by
  cases h with
  | call hs hp hd hBody =>
    rw [he,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hInit,hn,hw⟩ := oracleLightSparseDigitEmit_initialized (r := r) hBody
    exact ⟨r',.call hs hRead he hd hInit,by simpa using hn,
      fun i hi hlo => hw i hi (by simpa using hlo)⟩

/-- One left row reads its cached operand and leaves the returned support
prefix initialized. -/
theorem oracleLightSparseLeftSupport_initialized
    {lim : Limits} {P : Program} {d t pSeed pEmit : ℕ} {σ σ' : State} {r : Set ℤ}
    (hs : P[pSeed]? = some oracleSparseLeftSeedBody)
    (he : P[pEmit]? = some oracleSparseDigitEmitBody)
    (h : Exec lim P d (oracleSparseLeftSupportBody pSeed pEmit) σ σ' t)
    (hCache : σ.loc 0 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleSparseLeftSupportBody pSeed pEmit) σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 → σ.loc 3+i ∈ r' := by
  unfold oracleSparseLeftSupportBody at h ⊢
  cases h with
  | seq hSeed hEmit =>
    cases hSeed with
    | call hSafe hp hd hBody =>
      rw [hs,Option.some.injEq] at hp
      cases hp
      obtain ⟨r₁,hSeed'⟩ := oracleLightSparseLeftSeed_initialized hBody
        (by simpa [frame,Expr.val] using hCache)
      obtain ⟨r₂,hEmit',hn,hw⟩ := sparseEmitCall_initialized (r := r₁) he hEmit (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial)
      refine ⟨r₂,.seq (.call hSafe ?_ hs hd hSeed') hEmit',hn,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial
      · intro i hi hlo
        simpa [frame,Expr.val] using hw i hi hlo

/-- One right row adds the modular seed call and initializes the same
returned contiguous support prefix. -/
theorem oracleLightSparseRightSupport_initialized
    {lim : Limits} {P : Program} {d t pSeed pEmit pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hs : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (he : P[pEmit]? = some oracleSparseDigitEmitBody) (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleSparseRightSupportBody pSeed pEmit) σ σ' t)
    (hCache : σ.loc 0 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleSparseRightSupportBody pSeed pEmit) σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 → σ.loc 5+i ∈ r' := by
  unfold oracleSparseRightSupportBody at h ⊢
  cases h with
  | seq hSeed hEmit =>
    cases hSeed with
    | call hSafe hp hd hBody =>
      rw [hs,Option.some.injEq] at hp
      cases hp
      obtain ⟨r₁,hSeed'⟩ := oracleLightSparseRightSeed_initialized hm hBody
        (by simpa [frame,Expr.val] using hCache)
      obtain ⟨r₂,hEmit',hn,hw⟩ := sparseEmitCall_initialized (r := r₁) he hEmit (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial)
      refine ⟨r₂,.seq (.call hSafe ?_ hs hd hSeed') hEmit',hn,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial
      · intro i hi hlo
        simpa [frame,Expr.val] using hw i hi hlo

private def sparseAppendStep (p row count ret : ℕ) (args : List Expr) : Stmt :=
  (.call p args ret ;; .set count (v count +' v ret)) ;;
  .set row (v row +' k 1)

private def sparseAppendLoop (p row count ret : ℕ) (args : List Expr) : Stmt :=
  .while (v row <' v 1) (sparseAppendStep p row count ret args)

private def sparseStable (origin σ : State) (row count ret : ℕ) : Prop :=
  ∀ j, j ≠ row → j ≠ count → j ≠ ret → σ.loc j = origin.loc j

private theorem sparseAppendLoop_initialized
    {lim : Limits} {P : Program} {d t p row count ret : ℕ} {args : List Expr}
    {s : Stmt} {origin σ σ' : State} {known ready : Set ℤ} {base : ℤ}
    (hrc : row ≠ count) (hrr : row ≠ ret) (hcr : count ≠ ret)
    (hLen : 1 ≠ row ∧ 1 ≠ count ∧ 1 ≠ ret)
    (h : Exec lim P d s σ σ' t) (hCode : s = sparseAppendLoop p row count ret args)
    (hCall : ∀ {a b : State} {t : ℕ} {r : Set ℤ},
      sparseStable origin a row count ret → known ⊆ r →
      0 ≤ a.loc row → a.loc row < origin.loc 1 →
      Exec lim P d (.call p args ret) a b t →
      ∃ r', OracleNativeInitializedExec lim P d (.call p args ret) a b t r r' ∧
        0 ≤ b.loc ret ∧ sparseWritten r' (base+a.loc count) (b.loc ret))
    (hStable : sparseStable origin σ row count ret)
    (hKnown : known ⊆ ready) (hRow : 0 ≤ σ.loc row) (hCount : 0 ≤ σ.loc count)
    (hWritten : sparseWritten ready base (σ.loc count)) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      0 ≤ σ'.loc count ∧ sparseWritten final base (σ'.loc count) := by
  unfold sparseAppendLoop at hCode
  induction h generalizing ready with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨ready,.whileFalse hs hc (by trivial),hCount,hWritten⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hStep hTail _ ih =>
    cases hCode
    have hStepSaved := hStep
    unfold sparseAppendStep at hStep
    cases hStep with
    | seq hPair hInc =>
      cases hPair with
      | seq hBody hAdvance =>
        have hGo : before.loc row < origin.loc 1 := by
          simpa only [Cond.Holds,Expr.val,hStable 1 hLen.1 hLen.2.1 hLen.2.2] using hc
        obtain ⟨r₁,hBody',hAmount,hNew⟩ := hCall hStable hKnown hRow hGo hBody
        have hCur := hBody.loc_eq_of_notMem_assigns (y := count) (by
          simpa [Stmt.assigns] using hcr)
        have hIdx := hBody.loc_eq_of_notMem_assigns (y := row) (by
          simpa [Stmt.assigns] using hrr)
        have hKeep := hBody'.keeps
        have hStable' : sparseStable origin mid row count ret := by
          intro j hj hk hl
          have hh := hStepSaved.loc_eq_of_notMem_assigns (y := j) (by
            simp [sparseAppendStep,Stmt.assigns,hj,hk,hl])
          exact hh.trans (hStable j hj hk hl)
        let middle := mid
        cases hAdvance with
        | set hAdvance =>
          cases hInc with
          | set hInc =>
            have hStep' := OracleNativeInitializedExec.seq
              (OracleNativeInitializedExec.seq hBody' (.set (x := count) hAdvance (by trivial)))
              (.set (x := row) hInc (by trivial))
            have hNRow : 0 ≤ middle.loc row := by
              simp only [middle,Expr.val,Op.eval,Function.update_self,Function.update_of_ne hrc,hIdx]
              omega
            have hNCount : 0 ≤ middle.loc count := by
              simp only [middle,Expr.val,Op.eval,Function.update_of_ne (Ne.symm hrc),Function.update_self,hCur]
              omega
            have hAll : sparseWritten r₁ base (middle.loc count) := by
              intro i hi hlo
              simp only [middle,Expr.val,Op.eval,Function.update_of_ne (Ne.symm hrc),Function.update_self,hCur]
                at hlo
              by_cases hOld : i < before.loc count
              · exact hKeep (hWritten i hi hOld)
              · have hh := hNew (i-before.loc count) (by omega) (by omega)
                rwa [show base+before.loc count+(i-before.loc count) = base+i by ring] at hh
            obtain ⟨r₂,hTail',hn,hw⟩ := ih rfl hCall hStable' (hKnown.trans hKeep) hNRow hNCount hAll
            exact ⟨r₂,.whileTrue hs hc (by trivial) hStep' hTail',hn,hw⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Run the common row-list producer around the side-specific sparse call.
The loop extends the initialized output prefix by the count returned by each row. -/
private theorem sparseAppendRows_initialized
    {lim : Limits} {P : Program} {d t p row count ret : ℕ} {args : List Expr}
    {σ σ' : State} {ready : Set ℤ} {base : ℤ}
    (hrc : row ≠ count) (hrr : row ≠ ret) (hcr : count ≠ ret)
    (hLen : 1 ≠ row ∧ 1 ≠ count ∧ 1 ≠ ret)
    (h : Exec lim P d
      (.set count (k 0) ;; (.set row (k 0) ;; sparseAppendLoop p row count ret args) ;; .set 0 (v count))
      σ σ' t)
    (hCall : ∀ {a b : State} {t : ℕ} {r : Set ℤ},
      sparseStable σ a row count ret → ready ⊆ r →
      0 ≤ a.loc row → a.loc row < σ.loc 1 → Exec lim P d (.call p args ret) a b t →
      ∃ r', OracleNativeInitializedExec lim P d (.call p args ret) a b t r r' ∧
        0 ≤ b.loc ret ∧ sparseWritten r' (base+a.loc count) (b.loc ret)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (.set count (k 0) ;; (.set row (k 0) ;; sparseAppendLoop p row count ret args) ;; .set 0 (v count))
      σ σ' t ready final ∧ 0 ≤ σ'.loc 0 ∧ sparseWritten final base (σ'.loc 0) := by
  cases h with
  | seq hZero hTail =>
    cases hZero with
    | set hZero =>
      cases hTail with
      | seq hFor hExit =>
        cases hFor with
        | seq hRow hLoop =>
          cases hRow with
          | set hRow =>
            obtain ⟨r',hLoop',hn,hw⟩ := sparseAppendLoop_initialized hrc hrr hcr hLen
              hLoop rfl hCall (by
                intro j hj hk hl
                simp only [Function.update_of_ne hj,Function.update_of_ne hk])
              Set.Subset.rfl (by simp [Expr.val]) (by simp [Expr.val,Function.update_of_ne (Ne.symm hrc)])
              (by intro i hi hlo; simp [Expr.val,Function.update_of_ne (Ne.symm hrc)] at hlo; omega)
            cases hExit with
            | set hExit =>
              exact ⟨r',.seq (.set hZero (by trivial)) (.seq
                (.seq (.set hRow (by trivial)) hLoop') (.set hExit (by trivial))),
                by simpa [Expr.val] using hn,by simpa [Expr.val] using hw⟩

private theorem sparseRowCall_initialized
    {lim : Limits} {P : Program} {d t p ret slot : ℕ} {args : List Expr}
    {body : Stmt} {σ σ' : State} {r : Set ℤ}
    (hEntry : P[p]? = some body)
    (h : Exec lim P d (.call p args ret) σ σ' t)
    (hRead : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hCache : frame (args.map (·.val σ)) 0 ∈ r)
    (hBody : ∀ {a b : State} {t : ℕ}, Exec lim P (d+1) body a b t → a.loc 0 ∈ r →
      ∃ r', OracleNativeInitializedExec lim P (d+1) body a b t r r' ∧
        0 ≤ b.loc 0 ∧ sparseWritten r' (a.loc slot) (b.loc 0)) :
    ∃ r', OracleNativeInitializedExec lim P d (.call p args ret) σ σ' t r r' ∧
      0 ≤ σ'.loc ret ∧ sparseWritten r' (frame (args.map (·.val σ)) slot) (σ'.loc ret) := by
  cases h with
  | call hs hp hd hRun =>
    rw [hEntry,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hRun',hn,hw⟩ := hBody hRun hCache
    exact ⟨r',.call hs hRead hEntry hd hRun',by simpa using hn,by simpa using hw⟩

private def sparseLeftRowArgs : List Expr :=
  [v 0 +' v 8 *' v 1 +' v 2,v 3,v 4,v 5 +' v 7,v 8 *' v 6,v 6]

private def sparseRightRowArgs : List Expr :=
  [v 0 +' v 10 *' v 1 +' v 2,v 3,v 4,v 5,v 6,v 7 +' v 9,v 10 *' v 8,v 8]

/-- The actual left-row loop reads the cached column and initializes
every emitted support rank up to its returned count. -/
theorem oracleLightSparseLeftRows_initialized
    {lim : Limits} {P : Program} {d t pRow pSeed pEmit : ℕ} {σ σ' : State} {r : Set ℤ}
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hs : P[pSeed]? = some oracleSparseLeftSeedBody)
    (he : P[pEmit]? = some oracleSparseDigitEmitBody)
    (h : Exec lim P d (oracleSparseLeftRowsBody pRow) σ σ' t)
    (hCache : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i*σ.loc 1+σ.loc 2 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleSparseLeftRowsBody pRow) σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 → σ.loc 5+i ∈ r' := by
  exact sparseAppendRows_initialized (row := 8) (count := 7) (ret := 9)
    (args := sparseLeftRowArgs) (base := σ.loc 5) (by decide) (by decide) (by decide)
    (by decide) h (by
      intro a b u ready hLoc hKeep hi hlo hCall
      have hReady := hKeep (hCache _ hi hlo)
      obtain ⟨r',hRun,hn,hw⟩ := sparseRowCall_initialized (slot := 3) hRow hCall (by
        intro e he
        simp only [sparseLeftRowArgs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
        (by simpa [sparseLeftRowArgs,frame,Expr.val,Op.eval,
          hLoc 0 (by decide) (by decide) (by decide),
          hLoc 1 (by decide) (by decide) (by decide),
          hLoc 2 (by decide) (by decide) (by decide)] using hReady)
        (fun hRun hCell => oracleLightSparseLeftSupport_initialized hs he hRun hCell)
      refine ⟨r',hRun,hn,?_⟩
      simpa [sparseLeftRowArgs,frame,Expr.val,Op.eval,
        hLoc 5 (by decide) (by decide) (by decide)] using hw)

/-- The right-row loop uses the same packed-support invariant with its
native signed-residue and inverse arguments. -/
theorem oracleLightSparseRightRows_initialized
    {lim : Limits} {P : Program} {d t pRow pSeed pEmit pMod : ℕ} {σ σ' : State} {r : Set ℤ}
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hs : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (he : P[pEmit]? = some oracleSparseDigitEmitBody) (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleSparseRightRowsBody pRow) σ σ' t)
    (hCache : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i*σ.loc 1+σ.loc 2 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleSparseRightRowsBody pRow) σ σ' t r r' ∧
      0 ≤ σ'.loc 0 ∧ ∀ i : ℤ, 0 ≤ i → i < σ'.loc 0 → σ.loc 7+i ∈ r' := by
  exact sparseAppendRows_initialized (row := 10) (count := 9) (ret := 11)
    (args := sparseRightRowArgs) (base := σ.loc 7) (by decide) (by decide) (by decide)
    (by decide) h (by
      intro a b u ready hLoc hKeep hi hlo hCall
      have hReady := hKeep (hCache _ hi hlo)
      obtain ⟨r',hRun,hn,hw⟩ := sparseRowCall_initialized (slot := 5) hRow hCall (by
        intro e he
        simp only [sparseRightRowArgs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
        (by simpa [sparseRightRowArgs,frame,Expr.val,Op.eval,
          hLoc 0 (by decide) (by decide) (by decide),
          hLoc 1 (by decide) (by decide) (by decide),
          hLoc 2 (by decide) (by decide) (by decide)] using hReady)
        (fun hRun hCell => oracleLightSparseRightSupport_initialized hs he hm hRun hCell)
      refine ⟨r',hRun,hn,?_⟩
      simpa [sparseRightRowArgs,frame,Expr.val,Op.eval,
        hLoc 7 (by decide) (by decide) (by decide)] using hw)

end APSPResearch

end

/-! ### merged from `OracleLightWalshBatchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def walshInitJob (p : ℕ) (args : List Expr) : Stmt :=
  .set 10 (v 3 +' k 2 *' v 9) ;; .call p args 13

private def walshInitJobLoop (p : ℕ) (args : List Expr) : Stmt :=
  .while (v 9 <' v 8) (walshInitJob p args ;; .set 9 (v 9 +' k 1))

def walshJobStable (origin σ : State) : Prop :=
  ∀ i, i ≠ 9 → i ≠ 10 → i ≠ 13 → σ.loc i = origin.loc i

private theorem walshJobLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {args : List Expr}
    {s : Stmt} {origin σ σ' : State} {ready : Set ℤ}
    (I : ℤ → State → Set ℤ → Prop)
    (h : Exec lim P d s σ σ' t) (hCode : s = walshInitJobLoop p args)
    (hJob : ∀ {a b : State} {t : ℕ} {live : Set ℤ},
      walshJobStable origin a → 0 ≤ a.loc 9 → a.loc 9 < origin.loc 8 →
      I (a.loc 9) a live →
      Exec lim P d (walshInitJob p args ;; .set 9 (v 9 +' k 1)) a b t →
      ∃ next, OracleNativeInitializedExec lim P d
        (walshInitJob p args ;; .set 9 (v 9 +' k 1)) a b t live next ∧
        I (a.loc 9+1) b next)
    (hStable : walshJobStable origin σ) (hi : 0 ≤ σ.loc 9)
    (hBound : σ.loc 9 ≤ origin.loc 8) (hInv : I (σ.loc 9) σ ready) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      I (origin.loc 8) σ' final := by
  unfold walshInitJobLoop at hCode
  induction h generalizing ready with
  | whileFalse hs hc =>
    cases hCode
    have hcNative := hc
    simp only [Cond.Holds,Expr.val,hStable 8 (by decide) (by decide) (by decide)] at hc
    have he : _ = origin.loc 8 := le_antisymm hBound (le_of_not_gt hc)
    exact ⟨ready,.whileFalse hs hcNative (by trivial),he ▸ hInv⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hStep _ _ ih =>
    cases hCode
    have hlt : before.loc 9 < origin.loc 8 := by
      simpa only [Cond.Holds,Expr.val,hStable 8 (by decide) (by decide) (by decide)] using hc
    obtain ⟨next,hStep',hNext⟩ := hJob hStable hi hlt hInv hStep
    have hStable' : walshJobStable origin mid := by
      intro j h9 h10 h13
      exact (hStep.loc_eq_of_notMem_assigns (y := j) (by
        simp [walshInitJob,Stmt.assigns,h9,h10,h13])).trans (hStable j h9 h10 h13)
    have hIdx : mid.loc 9 = before.loc 9+1 := by
      cases hStep with
      | seq hJob hInc =>
        have hNo := hJob.loc_eq_of_notMem_assigns (y := 9) (by simp [walshInitJob,Stmt.assigns])
        cases hInc
        simpa only [Expr.val,Op.eval,Function.update_self,hNo,Nat.cast_one]
    obtain ⟨final,hTail,hDone⟩ := ih rfl hJob hStable'
      (by omega) (by omega) (by rwa [hIdx])
    exact ⟨final,.whileTrue hs hc (by trivial) hStep' hTail,hDone⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Trace the job loop used by both coefficient batches. Descriptor loads
are checked in each round, and the job callback receives the actual frame
and the reporting invariant. -/
theorem oracleWalshJobBatch_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {args : List Expr}
    {σ σ' : State} {ready : Set ℤ}
    (I : ℤ → State → Set ℤ → Prop) (Q : Set ℤ → Prop)
    (h : Exec lim P d ((.set 9 (k 0) ;; walshInitJobLoop p args) ;; .set 0 (k 0)) σ σ' t)
    (hBound : 0 ≤ σ.loc 8)
    (hStart : I 0 {σ with loc := Function.update σ.loc 9 0} ready)
    (hDescriptors : ∀ {a : State} {live : Set ℤ}, I (a.loc 9) a live →
      a.loc 9 < σ.loc 8 → a.loc 3+2*a.loc 9 ∈ live ∧ a.loc 3+2*a.loc 9+1 ∈ live)
    (hReads : ∀ {a : State} {live : Set ℤ},
      a.loc 10 ∈ live → a.loc 10+1 ∈ live → ∀ e ∈ args, OracleNativeExpressionReads a live e)
    (hInvoke : ∀ {a b : State} {t : ℕ} {live : Set ℤ},
      walshJobStable σ a → 0 ≤ a.loc 9 → a.loc 9 < σ.loc 8 → I (a.loc 9) a live →
      Exec lim P d (.call p args 13)
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} b t →
      (∀ e ∈ args, OracleNativeExpressionReads
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} live e) →
      ∃ next, OracleNativeInitializedExec lim P d (.call p args 13)
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} b t live next ∧
      I (a.loc 9+1) {b with loc := Function.update b.loc 9 (a.loc 9+1)} next)
    (hDone : ∀ {a : State} {r : Set ℤ}, I (σ.loc 8) a r → Q r) :
    ∃ final, OracleNativeInitializedExec lim P d
      ((.set 9 (k 0) ;; walshInitJobLoop p args) ;; .set 0 (k 0)) σ σ' t ready final ∧ Q final := by
  cases h with
  | seq hLoop hExit =>
    cases hLoop with
    | seq hSet hLoop =>
      cases hSet with
      | set hZero =>
        have hRound : ∀ {a b : State} {t : ℕ} {live : Set ℤ},
            walshJobStable σ a → 0 ≤ a.loc 9 → a.loc 9 < σ.loc 8 → I (a.loc 9) a live →
            Exec lim P d (walshInitJob p args ;; .set 9 (v 9 +' k 1)) a b t →
            ∃ next, OracleNativeInitializedExec lim P d
              (walshInitJob p args ;; .set 9 (v 9 +' k 1)) a b t live next ∧
              I (a.loc 9+1) b next := by
          intro a b t live hSt hi hlo hInv hRun
          cases hRun with
          | seq hJob hInc =>
            unfold walshInitJob at hJob ⊢
            cases hJob with
            | seq hAddr hCall =>
              cases hAddr with
              | set hAddr =>
                have hPrev := hCall.loc_eq_of_notMem_assigns (y := 9) (by simp [Stmt.assigns])
                obtain ⟨hD₀,hD₁⟩ := hDescriptors hInv hlo
                obtain ⟨next,hCall',hNext⟩ := hInvoke hSt hi hlo hInv hCall
                  (hReads (by simpa [Expr.val,Op.eval] using hD₀) (by simpa [Expr.val,Op.eval] using hD₁))
                cases hInc with
                | set hInc =>
                  refine ⟨next,.seq (.seq (.set hAddr (by trivial)) hCall')
                    (.set hInc (by trivial)),?_⟩
                  simpa [Expr.val,Op.eval,Function.update_of_ne (show 9 ≠ 10 by decide)] using
                    (by rwa [hPrev] : I (a.loc 9+1)
                      { loc := Function.update _ 9 (_ +1), mem := _ } next)
        obtain ⟨final,hLoop',hInv⟩ := walshJobLoop_initialized I hLoop rfl hRound
          (by intro i hi _ _; simp [Function.update_of_ne hi])
          (by simp [Expr.val]) (by simpa [Expr.val] using hBound) (by simpa [Expr.val] using hStart)
        cases hExit with
        | set hExit =>
          exact ⟨final,.seq (.seq (.set hZero (by trivial)) hLoop') (.set hExit (by trivial)),hDone hInv⟩

/-- Argument lists of the existing two coefficient job loops. -/
def oracleWalshBatchJobArgs (right : Bool) : List Expr :=
  if right then
    [v 0,v 1,M (v 10),M (v 10 +' k 1),v 14,v 2,v 15,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11]
  else
    [v 0,v 1,M (v 10),M (v 10 +' k 1),v 2,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11]

/-- The fixed descriptor loads in the native left and right batches. -/
theorem oracleWalshBatchJobArgs_reads (right : Bool) {a : State} {r : Set ℤ}
    (h₀ : a.loc 10 ∈ r) (h₁ : a.loc 10+1 ∈ r) :
    ∀ e ∈ oracleWalshBatchJobArgs right, OracleNativeExpressionReads a r e := by
  intro e he
  cases right with
  | false =>
    simp only [oracleWalshBatchJobArgs,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,
      or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,h₀,h₁]
  | true =>
    simp only [oracleWalshBatchJobArgs,ite_true,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,h₀,h₁]

/-- The actual batch bodies read exactly the two descriptor cells per job.
The invariant retains the initialized descriptors, original input cells,
and all coefficient rows completed so far. -/
theorem oracleWalshConcreteBatch_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {σ σ' : State} {ready : Set ℤ}
    (right : Bool) (R : ℤ → State → Prop)
    (h : Exec lim P d (if right then walshRightBatchBody p else walshLeftBatchBody p) σ σ' t)
    (hBound : 0 ≤ σ.loc 8)
    (hInitial : R 0 {σ with loc := Function.update σ.loc 9 0})
    (hDesc : ∀ j : ℤ, 0 ≤ j → j < σ.loc 8 →
      σ.loc 3+2*j ∈ ready ∧ σ.loc 3+2*j+1 ∈ ready)
    (hInvoke : ∀ {a b : State} {t : ℕ} {live : Set ℤ},
      walshJobStable σ a → 0 ≤ a.loc 9 → a.loc 9 < σ.loc 8 →
      ready ⊆ live → R (a.loc 9) a →
      Exec lim P d (.call p (oracleWalshBatchJobArgs right) 13)
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} b t →
      (∀ e ∈ oracleWalshBatchJobArgs right, OracleNativeExpressionReads
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} live e) →
      ∃ next, OracleNativeInitializedExec lim P d (.call p (oracleWalshBatchJobArgs right) 13)
        {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)} b t live next ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 11 → σ.loc 6+σ.loc 11*a.loc 9+i ∈ next) ∧
      R (a.loc 9+1) {b with loc := Function.update b.loc 9 (a.loc 9+1)}) :
    ∃ final, OracleNativeInitializedExec lim P d
      (if right then walshRightBatchBody p else walshLeftBatchBody p) σ σ' t ready final ∧
      ∀ j i : ℤ, 0 ≤ j → j < σ.loc 8 → 0 ≤ i → i < σ.loc 11 → σ.loc 6+σ.loc 11*j+i ∈ final := by
  let args := oracleWalshBatchJobArgs right
  let code := ((.set 9 (k 0) ;; walshInitJobLoop p args) ;; .set 0 (k 0))
  have hCode : (if right then walshRightBatchBody p else walshLeftBatchBody p) = code := by
    cases right <;> rfl
  rw [hCode] at h ⊢
  let I (j : ℤ) (a : State) (live : Set ℤ) :=
    walshJobStable σ a ∧ 0 ≤ a.loc 9 ∧ ready ⊆ live ∧ R j a ∧
    ∀ k i : ℤ, 0 ≤ k → k < j → 0 ≤ i → i < σ.loc 11 → σ.loc 6+σ.loc 11*k+i ∈ live
  refine oracleWalshJobBatch_initialized I _ h hBound ?_ ?_
    (oracleWalshBatchJobArgs_reads right) ?_ ?_
  · refine ⟨?_,by simp,Set.Subset.rfl,hInitial,?_⟩
    · intro j hj _ _
      exact Function.update_of_ne hj _ _
    · intro k i hk hlt
      omega
  · intro a live hInv hlt
    obtain ⟨hst,h0,hKeep,_,_⟩ := hInv
    rw [hst 3 (by decide) (by decide) (by decide)]
    exact ⟨hKeep (hDesc _ h0 hlt).1,hKeep (hDesc _ h0 hlt).2⟩
  · intro a b t live hSt hi hlo hInv hRun hRead
    obtain ⟨_,_,hKeep,hR,hPast⟩ := hInv
    obtain ⟨next,hRun',hRow,hR'⟩ := hInvoke hSt hi hlo hKeep hR hRun hRead
    have hNew : live ⊆ next := hRun'.keeps
    refine ⟨next,hRun',⟨?_,by simp; omega,hKeep.trans hNew,hR',?_⟩⟩
    · intro j h9 h10 h13
      have hSame := hRun.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using h13)
      simp only [Function.update_of_ne h9,Function.update_of_ne h10] at hSame ⊢
      exact hSame.trans (hSt j h9 h10 h13)
    · intro j i hj hlt hi hI
      by_cases hnow : j = a.loc 9
      · exact hnow ▸ hRow i hi hI
      · exact hNew (hPast j i hj (by omega) hi hI)
  · intro a live hInv
    exact hInv.2.2.2.2

end APSPResearch

end

/-! ### merged from `OracleLightWalshBlockInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Initialized addresses in a contiguous word interval. -/
def OracleWalshInitializedRange (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r

theorem OracleWalshInitializedRange.mono {r s : Set ℤ} {base len : ℤ}
    (h : OracleWalshInitializedRange r base len) (hrs : r ⊆ s) :
    OracleWalshInitializedRange s base len :=
  fun i hi hj => hrs (h i hi hj)

private def walshInitBlockRound : Stmt :=
  (.set 3 (M (v 0 +' v 2)) ;;
    .set 4 (M (v 0 +' v 1 +' v 2)) ;;
    .store (v 0 +' v 2) (v 3 +' v 4) ;;
    .store (v 0 +' v 1 +' v 2) (v 3 -' v 4)) ;;
  .set 2 (v 2 +' k 1)

private def walshInitBlockLoop : Stmt :=
  .while (v 2 <' v 1) walshInitBlockRound

private theorem walshInitBlockRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshInitBlockRound σ σ' t)
    (hCounter : 0 ≤ σ.loc 2) (hStep : σ.loc 2 < σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d walshInitBlockRound σ σ' t r r ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2+1 := by
  have left : σ.loc 0+σ.loc 2 ∈ r := hRange _ hCounter (by omega)
  have right : σ.loc 0+σ.loc 1+σ.loc 2 ∈ r := by
    rw [add_assoc]
    exact hRange _ (by omega) (by omega)
  unfold walshInitBlockRound at h ⊢
  cases h with
  | seq hFirst hStepExec =>
    cases hFirst with
    | seq hLoadL hTail =>
      cases hTail with
      | seq hLoadR hStores =>
        cases hStores with
        | seq hStoreL hStoreR =>
          cases hLoadL with | set hL =>
            cases hLoadR with | set hR =>
              cases hStoreL with | store hA hV hOK =>
                cases hStoreR with | store hA2 hV2 hOK2 =>
                  cases hStepExec with | set hInc =>
                    have hPrimL := OracleNativeInitializedExec.set (P := P) (d := d) (r := r) (x := 3) hL
                      (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,left])
                    have hPrimR := OracleNativeInitializedExec.set (P := P) (d := d) (r := r) (x := 4) hR
                      (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,right,Function.update_of_ne])
                    have hWriteL := OracleNativeInitializedExec.store (P := P) (d := d) (r := r)
                      hA hV hOK (by trivial) (by trivial)
                    have hWriteR := OracleNativeInitializedExec.store (P := P) (d := d) (r := r)
                      hA2 hV2 hOK2 (by trivial) (by trivial)
                    have hWriteL' : _ := hWriteL
                    have hWriteR' : _ := hWriteR
                    simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 4),
                      Function.update_of_ne (by decide : 0 ≠ 3),Function.update_of_ne (by decide : 1 ≠ 4),
                      Function.update_of_ne (by decide : 1 ≠ 3),Function.update_of_ne (by decide : 2 ≠ 4),
                      Function.update_of_ne (by decide : 2 ≠ 3)] at hWriteL' hWriteR'
                    rw [Set.insert_eq_of_mem left] at hWriteL'
                    rw [Set.insert_eq_of_mem right] at hWriteR'
                    refine ⟨.seq (.seq hPrimL (.seq hPrimR (.seq hWriteL' hWriteR')))
                      (.set hInc (by trivial)),?_⟩
                    simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem walshInitBlockLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = walshInitBlockLoop)
    (hCounter : 0 ≤ σ.loc 2)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold walshInitBlockLoop at hCode
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hRound',hBase,hWidth,hNext⟩ :=
      walshInitBlockRound_initialized hRound hCounter (by exact hy) hRange
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl
      (by rw [hNext]; omega) (by rw [hBase,hWidth]; exact hRange))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The block only reads its two initialized halves and its stores
do not enlarge the initialized set. -/
theorem oracleWalshButterflyBlock_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshButterflyBlockBody σ σ' t)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d walshButterflyBlockBody σ σ' t r r := by
  unfold walshButterflyBlockBody at h ⊢
  cases h with
  | seq hLoop hReturn =>
    cases hLoop with
    | seq hZero hWhile =>
      cases hZero with | set hZero =>
        cases hReturn with | set hReturn =>
          exact .seq (.seq (.set hZero (by trivial))
            (walshInitBlockLoop_initialized hWhile rfl (by simp [Expr.val])
              (by simpa [Expr.val,Function.update_of_ne] using hRange))) (.set hReturn (by trivial))

end APSPResearch

end

/-! ### merged from `OracleLightWalshStageInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def walshInitStageRound (pBlock : ℕ) : Stmt :=
  .call pBlock [v 0 +' v 4 *' v 3,v 1] 5 ;; .set 4 (v 4 +' k 1)

private def walshInitStageLoop (pBlock : ℕ) : Stmt :=
  .while (v 4 <' v 2) (walshInitStageRound pBlock)

private theorem walshInitStageRound_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshInitStageRound pBlock) σ σ' t)
    (hWidth : 0 ≤ σ.loc 1) (hCounter : 0 ≤ σ.loc 4) (hStep : σ.loc 4 < σ.loc 2)
    (hStride : σ.loc 3 = 2*σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*σ.loc 3)) :
    OracleNativeInitializedExec lim P d (walshInitStageRound pBlock) σ σ' t r r ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2 ∧
      σ'.loc 3 = σ.loc 3 ∧ σ'.loc 4 = σ.loc 4+1 := by
  have hNonneg : 0 ≤ σ.loc 3 := by omega
  have hBlockRange : OracleWalshInitializedRange r
      (σ.loc 0+σ.loc 4*σ.loc 3) (2*σ.loc 1) := by
    intro i hi hlt
    rw [add_assoc]
    refine hRange _ (add_nonneg (mul_nonneg hCounter hNonneg) hi) ?_
    have hMul := mul_le_mul_of_nonneg_right (show σ.loc 4+1 ≤ σ.loc 2 by omega) hNonneg
    rw [add_mul,one_mul] at hMul
    omega
  unfold walshInitStageRound at h ⊢
  cases h with
  | seq hCall hInc =>
    cases hCall with
    | call hArgs hEntry hDepth hRun =>
      rw [hBlock, Option.some.injEq] at hEntry
      subst_vars
      have hRun' := oracleWalshButterflyBlock_initialized (r := r) hRun
        (by simpa [frame,Expr.val,Op.eval] using hBlockRange)
      cases hInc with
      | set hI =>
        refine ⟨.seq (.call hArgs ?_ hBlock hDepth hRun') (.set hI (by trivial)),?_⟩
        · intro e he
          simp at he
          rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
        · simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem walshInitStageLoop_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody) (h : Exec lim P d s σ σ' t)
    (hCode : s = walshInitStageLoop pBlock)
    (hWidth : 0 ≤ σ.loc 1) (hCounter : 0 ≤ σ.loc 4)
    (hStride : σ.loc 3 = 2*σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*σ.loc 3)) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold walshInitStageLoop at hCode
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hRound',hBase,hWidth',hBlocks,hStride',hNext⟩ :=
      walshInitStageRound_initialized hBlock hRound hWidth hCounter (by exact hy) hStride hRange
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl
      (by rwa [hWidth']) (by rw [hNext]; omega) (by rwa [hStride',hWidth'])
      (by rwa [hBase,hBlocks,hStride']))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each call in a butterfly stage stays inside the initialized arena.
The stage returns exactly the same initialized set. -/
theorem oracleWalshButterflyStage_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshButterflyStageBody pBlock) σ σ' t)
    (hWidth : 0 ≤ σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*(2*σ.loc 1))) :
    OracleNativeInitializedExec lim P d (walshButterflyStageBody pBlock) σ σ' t r r := by
  unfold walshButterflyStageBody at h ⊢
  cases h with
  | seq hSet hTail =>
    cases hSet with
    | set hSet =>
      cases hTail with
      | seq hFor hReturn =>
        cases hFor with
        | seq hZero hLoop =>
          cases hZero with
          | set hZero =>
            cases hReturn with
            | set hReturn =>
              refine .seq (.set hSet (by trivial)) (.seq
                (.seq (.set hZero (by trivial))
                  (walshInitStageLoop_initialized hBlock hLoop rfl
                    (by simpa [Expr.val,Function.update_of_ne] using hWidth)
                    (by simp [Expr.val])
                    (by simp [Expr.val,Op.eval,Function.update_of_ne,two_mul])
                    (by simpa [Expr.val,Op.eval,Function.update_of_ne,two_mul] using hRange)))
                (.set hReturn (by trivial)))

end APSPResearch

end

/-! ### merged from `OracleLightWalshInitializationFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A cell outside the final initialized set has not been stored by the
trace, because every store adds its address to that set. -/
theorem OracleNativeInitializedExec.frameNotReady
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') {i : ℕ}
    (hNot : (i : ℤ) ∉ r') : σ'.mem i = σ.mem i := by
  induction h with
  | skip | set | whileFalse => rfl
  | @store d state addr value ready _ _ hAddr _ _ =>
    apply Function.update_of_ne
    intro hEq
    have hc : (i : ℤ) = addr.val state := by rw [hEq,Int.toNat_of_nonneg hAddr.1]
    exact hNot (hc.symm ▸ Set.mem_insert ..)
  | seq first second hFirst hSecond | whileTrue _ _ _ first second hFirst hSecond =>
    exact (hSecond hNot).trans (hFirst (fun hMem => hNot (second.keeps hMem)))
  | iteTrue _ _ _ _ ih | iteFalse _ _ _ _ ih | call _ _ _ _ _ ih => exact ih hNot

/-- A butterfly stage preserves all words outside its contiguous arena,
independently of the contents and the initialized status of other cells. -/
theorem oracleWalshButterflyStage_init_frame
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {σ σ' : State}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshButterflyStageBody pBlock) σ σ' t)
    (hWidth : 0 ≤ σ.loc 1) {i : ℕ}
    (hOutside : (i : ℤ) < σ.loc 0 ∨ σ.loc 0+σ.loc 2*(2*σ.loc 1) ≤ i) :
    σ'.mem i = σ.mem i := by
  let r : Set ℤ := {z | σ.loc 0 ≤ z ∧ z < σ.loc 0+σ.loc 2*(2*σ.loc 1)}
  have hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*(2*σ.loc 1)) := by
    intro j hj ht
    change σ.loc 0 ≤ σ.loc 0+j ∧ σ.loc 0+j < σ.loc 0+σ.loc 2*(2*σ.loc 1)
    omega
  exact (oracleWalshButterflyStage_initialized hBlock h hWidth hRange).frameNotReady
    (fun hi => by change σ.loc 0 ≤ (i : ℤ) ∧ (i : ℤ) < _ at hi; omega)

end APSPResearch

end

/-! ### merged from `OracleLightPowerTableInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.PowTable

private def oraclePowerInitRound : Stmt :=
  powTableRound ;; .set Expo (v Expo +' k 1)

private def oraclePowerInitLoop : Stmt :=
  .while (v Expo <' v Len) oraclePowerInitRound

private def oraclePowerPrefix (σ : State) (r : Set ℤ) : Prop :=
  0 ≤ σ.loc Expo ∧ σ.loc Expo ≤ σ.loc Len ∧
  σ.loc Power = (σ.loc Base)^((σ.loc Expo).toNat) ∧
  ∀ j : ℕ, (j : ℤ) < σ.loc Expo →
    σ.loc Dest+j ∈ r ∧
      σ.mem ((σ.loc Dest+j).toNat) = (σ.loc Base)^j

private theorem oraclePowerInitRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d oraclePowerInitRound σ σ' t)
    (hStep : σ.loc Expo < σ.loc Len) (hDest : 0 ≤ σ.loc Dest)
    (hPrefix : oraclePowerPrefix σ r) :
    ∃ r', OracleNativeInitializedExec lim P d oraclePowerInitRound σ σ' t r r' ∧
      σ'.loc Dest = σ.loc Dest ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Base = σ.loc Base ∧
      oraclePowerPrefix σ' r' ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  obtain ⟨hExpo,hLE,hPower,hPrev⟩ := hPrefix
  unfold oraclePowerInitRound powTableRound at h ⊢
  cases h with
  | seq hRound hTick =>
    cases hRound with
    | seq hStore hMul =>
      cases hStore with
      | store hAddr hVal hSafe =>
        cases hMul with
        | set hMul =>
          cases hTick with
          | set hTick =>
            refine ⟨insert (σ.loc Dest+σ.loc Expo) r,
              .seq (.seq (.store hAddr hVal hSafe (by trivial) (by trivial))
                (.set hMul (by trivial))) (.set hTick (by trivial)),?_⟩
            have hNat : (σ.loc Expo+1).toNat = (σ.loc Expo).toNat+1 := by omega
            have hExpCast : ((σ.loc Expo).toNat : ℤ) = σ.loc Expo := Int.toNat_of_nonneg hExpo
            simp only [oraclePowerPrefix,Expr.val,Op.eval,Dest,Len,Base,Expo,Power,
              Function.update_of_ne (by decide : 0 ≠ 3),Function.update_of_ne (by decide : 0 ≠ 4),
              Function.update_of_ne (by decide : 1 ≠ 3),Function.update_of_ne (by decide : 1 ≠ 4),
              Function.update_of_ne (by decide : 2 ≠ 3),Function.update_of_ne (by decide : 2 ≠ 4),
              Function.update_of_ne (by decide : 3 ≠ 4),Function.update_of_ne (by decide : 4 ≠ 3),
              Function.update_self,true_and] at *
            refine ⟨⟨by omega,by omega,by change σ.loc 4 * σ.loc 2 = σ.loc 2 ^ (σ.loc 3 + (1 : ℤ)).toNat; rw [hNat,pow_succ,hPower],?_⟩,?_⟩
            · intro j hj
              by_cases hEq : (j : ℤ) = σ.loc 3
              · rw [hEq,Function.update_self]
                have hj' : j = (σ.loc 3).toNat := by omega
                exact ⟨Set.mem_insert ..,hPower.trans (by rw [hj'])⟩
              · have hRead := hPrev j (by omega)
                have hNe : (σ.loc 0+(j : ℤ)).toNat ≠ (σ.loc 0+σ.loc 3).toNat := by omega
                rw [Function.update_of_ne hNe]
                exact ⟨Set.mem_insert_of_mem _ hRead.1,hRead.2⟩
            · intro z hz
              rcases Set.mem_insert_iff.mp hz with hEq | hOld
              · exact Or.inr (by subst z; change σ.loc 0 ≤ σ.loc 0+σ.loc 3 ∧ _; omega)
              · exact Or.inl hOld

private theorem oraclePowerInitLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = oraclePowerInitLoop)
    (hDest : 0 ≤ σ.loc Dest) (hPrefix : oraclePowerPrefix σ r) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' ∧
      σ'.loc Dest = σ.loc Dest ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Base = σ.loc Base ∧
      σ'.loc Expo = σ.loc Len ∧ oraclePowerPrefix σ' r' ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  unfold oraclePowerInitLoop at hCode
  induction h generalizing r with
  | @whileFalse _ state _ _ hs hn =>
    cases hCode
    have hn' : ¬ state.loc Expo < state.loc Len := hn
    exact ⟨r,.whileFalse hs hn (by trivial),rfl,rfl,rfl,by have := hPrefix.2.1; omega,hPrefix,
      Set.subset_union_left⟩
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨q,hRound',hb,hLen,hBase,hRoundInv,hRoundSubset⟩ :=
      oraclePowerInitRound_initialized hRound (by exact hy) hDest hPrefix
    obtain ⟨r',hTail,hb',hLen',hBase',hExpo,hFinal,hSubset⟩ :=
      ihTail (r := q) rfl (by rwa [hb]) hRoundInv
    refine ⟨r',.whileTrue hs hy (by trivial) hRound' hTail,hb'.trans hb,hLen'.trans hLen,hBase'.trans hBase,
      hExpo.trans hLen,hFinal,?_⟩
    intro x hx
    rcases hSubset hx with hq | hq
    · exact hRoundSubset hq
    · exact Or.inr (by simpa only [hb,hLen] using hq)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The actual power-table trace reads no heap input and initializes its
entire output interval, with the exact power at each cell. -/
theorem oracleNativePowerTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d powTableBody σ σ' t)
    (hDest : 0 ≤ σ.loc Dest) (hLen : 0 ≤ σ.loc Len) :
    ∃ r', OracleNativeInitializedExec lim P d powTableBody σ σ' t r r' ∧
      (∀ j : ℕ, (j : ℤ) < σ.loc Len → σ.loc Dest+j ∈ r' ∧
        σ'.mem ((σ.loc Dest+j).toNat) = (σ.loc Base)^j) ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  unfold powTableBody at h ⊢
  cases h with
  | seq hOne hFor =>
    cases hOne with
    | set hOne =>
      cases hFor with
      | seq hZero hLoop =>
        cases hZero with
        | set hZero =>
          obtain ⟨r', hLoop',hD,hL,hB,hE,hPower,hFrame⟩ :=
            oraclePowerInitLoop_initialized (r := r) hLoop rfl
              (by simpa [Expr.val,Dest,Expo,Power,Function.update_of_ne] using hDest)
              (by simp [oraclePowerPrefix,Expr.val,Expo,Len,Power,Base,Function.update_of_ne,hLen])
          refine ⟨r',.seq (.set hOne (by trivial)) (.seq (.set hZero (by trivial)) hLoop'),?_,?_⟩
          · intro j hj
            have h := hPower.2.2.2 j
            simp [Expr.val,Dest,Len,Base,Expo,Power,Function.update_of_ne] at hD hL hB hE
            rw [hD,hE,hB] at h
            exact h hj
          · simpa [Expr.val,Dest,Len,Expo,Power,Function.update_of_ne] using hFrame

end APSPResearch

end

/-! ### merged from `OracleLightWalshControllerInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def walshInitControllerRound (pStage : ℕ) : Stmt :=
  (.set 6 (M (v 2 +' (v 1 -' k 1 -' v 4))) ;;
    .call pStage [v 0,v 3,v 6] 5 ;;
    .set 3 (v 3 +' v 3)) ;;
  .set 4 (v 4 +' k 1)

private def walshInitControllerLoop (pStage : ℕ) : Stmt :=
  .while (v 4 <' v 1) (walshInitControllerRound pStage)

private def walshControllerReady (σ : State) (base bits powers : ℕ) : Prop :=
  σ.loc 0 = (base : ℤ) ∧ σ.loc 1 = (bits : ℤ) ∧ σ.loc 2 = (powers : ℤ) ∧
    (∃ j : ℕ, j ≤ bits ∧ σ.loc 4 = (j : ℤ) ∧ σ.loc 3 = (2 : ℤ)^j) ∧
    ∀ i < bits, σ.mem (powers+i) = (2 : ℤ)^i

private theorem walshInitControllerRound_initialized
    {lim : Limits} {P : Program} {d t pStage pBlock base bits powers : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshInitControllerRound pStage) σ σ' t)
    (hStep : σ.loc 4 < σ.loc 1) (hInv : walshControllerReady σ base bits powers)
    (hArena : OracleWalshInitializedRange r (base : ℤ) ((2 : ℤ)^bits))
    (hPowers : OracleWalshInitializedRange r (powers : ℤ) (bits : ℤ))
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    OracleNativeInitializedExec lim P d (walshInitControllerRound pStage) σ σ' t r r ∧
      walshControllerReady σ' base bits powers := by
  obtain ⟨hBase,hBits,hPow,⟨j,hJ,hCounter,hWidth⟩,hData⟩ := hInv
  have hj : j < bits := by omega
  let ix := bits-(j+1)
  have hIx : ix < bits := by dsimp [ix]; omega
  have hIxZ : (bits : ℤ)-1-(j : ℤ) = (ix : ℤ) := by dsimp [ix]; omega
  have hCell : (powers : ℤ)+ix ∈ r := hPowers _ (by positivity) (by exact_mod_cast hIx)
  have hAddr : ((powers : ℤ)+(ix : ℤ)).toNat = powers+ix := by omega
  have hLoad : (M (v 2 +' (v 1 -' k 1 -' v 4))).val σ = (2 : ℤ)^ix := by
    simp only [Expr.val,Op.eval,hPow,hBits,hCounter]
    change σ.mem ((powers : ℤ)+((bits : ℤ)-1-(j : ℤ))).toNat = _
    rw [hIxZ,hAddr]
    exact hData ix hIx
  have hGeometry : (2 : ℤ)^ix*(2*2^j) = (2 : ℤ)^bits := by
    exact_mod_cast walshStageGeometry hj
  unfold walshInitControllerRound at h ⊢
  cases h with
  | seq hRound hInc =>
    cases hRound with
    | seq hGet hRest =>
      cases hRest with
      | seq hCall hDouble =>
        cases hGet with
        | set hGet =>
          cases hCall with
          | @call _ _ stageOut _ _ _ _ _ hArgs hEntry hDepth hRun =>
            rw [hStage,Option.some.injEq] at hEntry
            subst_vars
            have hRun' := oracleWalshButterflyStage_initialized hBlock hRun
              (by simp [frame,Expr.val,hWidth,Function.update_of_ne])
              (by
                change OracleWalshInitializedRange r (σ.loc 0)
                  ((M (v 2 +' (v 1 -' k 1 -' v 4))).val σ*(2*σ.loc 3))
                rwa [hBase,hWidth,hLoad,hGeometry])
            have hFrame (i : ℕ) (hi : i < bits) : stageOut.mem (powers+i) = σ.mem (powers+i) := by
              apply oracleWalshButterflyStage_init_frame hBlock hRun
              · simp [frame,Expr.val,hWidth,Function.update_of_ne]
              · change ((powers+i : ℕ) : ℤ) < σ.loc 0 ∨ σ.loc 0+
                  (M (v 2 +' (v 1 -' k 1 -' v 4))).val σ*(2*σ.loc 3) ≤ ((powers+i : ℕ) : ℤ)
                rw [hBase,hWidth,hLoad,hGeometry]
                have hInt : ((2 : ℕ)^bits : ℤ) = (2 : ℤ)^bits := by norm_cast
                unfold Apart at hSep
                rcases hSep with hLeft | hRight
                · right
                  omega
                · left
                  omega
            cases hDouble with
            | set hDouble =>
              cases hInc with
              | set hInc =>
                refine ⟨.seq (.seq (.set hGet ?_) (.seq (.call hArgs ?_ hStage hDepth hRun')
                  (.set hDouble (by trivial)))) (.set hInc (by trivial)),?_⟩
                · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,hPow,hBits,hCounter,
                    and_self,true_and]
                  change (powers : ℤ)+((bits : ℤ)-1-(j : ℤ)) ∈ r
                  rwa [hIxZ]
                · intro e he
                  simp at he
                  rcases he with rfl | rfl | rfl <;> trivial
                · simp [walshControllerReady,Expr.val,Op.eval,Function.update_of_ne,hBase,hBits,hPow]
                  refine ⟨⟨j+1,by omega,by omega,?_⟩,?_⟩
                  · rw [hWidth,pow_succ]
                    ring
                  · intro i hi
                    exact (hFrame i hi).trans (hData i hi)

private theorem walshInitControllerLoop_initialized
    {lim : Limits} {P : Program} {d t pStage pBlock base bits powers : ℕ} {s : Stmt}
    {σ σ' : State} {r : Set ℤ}
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d s σ σ' t) (hCode : s = walshInitControllerLoop pStage)
    (hInv : walshControllerReady σ base bits powers)
    (hArena : OracleWalshInitializedRange r (base : ℤ) ((2 : ℤ)^bits))
    (hPowers : OracleWalshInitializedRange r (powers : ℤ) (bits : ℤ))
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold walshInitControllerLoop at hCode
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hRound',hNext⟩ := walshInitControllerRound_initialized
      hStage hBlock hRound (by exact hy) hInv hArena hPowers hSep
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl hNext)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The controller reads only the initialized powers and its stages only
touch the initialized contiguous transform arena. -/
theorem oracleWalshButterflyLoop_initialized
    {lim : Limits} {P : Program} {d t pStage pBlock base bits powers : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshButterflyLoopBody pStage) σ σ' t)
    (hBase : σ.loc 0 = (base : ℤ)) (hBits : σ.loc 1 = (bits : ℤ)) (hPow : σ.loc 2 = (powers : ℤ))
    (hData : ∀ i < bits, σ.mem (powers+i) = (2 : ℤ)^i)
    (hArena : OracleWalshInitializedRange r (base : ℤ) ((2 : ℤ)^bits))
    (hPowers : OracleWalshInitializedRange r (powers : ℤ) (bits : ℤ))
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    OracleNativeInitializedExec lim P d (walshButterflyLoopBody pStage) σ σ' t r r := by
  unfold walshButterflyLoopBody at h ⊢
  cases h with
  | seq hOne hTail =>
    cases hOne with
    | set hOne =>
      cases hTail with
      | seq hFor hRet =>
        cases hFor with
        | seq hZero hWhile =>
          cases hZero with
          | set hZero =>
            cases hRet with
            | set hRet =>
              refine .seq (.set hOne (by trivial))
                (.seq (.seq (.set hZero (by trivial))
                  (walshInitControllerLoop_initialized hStage hBlock hWhile rfl ?_
                    hArena hPowers hSep)) (.set hRet (by trivial)))
              refine ⟨hBase,hBits,hPow,⟨0,Nat.zero_le _,rfl,by simp [Expr.val]⟩,hData⟩

end APSPResearch

end

/-! ### merged from `OracleLightWalshTransformInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The native transform reads only its initialized input arena. It
produces the required powers itself, then runs the checked stage loop. -/
theorem oracleWalshButterflyInit_initialized
    {lim : Limits} {P : Program} {d t pPow pLoop pStage pBlock base bits powers : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshButterflyInitBody pPow pLoop) σ σ' t)
    (hBase : σ.loc 0 = (base : ℤ)) (hBits : σ.loc 1 = (bits : ℤ)) (hPow : σ.loc 2 = (powers : ℤ))
    (hArena : OracleWalshInitializedRange r (base : ℤ) ((2 : ℤ)^bits))
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    OracleNativeInitializedExec lim P d (walshButterflyInitBody pPow pLoop) σ σ' t r
      (r ∪ {x | (powers : ℤ) ≤ x ∧ x < (powers : ℤ)+bits}) := by
  unfold walshButterflyInitBody at h ⊢
  cases h with
  | seq hPower hLoop =>
    cases hPower with
    | @call _ _ powerOut _ _ _ _ _ hArgs hEntry hDepth hRun =>
      rw [hp,Option.some.injEq] at hEntry
      subst_vars
      obtain ⟨r₁,hInit,hValues,hSubset⟩ := oracleNativePowerTable_initialized (r := r) hRun
        (by simp [frame,Expr.val,hPow]) (by simp [frame,Expr.val,hBits])
      have hValues' (i : ℕ) (hi : i < bits) :
          (powers : ℤ)+i ∈ r₁ ∧ powerOut.mem (powers+i) = (2 : ℤ)^i := by
        have h := hValues i
        change (i : ℤ) < σ.loc 1 → σ.loc 2+(i : ℤ) ∈ r₁ ∧
          powerOut.mem (σ.loc 2+(i : ℤ)).toNat = (2 : ℤ)^i at h
        rw [hPow,hBits,← Nat.cast_add,Int.toNat_natCast] at h
        exact h (by exact_mod_cast hi)
      have hRange : OracleWalshInitializedRange r₁ (powers : ℤ) (bits : ℤ) := by
        intro i h0 hi
        let j := i.toNat
        have hJ : (j : ℤ) = i := Int.toNat_of_nonneg h0
        have hj : j < bits := by omega
        rw [← hJ]
        exact (hValues' j hj).1
      have hExact : r₁ = r ∪ {x | (powers : ℤ) ≤ x ∧ x < (powers : ℤ)+bits} := by
        apply Set.Subset.antisymm
        · simpa [frame,Expr.val,hPow,hBits] using hSubset
        · intro x hx
          rcases hx with hOld | hNew
          · exact hInit.keeps hOld
          · change (powers : ℤ) ≤ x ∧ x < (powers : ℤ)+bits at hNew
            have ha := hRange (x-(powers : ℤ)) (by omega) (by omega)
            rwa [show (powers : ℤ)+(x-(powers : ℤ)) = x by omega] at ha
      cases hLoop with
      | @call _ _ _ _ _ _ loopCode _ hArgs' hEntry' hDepth' hRun' =>
        rw [hl,Option.some.injEq] at hEntry'
        subst loopCode
        have hLoopReady := oracleWalshButterflyLoop_initialized hs hb hRun'
          (by simp [frame,Expr.val,Function.update_of_ne,hBase])
          (by simp [frame,Expr.val,Function.update_of_ne,hBits])
          (by simp [frame,Expr.val,Function.update_of_ne,hPow])
          (fun i hi => (hValues' i hi).2) (hArena.mono hInit.keeps) hRange hSep
        rw [← hExact]
        refine .seq (.call hArgs ?_ hp hDepth hInit) (.call hArgs' ?_ hl hDepth' hLoopReady)
        · intro e he
          simp at he
          rcases he with rfl | rfl | rfl <;> trivial
        · intro e he
          simp at he
          rcases he with rfl | rfl | rfl <;> trivial

/-- Execute the existing verified Walsh transform with an initialized
native trace and its existing bound, output and full memory frame. -/
theorem oracleWalshTransform_initializedRun
    {lim : Limits} {P : Program} {d entry pPow pLoop pStage pBlock base bits powers B : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (he : P[entry]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+2 < lim.depth)
    (hTwo : (2 : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+2^bits ≤ lim.space) (hPowSpace : powers+bits ≤ lim.space)
    (hSep : Apart base (2^bits) powers bits)
    (hWord : ((2^bits*B : ℕ) : ℤ) ≤ lim.word)
    (hInput : ∀ i < 2^bits, |μ (base+i)| ≤ (B : ℤ))
    (hArena : OracleWalshInitializedRange r (base : ℤ) ((2 : ℤ)^bits)) :
    ∃ σ' t, OracleNativeInitializedExec lim P d (walshButterflyInitBody pPow pLoop)
        ⟨frame [base,bits,powers],μ⟩ σ' t r
        (r ∪ {x | (powers : ℤ) ≤ x ∧ x < (powers : ℤ)+bits}) ∧
      t ≤ walshButterflyInitTime bits ∧ σ'.loc 0 = ((2^bits : ℕ) : ℤ) ∧
      (∀ i : Fin (2^bits), σ'.mem (base+i.val) = walshAddressValue bits (fun k => μ (base+k)) i) ∧
      Seg σ'.mem powers (powList 2 bits) ∧ SameOutside2 μ σ'.mem base (2^bits) powers bits := by
  obtain ⟨body,hBody,σ',t,hExec,hTime,hPost⟩ :=
    walshTransform_meets he hp hl hs hb hDepth hTwo hSpace hBase hPowSpace hSep hWord hInput
  rw [he,Option.some.injEq] at hBody
  subst body
  have hReady := oracleWalshButterflyInit_initialized hp hl hs hb hExec
    (by simp [frame]) (by simp [frame]) (by simp [frame]) hArena hSep
  exact ⟨σ',t,hReady,hTime,hPost⟩

end APSPResearch

end

/-! ### merged from `OracleLightLinkedWalshSupportInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The linked support encoder's native fill, scatter and transform
form one initialized execution. Only the compact input rank list
must be initialized at entry. -/
theorem oracleLightLinkedEncodeSupport_initialized
    {lim : Limits} {d t base bits powers : ℕ} {suffix : Program}
    {σ σ' : State} {r : Set ℤ}
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshEncodeSupportBody 14 15 13) σ σ' t)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r)
    (hBase : σ.loc 2 = (base : ℤ)) (hBits : σ.loc 3 = (bits : ℤ))
    (hPow : σ.loc 4 = (powers : ℤ)) (hSize : σ.loc 5 = (2 : ℤ)^bits)
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshEncodeSupportBody 14 15 13) σ σ' t r final := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have hFill : P[14]? = some fillBody := rfl
  have hScatter : P[15]? = some walshSupportScatterBody := rfl
  have hTransform : P[13]? = some (walshButterflyInitBody 9 12) := rfl
  have hPowEntry : P[9]? = some powTableBody := rfl
  have hLoop : P[12]? = some (walshButterflyLoopBody 11) := rfl
  have hStage : P[11]? = some (walshButterflyStageBody 10) := rfl
  have hBlock : P[10]? = some walshButterflyBlockBody := rfl
  refine oracleLightEncodeSupport_initialized hFill hScatter h hSupport ?_
  intro mid after fuel ready hMidBase hMidBits hMidPow _ hLive hCall
  have hArena : OracleWalshInitializedRange ready (base : ℤ) ((2 : ℤ)^bits) := by
    simpa only [OracleWalshInitializedRange,hBase,hSize] using hLive
  cases hCall with
  | call hArgs hEntry hDepth hBody =>
    rw [hTransform,Option.some.injEq] at hEntry
    subst_vars
    have hReady := oracleWalshButterflyInit_initialized hPowEntry hLoop hStage hBlock hBody
      (by simp [frame,Expr.val,hMidBase,hBase])
      (by simp [frame,Expr.val,hMidBits,hBits])
      (by simp [frame,Expr.val,hMidPow,hPow])
      hArena hSep
    refine ⟨_,.call hArgs ?_ hTransform hDepth hReady⟩
    intro e he
    simp at he
    rcases he with rfl | rfl | rfl <;> trivial

end APSPResearch

end

/-! ### merged from `OracleLightTargetEncoderInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A live square residue cache contains every entry of a fixed native
row or column. The sparse row loop uses this exact flattened address. -/
private theorem oracleLightEncoderCacheColumn_ready
    {cache n target : ℕ} {r : Set ℤ}
    (hCache : OracleWalshInitializedRange r (cache : ℤ) ((n*n : ℕ) : ℤ))
    (hTarget : target < n) {i : ℤ} (h0 : 0 ≤ i) (hi : i < n) :
    (cache : ℤ)+i*n+target ∈ r := by
  let j := i.toNat
  have hj : j < n := by dsimp [j]; omega
  have hLast := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hLast
  have hOffset : j*n+target < n*n := by omega
  have hAddr := hCache ((j*n+target : ℕ) : ℤ) (by positivity) (by exact_mod_cast hOffset)
  have hInt : (j : ℤ) = i := Int.toNat_of_nonneg h0
  push_cast at hAddr
  simpa only [hInt,← add_assoc] using hAddr

/-- The returned ready set contains the output row initialized by fill
and subsequently transformed in place. -/
theorem oracleLightLinkedEncodeSupport_row_initialized
    {lim : Limits} {d t base bits powers : ℕ} {suffix : Program}
    {σ σ' : State} {r : Set ℤ}
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshEncodeSupportBody 14 15 13) σ σ' t)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r)
    (hBase : σ.loc 2 = (base : ℤ)) (hBits : σ.loc 3 = (bits : ℤ))
    (hPow : σ.loc 4 = (powers : ℤ)) (hSize : σ.loc 5 = (2 : ℤ)^bits)
    (hSep : Apart base ((2 : ℕ)^bits) powers bits) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshEncodeSupportBody 14 15 13) σ σ' t r final ∧
      OracleWalshInitializedRange final (base : ℤ) ((2 : ℤ)^bits) := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have hFill : P[14]? = some fillBody := rfl
  have hScatter : P[15]? = some walshSupportScatterBody := rfl
  have hTransform : P[13]? = some (walshButterflyInitBody 9 12) := rfl
  have hPowEntry : P[9]? = some powTableBody := rfl
  have hLoop : P[12]? = some (walshButterflyLoopBody 11) := rfl
  have hStage : P[11]? = some (walshButterflyStageBody 10) := rfl
  have hBlock : P[10]? = some walshButterflyBlockBody := rfl
  unfold walshEncodeSupportBody at h ⊢
  cases h with
  | seq hf hTail =>
    have hOld (i : ℕ) (hi : i ≠ 6) := hf.loc_eq_of_notMem_assigns (y := i)
      (by simpa [Stmt.assigns] using hi)
    obtain ⟨r₁,hf',hFillLive⟩ := oracleLightFillCall_initialized (r := r) hFill hf (by
      intro e he
      simp at he
      rcases he with rfl|rfl|rfl <;> trivial)
    cases hTail with
    | seq hs ht =>
      have hLater (i : ℕ) (hi : i ≠ 6) := (hs.loc_eq_of_notMem_assigns (y := i)
        (by simpa [Stmt.assigns] using hi)).trans (hOld i hi)
      obtain ⟨r₂,hs'⟩ := oracleLightScatterCall_initialized (r := r₁) hScatter hs (by
        intro e he
        simp at he
        rcases he with rfl|rfl|rfl <;> trivial) (by
        intro i hi hlo
        simp only [frame,Expr.val,List.map_cons,List.map_nil,List.getD_cons_succ,List.getD_cons_zero,
          hOld 0 (by decide),hOld 1 (by decide)] at hlo ⊢
        exact hf'.keeps (hSupport i hi hlo))
      have hLive : OracleWalshInitializedRange r₂ (base : ℤ) ((2 : ℤ)^bits) := by
        intro i hi hlo
        apply hs'.keeps
        simpa [frame,Expr.val,hBase] using hFillLive i hi (by simpa [frame,Expr.val,hSize] using hlo)
      cases ht with
      | call hArgs hEntry hDepth hBody =>
        rw [hTransform,Option.some.injEq] at hEntry
        subst_vars
        have hReady := oracleWalshButterflyInit_initialized hPowEntry hLoop hStage hBlock hBody
          (by simp [frame,Expr.val,hLater 2 (by decide),hBase])
          (by simp [frame,Expr.val,hLater 3 (by decide),hBits])
          (by simp [frame,Expr.val,hLater 4 (by decide),hPow])
          hLive hSep
        refine ⟨_,.seq hf' (.seq hs' (.call hArgs ?_ hTransform hDepth hReady)),
          hLive.mono hReady.keeps⟩
        intro e he
        simp at he
        rcases he with rfl|rfl|rfl <;> trivial

private theorem oracleLightTargetSupportCall_initialized
    {lim : Limits} {d t arena bits powers target : ℕ} {suffix : Program}
    {args : List Expr} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d (.call 16 args target) σ σ' t)
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < frame (args.map (·.val σ)) 1 →
      frame (args.map (·.val σ)) 0+i ∈ r)
    (hArena : frame (args.map (·.val σ)) 2 = (arena : ℤ))
    (hBits : frame (args.map (·.val σ)) 3 = (bits : ℤ))
    (hPowers : frame (args.map (·.val σ)) 4 = (powers : ℤ))
    (hSize : frame (args.map (·.val σ)) 5 = (2 : ℤ)^bits)
    (hSep : Apart arena ((2 : ℕ)^bits) powers bits) :
    ∃ out, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (.call 16 args target) σ σ' t r out ∧
      OracleWalshInitializedRange out (arena : ℤ) ((2 : ℤ)^bits) := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have hEntry : P[16]? = some (walshEncodeSupportBody 14 15 13) := rfl
  cases h with
  | call hArgs hCode hDepth hBody =>
    rw [hEntry,Option.some.injEq] at hCode
    subst_vars
    obtain ⟨out,hRun,hReady⟩ :=
      oracleLightLinkedEncodeSupport_row_initialized hBody hSupport hArena hBits hPowers hSize hSep
    exact ⟨out,.call hArgs hReads hEntry hDepth hRun,hReady⟩

/-- The genuine per-target left Walsh encoder reads its live BC cache
column, constructs its own support, and initializes the whole output
coefficient row of the actual packed layout. -/
theorem oracleLightWalshLeftEncoder_initialized
    {x : Light.Filter2.OracleInst} {index : ℕ} [NeZero x.p]
    {lim : Limits} {d t cache support arena powers : ℕ} {suffix : Program}
    {μ : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (layout : OraclePackedLayout x index)
    (target : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d (walshLeftEncoderBody 20 16)
      ⟨frame [cache,x.n,target.1.val,target.2.val,x.p,support,layout.side,arena,layout.outerBits,
        powers,((2^layout.outerBits : ℕ) : ℤ)],μ⟩ σ' t)
    (hCache : OracleWalshInitializedRange r (cache : ℤ) ((x.n*x.n : ℕ) : ℤ))
    (hSep : Apart arena ((2 : ℕ)^layout.outerBits) powers layout.outerBits) :
    ∃ out, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshLeftEncoderBody 20 16)
      ⟨frame [cache,x.n,target.1.val,target.2.val,x.p,support,layout.side,arena,layout.outerBits,
        powers,((2^layout.outerBits : ℕ) : ℤ)],μ⟩ σ' t r out ∧
      OracleWalshInitializedRange out (arena : ℤ) ((2 : ℤ)^layout.outerBits) := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have hRows : P[20]? = some (oracleSparseLeftRowsBody 19) := rfl
  have hRow : P[19]? = some (oracleSparseLeftSupportBody 18 17) := rfl
  have hSeed : P[18]? = some oracleSparseLeftSeedBody := rfl
  have hEmit : P[17]? = some oracleSparseDigitEmitBody := rfl
  have hMid : target.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp target.1.property).1
  unfold walshLeftEncoderBody at h ⊢
  cases h with
  | seq hFirst hLast =>
    cases hFirst with
    | call hArgs hEntry hDepth hRun =>
      rw [hRows,Option.some.injEq] at hEntry
      subst_vars
      obtain ⟨r₁,hRun',_,hSupport⟩ := oracleLightSparseLeftRows_initialized hRow hSeed hEmit hRun
        (r := r) (by
          intro i hi hlo
          have hn : i < (x.n : ℤ) := by simpa [frame,Expr.val] using hlo
          simpa [frame,Expr.val] using oracleLightEncoderCacheColumn_ready hCache hMid hi hn)
      obtain ⟨out,hAfter,hReady⟩ := oracleLightTargetSupportCall_initialized hLast
        (r := r₁)
        (by intro e he; simp at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
        (by simpa [frame,Expr.val,Function.update_of_ne] using hSupport)
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne]) hSep
      refine ⟨out,.seq (.call hArgs ?_ hRows hDepth hRun') hAfter,hReady⟩
      intro e he
      simp at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

/-- The genuine per-target right Walsh encoder initializes its output
coefficient row from the live AC cache. Its remainder scratch is
handled by the initialized sparse-right producer. -/
theorem oracleLightWalshRightEncoder_initialized
    {x : Light.Filter2.OracleInst} {index : ℕ} [NeZero x.p]
    {lim : Limits} {d t cache support arena powers fr : ℕ} {suffix : Program}
    {μ : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (layout : OraclePackedLayout x index)
    (target : FullFoldWalshRequest.blockIndices x index × ZMod x.p) (inverse : ℤ)
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d (oracleWalshRightEncodeBody 29 16)
      ⟨frame [cache,x.n,target.1.val,target.2.val,inverse,x.p,fr,support,layout.side,
        arena,layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)],μ⟩ σ' t)
    (hCache : OracleWalshInitializedRange r (cache : ℤ) ((x.n*x.n : ℕ) : ℤ))
    (hSep : Apart arena ((2 : ℕ)^layout.outerBits) powers layout.outerBits) :
    ∃ out, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (oracleWalshRightEncodeBody 29 16)
      ⟨frame [cache,x.n,target.1.val,target.2.val,inverse,x.p,fr,support,layout.side,
        arena,layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)],μ⟩ σ' t r out ∧
      OracleWalshInitializedRange out (arena : ℤ) ((2 : ℤ)^layout.outerBits) := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have hRows : P[29]? = some (oracleSparseRightRowsBody 28) := rfl
  have hRow : P[28]? = some (oracleSparseRightSupportBody 27 17) := rfl
  have hSeed : P[27]? = some (oracleSparseRightSeedBody 4) := rfl
  have hEmit : P[17]? = some oracleSparseDigitEmitBody := rfl
  have hMod : P[4]? = some emodBody := rfl
  have hMid : target.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp target.1.property).1
  unfold oracleWalshRightEncodeBody at h ⊢
  cases h with
  | seq hFirst hLast =>
    cases hFirst with
    | call hArgs hEntry hDepth hRun =>
      rw [hRows,Option.some.injEq] at hEntry
      subst_vars
      obtain ⟨r₁,hRun',_,hSupport⟩ := oracleLightSparseRightRows_initialized hRow hSeed hEmit hMod hRun
        (r := r) (by
          intro i hi hlo
          have hn : i < (x.n : ℤ) := by simpa [frame,Expr.val] using hlo
          simpa [frame,Expr.val] using oracleLightEncoderCacheColumn_ready hCache hMid hi hn)
      obtain ⟨out,hAfter,hReady⟩ := oracleLightTargetSupportCall_initialized hLast
        (r := r₁)
        (by intro e he; simp at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
        (by simpa [frame,Expr.val,Function.update_of_ne] using hSupport)
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne])
        (by simp [frame,Expr.val,Function.update_of_ne]) hSep
      refine ⟨out,.seq (.call hArgs ?_ hRows hDepth hRun') hAfter,hReady⟩
      intro e he
      simp at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

end APSPResearch

end

/-! ### merged from `OracleLightLinkedLeftBatchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Track every linked left job. The existing job specification establishes
the memory frame, and the target encoder's trace initializes its output row. -/
theorem oracleLightLinkedLeftBatch_initialized
    {lim : Limits} {d t cache descriptor support output powers jobs : ℕ}
    {x : OracleInst} {index : ℕ} [NeZero x.p] {μ : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (layout : OraclePackedLayout x index)
    (job : ℕ → FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (h : Exec lim oracleLightCoefficientProcedures d (walshLeftBatchBody 21)
      ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,jobs,0,0,
        ((2^layout.outerBits : ℕ) : ℤ),powers],μ⟩ σ' t)
    (hDesc : OracleWalshInitializedRange r descriptor ((2*jobs : ℕ) : ℤ))
    (hCache : OracleWalshInitializedRange r cache ((x.n*x.n : ℕ) : ℤ))
    (hLoad : ∀ j < jobs, μ (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      μ (descriptor+2*j+1) = ((job j).2.val : ℤ))
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^layout.outerBits))
    (hDescSupport : Apart descriptor (2*jobs) support x.n)
    (hDescPowers : Apart descriptor (2*jobs) powers layout.outerBits)
    (hDstPowers : Apart output (jobs*2^layout.outerBits) powers layout.outerBits)
    (hJob : ∀ j < jobs, ∀ mem,
      SameOutside3 μ mem output (j*2^layout.outerBits) support x.n powers layout.outerBits →
      Meets lim oracleLightCoefficientProcedures 21 (d+1)
        [cache,x.n,(job j).1.val,(job j).2.val,x.p,support,layout.side,output+j*2^layout.outerBits,
          layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)] mem
          (walshLeftEncoderTime x.n layout.outerBits)
        (fun _ out => SameOutside3 mem out support x.n (output+j*2^layout.outerBits)
          (2^layout.outerBits) powers layout.outerBits)) :
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d (walshLeftBatchBody 21)
      ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,jobs,0,0,
        ((2^layout.outerBits : ℕ) : ℤ),powers],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final output ((jobs*2^layout.outerBits : ℕ) : ℤ) := by
  let stride : ℕ := 2^layout.outerBits
  let R (j : ℤ) (a : State) :=
    SameOutside3 μ a.mem output (j.toNat*stride) support x.n powers layout.outerBits
  suffices hBatch : ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (walshLeftBatchBody 21)
      ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,jobs,0,0,
        (stride : ℤ),powers],μ⟩ σ' t r final ∧
      ∀ j i : ℤ, 0 ≤ j → j < jobs → 0 ≤ i → i < stride →
        (output : ℤ)+(stride : ℤ)*j+i ∈ final by
    obtain ⟨final,hInit,hLive⟩ := hBatch
    refine ⟨final,hInit,?_⟩
    intro i hi hlo
    have hPos : 0 < (stride : ℤ) := by dsimp [stride]; positivity
    let j := i/(stride : ℤ)
    let q := i%(stride : ℤ)
    have hj : 0 ≤ j := Int.ediv_nonneg hi hPos.le
    have hq : 0 ≤ q := Int.emod_nonneg _ (ne_of_gt hPos)
    have hq' : q < stride := Int.emod_lt_of_pos _ hPos
    have hre : (stride : ℤ)*j+q = i := by
      simpa only [j,q,add_comm] using Int.emod_add_mul_ediv i (stride : ℤ)
    have hj' : j < (jobs : ℤ) := by
      have hCap : i < (jobs : ℤ)*(stride : ℤ) := by exact_mod_cast hlo
      by_contra! hn
      have hh := mul_le_mul_of_nonneg_left hn hPos.le
      rw [mul_comm] at hCap
      linarith only [hCap,hq,hre,hh]
    have hh := hLive j q hj hj' hq hq'
    rwa [add_assoc,hre] at hh
  change ∃ final, _ ∧ _
  refine oracleWalshConcreteBatch_initialized false R h (by simp [frame]) (fun _ _ => rfl) ?_ ?_
  · intro j hj hj'
    simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at hj' ⊢
    have hLim : (2 : ℤ)*j < ((2*jobs : ℕ) : ℤ) := by push_cast; omega
    have hLim' : (2 : ℤ)*j+1 < ((2*jobs : ℕ) : ℤ) := by push_cast; omega
    exact ⟨hDesc _ (by omega) hLim,by
      simpa [add_assoc] using hDesc (2*j+1) (by omega) hLim'⟩
  · intro a b time live hStable hj hj' hKeep hR hCall hRead
    let j := (a.loc 9).toNat
    have hjZ : (j : ℤ) = a.loc 9 := Int.toNat_of_nonneg hj
    have hjN : j < jobs := by
      simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at hj'
      omega
    let dst := output+j*stride
    let ptr := descriptor+2*j
    have hUp : (j+1)*stride ≤ jobs*stride := Nat.mul_le_mul_right _ (by omega)
    have hPrior : j*stride ≤ jobs*stride := Nat.mul_le_mul_right _ hjN.le
    change Apart descriptor (2*jobs) output (jobs*stride) at hDescDst
    change Apart output (jobs*stride) powers layout.outerBits at hDstPowers
    change SameOutside3 μ a.mem output (j*stride) support x.n powers layout.outerBits at hR
    have hBounds : descriptor ≤ ptr ∧ ptr+1 < descriptor+2*jobs := by dsimp [ptr]; omega
    have hOutside (i : ℕ) (hi : i ≤ 1) :
        Outside output (j*stride) (ptr+i) ∧ Outside support x.n (ptr+i) ∧
        Outside powers layout.outerBits (ptr+i) := by
      unfold Outside Apart at *
      omega
    have hLoad0 : a.mem ptr = ((job j).1.val : ℤ) :=
      (hR ptr (by simpa using hOutside 0 (by decide))).trans (hLoad j hjN).1
    have hLoad1 : a.mem (ptr+1) = ((job j).2.val : ℤ) :=
      (hR (ptr+1) (hOutside 1 (by decide))).trans (hLoad j hjN).2
    cases hCall with
    | call hSafe hProc hDepth hExec =>
      have hEntry : oracleLightCoefficientProcedures[21]? = some (walshLeftEncoderBody 20 16) := rfl
      rw [hEntry,Option.some.injEq] at hProc
      cases hProc
      have hArgs : ((oracleWalshBatchJobArgs false).map
          (·.val {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)})) =
        ([cache,x.n,(job j).1.val,(job j).2.val,x.p,support,layout.side,dst,layout.outerBits,
          powers,(stride : ℤ)] : List ℤ) := by
        have hptr : a.loc 3+2*a.loc 9 = (ptr : ℤ) := by
          simp [ptr,← hjZ,hStable 3 (by decide) (by decide) (by decide),frame,Nat.cast_add,Nat.cast_mul]
        have hptr₀ : ((ptr : ℤ)).toNat = ptr := Int.toNat_natCast ptr
        have hptr₁ : ((ptr : ℤ)+1).toNat = ptr+1 := by omega
        have hh (i : ℕ) (hi : i ≠ 9) (hii : i ≠ 10) (hiii : i ≠ 13) :=
          hStable i hi hii hiii
        have hpc : (ptr : ℤ) = (descriptor : ℤ)+2*(j : ℤ) := by push_cast [ptr]; rfl
        have hn₀ : a.mem ((descriptor : ℤ)+2*(j : ℤ)).toNat = ((job j).1.val : ℤ) := by
          rwa [← hpc,hptr₀]
        have hn₁ : a.mem ((descriptor : ℤ)+2*(j : ℤ)+1).toNat = ((job j).2.val : ℤ) := by
          rwa [← hpc,hptr₁]
        simp [oracleWalshBatchJobArgs,Expr.val,Op.eval,Function.update_of_ne,frame,hh,← hjZ,
          hn₀,hn₁,dst,Nat.cast_add,Nat.cast_mul,mul_comm,stride]
      rw [hArgs] at hExec
      have hSep : Apart dst stride powers layout.outerBits := by
        unfold Apart at hDstPowers ⊢
        rw [Nat.add_mul,Nat.one_mul] at hUp
        dsimp [dst]
        omega
      have hp : oracleLightCoefficientProcedures = oracleLightCoefficientProcedures ++ [] :=
        (List.append_nil _).symm
      obtain ⟨next,hInit,hRow⟩ := oracleLightWalshLeftEncoder_initialized layout (job j)
        (hp ▸ hExec) (fun i hi hlo => hKeep (hCache i hi hlo)) hSep
      obtain ⟨body,hBody,hEnds⟩ := hJob j hjN a.mem hR
      rw [hEntry,Option.some.injEq] at hBody
      cases hBody
      obtain ⟨good,tgood,hGood,_,hFrame⟩ := hEnds
      obtain ⟨heq,_⟩ := oracleNativeExec_unique hExec hGood
      cases heq
      have hTracked := hArgs.symm ▸ (hp.symm ▸ hInit)
      refine ⟨next,.call hSafe hRead hEntry hDepth hTracked,?_,?_⟩
      · intro i hi hlo
        have hh := hRow i hi (by exact_mod_cast hlo)
        simpa [dst,← hjZ,Nat.cast_add,Nat.cast_mul,stride,mul_comm] using hh
      · intro i hi
        obtain ⟨hDst,hSup,hPow⟩ := hi
        have hNat : (a.loc 9+1).toNat = j+1 := by omega
        change Outside output ((a.loc 9+1).toNat*stride) i at hDst
        rw [hNat,Nat.add_mul,Nat.one_mul] at hDst
        change i < output ∨ output + (j*stride + stride) ≤ i at hDst
        have hBefore : Outside output (j*stride) i := by
          change i < output ∨ output + j*stride ≤ i
          rcases hDst with h | h
          · exact Or.inl h
          · exact Or.inr ((Nat.le_add_right _ stride).trans (by simpa only [Nat.add_assoc] using h))
        have hCurrent : Outside dst stride i := by
          change i < output + j*stride ∨ output + j*stride + stride ≤ i
          omega
        exact (hFrame i ⟨hSup,hCurrent,hPow⟩).trans
          (hR i ⟨hBefore,hSup,hPow⟩)

end APSPResearch

end

/-! ### merged from `OracleLightMiddleDescriptorInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def oracleMiddleDescriptorRowAddr (dst vertex p residue : ℤ) : ℤ :=
  dst+2*(vertex*p+residue)

private def oracleMiddleDescriptorRowRound : Stmt :=
  .set 6 (v 0 +' k 2 *' (v 4 *' v 3 +' v 5)) ;;
    .store (v 6) (v 1 +' v 4) ;;
    .store (v 6 +' k 1) (v 5)

private def oracleMiddleDescriptorInnerLoop : Stmt :=
  .while (v 5 <' v 3) (.seq oracleMiddleDescriptorRowRound (.set 5 (v 5 +' k 1)))

private def oracleMiddleDescriptorInner : Stmt :=
  .seq (.set 5 (k 0)) oracleMiddleDescriptorInnerLoop

private def oracleMiddleDescriptorOuterLoop : Stmt :=
  .while (v 4 <' v 2) (.seq oracleMiddleDescriptorInner (.set 4 (v 4 +' k 1)))

private def oracleMiddleResidueCells (dst vertex p lo hi : ℤ) : Set ℤ :=
  {z | ∃ i : ℤ, lo ≤ i ∧ i < hi ∧
    (z = oracleMiddleDescriptorRowAddr dst vertex p i ∨ z = oracleMiddleDescriptorRowAddr dst vertex p i+1)}

private def oracleMiddleVertexCells (dst p lo hi : ℤ) : Set ℤ :=
  {z | ∃ j : ℤ, lo ≤ j ∧ j < hi ∧ z ∈ oracleMiddleResidueCells dst j p 0 p}

private theorem oracleMiddleDescriptorInnerRound_effect
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq oracleMiddleDescriptorRowRound (.set 5 (v 5 +' k 1))) σ σ' t r r') :
    r' = insert (oracleMiddleDescriptorRowAddr (σ.loc 0) (σ.loc 4) (σ.loc 3) (σ.loc 5)+1)
      (insert (oracleMiddleDescriptorRowAddr (σ.loc 0) (σ.loc 4) (σ.loc 3) (σ.loc 5)) r) ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 3 = σ.loc 3 ∧ σ'.loc 4 = σ.loc 4 ∧ σ'.loc 5 = σ.loc 5+1 := by
  unfold oracleMiddleDescriptorRowRound at h
  cases h with
  | seq hWrite hInc =>
    cases hWrite with
    | seq hSet hStores =>
      cases hSet
      cases hStores with
      | seq hWriteVertex hWriteResidue =>
        cases hWriteVertex
        cases hWriteResidue
        cases hInc
        simp [oracleMiddleDescriptorRowAddr,Expr.val,Op.eval,Function.update_of_ne]

private theorem oracleMiddleDescriptorInnerLoop_effect
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = oracleMiddleDescriptorInnerLoop) :
    r' = r ∪ oracleMiddleResidueCells (σ.loc 0) (σ.loc 4) (σ.loc 3) (σ.loc 5) (σ.loc 3) := by
  unfold oracleMiddleDescriptorInnerLoop at hCode
  induction h with
  | whileFalse _ hFalse =>
    cases hCode
    simp only [Cond.Holds,Expr.val] at hFalse
    ext a
    simp only [Set.mem_union,oracleMiddleResidueCells,Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (hLive | ⟨i,hi,hEnd,_⟩)
      · exact hLive
      · omega
  | @whileTrue _ beg _ _ _ _ _ _ _ _ _ _ hTrue _ hRound _ ihRound ihTail =>
    cases hCode
    obtain ⟨hCells,hBase,hP,hVertex,hRes⟩ := oracleMiddleDescriptorInnerRound_effect hRound
    rw [ihTail rfl,hCells,hBase,hP,hVertex,hRes]
    simp only [Cond.Holds,Expr.val] at hTrue
    ext a
    simp only [Set.mem_union,Set.mem_insert_iff,oracleMiddleResidueCells,Set.mem_ofPred_eq]
    constructor
    · rintro ((hNext | hCur | hOld) | ⟨i,hi,hEnd,hRow⟩)
      · exact Or.inr ⟨_,le_rfl,hTrue,Or.inr hNext⟩
      · exact Or.inr ⟨_,le_rfl,hTrue,Or.inl hCur⟩
      · exact Or.inl hOld
      · exact Or.inr ⟨i,by omega,hEnd,hRow⟩
    · rintro (hOld | ⟨i,hi,hEnd,hRow⟩)
      · exact Or.inl (Or.inr (Or.inr hOld))
      · by_cases hEq : i = beg.loc 5
        · subst i
          exact Or.inl (hRow.elim (fun h => Or.inr (Or.inl h)) Or.inl)
        · exact Or.inr ⟨i,by omega,hEnd,hRow⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem oracleMiddleDescriptorInner_effect
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d oracleMiddleDescriptorInner σ σ' t r r') :
    r' = r ∪ oracleMiddleResidueCells (σ.loc 0) (σ.loc 4) (σ.loc 3) 0 (σ.loc 3) := by
  unfold oracleMiddleDescriptorInner at h
  cases h with
  | seq hInit hLoop =>
    cases hInit
    simpa [Expr.val] using oracleMiddleDescriptorInnerLoop_effect hLoop rfl

private theorem oracleMiddleDescriptorOuterRound_effect
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq oracleMiddleDescriptorInner (.set 4 (v 4 +' k 1))) σ σ' t r r') :
    r' = r ∪ oracleMiddleResidueCells (σ.loc 0) (σ.loc 4) (σ.loc 3) 0 (σ.loc 3) ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 2 = σ.loc 2 ∧ σ'.loc 3 = σ.loc 3 ∧ σ'.loc 4 = σ.loc 4+1 := by
  cases h with
  | seq hInner hInc =>
    have h0 := hInner.exec.loc_eq_of_notMem_assigns (y := 0)
      (by decide : 0 ∉ oracleMiddleDescriptorInner.assigns)
    have h2 := hInner.exec.loc_eq_of_notMem_assigns (y := 2)
      (by decide : 2 ∉ oracleMiddleDescriptorInner.assigns)
    have h3 := hInner.exec.loc_eq_of_notMem_assigns (y := 3)
      (by decide : 3 ∉ oracleMiddleDescriptorInner.assigns)
    have h4 := hInner.exec.loc_eq_of_notMem_assigns (y := 4)
      (by decide : 4 ∉ oracleMiddleDescriptorInner.assigns)
    cases hInc
    exact ⟨oracleMiddleDescriptorInner_effect hInner,by simpa,by simpa,by simpa,by simpa [Expr.val,Op.eval]⟩

private theorem oracleMiddleDescriptorOuterLoop_effect
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = oracleMiddleDescriptorOuterLoop) :
    r' = r ∪ oracleMiddleVertexCells (σ.loc 0) (σ.loc 3) (σ.loc 4) (σ.loc 2) := by
  unfold oracleMiddleDescriptorOuterLoop at hCode
  induction h with
  | whileFalse _ hFalse =>
    cases hCode
    simp only [Cond.Holds,Expr.val] at hFalse
    ext a
    simp only [Set.mem_union,oracleMiddleVertexCells,Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (hLive | ⟨i,hi,hEnd,_⟩)
      · exact hLive
      · omega
  | @whileTrue _ beg _ _ _ _ _ _ _ _ _ _ hTrue _ hRound _ ihRound ihTail =>
    cases hCode
    obtain ⟨hRow,hBase,hN,hP,hVertex⟩ := oracleMiddleDescriptorOuterRound_effect hRound
    rw [ihTail rfl,hRow,hBase,hN,hP,hVertex]
    simp only [Cond.Holds,Expr.val] at hTrue
    ext a
    simp only [Set.mem_union,oracleMiddleVertexCells,Set.mem_ofPred_eq]
    constructor
    · rintro ((hOld | hCur) | ⟨i,hi,hEnd,hLive⟩)
      · exact Or.inl hOld
      · exact Or.inr ⟨_,le_rfl,hTrue,hCur⟩
      · exact Or.inr ⟨i,by omega,hEnd,hLive⟩
    · rintro (hOld | ⟨i,hi,hEnd,hLive⟩)
      · exact Or.inl (Or.inl hOld)
      · by_cases hEq : i = beg.loc 4
        · subst i
          exact Or.inl (Or.inr hLive)
        · exact Or.inr ⟨i,by omega,hEnd,hLive⟩

  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The native middle descriptor emitter reads no heap and initializes
exactly the two words for each live vertex/residue coordinate. -/
theorem oracleLightMiddleDescriptors_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshMiddleDescriptorsBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d walshMiddleDescriptorsBody σ σ' t r r' ∧
      r' = r ∪ oracleMiddleVertexCells (σ.loc 0) (σ.loc 3) 0 (σ.loc 2) := by
  obtain ⟨r',hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads h
    (fun _ _ hAllowed _ => Bool.noConfusion hAllowed)
    (by decide : oracleNativeNoHeapReads (fun _ => false) walshMiddleDescriptorsBody = true) r
  refine ⟨r',hTrack,?_⟩
  change OracleNativeInitializedExec lim P d
    (.seq (.seq (.set 4 (k 0)) oracleMiddleDescriptorOuterLoop) (.set 0 (v 2 *' v 3))) σ σ' t r r' at hTrack
  cases hTrack with
  | seq hOuter hResult =>
    cases hOuter with
    | seq hInit hLoop =>
      cases hInit
      cases hResult
      simpa [Expr.val] using oracleMiddleDescriptorOuterLoop_effect hLoop rfl

private theorem oracleMiddleVertexCells_eq_Ico (dst : ℤ) (vertices p : ℕ) :
    oracleMiddleVertexCells dst p 0 vertices = Set.Ico dst (dst+2*((vertices : ℤ)*p)) := by
  ext a
  simp only [oracleMiddleVertexCells,oracleMiddleResidueCells,Set.mem_ofPred_eq,Set.mem_Ico]
  constructor
  · rintro ⟨i,hi,hEnd,j,hj,hResidue,ha⟩
    have hP : 0 ≤ (p : ℤ) := Int.natCast_nonneg _
    have hProd := mul_le_mul_of_nonneg_right (show i+1 ≤ (vertices : ℤ) by omega) hP
    have hProd0 : 0 ≤ i*(p : ℤ) := mul_nonneg hi hP
    rw [add_mul,one_mul] at hProd
    unfold oracleMiddleDescriptorRowAddr at ha
    rcases ha with rfl | rfl <;> omega
  · rintro ⟨hLo,hHi⟩
    let off := (a-dst).toNat
    have hOff : (off : ℤ) = a-dst := Int.toNat_of_nonneg (by omega)
    have hOffLt : off < 2*(vertices*p) := by
      apply Int.ofNat_lt.mp
      push_cast
      omega
    let j := off/2
    have hj : j < vertices*p := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [Nat.mul_comm] using hOffLt)
    have hp : 0 < p := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hj; omega
    let i := j/p
    let residue := j%p
    have hi : i < vertices := (Nat.div_lt_iff_lt_mul hp).mpr hj
    have hr : residue < p := Nat.mod_lt _ hp
    have hUnpack : i*p+residue = j := by
      simpa [i,residue,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j p
    have hOffset : 2*(i*p+residue)+off%2 = off := by
      rw [hUnpack,Nat.add_comm]
      exact Nat.mod_add_div off 2
    have hIntOffset : 2*((i : ℤ)*p+residue)+(off%2 : ℕ) = (off : ℤ) := by exact_mod_cast hOffset
    refine ⟨i,by positivity,by exact_mod_cast hi,residue,by positivity,by exact_mod_cast hr,?_⟩
    have hBit : off%2 = 0 ∨ off%2 = 1 := by omega
    unfold oracleMiddleDescriptorRowAddr
    rcases hBit with hZero | hOne
    · left
      rw [hZero] at hIntOffset
      omega
    · right
      rw [hOne] at hIntOffset
      omega

/-- For the actual natural-number descriptor ABI, the newly initialized
cells form a single interval of exactly two words per scheduled coordinate. -/
theorem oracleLightMiddleDescriptors_allocated
    {lim : Limits} {P : Program} {d t dst start vertices p : ℕ} {μ : ℕ → ℤ}
    {σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshMiddleDescriptorsBody ⟨frame [dst,start,vertices,p],μ⟩ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d walshMiddleDescriptorsBody
      ⟨frame [dst,start,vertices,p],μ⟩ σ' t r r' ∧
      r' = r ∪ Set.Ico (dst : ℤ) ((dst : ℤ)+2*((vertices : ℤ)*p)) := by
  obtain ⟨r',hTrack,hCells⟩ := oracleLightMiddleDescriptors_initialized (r := r) h
  refine ⟨r',hTrack,?_⟩
  simpa [frame,oracleMiddleVertexCells_eq_Ico] using hCells

/-- The native block preparation chooses the truncated middle width
before invoking the descriptor emitter. It has no incoming heap reads. -/
theorem oracleLightMiddleNativeBlock_initialized
    {lim : Limits} {P : Program} {d t pDesc : ℕ} {σ σ' : State} {r : Set ℤ}
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (h : Exec lim P d (walshMiddleNativeBlockBody pDesc) σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshMiddleNativeBlockBody pDesc) σ σ' t r r' ∧
      r' = r ∪ oracleMiddleVertexCells (σ.loc 0) (σ.loc 4) 0
        (min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3)) := by
  unfold walshMiddleNativeBlockBody at h ⊢
  cases h with
  | seq hStart hTail =>
    cases hStart with
    | set hStartSafe =>
      cases hTail with
      | seq hLength hBranch =>
        cases hLength with
        | set hLengthSafe =>
          cases hBranch with
          | iteTrue hSafe hChosen hCall =>
            cases hCall with
            | call hArgs hLookup hDepth hRun =>
              rw [hDesc,Option.some.injEq] at hLookup
              cases hLookup
              obtain ⟨r',hTrack,hCells⟩ := oracleLightMiddleDescriptors_initialized (r := r) hRun
              have hLess : σ.loc 2-σ.loc 1*σ.loc 3 < σ.loc 3 := by
                simpa [Cond.Holds,Expr.val,Op.eval] using hChosen
              refine ⟨r',.seq (.set hStartSafe (by trivial)) (.seq (.set hLengthSafe (by trivial))
                (.iteTrue hSafe hChosen (by trivial) (.call hArgs ?_ hDesc hDepth hTrack))),?_⟩
              · intro e he
                simp only [List.mem_cons,List.not_mem_nil,or_false] at he
                rcases he with rfl | rfl | rfl | rfl <;> trivial
              · simpa [frame,Expr.val,Op.eval,min_eq_right hLess.le] using hCells
          | iteFalse hSafe hChosen hCall =>
            cases hCall with
            | call hArgs hLookup hDepth hRun =>
              rw [hDesc,Option.some.injEq] at hLookup
              cases hLookup
              obtain ⟨r',hTrack,hCells⟩ := oracleLightMiddleDescriptors_initialized (r := r) hRun
              have hLe : σ.loc 3 ≤ σ.loc 2-σ.loc 1*σ.loc 3 := by
                simpa [Cond.Holds,Expr.val,Op.eval] using hChosen
              refine ⟨r',.seq (.set hStartSafe (by trivial)) (.seq (.set hLengthSafe (by trivial))
                (.iteFalse hSafe hChosen (by trivial) (.call hArgs ?_ hDesc hDepth hTrack))),?_⟩
              · intro e he
                simp only [List.mem_cons,List.not_mem_nil,or_false] at he
                rcases he with rfl | rfl | rfl | rfl <;> trivial
              · simpa [frame,Expr.val,Op.eval,min_eq_left hLe] using hCells

/-- The block ABI initializes precisely the descriptor interval of the
truncated live block; padding capacity is not marked initialized. -/
theorem oracleLightMiddleNativeBlock_allocated
    {lim : Limits} {P : Program} {d t pDesc dst block n s p : ℕ} {μ : ℕ → ℤ}
    {σ' : State} {r : Set ℤ}
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hLive : block*s ≤ n)
    (h : Exec lim P d (walshMiddleNativeBlockBody pDesc) ⟨frame [dst,block,n,s,p],μ⟩ σ' t) :
    let vertices := min s (n-block*s)
    ∃ r', OracleNativeInitializedExec lim P d (walshMiddleNativeBlockBody pDesc)
      ⟨frame [dst,block,n,s,p],μ⟩ σ' t r r' ∧
      r' = r ∪ Set.Ico (dst : ℤ) ((dst : ℤ)+2*((vertices : ℤ)*p)) := by
  intro vertices
  obtain ⟨r',hTrack,hCells⟩ := oracleLightMiddleNativeBlock_initialized (r := r) hDesc h
  have hVertices : (vertices : ℤ) = min (s : ℤ) ((n : ℤ)-block*s) := by
    simp [vertices,Nat.cast_min,Nat.cast_sub hLive,Nat.cast_mul]
  refine ⟨r',hTrack,?_⟩
  rw [← oracleMiddleVertexCells_eq_Ico dst vertices p]
  simpa [frame,hVertices] using hCells

/-- First call of either native encoder batch. The caller passes the
same five register arguments and chooses its return slot. -/
theorem oracleLightMiddleNativeBlock_call_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDesc retSlot : ℕ} {σ σ' : State} {r : Set ℤ}
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (h : Exec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4] retSlot) σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4] retSlot) σ σ' t r r' ∧
      ∀ (verts p : ℕ), min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3) = (verts : ℤ) →
        σ.loc 4 = (p : ℤ) →
        r' = r ∪ Set.Ico (σ.loc 0) (σ.loc 0+2*((verts : ℤ)*p)) := by
  cases h with
  | call hSafe hBody hDepth hRun =>
    rw [hPrepare,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨r',hTrack,hCells⟩ :=
      oracleLightMiddleNativeBlock_initialized (r := r) hDesc hRun
    refine ⟨r',.call hSafe ?_ hPrepare hDepth hTrack,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · intro verts p hv hp
      have hRange : r' = r ∪ oracleMiddleVertexCells (σ.loc 0) (σ.loc 4) 0
          (min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3)) := by simpa [frame,Expr.val] using hCells
      rw [hRange,hv,hp,oracleMiddleVertexCells_eq_Ico]

end APSPResearch

end

/-! ### merged from `OracleLightNativeBatchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A verified native procedure specification applies to the result of
the actual call in a larger execution. -/
theorem oracleLightNativeCall_post
    {lim : Limits} {P : Program} {d t p retSlot T : ℕ} {args : List Expr} {σ out : State}
    {Q : ℤ → (ℕ → ℤ) → Prop}
    (hMeets : Meets lim P p (d+1) (args.map (·.val σ)) σ.mem T Q)
    (hRun : Exec lim P d (.call p args retSlot) σ out t) :
    Q (out.loc retSlot) out.mem := by
  obtain ⟨_,hCode,hEnds⟩ := hMeets
  obtain ⟨ref,tRef,hRef,_,hPost⟩ := hEnds
  cases hRun with
  | call hSafe hActual hDepth hBody =>
    rw [hCode,Option.some.injEq] at hActual
    cases hActual
    obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef hBody
    simpa using hPost

private theorem nativeBatch_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDesc pBatch retSlot verts p : ℕ}
    {body : Stmt} {args : List Expr} {σ out : State} {r : Set ℤ} {Q : Set ℤ → Prop}
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatch : P[pBatch]? = some body)
    (hVerts : min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3) = (verts : ℤ))
    (hPrime : σ.loc 4 = (p : ℤ))
    (hArgs : ∀ e ∈ args, ∀ state ready, OracleNativeExpressionReads state ready e)
    (hRun : Exec lim P d
      (.call pPrepare [v 0,v 1,v 2,v 3,v 4] retSlot ;; .call pBatch args 0) σ out t)
    (hContinue : ∀ prep batchOut tPrep tBatch,
      Exec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4] retSlot) σ prep tPrep →
      Exec lim P (d+1) body ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch
        (r ∪ Set.Ico (σ.loc 0) (σ.loc 0+2*((verts : ℤ)*p))) ready ∧ Q ready) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (.call pPrepare [v 0,v 1,v 2,v 3,v 4] retSlot ;; .call pBatch args 0)
      σ out t r ready ∧ Q ready := by
  cases hRun with
  | seq hPrep hProd =>
    obtain ⟨ready,hTrack,hCells⟩ := oracleLightMiddleNativeBlock_call_initialized
      (r := r) hPrepare hDesc hPrep
    rw [hCells verts p hVerts hPrime] at hTrack
    cases hProd with
    | call hSafe hCode hDepth hBody =>
      rw [hBatch,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨ready',hTail,hQ⟩ := hContinue _ _ _ _ hPrep hBody
      exact ⟨ready',.seq hTrack (.call hSafe (fun e he => hArgs e he _ _) hBatch hDepth hTail),hQ⟩

/-- The native left batch passes the tracked live descriptor interval to its batch body. -/
theorem oracleLightNativeLeftBatch_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDesc pBatch verts p : ℕ}
    {body : Stmt} {σ out : State} {r : Set ℤ} {Q : Set ℤ → Prop}
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatch : P[pBatch]? = some body)
    (hVerts : min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3) = (verts : ℤ))
    (hPrime : σ.loc 4 = (p : ℤ))
    (hRun : Exec lim P d (walshNativeLeftBatchBody pPrepare pBatch) σ out t)
    (hContinue :
      let args := [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 12,k 0,k 0,v 11,v 10]
      ∀ prep batchOut tPrep tBatch,
        Exec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4] 12) σ prep tPrep →
        Exec lim P (d+1) body ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch →
        ∃ ready, OracleNativeInitializedExec lim P (d+1) body
          ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch
          (r ∪ Set.Ico (σ.loc 0) (σ.loc 0+2*((verts : ℤ)*p))) ready ∧ Q ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshNativeLeftBatchBody pPrepare pBatch)
      σ out t r ready ∧ Q ready := by
  unfold walshNativeLeftBatchBody at hRun ⊢
  apply nativeBatch_initialized hPrepare hDesc hBatch hVerts hPrime _ hRun hContinue
  intro e he state ready
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- The native right batch passes the tracked live descriptor interval to its batch body. -/
theorem oracleLightNativeRightBatch_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDesc pBatch verts p : ℕ}
    {body : Stmt} {σ out : State} {r : Set ℤ} {Q : Set ℤ → Prop}
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatch : P[pBatch]? = some body)
    (hVerts : min (σ.loc 3) (σ.loc 2-σ.loc 1*σ.loc 3) = (verts : ℤ))
    (hPrime : σ.loc 4 = (p : ℤ))
    (hRun : Exec lim P d (walshNativeRightBatchBody pPrepare pBatch) σ out t)
    (hContinue :
      let args := [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 14,k 0,k 0,v 13,v 10,k 0,v 11,v 12]
      ∀ prep batchOut tPrep tBatch,
        Exec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4] 14) σ prep tPrep →
        Exec lim P (d+1) body ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch →
        ∃ ready, OracleNativeInitializedExec lim P (d+1) body
          ⟨frame (args.map (·.val prep)),prep.mem⟩ batchOut tBatch
          (r ∪ Set.Ico (σ.loc 0) (σ.loc 0+2*((verts : ℤ)*p))) ready ∧ Q ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshNativeRightBatchBody pPrepare pBatch)
      σ out t r ready ∧ Q ready := by
  unfold walshNativeRightBatchBody at hRun ⊢
  apply nativeBatch_initialized hPrepare hDesc hBatch hVerts hPrime _ hRun hContinue
  intro e he state ready
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

end APSPResearch

end

/-! ### merged from `OracleLightInverseInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The interval of live powers as seen through the two current
quotient registers. It shrinks with each successful loop test. -/
private def exactQuotientInitializedPowers (σ : State) (r : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 2+i ∈ r

private theorem exactQuotientBit_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d exactQuotientBit σ σ' t)
    (hCount : 0 < σ.loc 3) (hPower : exactQuotientInitializedPowers σ r) :
    OracleNativeInitializedExec lim P d exactQuotientBit σ σ' t r r ∧
      exactQuotientInitializedPowers σ' r := by
  have hCell : σ.loc 2+(σ.loc 3-1) ∈ r := hPower _ (by omega) (by omega)
  unfold exactQuotientBit at h ⊢
  cases h with
  | seq hDec hTail =>
    cases hDec with
    | set hDecSafe =>
      cases hTail with
      | seq hLoad hTail =>
        cases hLoad with
        | set hLoadSafe =>
          cases hTail with
          | seq hMul hBranch =>
            cases hMul with
            | set hMulSafe =>
              refine ⟨.seq (.set hDecSafe (by trivial)) (.seq (.set hLoadSafe ?_)
                (.seq (.set hMulSafe (by trivial)) ?_)),?_⟩
              · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hCell
              · cases hBranch with
                | iteTrue hSafe hLess hSkip =>
                  cases hSkip
                  exact .iteTrue hSafe hLess (by trivial) .skip
                | iteFalse hSafe hEnough hSubtract =>
                  cases hSubtract with
                  | seq hRest hAdd =>
                    cases hRest
                    cases hAdd
                    exact .iteFalse hSafe hEnough (by trivial) (.seq (.set ‹_› (by trivial)) (.set ‹_› (by trivial)))
              · have hBase := hBranch.loc_eq_of_notMem_assigns (y := 2) (by decide)
                have hCount' := hBranch.loc_eq_of_notMem_assigns (y := 3) (by decide)
                simp only [exactQuotientInitializedPowers] at hPower ⊢
                simp [Expr.val,Op.eval] at hBase hCount'
                intro i hi hj
                rw [hBase]
                exact hPower i hi (by omega)

private theorem exactQuotientLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = .while (k 0 <' v 3) exactQuotientBit)
    (hPower : exactQuotientInitializedPowers σ r) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound hTail ihRound ihTail =>
    cases hCode
    obtain ⟨hRound',hPower'⟩ := exactQuotientBit_initialized hRound (by exact hy) hPower
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl hPower')
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The exact quotient reads only its incoming powers of two. -/
theorem oracleLightExactQuotient_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d exactQuotientBody σ σ' t)
    (hPower : ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 2+i ∈ r) :
    OracleNativeInitializedExec lim P d exactQuotientBody σ σ' t r r := by
  unfold exactQuotientBody at h ⊢
  cases h with
  | seq hInit hTail =>
    cases hInit with
    | set hInitSafe =>
      cases hTail with
      | seq hLoop hResult =>
        cases hResult with
        | set hResultSafe =>
          exact .seq (.set hInitSafe (by trivial)) (.seq
            (exactQuotientLoop_initialized hLoop rfl (by simpa [exactQuotientInitializedPowers] using hPower))
            (.set hResultSafe (by trivial)))

/-- Modular halving initializes its remainder scratch internally and
uses the externally initialized quotient powers. -/
theorem oracleLightOddHalf_initialized
    {lim : Limits} {P : Program} {d t pMod pQuot : ℕ} {σ σ' : State} {r : Set ℤ}
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleOddHalfBody pMod pQuot) σ σ' t)
    (hPower : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4 → σ.loc 3+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleOddHalfBody pMod pQuot) σ σ' t r r' := by
  unfold oracleOddHalfBody at h ⊢
  cases h with
  | seq hRem hDiv =>
    cases hRem with
    | call hs hb hd hRemRun =>
      rw [hMod,Option.some.injEq] at hb
      cases hb
      obtain ⟨r₁,hRem'⟩ := oracleLightEmod_initialized (r := r) hRemRun
      cases hDiv with
      | call hs' hb' hd' hDivRun =>
        rw [hQuot,Option.some.injEq] at hb'
        cases hb'
        have hPower' (i : ℤ) (hi : 0 ≤ i) (hlt : i < σ.loc 4) : σ.loc 3+i ∈ r₁ :=
          hRem'.keeps (hPower i hi hlt)
        have hDiv' := oracleLightExactQuotient_initialized (r := r₁) hDivRun
          (by simpa [frame,Expr.val,Op.eval] using hPower')
        refine ⟨r₁,.seq (.call hs ?_ hMod hd hRem') (.call hs' ?_ hQuot hd' hDiv')⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl <;> trivial
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> trivial

private def oraclePowTwoInverseLoop (pHalf : ℕ) : Stmt :=
  .while (v 6 <' v 1)
    (.call pHalf [v 5,v 0,v 2,v 3,v 4] 5 ;; .set 6 (v 6 +' k 1))

private theorem oraclePowTwoInverseLoop_initialized
    {lim : Limits} {P : Program} {d t pHalf pMod pQuot : ℕ} {s : Stmt}
    {σ σ' : State} {r : Set ℤ}
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s σ σ' t) (hCode : s = oraclePowTwoInverseLoop pHalf)
    (hPower : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4 → σ.loc 3+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' := by
  unfold oraclePowTwoInverseLoop at hCode
  induction h generalizing r with
  | whileFalse hs hn =>
    cases hCode
    exact ⟨r,.whileFalse hs hn (by trivial)⟩
  | whileTrue hs hy hRound hTail ihRound ihTail =>
    cases hCode
    cases hRound with
    | seq hCall hInc =>
      cases hCall with
      | call hsCall hBody hd hHalfRun =>
        rw [hHalf,Option.some.injEq] at hBody
        cases hBody
        obtain ⟨r₁,hHalf'⟩ := oracleLightOddHalf_initialized (r := r) hMod hQuot hHalfRun
          (by simpa [frame,Expr.val] using hPower)
        have hPower' (i : ℤ) (hi : 0 ≤ i) (hlt : i < _) := hHalf'.keeps (hPower i hi hlt)
        cases hInc with
        | set hIncSafe =>
          obtain ⟨r₂,hTail'⟩ := ihTail rfl (by simpa using hPower')
          refine ⟨r₂,.whileTrue hs hy (by trivial)
            (.seq (.call hsCall ?_ hHalf hd hHalf') (.set hIncSafe (by trivial))) hTail'⟩
          intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The repeated native modular halving needs only the shared powers
interval. Every remainder call initializes its own scratch. -/
theorem oracleLightPowTwoInverse_initialized
    {lim : Limits} {P : Program} {d t pHalf pMod pQuot : ℕ} {σ σ' : State} {r : Set ℤ}
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oraclePowTwoInverseBody pHalf) σ σ' t)
    (hPower : ∀ i : ℤ, 0 ≤ i → i < σ.loc 4 → σ.loc 3+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oraclePowTwoInverseBody pHalf) σ σ' t r r' := by
  change Exec lim P d
    (.seq (.set 5 (k 1)) (.seq (.seq (.set 6 (k 0)) (oraclePowTwoInverseLoop pHalf)) (.set 0 (v 5)))) σ σ' t at h
  cases h with
  | seq hAcc hTail =>
    cases hAcc with
    | set hAccSafe =>
      cases hTail with
      | seq hFor hExit =>
        cases hFor with
        | seq hCounter hLoop =>
          cases hCounter with
          | set hCounterSafe =>
            obtain ⟨r',hLoop'⟩ := oraclePowTwoInverseLoop_initialized (r := r)
              hHalf hMod hQuot hLoop rfl (by simpa using hPower)
            cases hExit with
            | set hExitSafe =>
              exact ⟨r',.seq (.set hAccSafe (by trivial))
                (.seq (.seq (.set hCounterSafe (by trivial)) hLoop') (.set hExitSafe (by trivial)))⟩

open Light.PowTable in
private def oraclePowerTablePrefix (σ : State) (r : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < σ.loc Expo → σ.loc Dest+i ∈ r

open Light.PowTable in
private theorem oraclePowerTableRound_prefix
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq powTableRound (.set Expo (v Expo +' k 1))) σ σ' t r r')
    (hCount : 0 ≤ σ.loc Expo) (hPrefix : oraclePowerTablePrefix σ r) :
    0 ≤ σ'.loc Expo ∧ oraclePowerTablePrefix σ' r' ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Dest = σ.loc Dest := by
  unfold powTableRound at h
  cases h with
  | seq hRound hIncrement =>
    cases hRound with
    | seq hStore hPower =>
      cases hStore
      cases hPower
      cases hIncrement
      change 0 ≤ σ.loc 3 at hCount
      change ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 0+i ∈ r at hPrefix
      simp [oraclePowerTablePrefix,Expr.val,Op.eval,Dest,Len,Expo,Power,Base,Function.update_of_ne]
      refine ⟨by omega,?_⟩
      intro i hi hlt
      by_cases he : i = σ.loc 3
      · exact Or.inl (by simpa [he])
      · exact Or.inr (hPrefix i hi (by omega))

open Light.PowTable in
private theorem oraclePowerTableLoop_prefix
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = .while (v Expo <' v Len) (.seq powTableRound (.set Expo (v Expo +' k 1))))
    (hCount : 0 ≤ σ.loc Expo) (hPrefix : oraclePowerTablePrefix σ r) :
    ∀ i : ℤ, 0 ≤ i → i < σ.loc Len → σ.loc Dest+i ∈ r' := by
  induction h with
  | whileFalse _ hn _ =>
    cases hCode
    intro i hi hlt
    exact hPrefix i hi (by
      simp only [Cond.Holds,Expr.val] at hn
      omega)
  | whileTrue _ _ _ hRound _ ihRound ihTail =>
    cases hCode
    obtain ⟨hCount',hPrefix',hLen,hDest⟩ := oraclePowerTableRound_prefix hRound hCount hPrefix
    simpa only [hLen,hDest] using ihTail rfl hCount' hPrefix'
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The reusable native power-table producer reads no heap values and
initializes its entire destination interval. -/
theorem oracleLightPowTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d powTableBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d powTableBody σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r' := by
  obtain ⟨r',hInit⟩ := oracleNativeInitializedExec_of_noHeapReads h
    (fun _ _ hAllowed _ => Bool.noConfusion hAllowed) (by decide : oracleNativeNoHeapReads (fun _ => false) powTableBody = true) r
  refine ⟨r',hInit,?_⟩
  unfold powTableBody Stmt.for at hInit
  cases hInit with
  | seq hInitPower hFor =>
    cases hInitPower
    cases hFor with
    | seq hCounter hLoop =>
      cases hCounter
      have hTable := oraclePowerTableLoop_prefix hLoop rfl
        (by change (0 : ℤ) ≤ 0; decide) (fun i hi hlt => by change i < 0 at hlt; omega)
      simpa [Light.PowTable.Len,Light.PowTable.Dest,Expr.val] using hTable

/-- One entire inverse preparation call writes its powers before any
read and then computes the same verified modular inverse. -/
theorem oracleLightTrialInversePrepare_initialized
    {lim : Limits} {P : Program} {d t pPow pInverse pHalf pMod pQuot : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hPow : P[pPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshTrialInversePrepareBody pPow pInverse) σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTrialInversePrepareBody pPow pInverse) σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 4 → σ.loc 3+i ∈ r' := by
  unfold walshTrialInversePrepareBody at h ⊢
  cases h with
  | seq hTable hInvert =>
    cases hTable with
    | call hs hb hd hTableRun =>
      rw [hPow,Option.some.injEq] at hb
      cases hb
      obtain ⟨r₁,hTable',hLive⟩ := oracleLightPowTable_initialized (r := r) hTableRun
      cases hInvert with
      | call hs' hb' hd' hInvertRun =>
        rw [hInverse,Option.some.injEq] at hb'
        cases hb'
        have hPowers (i : ℤ) (hi : 0 ≤ i) (hlt : i < σ.loc 4) : σ.loc 3+i ∈ r₁ := by
          simpa [frame,Expr.val] using hLive i hi (by simpa [frame,Expr.val] using hlt)
        obtain ⟨r₂,hInvert'⟩ := oracleLightPowTwoInverse_initialized hHalf hMod hQuot hInvertRun
          (by simpa [frame,Expr.val] using hPowers)
        refine ⟨r₂,.seq (.call hs ?_ hPow hd hTable') (.call hs' ?_ hInverse hd' hInvert'),
          fun i hi hlt => hInvert'.keeps (hPowers i hi hlt)⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl <;> trivial
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial

end APSPResearch

end

/-! ### merged from `OracleLightWalshTrialInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The right simulator gets the inverse returned by the actual
initialization call, and the powers generated on that same execution. -/
def oracleLightWalshRightScanArgs (σ : State) (inverse : ℤ) : List ℤ :=
  [σ.loc 0,0,σ.loc 2,σ.loc 3,σ.loc 4,σ.loc 5,σ.loc 6,σ.loc 7,σ.loc 8,
    σ.loc 9,σ.loc 10,inverse,σ.loc 12,σ.loc 13,σ.loc 14]

def oracleLightWalshSpanInitialized (base count : ℤ) (ready : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < count → base+i ∈ ready

/-- Track the native right controller entry. The inverse phase supplies
actual initialization evidence for the power table before the all-block
runner receives its concrete ABI. -/
theorem oracleLightWalshUnitAllRight_initialized
    {lim : Limits} {P : Program}
    {d t pPrepare pAll pNative pPow pInverse pHalf pMod pQuot : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hPrepare : P[pPrepare]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hPow : P[pPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshUnitAllRightBlocksBody pPrepare pAll) σ σ' t)
    (hScan : ∀ {prepared after : State} {work : ℕ} {ready : Set ℤ},
      r ⊆ ready →
      oracleLightWalshSpanInitialized (σ.loc 15) (σ.loc 16) ready →
      Exec lim P (d+1) (walshAllRightBlocksBody pNative)
        ⟨frame (oracleLightWalshRightScanArgs σ (prepared.loc 0)),prepared.mem⟩ after work →
      ∃ finished, OracleNativeInitializedExec lim P (d+1) (walshAllRightBlocksBody pNative)
        ⟨frame (oracleLightWalshRightScanArgs σ (prepared.loc 0)),prepared.mem⟩ after work ready finished ∧
        oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 2*σ.loc 4*σ.loc 13) finished) :
    ∃ r', OracleNativeInitializedExec lim P d (walshUnitAllRightBlocksBody pPrepare pAll) σ σ' t r r' ∧
      oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 2*σ.loc 4*σ.loc 13) r' := by
  unfold walshUnitAllRightBlocksBody at h ⊢
  cases h with
  | seq hInv hRight =>
    cases hInv with
    | call hs hb hd hInvRun =>
      rw [hPrepare,Option.some.injEq] at hb
      cases hb
      obtain ⟨ready,hInv',hLive⟩ := oracleLightTrialInversePrepare_initialized (r := r)
        hPow hInverse hHalf hMod hQuot hInvRun
      have hReady : oracleLightWalshSpanInitialized (σ.loc 15) (σ.loc 16) ready := by
        intro i hi hEnd
        simpa [frame,Expr.val] using hLive i hi (by simpa [frame,Expr.val] using hEnd)
      cases hRight with
      | call hs' hb' hd' hAllRun =>
        rw [hAll,Option.some.injEq] at hb'
        cases hb'
        have hRunEq (z : State) : [v 0,k 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 17,v 12,v 13,v 14].map
            (fun e => e.val ⟨Function.update σ.loc 17 (z.loc 0),z.mem⟩) =
            oracleLightWalshRightScanArgs σ (z.loc 0) := by
          simp [oracleLightWalshRightScanArgs,Expr.val,Function.update_of_ne]
        rw [hRunEq] at hAllRun
        obtain ⟨r',hAll',hTable⟩ := hScan hInv'.keeps hReady hAllRun
        refine ⟨r',.seq (.call hs ?_ hPrepare hd hInv') (.call hs' ?_ hAll hd' ?_),hTable⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
        · rw [hRunEq]
          exact hAll'

def oracleLightWalshTrialLeftArgs (σ : State) : List ℤ :=
  [σ.loc 0,0,σ.loc 1,σ.loc 2,σ.loc 3,σ.loc 4,σ.loc 6,σ.loc 7,σ.loc 8,
    σ.loc 10,σ.loc 11,σ.loc 12,σ.loc 13]

def oracleLightWalshTrialRightArgs (σ : State) : List ℤ :=
  [σ.loc 0,0,σ.loc 1,σ.loc 2,σ.loc 3,σ.loc 5,σ.loc 6,σ.loc 7,σ.loc 9,
    σ.loc 10,σ.loc 11,σ.loc 14,σ.loc 15,σ.loc 12,σ.loc 13,σ.loc 16,σ.loc 17]

/-- Track both native table calls. Both operate on the same initialized
set, with the right controller receiving every address proved live by
the left controller and retaining both output tables. -/
theorem oracleLightWalshTrialTables_initialized
    {lim : Limits} {P : Program} {d t pLeft pRight pLNative pPrepare pAll : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pPrepare pAll))
    (h : Exec lim P d (walshTrialTablesBody pLeft pRight) σ σ' t)
    (hScanLeft : ∀ {after : State} {work : ℕ},
      Exec lim P (d+1) (walshAllLeftBlocksBody pLNative)
        ⟨frame (oracleLightWalshTrialLeftArgs σ),σ.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) (walshAllLeftBlocksBody pLNative)
        ⟨frame (oracleLightWalshTrialLeftArgs σ),σ.mem⟩ after work r ready ∧
        oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) ready)
    (hScanRight : ∀ {left after : State} {work : ℕ} {ready : Set ℤ},
      r ⊆ ready → oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) ready →
      Exec lim P (d+1) (walshUnitAllRightBlocksBody pPrepare pAll)
        ⟨frame (oracleLightWalshTrialRightArgs σ),left.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshUnitAllRightBlocksBody pPrepare pAll)
        ⟨frame (oracleLightWalshTrialRightArgs σ),left.mem⟩ after work ready final ∧
        oracleLightWalshSpanInitialized (σ.loc 9) (σ.loc 1*σ.loc 3*σ.loc 12) final) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTrialTablesBody pLeft pRight) σ σ' t r r' ∧
      oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) r' ∧
      oracleLightWalshSpanInitialized (σ.loc 9) (σ.loc 1*σ.loc 3*σ.loc 12) r' := by
  unfold walshTrialTablesBody at h ⊢
  cases h with
  | seq hL hR =>
    cases hL with
    | call hs hb hd hLRun =>
      rw [hLeft,Option.some.injEq] at hb
      cases hb
      obtain ⟨ready,hL',hLTable⟩ := hScanLeft hLRun
      cases hR with
      | call hs' hb' hd' hRRun =>
        rw [hRight,Option.some.injEq] at hb'
        cases hb'
        have hRunEq (z : State) : [v 0,k 0,v 1,v 2,v 3,v 5,v 6,v 7,v 9,v 10,v 11,v 14,v 15,v 12,v 13,v 16,v 17].map
            (fun e => e.val ⟨Function.update σ.loc 18 (z.loc 0),z.mem⟩) =
            oracleLightWalshTrialRightArgs σ := by
          simp [oracleLightWalshTrialRightArgs,Expr.val,Function.update_of_ne]
        rw [hRunEq] at hRRun
        obtain ⟨final,hR',hRTable⟩ := hScanRight hL'.keeps hLTable hRRun
        refine ⟨final,.seq (.call hs ?_ hLeft hd hL') (.call hs' ?_ hRight hd' ?_),?_,hRTable⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
        · rw [hRunEq]
          exact hR'
        · intro i hi hEnd
          exact hR'.keeps (hLTable i hi hEnd)

/-- Both table calls and the inverse setup are tracked inside the
wrapper. The only remaining tracking contracts concern the two actual
all-block scans. -/
theorem oracleLightWalshTrialTables_fromScans_initialized
    {lim : Limits} {P : Program}
    {d t pLeft pRight pLNative pPrepare pAll pRNative pPow pInverse pHalf pMod pQuot : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pPrepare pAll))
    (hPrepare : P[pPrepare]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pRNative))
    (hPow : P[pPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshTrialTablesBody pLeft pRight) σ σ' t)
    (hScanLeft : ∀ {after : State} {work : ℕ},
      Exec lim P (d+1) (walshAllLeftBlocksBody pLNative)
        ⟨frame (oracleLightWalshTrialLeftArgs σ),σ.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) (walshAllLeftBlocksBody pLNative)
        ⟨frame (oracleLightWalshTrialLeftArgs σ),σ.mem⟩ after work r ready ∧
        oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) ready)
    (hScanRight : ∀ {prepared after : State} {work : ℕ} {ready : Set ℤ},
      r ⊆ ready →
      oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) ready →
      oracleLightWalshSpanInitialized (σ.loc 16) (σ.loc 17) ready →
      let args := oracleLightWalshRightScanArgs ⟨frame (oracleLightWalshTrialRightArgs σ),σ.mem⟩ (prepared.loc 0)
      Exec lim P (d+2) (walshAllRightBlocksBody pRNative) ⟨frame args,prepared.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshAllRightBlocksBody pRNative)
        ⟨frame args,prepared.mem⟩ after work ready final ∧
        oracleLightWalshSpanInitialized (σ.loc 9) (σ.loc 1*σ.loc 3*σ.loc 12) final) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTrialTablesBody pLeft pRight) σ σ' t r r' ∧
      oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) r' ∧
      oracleLightWalshSpanInitialized (σ.loc 9) (σ.loc 1*σ.loc 3*σ.loc 12) r' := by
  refine oracleLightWalshTrialTables_initialized hLeft hRight h hScanLeft ?_
  intro left _ _ ready hKept hLeftDone hRun
  have hRightRun := oracleLightWalshUnitAllRight_initialized hPrepare hAll hPow hInverse hHalf
    hMod hQuot hRun (r := ready) ?_
  · simpa [oracleLightWalshTrialRightArgs,frame] using hRightRun
  · intro prepared after work inverseReady hInvKeep hPowers hAllRun
    have hLeftDone' : oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 1*σ.loc 3*σ.loc 12) inverseReady :=
      fun i hi hn => hInvKeep (hLeftDone i hi hn)
    have hPowers' : oracleLightWalshSpanInitialized (σ.loc 16) (σ.loc 17) inverseReady := by
      simpa [oracleLightWalshTrialRightArgs,frame] using hPowers
    have hAllRun' : Exec lim P (d+2) (walshAllRightBlocksBody pRNative)
        ⟨frame (oracleLightWalshRightScanArgs ⟨frame (oracleLightWalshTrialRightArgs σ),σ.mem⟩ (prepared.loc 0)),
          prepared.mem⟩ after work := hAllRun
    simpa [oracleLightWalshRightScanArgs,oracleLightWalshTrialRightArgs,frame] using
      hScanRight (hKept.trans hInvKeep) hLeftDone' hPowers' hAllRun'

end APSPResearch

end

/-! ### merged from `OracleLightWalshNativeBlockInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def oracleNativeCallLoop (idx len p ret : ℕ) (args : List Expr) : Stmt :=
  .while (v idx <' v len) (.call p args ret ;; .set idx (v idx +' k 1))

private theorem oracleTrackedCallLoop_memory_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {s callee : Stmt} {origin σ σ' : State} {known ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d s σ σ' t) (hCode : s = oracleNativeCallLoop idx len p ret args)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = origin.loc j) →
      known ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < origin.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem)
    (hInv : inv σ.mem) (hLoc : ∀ j ≠ idx, j ≠ ret → σ.loc j = origin.loc j)
    (hKnown : known ⊆ ready) (hStart : 0 ≤ σ.loc idx)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < σ.loc idx → want i ⊆ ready) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      (∀ i : ℤ, 0 ≤ i → i < origin.loc len → want i ⊆ final) ∧ inv σ'.mem := by
  unfold oracleNativeCallLoop at hCode
  induction h generalizing ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    refine ⟨ready,.whileFalse hSafe hFalse (by trivial),?_,hInv⟩
    intro i hi hlo
    simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hIdx) (Ne.symm hRet)] at hFalse
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body k₁ k₂ hSafe hTrue hRound _ _ ih =>
    cases hCode
    cases hRound with
    | seq hCall hInc =>
      cases hCall with
      | call hArgs hGet hDepth hSub =>
        rw [hLink,Option.some.injEq] at hGet
        cases hGet
        cases hInc with
        | set hInc =>
          have hi : _ := hTrue
          simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hIdx) (Ne.symm hRet)] at hi
          obtain ⟨hReads,live,hCall',hWant,hNextInv⟩ := hStep before _ ready _ hLoc hKnown hStart hi hInv hSub
          have hRound' := OracleNativeInitializedExec.seq
            (OracleNativeInitializedExec.call (x := ret) hArgs hReads hLink hDepth hCall')
            (OracleNativeInitializedExec.set (x := idx) hInc (by trivial))
          obtain ⟨final,hLoop',hFinal,hFrame⟩ := ih rfl hStep hNextInv
            (fun j hj hr => by simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr)
            (hKnown.trans hCall'.keeps)
            (by simp [Expr.val,Op.eval,Function.update_of_ne hSep]; omega) (by
              intro i hI hBefore
              simp only [Expr.val,Op.eval,Function.update_self,Function.update_of_ne hSep] at hBefore
              by_cases hNow : i = before.loc idx
              · rw [hNow]
                exact hWant
              · exact (hPrefix i hI (by omega)).trans hCall'.keeps)
          exact ⟨final,.whileTrue hSafe hTrue (by trivial) hRound' hLoop',hFinal,hFrame⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- A counted native call loop tracks each actual callee. The caller's
unchanged locals and the written range of every completed iteration
are available at the handoff. -/
theorem oracleTrackedCallFor_withFrame_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t) (hInv : inv σ.mem)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final) ∧ inv σ'.mem := by
  cases h with
  | seq hInit hLoop =>
    cases hInit with
    | set hSet =>
      obtain ⟨final,hLoop',hWrites,hFrame⟩ := oracleTrackedCallLoop_memory_initialized hIdx hRet hSep want inv hLink
        hLoop rfl hStep hInv (fun _ hj _ => by simp only [Function.update_of_ne hj]) Set.Subset.rfl
        (by simp [Expr.val]) (fun i hi hlt => by simp [Expr.val] at hlt; omega)
      exact ⟨final,.seq (.set hSet (by trivial)) hLoop',hWrites,hFrame⟩

theorem oracleTrackedCallFor_memory_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t) (hInv : inv σ.mem)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  obtain ⟨final,hTrack,hOut,_⟩ := oracleTrackedCallFor_withFrame_initialized hIdx hRet hSep
    want inv hLink h hInv hStep
  exact ⟨final,hTrack,hOut⟩

theorem oracleTrackedCallFor_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  apply oracleTrackedCallFor_memory_initialized hIdx hRet hSep want (fun _ => True) hLink h trivial
  intro τ after live work hLoc hKeep hlo hhi _ hRun
  obtain ⟨hRead,final,hInit,hOut⟩ := hStep τ after live work hLoc hKeep hlo hhi hRun
  exact ⟨hRead,final,hInit,hOut,trivial⟩

def oracleLightWalshLeftBlockExprs : List Expr :=
  [v 0,v 13,v 2,v 3,v 4,v 5,v 6,v 7,v 8 +' v 13 *' v 3 *' v 4 *' v 11,v 9,v 10,v 11]

def oracleLightWalshRightBlockExprs : List Expr :=
  [v 0,v 15,v 2,v 3,v 4,v 5,v 6,v 7,v 8 +' v 15 *' v 3 *' v 4 *' v 13,v 9,v 10,v 11,v 12,v 13]

/-- Left all-block certificate from the exact per-block runner. -/
theorem oracleLightWalshAllLeftBlocks_memory_initialized
    {lim : Limits} {P : Program} {d t pNative : ℕ}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (want : ℤ → Set ℤ) (inv : (ℕ → ℤ) → Prop)
    (hLink : P[pNative]? = some callee)
    (h : Exec lim P d (walshAllLeftBlocksBody pNative) σ σ' t) (hInv : inv σ.mem)
    (hBlock : ∀ τ after live work, (∀ j ≠ 13, j ≠ 14 → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc 13 → τ.loc 13 < σ.loc 12 → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (oracleLightWalshLeftBlockExprs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (oracleLightWalshLeftBlockExprs.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc 13) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshAllLeftBlocksBody pNative) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 12 → want i ⊆ final := by
  unfold walshAllLeftBlocksBody at h ⊢
  cases h with
  | seq hLoop hFinish =>
    have hLoopCode : Exec lim P d (.for 13 (v 12) (.call pNative oracleLightWalshLeftBlockExprs 14)) σ _ _ := hLoop
    obtain ⟨final,hLoop',hWrites⟩ := oracleTrackedCallFor_memory_initialized
      (by decide) (by decide) (by decide) want inv hLink hLoopCode hInv (fun τ after live work hLoc hKeep hlo hhi hMem hRun =>
        ⟨by
          intro e he
          simp only [oracleLightWalshLeftBlockExprs,List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial,
          hBlock τ after live work hLoc hKeep hlo hhi hMem hRun⟩)
    cases hFinish with
    | set hSet =>
      exact ⟨final,.seq hLoop' (.set hSet (by trivial)),hWrites⟩

/-- Right all-block certificate, retaining the inverse setup's evidence
in the initialized set passed to every native block. -/
theorem oracleLightWalshAllRightBlocks_memory_initialized
    {lim : Limits} {P : Program} {d t pNative : ℕ}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (want : ℤ → Set ℤ) (inv : (ℕ → ℤ) → Prop)
    (hLink : P[pNative]? = some callee)
    (h : Exec lim P d (walshAllRightBlocksBody pNative) σ σ' t) (hInv : inv σ.mem)
    (hBlock : ∀ τ after live work, (∀ j ≠ 15, j ≠ 16 → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc 15 → τ.loc 15 < σ.loc 14 → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (oracleLightWalshRightBlockExprs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (oracleLightWalshRightBlockExprs.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc 15) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshAllRightBlocksBody pNative) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 14 → want i ⊆ final := by
  unfold walshAllRightBlocksBody at h ⊢
  cases h with
  | seq hLoop hFinish =>
    have hLoopCode : Exec lim P d (.for 15 (v 14) (.call pNative oracleLightWalshRightBlockExprs 16)) σ _ _ := hLoop
    obtain ⟨final,hLoop',hWrites⟩ := oracleTrackedCallFor_memory_initialized
      (by decide) (by decide) (by decide) want inv hLink hLoopCode hInv (fun τ after live work hLoc hKeep hlo hhi hMem hRun =>
        ⟨by
          intro e he
          simp only [oracleLightWalshRightBlockExprs,List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial,
          hBlock τ after live work hLoc hKeep hlo hhi hMem hRun⟩)
    cases hFinish with
    | set hSet =>
      exact ⟨final,.seq hLoop' (.set hSet (by trivial)),hWrites⟩

/-- Left all-block certificate from the exact per-block runner. -/
theorem oracleLightWalshAllLeftBlocks_initialized
    {lim : Limits} {P : Program} {d t pNative : ℕ}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (want : ℤ → Set ℤ)
    (hLink : P[pNative]? = some callee)
    (h : Exec lim P d (walshAllLeftBlocksBody pNative) σ σ' t)
    (hBlock : ∀ τ after live work, (∀ j ≠ 13, j ≠ 14 → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc 13 → τ.loc 13 < σ.loc 12 →
      Exec lim P (d+1) callee ⟨frame (oracleLightWalshLeftBlockExprs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (oracleLightWalshLeftBlockExprs.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc 13) ⊆ final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshAllLeftBlocksBody pNative) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 12 → want i ⊆ final := by
  apply oracleLightWalshAllLeftBlocks_memory_initialized want (fun _ => True) hLink h trivial
  intro τ after live work hLoc hKeep hlo hhi _ hRun
  obtain ⟨final,hInit,hOut⟩ := hBlock τ after live work hLoc hKeep hlo hhi hRun
  exact ⟨final,hInit,hOut,trivial⟩

/-- Right all-block certificate, retaining the inverse setup's evidence
in the initialized set passed to every native block. -/
theorem oracleLightWalshAllRightBlocks_initialized
    {lim : Limits} {P : Program} {d t pNative : ℕ}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (want : ℤ → Set ℤ)
    (hLink : P[pNative]? = some callee)
    (h : Exec lim P d (walshAllRightBlocksBody pNative) σ σ' t)
    (hBlock : ∀ τ after live work, (∀ j ≠ 15, j ≠ 16 → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc 15 → τ.loc 15 < σ.loc 14 →
      Exec lim P (d+1) callee ⟨frame (oracleLightWalshRightBlockExprs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (oracleLightWalshRightBlockExprs.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc 15) ⊆ final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshAllRightBlocksBody pNative) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 14 → want i ⊆ final := by
  apply oracleLightWalshAllRightBlocks_memory_initialized want (fun _ => True) hLink h trivial
  intro τ after live work hLoc hKeep hlo hhi _ hRun
  obtain ⟨final,hInit,hOut⟩ := hBlock τ after live work hLoc hKeep hlo hhi hRun
  exact ⟨final,hInit,hOut,trivial⟩

/-- The actual live block slices cover the full coefficient table,
including the final block that may be shorter. -/
theorem oracleLightWalshBlockSpans_cover {out : ℤ} {n s p stride blocks : ℕ} {ready : Set ℤ}
    (hs : 0 < s) (hCover : n ≤ blocks*s)
    (hBlocks : ∀ j < blocks, oracleLightWalshSpanInitialized
      (out+(j*s*p*stride : ℕ)) (min s (n-j*s)*p*stride : ℕ) ready) :
    oracleLightWalshSpanInitialized out (n*p*stride : ℕ) ready := by
  intro i hi hUpper
  let a := i.toNat
  let size := s*p*stride
  have hCast : (a : ℤ) = i := Int.toNat_of_nonneg hi
  have ha : a < n*p*stride := by exact_mod_cast (show (a : ℤ) < ((n*p*stride : ℕ) : ℤ) by rwa [hCast])
  have hp : 0 < p := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha
  have hStride : 0 < stride := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha
  have hSize : 0 < size := by dsimp [size]; positivity
  let j := a/size
  have hMul := Nat.mul_le_mul_right (p*stride) hCover
  have hAll : n*p*stride ≤ blocks*size := by
    simpa only [size,Nat.mul_assoc] using hMul
  have hj : j < blocks := (Nat.div_lt_iff_lt_mul hSize).2 (ha.trans_le hAll)
  let off := a%size
  have hOffMax : off < size := Nat.mod_lt _ hSize
  have hIdx : a = j*s*p*stride+off := by
    have hMulEq : size*j = j*s*p*stride := by dsimp [size]; ring
    calc
      a = size*j+off := by simpa [j,off,add_comm] using (Nat.mod_add_div a size).symm
      _ = _ := by rw [hMulEq]
  have hBlockStart : j*s ≤ n := by
    by_contra! h
    have hLe : n*p*stride ≤ j*s*p*stride := Nat.mul_le_mul_right stride (Nat.mul_le_mul_right p h.le)
    omega
  have hOff : off < min s (n-j*s)*p*stride := by
    have hm := walshBlockOutputExtent_eq (p := p) (stride := stride) hBlockStart
    have hBound : a < ((j+1)*s)*p*stride := by
      have hNext : ((j+1)*s)*p*stride = j*s*p*stride+size := by dsimp [size]; ring
      omega
    by_cases hSmall : n ≤ (j+1)*s
    · rw [min_eq_left hSmall] at hm
      omega
    · rw [min_eq_right (le_of_not_ge hSmall)] at hm
      omega
  have hMem := hBlocks j hj (off : ℤ) (by positivity) (by exact_mod_cast hOff)
  rw [add_assoc,← Nat.cast_add,← hIdx,hCast] at hMem
  exact hMem

end APSPResearch

end

/-! ### merged from `OracleLightLinkedLeftBlocksInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1200000 in
/-- Track the actual linked native left block, using its generated descriptor rows
and the existing row-encoder frame contract. -/
theorem oracleLightLinkedNativeLeftBlock_initialized
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {lim : Limits} {d t cache descriptor support output powers : ℕ}
    {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word) :
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    let jobs := vertices*x.p
    let stride := 2^layout.outerBits
    descriptor+2*jobs ≤ lim.space →
    output+jobs*stride ≤ lim.space →
    powers+layout.outerBits ≤ lim.space →
    Apart descriptor (2*jobs) output (jobs*stride) →
    Apart descriptor (2*jobs) support x.n →
    Apart descriptor (2*jobs) powers layout.outerBits →
    Apart support x.n output (jobs*stride) →
    Apart output (jobs*stride) powers layout.outerBits →
    Apart cache (x.n*x.n) descriptor (2*jobs) →
    Apart cache (x.n*x.n) support x.n →
    Apart cache (x.n*x.n) output (jobs*stride) →
    Apart cache (x.n*x.n) powers layout.outerBits →
    (∀ k < x.n*x.n, μ (cache+k) = source (x.bc+k) % (x.p : ℤ)) →
    OracleWalshInitializedRange r cache ((x.n*x.n : ℕ) : ℤ) →
    Exec lim oracleLightCoefficientProcedures d (walshNativeLeftBatchBody 24 22)
      ⟨frame [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        (stride : ℤ)],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (walshNativeLeftBatchBody 24 22)
      ⟨frame [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        (stride : ℤ)],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final output ((jobs*stride : ℕ) : ℤ) := by
  intro vertices jobs stride hDesc hDst hPowers hDescDst hDescSupport hDescPowers hDstSupport
    hDstPowers hCacheDesc hCacheSupport hCacheDst hCachePowers hCacheVal hCacheInit hRun
  have hN : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x (block*(x.n*x.n)) = block*x.s := by
    unfold walshMiddleBlockStart
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hVertices : vertices = min x.s (x.n-block*x.s) := by
    dsimp [vertices,walshMiddleBlockVertices]
    rw [hStart]
  have hJobs : 0 < jobs := by
    dsimp [jobs]
    rw [hVertices]
    exact Nat.mul_pos (lt_min hS (by omega)) (NeZero.pos x.p)
  let job (j : ℕ) := (OraclePackedLayout.middleRank (x := x) (index := block*(x.n*x.n))).symm
    (if hj : j < jobs then ⟨j,hj⟩ else ⟨0,hJobs⟩)
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have := Nat.le_mul_of_pos_right x.n layout.sidePos
    omega
  have hPW : (x.p : ℤ) ≤ lim.word := by omega
  have hDescSpec := walshMiddleNativeBlock_meets (d := d+1) (entry := 24) (pDesc := 23)
    (P := oracleLightCoefficientProcedures) (μ := μ) layout rfl rfl (by omega) hN hLive.le
    hSpace hTwo hNW hSW hPW hBW hDesc
  refine oracleLightNativeLeftBatch_initialized (verts := vertices) (p := x.p) (body := walshLeftBatchBody 21)
    rfl rfl rfl ?_ (by simp [frame]) hRun ?_
  · simp [frame,hVertices,Nat.cast_min,Nat.cast_sub hLive.le,Nat.cast_mul]
  · dsimp only
    intro prep batchOut tPrep tBatch hPrep hBatch
    have hSpec := oracleLightNativeCall_post (retSlot := 12)
      hDescSpec hPrep
    change prep.loc 12 = (jobs : ℤ) ∧ _ at hSpec
    obtain ⟨hCount,hRows,hDescFrame⟩ := hSpec
    cases hPrep with
    | @call _ _ prepared _ _ _ _ _ _ _ _ hExec =>
      simp only [Function.update_self] at hCount
      simp [Expr.val,Function.update_of_ne,frame,hCount,stride] at hBatch ⊢
      change SameOutside μ prepared.mem descriptor (2*jobs) at hDescFrame
      have hRow (j : ℕ) (hj : j < jobs) :
          prepared.mem (descriptor+2*j) = ((job j).1.val : ℤ) ∧
          prepared.mem (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧
          layout.middleDecode (layout.middleEmbed (job j)) = some (job j) := by
        have hh := hRows (⟨j,hj⟩ : Fin jobs)
        dsimp only at hh
        unfold job
        rw [dif_pos hj]
        exact hh
      refine oracleLightLinkedLeftBatch_initialized layout job hBatch ?_ ?_
        (fun j hj => ⟨(hRow j hj).1,(hRow j hj).2.1⟩)
        hDescDst hDescSupport hDescPowers hDstPowers ?_
      · intro i hi hlo
        apply Set.mem_union_right
        change (descriptor : ℤ) ≤ (descriptor : ℤ)+i ∧
          (descriptor : ℤ)+i < (descriptor : ℤ)+2*((vertices : ℤ)*x.p)
        push_cast [jobs] at hlo
        omega
      · exact fun i hi hlo => Or.inl (hCacheInit i hi hlo)
      · intro j hj mem hFrame
        have hLen : (j+1)*stride ≤ jobs*stride := Nat.mul_le_mul_right _ (by omega)
        have hPrior : j*stride ≤ jobs*stride := Nat.mul_le_mul_right _ hj.le
        have hTail : j*stride+stride ≤ jobs*stride := by simpa [Nat.add_mul] using hLen
        have hCache' (i : ℕ) (hi : i < x.n*x.n) :
            prepared.mem (cache+i) = source (x.bc+i) % (x.p : ℤ) :=
          (hDescFrame _ (by unfold Outside Apart at *; omega)).trans (hCacheVal i hi)
        have hOL : output+(j+1)*2^layout.outerBits ≤ lim.space := by
          change output+(j+1)*stride ≤ lim.space
          omega
        have hSL : Apart support x.n (output+j*2^layout.outerBits) (2^layout.outerBits) := by
          change Apart support x.n (output+j*stride) stride
          unfold Apart at *
          omega
        have hCL : Apart cache (x.n*x.n) output (j*2^layout.outerBits) := by
          change Apart cache (x.n*x.n) output (j*stride)
          unfold Apart at *
          omega
        have hPL : Apart (output+j*2^layout.outerBits) (2^layout.outerBits) powers layout.outerBits := by
          change Apart (output+j*stride) stride powers layout.outerBits
          unfold Apart at *
          omega
        exact (walshLeftBatch_job_meets (μ := source) layout (layout.middleEmbed (job j)) (job j)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) hTwo hSpace
          (hRow j hj).2.2 hSide hCache hSupport hOL hPowers hSL hCacheSupport
          hCL hCachePowers hPL hWord hCache' hFrame).mono le_rfl (fun _ _ hh => hh.2)

set_option maxHeartbeats 1600000 in
/-- Track the linked left all-block controller with a persistent initialized
BC cache and the exact live output interval for each block. -/
theorem oracleLightLinkedAllLeftBlocks_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cache descriptor support output powers : ℕ}
    {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (hp : 0 < x.p) (hS : 0 < x.s)
    (hDepth : d+7 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCache : cache+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hSW : (x.s : ℤ) ≤ lim.word) :
    let layout := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^layout.outerBits
    let volume := x.n*x.p*stride
    let cap := 2*(min x.s x.n*x.p)
    descriptor+cap ≤ lim.space →
    output+volume ≤ lim.space →
    powers+layout.outerBits ≤ lim.space →
    Apart descriptor cap output volume →
    Apart descriptor cap support x.n →
    Apart descriptor cap powers layout.outerBits →
    Apart support x.n output volume →
    Apart output volume powers layout.outerBits →
    Apart cache (x.n*x.n) descriptor cap →
    Apart cache (x.n*x.n) support x.n →
    Apart cache (x.n*x.n) output volume →
    Apart cache (x.n*x.n) powers layout.outerBits →
    ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word →
    (stride : ℤ) ≤ lim.word →
    (∀ k < x.n*x.n, μ (cache+k) = source (x.bc+k) % (x.p : ℤ)) →
    OracleWalshInitializedRange r cache ((x.n*x.n : ℕ) : ℤ) →
    Exec lim oracleLightCoefficientProcedures d (walshAllLeftBlocksBody 25)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        (stride : ℤ),walshNativeBlockCount x.n x.s],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (walshAllLeftBlocksBody 25)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        (stride : ℤ),walshNativeBlockCount x.n x.s],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final output (volume : ℤ) := by
  intro layout stride volume cap hDesc hDst hPow hDescDst hDescSup hDescPow hSupDst hDstPow
    hCacheDesc hCacheSup hCacheDst hCachePow hWord hStride hCacheVal hCacheInit hRun
  let want (i : ℤ) := Set.Ico ((output+i.toNat*x.s*x.p*stride : ℕ) : ℤ)
    ((output+i.toNat*x.s*x.p*stride+min x.s (x.n-i.toNat*x.s)*x.p*stride : ℕ) : ℤ)
  let inv (mem : ℕ → ℤ) := ∀ k < x.n*x.n, mem (cache+k) = source (x.bc+k) % (x.p : ℤ)
  obtain ⟨final,hTrack,hBlocks⟩ := oracleLightWalshAllLeftBlocks_memory_initialized
    want inv (ready := r) (pNative := 25) (callee := walshNativeLeftBatchBody 24 22) rfl hRun hCacheVal (by
      intro τ after live work hLoc hKeep hlo hhi hMem hRun'
      let j := (τ.loc 13).toNat
      have hjZ : (j : ℤ) = τ.loc 13 := Int.toNat_of_nonneg hlo
      have hj : j < walshNativeBlockCount x.n x.s := by
        simp [frame] at hhi
        omega
      have hLive := (walshNativeBlockCount_live hS).1 j hj
      have hN : 0 < x.n := by omega
      have hJle : j ≤ j*x.s := Nat.le_mul_of_pos_right _ hS
      let localLayout := oracleUnitPackedLayout x (j*(x.n*x.n)) hp
      let vertices := walshMiddleBlockVertices x (j*(x.n*x.n))
      let jobs := vertices*x.p
      let base := j*x.s*x.p*stride
      let size := jobs*stride
      have hV : vertices = min x.s (x.n-j*x.s) := by
        dsimp [vertices,walshMiddleBlockVertices,walshMiddleBlockStart]
        rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
      have hLen : 2*jobs ≤ cap := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ (walshMiddleBlockVertices_le_cap x _))
      have hSpan : base+size ≤ volume := by
        simp only [base,size,jobs,hV,walshBlockOutputExtent_eq (p := x.p) (stride := stride) hLive.le]
        exact Nat.mul_le_mul_right stride (Nat.mul_le_mul_right _ (min_le_left _ _))
      have hArgs : oracleLightWalshLeftBlockExprs.map (·.val τ) =
          [(descriptor : ℤ),j,x.n,x.s,x.p,cache,support,localLayout.side,((output+base : ℕ) : ℤ),
            localLayout.outerBits,powers,(stride : ℤ)] := by
        have hh (i : ℕ) (hi : i ≠ 13) (hii : i ≠ 14) := hLoc i hi hii
        simp [oracleLightWalshLeftBlockExprs,Expr.val,Op.eval,hh,frame,← hjZ,base,Nat.cast_mul,Nat.cast_add,
          localLayout,layout,oracleUnitPackedLayout]
      rw [hArgs] at hRun'
      have hSide : localLayout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
      have hNW : (x.n : ℤ) ≤ lim.word := by
        have := Nat.le_mul_of_pos_right x.n localLayout.sidePos
        change ((x.n*localLayout.side+x.p : ℕ) : ℤ) ≤ lim.word at hWord
        omega
      have hBW : (j : ℤ) ≤ lim.word := by omega
      have hDL : descriptor+2*jobs ≤ lim.space := by omega
      have hOL : output+base+size ≤ lim.space := by omega
      have hDOL : Apart descriptor (2*jobs) (output+base) size := by unfold Apart at *; omega
      have hDSL : Apart descriptor (2*jobs) support x.n := by unfold Apart at *; omega
      have hDPL : Apart descriptor (2*jobs) powers layout.outerBits := by unfold Apart at *; omega
      have hSOL : Apart support x.n (output+base) size := by unfold Apart at *; omega
      have hOSL : Apart (output+base) size support x.n := by unfold Apart at *; omega
      have hOPL : Apart (output+base) size powers layout.outerBits := by unfold Apart at *; omega
      have hCDL : Apart cache (x.n*x.n) descriptor (2*jobs) := by unfold Apart at *; omega
      have hCOL : Apart cache (x.n*x.n) (output+base) size := by unfold Apart at *; omega
      obtain ⟨next,hInit,hRange⟩ := oracleLightLinkedNativeLeftBlock_initialized
        (source := source) localLayout (by omega) hTwo hSpace hSide hCache hSupport hS hLive hBW hSW hWord
        hDL hOL hPow hDOL hDSL hDPL hSOL hOPL hCDL hCacheSup hCOL hCachePow hMem
        (fun i hi hlt => hKeep (hCacheInit i hi hlt)) hRun'
      have hStrideEq : (2^localLayout.outerBits : ℕ) = stride := rfl
      refine ⟨next,by simpa only [hArgs,hStrideEq] using hInit,?_,?_⟩
      · intro a ha
        have ha' : (output+base : ℕ) ≤ a ∧
            a < ((output+base+size : ℕ) : ℤ) := by simpa [want,← hjZ,base,size,jobs,hV] using ha
        change OracleWalshInitializedRange next ((output+base : ℕ) : ℤ) (size : ℤ) at hRange
        have hwrite := hRange (a-((output+base : ℕ) : ℤ)) (by omega) (by omega)
        convert hwrite using 1 <;> omega
      · have hs := walshNativeLeftBatch_encoder_meets (μ := τ.mem) (source := source)
          (P := oracleLightCoefficientProcedures) (d := d+1) (entry := 25)
          (pPrepare := 24) (pDesc := 23) (pBatch := 22) (pEncode := 21) (pRows := 20)
          (pRow := 19) (pSeed := 18) (pEmit := 17) (pDense := 16) (pFill := 14)
          (pScatter := 15) (pTransform := 13) (pPow := 9) (pLoop := 12) (pStage := 11) (pBlock := 10)
          localLayout rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hDepth hTwo hSpace hSide hCache hSupport hS hLive hBW hSW hDL hOL hPow hDOL
          hDSL hDPL hOSL hOPL hCOL hCDL hCacheSup hCachePow hStride hWord hMem
        obtain ⟨_,hc,gra⟩ := hs
        have hc' : oracleLightCoefficientProcedures[25]? = some (walshNativeLeftBatchBody 24 22) := rfl
        rw [hc',Option.some.injEq] at hc
        cases hc
        obtain ⟨_,_,h_ref,_,h_post⟩ := gra
        obtain ⟨heq,_⟩ := oracleNativeExec_unique h_ref hRun'
        rw [heq] at h_post
        have hFr : ∀ i, Outside descriptor (2*jobs) i → Outside (output+base) size i →
            Outside support x.n i → Outside powers layout.outerBits i → after.mem i = τ.mem i :=
          h_post.2
        intro k hk
        exact (hFr _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)).trans (hMem k hk)
    )
  refine ⟨final,hTrack,oracleLightWalshBlockSpans_cover hS (walshNativeBlockCount_live hS).2 ?_⟩
  intro j hj i hi hlt
  apply hBlocks (j : ℤ) (by omega) (by simpa [frame] using hj)
  simp only [want,Set.mem_Ico,Int.toNat_natCast,Nat.cast_add]
  omega

end APSPResearch

end

/-! ### merged from `OracleLightRightJobInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 1800000 in
/-- The linked right job sweep checks each descriptor load, runs the
actual AC encoder, and initializes the entire range of output rows. -/
theorem oracleLightWalshRightBatch_initialized
    {x : OracleInst} {index : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (coord : ℕ → FoldMiddle layout.middleBits)
    (job : ℕ → FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    {source μ : ℕ → ℤ} (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {d t cache descriptor support output powers jobs fr : ℕ}
    {suffix : Program} {out : State} {ready : Set ℤ}
    (hExec : Exec lim (oracleLightCoefficientProcedures ++ suffix) d (walshRightBatchBody 30)
      ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,
        jobs,0,0,((2^layout.outerBits : ℕ) : ℤ),powers,0,inverse,fr],μ⟩ out t)
    (hDepth : d+5 < lim.depth) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr) (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*jobs ≤ fr) (hDst : output+jobs*2^layout.outerBits ≤ fr)
    (hPowers : powers+layout.outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^layout.outerBits))
    (hDescSupport : Apart descriptor (2*jobs) support x.n)
    (hDescPowers : Apart descriptor (2*jobs) powers layout.outerBits)
    (hDstSupport : Apart output (jobs*2^layout.outerBits) support x.n)
    (hDstPowers : Apart output (jobs*2^layout.outerBits) powers layout.outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output (jobs*2^layout.outerBits))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers layout.outerBits)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hLoad : ∀ j < jobs, μ (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      μ (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧ layout.middleDecode (coord j) = some (job j))
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ))
    (hCacheReady : OracleWalshInitializedRange ready (cache : ℤ) ((x.n*x.n : ℕ) : ℤ))
    (hDescReady : OracleWalshInitializedRange ready (descriptor : ℤ) (2*(jobs : ℤ))) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshRightBatchBody 30) ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,
        jobs,0,0,((2^layout.outerBits : ℕ) : ℤ),powers,0,inverse,fr],μ⟩ out t ready final ∧
      ∀ j < jobs, OracleWalshInitializedRange final ((output+j*2^layout.outerBits : ℕ) : ℤ)
        ((2 : ℤ)^layout.outerBits) := by
  let P := oracleLightCoefficientProcedures ++ suffix
  let bits := layout.outerBits
  let stride : ℕ := 2^bits
  change output+jobs*stride ≤ fr at hDst
  change Apart descriptor (2*jobs) output (jobs*stride) at hDescDst
  change Apart output (jobs*stride) support x.n at hDstSupport
  change Apart output (jobs*stride) powers bits at hDstPowers
  change Apart cache (x.n*x.n) output (jobs*stride) at hCacheDst
  let origin : State := ⟨frame [cache,x.n,x.p,descriptor,support,layout.side,output,bits,
    jobs,0,0,(stride : ℤ),powers,0,inverse,fr],μ⟩
  let R (_ : ℤ) (state : State) := ∀ i : ℕ,
    ((cache ≤ i ∧ i < cache+x.n*x.n) ∨ (descriptor ≤ i ∧ i < descriptor+2*jobs)) →
    state.mem i = μ i
  have hStrideCast : (stride : ℤ) = (2 : ℤ)^bits := by exact_mod_cast (rfl : stride = 2^bits)
  have hEncode : P[30]? = some (oracleWalshRightEncodeBody 29 16) := rfl
  have hBound : 0 ≤ origin.loc 8 := by simp [origin,frame]
  have hDescriptors (j : ℤ) (hj : 0 ≤ j) (hLt : j < origin.loc 8) :
      origin.loc 3+2*j ∈ ready ∧ origin.loc 3+2*j+1 ∈ ready := by
    change j < (jobs : ℤ) at hLt
    change (descriptor : ℤ)+2*j ∈ ready ∧ (descriptor : ℤ)+2*j+1 ∈ ready
    exact ⟨hDescReady _ (by omega) (by omega),by rw [add_assoc]; exact hDescReady _ (by omega) (by omega)⟩
  have hInit := oracleWalshConcreteBatch_initialized (right := true) (σ := origin) R hExec
    hBound (fun _ _ => rfl) hDescriptors
  obtain ⟨final,hTrace,hDone⟩ := hInit (by
    intro a b fuel live hStable hZero hBefore hReady hInv hCall hReads
    let j := (a.loc 9).toNat
    have hJ : (j : ℤ) = a.loc 9 := Int.toNat_of_nonneg hZero
    have hj : j < jobs := by change a.loc 9 < (jobs : ℤ) at hBefore; omega
    let arena := output+j*stride
    let caller := {a with loc := Function.update a.loc 10 (a.loc 3+2*a.loc 9)}
    have hLoc (i : ℕ) (h9 : i ≠ 9) (h10 : i ≠ 10) (h13 : i ≠ 13) :=
      hStable i h9 h10 h13
    have hD₀ := (hInv (descriptor+2*j) (Or.inr (by omega))).trans (hLoad j hj).1
    have hD₁ := (hInv (descriptor+2*j+1) (Or.inr (by omega))).trans (hLoad j hj).2.1
    have hDescAddr : (descriptor : ℤ)+2*(j : ℤ) = ((descriptor+2*j : ℕ) : ℤ) := by push_cast; ring
    have hDescAddr' : ((descriptor : ℤ)+2*(j : ℤ)+1).toNat = descriptor+2*j+1 := by omega
    have hArenaAddr : ((output : ℤ)+(stride : ℤ)*(j : ℤ)) = (arena : ℤ) := by
      dsimp [arena]
      ring
    have hArgsRaw : (oracleWalshBatchJobArgs true).map (·.val caller) =
      [a.loc 0,a.loc 1,a.mem (a.loc 3+2*a.loc 9).toNat,a.mem (a.loc 3+2*a.loc 9+1).toNat,
        a.loc 14,a.loc 2,a.loc 15,a.loc 4,a.loc 5,a.loc 6+a.loc 11*a.loc 9,a.loc 7,a.loc 12,a.loc 11] := by
      simp [oracleWalshBatchJobArgs,caller,Expr.val,Op.eval,Function.update_of_ne]
    have hArgs : (oracleWalshBatchJobArgs true).map (·.val caller) =
      ([cache,x.n,(job j).1.val,(job j).2.val,inverse,x.p,fr,support,layout.side,
        arena,bits,powers,stride] : List ℤ) := by
      rw [hArgsRaw,← hJ]
      simp only [hLoc 0 (by decide) (by decide) (by decide),
        hLoc 1 (by decide) (by decide) (by decide),
        hLoc 2 (by decide) (by decide) (by decide),
        hLoc 3 (by decide) (by decide) (by decide),
        hLoc 4 (by decide) (by decide) (by decide),
        hLoc 5 (by decide) (by decide) (by decide),
        hLoc 6 (by decide) (by decide) (by decide),
        hLoc 7 (by decide) (by decide) (by decide),
        hLoc 11 (by decide) (by decide) (by decide),
        hLoc 12 (by decide) (by decide) (by decide),
        hLoc 14 (by decide) (by decide) (by decide),
        hLoc 15 (by decide) (by decide) (by decide)]
      change ([cache,x.n,a.mem ((descriptor : ℤ)+2*(j : ℤ)).toNat,
        a.mem ((descriptor : ℤ)+2*(j : ℤ)+1).toNat,inverse,x.p,fr,support,layout.side,
        (output : ℤ)+(stride : ℤ)*(j : ℤ),bits,powers,stride] : List ℤ) = _
      rw [hDescAddr',hDescAddr,Int.toNat_natCast,hD₀,hD₁,hArenaAddr]
    have hUsed : (j+1)*stride ≤ jobs*stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hUsed
    have hFits : arena+stride ≤ lim.space := by dsimp [arena]; omega
    have hAS : Apart support x.n arena stride := by
      unfold Apart at hDstSupport ⊢
      dsimp [arena]
      omega
    have hAP : Apart arena stride powers bits := by
      unfold Apart at hDstPowers ⊢
      dsimp [arena]
      omega
    have hCacheMem (k : ℕ) (hk : k < x.n*x.n) :
        a.mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) :=
      (hInv _ (Or.inl (by omega))).trans (hCacheValues k hk)
    have hMeets := oracleWalshRightEncode_meets (P := P) (d := d+1) layout (coord j) (job j)
      (hLoad j hj).2.2 inverse unit hunit hinverse hEncode
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by omega) hTwo hSpace hModPre hSide hCache hSupport hFr hFits (by omega)
      hCacheSupport hAS hAP hWord hInverseFit hCacheMem
    have hCall' : Exec lim P d (.call 30 (oracleWalshBatchJobArgs true) 13) caller b fuel := hCall
    have hPost := oracleLightNativeCall_post (σ := caller) (out := b)
      (by rw [hArgs]; exact hMeets) hCall'
    obtain ⟨_,_,_,hFrame⟩ := hPost
    change ∀ i < fr, Outside support x.n i → Outside arena stride i → Outside powers bits i →
      b.mem i = a.mem i at hFrame
    have hNext : R (a.loc 9+1) {b with loc := Function.update b.loc 9 (a.loc 9+1)} := by
      intro i hi
      change b.mem i = μ i
      refine (hFrame i ?_ ?_ ?_ ?_).trans (hInv i hi)
      all_goals
        unfold Apart Outside at *
        dsimp [arena] at *
        rcases hi with hC | hD <;> omega
    cases hCall' with
    | call hSafe hEntry hLevel hBody =>
      rw [hEncode,Option.some.injEq] at hEntry
      subst_vars
      have hBody' := hBody
      rw [hArgs] at hBody'
      obtain ⟨next,hRun,hAll⟩ := oracleLightWalshRightEncoder_initialized layout (job j) inverse
        hBody' (hCacheReady.mono hReady) hAP
      refine ⟨next,.call hSafe hReads hEncode hLevel ?_,?_,hNext⟩
      · rwa [hArgs]
      · intro i h0 hi
        change i < (stride : ℤ) at hi
        change (output : ℤ)+(stride : ℤ)*a.loc 9+i ∈ next
        rw [← hJ,hArenaAddr]
        exact hAll i h0 (by rwa [← hStrideCast]))
  refine ⟨final,hTrace,?_⟩
  intro j hj i hi hRange
  have hA := hDone (j : ℤ) i (by positivity)
    (by change (j : ℤ) < (jobs : ℤ); exact_mod_cast hj) hi
    (by change i < (stride : ℤ); rwa [hStrideCast])
  change (output : ℤ)+(stride : ℤ)*(j : ℤ)+i ∈ final at hA
  convert hA using 1
  push_cast
  dsimp [stride,bits]
  ring

end APSPResearch

end

/-! ### merged from `OracleLightLinkedRightBlocksInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 2000000 in
/-- Authenticate all native right jobs in one live block. The actual
descriptor writer supplies the job count and every row read by the jobs. -/
theorem oracleLightLinkedNativeRightBlock_initialized
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n))) (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {d t cache descriptor support output powers fr : ℕ}
    {μ source : ℕ → ℤ} {out : State} {ready : Set ℤ} {suffix : Program}
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr) (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ)) :
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    let jobs := vertices*x.p
    let stride := 2^layout.outerBits
    descriptor+2*jobs ≤ fr → output+jobs*stride ≤ fr → powers+layout.outerBits ≤ fr →
    Apart descriptor (2*jobs) output (jobs*stride) → Apart descriptor (2*jobs) support x.n →
    Apart descriptor (2*jobs) powers layout.outerBits → Apart output (jobs*stride) support x.n →
    Apart output (jobs*stride) powers layout.outerBits →
    Apart cache (x.n*x.n) descriptor (2*jobs) → Apart cache (x.n*x.n) support x.n →
    Apart cache (x.n*x.n) output (jobs*stride) → Apart cache (x.n*x.n) powers layout.outerBits →
    (∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) →
    OracleWalshInitializedRange ready cache ((x.n*x.n : ℕ) : ℤ) →
    Exec lim (oracleLightCoefficientProcedures ++ suffix) d (walshNativeRightBatchBody 24 31)
      ⟨frame [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        inverse,fr,(stride : ℤ)],μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshNativeRightBatchBody 24 31)
      ⟨frame [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        inverse,fr,(stride : ℤ)],μ⟩ out t ready final ∧
      OracleWalshInitializedRange final output ((jobs*stride : ℕ) : ℤ) := by
  intro vertices jobs stride hDesc hDst hPowers hDescDst hDescSupport hDescPowers hDstSupport
    hDstPowers hCacheDesc hCacheSupport hCacheDst hCachePowers hCacheVal hCacheInit hRun
  let P := oracleLightCoefficientProcedures ++ suffix
  let index := block*(x.n*x.n)
  have hN : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x index = block*x.s := by
    unfold walshMiddleBlockStart index
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hVertices : vertices = min x.s (x.n-block*x.s) := by
    dsimp [vertices,walshMiddleBlockVertices]
    rw [show block*(x.n*x.n) = index from rfl,hStart]
  have hJobs : 0 < jobs := by
    dsimp [jobs]
    rw [hVertices]
    exact Nat.mul_pos (lt_min hS (by omega)) (NeZero.pos x.p)
  let job (j : ℕ) := (OraclePackedLayout.middleRank (x := x) (index := index)).symm
    (if hj : j < jobs then ⟨j,hj⟩ else ⟨0,hJobs⟩)
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have := Nat.le_mul_of_pos_right x.n layout.sidePos
    omega
  have hPW : (x.p : ℤ) ≤ lim.word := by omega
  have hDescSpec := walshMiddleNativeBlock_meets (d := d+1) (entry := 24) (pDesc := 23)
    (P := P) (μ := μ) layout rfl rfl (by omega) hN hLive.le
    hSpace hTwo hNW hSW hPW hBW (hDesc.trans hFr)
  refine oracleLightNativeRightBatch_initialized (verts := vertices) (p := x.p) (body := walshRightBatchBody 30)
    rfl rfl rfl ?_ (by simp [frame]) hRun ?_
  · simp [frame,hVertices,Nat.cast_min,Nat.cast_sub hLive.le,Nat.cast_mul]
  · dsimp only
    intro prep batchOut tPrep tBatch hPrep hBatch
    have hSpec := oracleLightNativeCall_post (retSlot := 14)
      (by simpa [Expr.val,frame] using hDescSpec) hPrep
    change prep.loc 14 = (jobs : ℤ) ∧ _ at hSpec
    obtain ⟨hCount,hRows,hDescFrame⟩ := hSpec
    cases hPrep with
    | @call _ _ prepared _ _ _ _ _ _ _ _ hExec =>
      simp only [Function.update_self] at hCount
      simp [Expr.val,Function.update_of_ne,frame,hCount,stride] at hBatch
      have hLoad (j : ℕ) (hj : j < jobs) :
          prepared.mem (descriptor+2*j) = ((job j).1.val : ℤ) ∧
          prepared.mem (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧
          layout.middleDecode (layout.middleEmbed (job j)) = some (job j) := by
        rw [show job j = OraclePackedLayout.middleRank.symm ⟨j,hj⟩ by simp [job,hj]]
        have h := hRows ⟨j,hj⟩
        refine ⟨h.1,?_,h.2.2⟩
        have hSecond := h.2.1
        rw [ZMod.cast_eq_val] at hSecond
        exact hSecond
      change SameOutside μ prepared.mem descriptor (2*jobs) at hDescFrame
      have hCacheVal' (i : ℕ) (hi : i < x.n*x.n) :
          prepared.mem (cache+i) = (-source (x.ac+i)) % (x.p : ℤ) := by
        rw [hDescFrame _ (by unfold Outside Apart at *; omega)]
        exact hCacheVal i hi
      let cells := ready ∪ Set.Ico (descriptor : ℤ) ((descriptor : ℤ)+2*(jobs : ℤ))
      have hCacheCells : OracleWalshInitializedRange cells (cache : ℤ) ((x.n*x.n : ℕ) : ℤ) := by
        intro i hi hlo
        exact Or.inl (hCacheInit i hi hlo)
      have hDescCells : OracleWalshInitializedRange cells (descriptor : ℤ) (2*(jobs : ℤ)) := by
        intro i hi hlo
        apply Or.inr
        exact ⟨by omega,by omega⟩
      obtain ⟨final,hTracked,hWritten⟩ := oracleLightWalshRightBatch_initialized layout
        (fun j => layout.middleEmbed (job j)) job inverse unit hunit hinverse hBatch
        (by omega) hTwo hSpace hModPre hSide hCache hSupport hFr hDesc hDst hPowers
        hDescDst hDescSupport hDescPowers hDstSupport hDstPowers hCacheDst hCacheSupport hCachePowers
        hWord hInverseFit hLoad hCacheVal' hCacheCells hDescCells
      refine ⟨final,?_,?_⟩
      · simpa [cells,frame,jobs,Nat.cast_mul,Expr.val,Function.update_of_ne,hCount,stride] using hTracked
      · intro i hi hEnd
        let j := i.toNat/stride
        let k := i.toNat%stride
        have hStride : 0 < stride := by dsimp [stride]; positivity
        have hiNat : i.toNat < jobs*stride := by omega
        have hj : j < jobs := (Nat.div_lt_iff_lt_mul hStride).2 hiNat
        have hk : k < stride := Nat.mod_lt _ hStride
        have hAddr : j*stride+k = i.toNat := by
          simpa [j,k,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.toNat stride
        have h := hWritten j hj (k : ℤ) (by positivity) (by exact_mod_cast hk)
        rw [Nat.cast_add,add_assoc,← Nat.cast_add,hAddr,Int.toNat_of_nonneg hi] at h
        exact h

set_option maxHeartbeats 2600000 in
/-- Track the linked right all-block controller with a persistent initialized
AC cache and the exact live output interval for each block. -/
theorem oracleLightLinkedAllRightBlocks_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cache descriptor support output powers fr : ℕ}
    {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ} {suffix : Program}
    (hp : 0 < x.p) (hS : 0 < x.s) (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = oracleUnitSide x.p)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hDepth : d+7 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr)
    (hFr : fr ≤ lim.space) (hSW : (x.s : ℤ) ≤ lim.word) :
    let layout := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^layout.outerBits
    let volume := x.n*x.p*stride
    let cap := 2*(min x.s x.n*x.p)
    descriptor+cap ≤ fr →
    output+volume ≤ fr →
    powers+layout.outerBits ≤ fr →
    Apart descriptor cap output volume →
    Apart descriptor cap support x.n →
    Apart descriptor cap powers layout.outerBits →
    Apart support x.n output volume →
    Apart output volume powers layout.outerBits →
    Apart cache (x.n*x.n) descriptor cap →
    Apart cache (x.n*x.n) support x.n →
    Apart cache (x.n*x.n) output volume →
    Apart cache (x.n*x.n) powers layout.outerBits →
    ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word →
    (stride : ℤ) ≤ lim.word →
    (∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) →
    OracleWalshInitializedRange r cache ((x.n*x.n : ℕ) : ℤ) →
    Exec lim (oracleLightCoefficientProcedures ++ suffix) d (walshAllRightBlocksBody 32)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        inverse,fr,(stride : ℤ),walshNativeBlockCount x.n x.s],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshAllRightBlocksBody 32)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        inverse,fr,(stride : ℤ),walshNativeBlockCount x.n x.s],μ⟩ σ' t r final ∧
      oracleLightWalshSpanInitialized (output : ℤ) (volume : ℤ) final := by
  intro layout stride volume cap hDesc hDst hPow hDescDst hDescSup hDescPow hSupDst hDstPow
    hCacheDesc hCacheSup hCacheDst hCachePow hWord hStride hCacheVal hCacheInit hRun
  let want (i : ℤ) := Set.Ico ((output+i.toNat*x.s*x.p*stride : ℕ) : ℤ)
    ((output+i.toNat*x.s*x.p*stride+min x.s (x.n-i.toNat*x.s)*x.p*stride : ℕ) : ℤ)
  let inv (mem : ℕ → ℤ) := ∀ k < x.n*x.n, mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)
  obtain ⟨final,hTrack,hBlocks⟩ := oracleLightWalshAllRightBlocks_memory_initialized
    want inv (ready := r) (pNative := 32) (callee := walshNativeRightBatchBody 24 31) rfl hRun hCacheVal (by
      intro τ after live work hLoc hKeep hlo hhi hMem hRun'
      let j := (τ.loc 15).toNat
      have hjZ : (j : ℤ) = τ.loc 15 := Int.toNat_of_nonneg hlo
      have hj : j < walshNativeBlockCount x.n x.s := by
        simp [frame] at hhi
        omega
      have hLive := (walshNativeBlockCount_live hS).1 j hj
      have hN : 0 < x.n := by omega
      have hJle : j ≤ j*x.s := Nat.le_mul_of_pos_right _ hS
      let localLayout := oracleUnitPackedLayout x (j*(x.n*x.n)) hp
      let vertices := walshMiddleBlockVertices x (j*(x.n*x.n))
      let jobs := vertices*x.p
      let base := j*x.s*x.p*stride
      let size := jobs*stride
      have hV : vertices = min x.s (x.n-j*x.s) := by
        dsimp [vertices,walshMiddleBlockVertices,walshMiddleBlockStart]
        rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
      have hLen : 2*jobs ≤ cap := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ (walshMiddleBlockVertices_le_cap x _))
      have hSpan : base+size ≤ volume := by
        simp only [base,size,jobs,hV,walshBlockOutputExtent_eq (p := x.p) (stride := stride) hLive.le]
        exact Nat.mul_le_mul_right stride (Nat.mul_le_mul_right _ (min_le_left _ _))
      have hArgs : oracleLightWalshRightBlockExprs.map (·.val τ) =
          [(descriptor : ℤ),j,x.n,x.s,x.p,cache,support,localLayout.side,((output+base : ℕ) : ℤ),
            localLayout.outerBits,powers,inverse,fr,(stride : ℤ)] := by
        have hh (i : ℕ) (hi : i ≠ 15) (hii : i ≠ 16) := hLoc i hi hii
        simp [oracleLightWalshRightBlockExprs,Expr.val,Op.eval,hh,frame,← hjZ,base,Nat.cast_mul,Nat.cast_add,
          localLayout,layout,oracleUnitPackedLayout]
      rw [hArgs] at hRun'
      have hSide : localLayout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
      have hNW : (x.n : ℤ) ≤ lim.word := by
        have := Nat.le_mul_of_pos_right x.n localLayout.sidePos
        change ((x.n*localLayout.side+x.p : ℕ) : ℤ) ≤ lim.word at hWord
        omega
      have hBW : (j : ℤ) ≤ lim.word := by omega
      have hDL : descriptor+2*jobs ≤ fr := by omega
      have hOL : output+base+size ≤ fr := by omega
      have hDOL : Apart descriptor (2*jobs) (output+base) size := by unfold Apart at *; omega
      have hDSL : Apart descriptor (2*jobs) support x.n := by unfold Apart at *; omega
      have hDPL : Apart descriptor (2*jobs) powers layout.outerBits := by unfold Apart at *; omega
      have hOSL : Apart (output+base) size support x.n := by unfold Apart at *; omega
      have hOPL : Apart (output+base) size powers layout.outerBits := by unfold Apart at *; omega
      have hCDL : Apart cache (x.n*x.n) descriptor (2*jobs) := by unfold Apart at *; omega
      have hCOL : Apart cache (x.n*x.n) (output+base) size := by unfold Apart at *; omega
      obtain ⟨next,hInit,hRange⟩ := oracleLightLinkedNativeRightBlock_initialized
        (source := source) localLayout inverse unit hunit hinverse (by omega) hTwo hSpace hModPre hSide
        hCache hSupport hFr hS hLive hBW hSW hWord hInverseFit
        hDL hOL hPow hDOL hDSL hDPL hOSL hOPL hCDL hCacheSup hCOL hCachePow hMem
        (fun i hi hlt => hKeep (hCacheInit i hi hlt)) hRun'
      refine ⟨next,?_,?_,?_⟩
      · rw [hArgs]
        exact hInit
      · intro a ha
        have ha' : (output+base : ℕ) ≤ a ∧
            a < ((output+base+size : ℕ) : ℤ) := by simpa [want,← hjZ,base,size,jobs,hV] using ha
        change OracleWalshInitializedRange next ((output+base : ℕ) : ℤ) (size : ℤ) at hRange
        have hwrite := hRange (a-((output+base : ℕ) : ℤ)) (by omega) (by omega)
        convert hwrite using 1
        omega
      · have hs := walshNativeRightBatch_encoder_meets (μ := τ.mem) (source := source)
          (P := oracleLightCoefficientProcedures ++ suffix) (d := d+1) (entry := 32)
          (pPrepare := 24) (pDesc := 23) (pBatch := 31) (pEncode := 30) (pRows := 29)
          (pRow := 28) (pSeed := 27) (pEmit := 17) (pMod := 4) (pDense := 16) (pFill := 14)
          (pScatter := 15) (pTransform := 13) (pPow := 9) (pLoop := 12) (pStage := 11) (pBlock := 10)
          localLayout inverse unit hunit hinverse rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hDepth hTwo hSpace hModPre hSide hCache hSupport hFr hS hLive hBW hSW hDL hOL hPow hDOL
          hDSL hDPL hOSL hOPL hCOL hCDL hCacheSup hCachePow hStride hWord hInverseFit hMem
        obtain ⟨_,hc,gra⟩ := hs
        have hc' : (oracleLightCoefficientProcedures ++ suffix)[32]? = some (walshNativeRightBatchBody 24 31) := rfl
        rw [hc',Option.some.injEq] at hc
        cases hc
        obtain ⟨_,_,h_ref,_,h_post⟩ := gra
        obtain ⟨rfl,_⟩ := oracleNativeExec_unique h_ref hRun'
        intro k hk
        have hFrame := h_post.2
        change ∀ i < fr, Outside descriptor (2*jobs) i → Outside (output+base) size i →
          Outside support x.n i → Outside powers layout.outerBits i → _ at hFrame
        exact (hFrame (cache+k) (by omega) (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega)).trans (hMem k hk))
  refine ⟨final,hTrack,oracleLightWalshBlockSpans_cover hS (walshNativeBlockCount_live hS).2 ?_⟩
  intro j hj i hi hlt
  apply hBlocks (j : ℤ) (by omega) (by simpa [frame] using hj)
  simp only [want,Set.mem_Ico,Int.toNat_natCast,Nat.cast_add]
  omega

end APSPResearch

end

/-! ### merged from `OracleLightLinkedRightUnitInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem oracleLightWalshUnitAllRight_withInverse
    {lim : Limits} {P : Program}
    {d t pPrepare pAll pNative pPow pInverse pHalf pMod pQuot : ℕ}
    {σ σ' : State} {r : Set ℤ}
    (hPrepare : P[pPrepare]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hPow : P[pPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshUnitAllRightBlocksBody pPrepare pAll) σ σ' t)
    (invResult : ℤ → (ℕ → ℤ) → Prop)
    (hPrep : ∀ {prepared : State} {work : ℕ},
      Exec lim P (d+1) (walshTrialInversePrepareBody pPow pInverse)
        ⟨frame ([v 4,v 11,v 12,v 15,v 16].map (·.val σ)),σ.mem⟩ prepared work →
      invResult (prepared.loc 0) prepared.mem)
    (hScan : ∀ {prepared after : State} {work : ℕ} {ready : Set ℤ},
      invResult (prepared.loc 0) prepared.mem →
      r ⊆ ready →
      oracleLightWalshSpanInitialized (σ.loc 15) (σ.loc 16) ready →
      Exec lim P (d+1) (walshAllRightBlocksBody pNative)
        ⟨frame (oracleLightWalshRightScanArgs σ (prepared.loc 0)),prepared.mem⟩ after work →
      ∃ finished, OracleNativeInitializedExec lim P (d+1) (walshAllRightBlocksBody pNative)
        ⟨frame (oracleLightWalshRightScanArgs σ (prepared.loc 0)),prepared.mem⟩ after work ready finished ∧
        oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 2*σ.loc 4*σ.loc 13) finished) :
    ∃ r', OracleNativeInitializedExec lim P d (walshUnitAllRightBlocksBody pPrepare pAll) σ σ' t r r' ∧
      oracleLightWalshSpanInitialized (σ.loc 8) (σ.loc 2*σ.loc 4*σ.loc 13) r' := by
  unfold walshUnitAllRightBlocksBody at h ⊢
  cases h with
  | seq hInv hRight =>
    cases hInv with
    | call hs hb hd hInvRun =>
      rw [hPrepare,Option.some.injEq] at hb
      cases hb
      obtain ⟨ready,hInv',hLive⟩ := oracleLightTrialInversePrepare_initialized (r := r)
        hPow hInverse hHalf hMod hQuot hInvRun
      have hReady : oracleLightWalshSpanInitialized (σ.loc 15) (σ.loc 16) ready := by
        intro i hi hEnd
        simpa [frame,Expr.val] using hLive i hi (by simpa [frame,Expr.val] using hEnd)
      cases hRight with
      | call hs' hb' hd' hAllRun =>
        rw [hAll,Option.some.injEq] at hb'
        cases hb'
        have hRunEq (z : State) : [v 0,k 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 17,v 12,v 13,v 14].map
            (fun e => e.val ⟨Function.update σ.loc 17 (z.loc 0),z.mem⟩) =
            oracleLightWalshRightScanArgs σ (z.loc 0) := by
          simp [oracleLightWalshRightScanArgs,Expr.val,Function.update_of_ne]
        rw [hRunEq] at hAllRun
        obtain ⟨r',hAll',hTable⟩ := hScan (hPrep hInvRun) hInv'.keeps hReady hAllRun
        refine ⟨r',.seq (.call hs ?_ hPrepare hd hInv') (.call hs' ?_ hAll hd' ?_),hTable⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
        · rw [hRunEq]
          exact hAll'

set_option maxHeartbeats 2600000 in
/-- Authenticate the right scan with its runtime inverse setup and live cache. -/
theorem oracleLightLinkedUnitAllRight_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cache descriptor support output powers fr invPowers invBits : ℕ}
    {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ} {suffix : Program}
    (hp : 0 < x.p) (hS : 0 < x.s) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    (hHalf : Emod.Pre lim 2 x.p fr) (hInverseRegion : invPowers+invBits ≤ fr)
    (hInvFit : x.p ≤ 2^invBits) (hInvWord : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hExp : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hCacheInverse : Apart cache (x.n*x.n) invPowers invBits)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hDepth : d+8 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr)
    (hFr : fr ≤ lim.space) (hSW : (x.s : ℤ) ≤ lim.word) :
    let layout := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^layout.outerBits
    let volume := x.n*x.p*stride
    let cap := 2*(min x.s x.n*x.p)
    descriptor+cap ≤ fr →
    output+volume ≤ fr →
    powers+layout.outerBits ≤ fr →
    Apart descriptor cap output volume →
    Apart descriptor cap support x.n →
    Apart descriptor cap powers layout.outerBits →
    Apart support x.n output volume →
    Apart output volume powers layout.outerBits →
    Apart cache (x.n*x.n) descriptor cap →
    Apart cache (x.n*x.n) support x.n →
    Apart cache (x.n*x.n) output volume →
    Apart cache (x.n*x.n) powers layout.outerBits →
    ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word →
    (stride : ℤ) ≤ lim.word →
    (∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) →
    OracleWalshInitializedRange r cache ((x.n*x.n : ℕ) : ℤ) →
    Exec lim (oracleLightCoefficientProcedures ++ suffix) d (walshUnitAllRightBlocksBody 37 33)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        Nat.clog 4 x.p,fr,(stride : ℤ),walshNativeBlockCount x.n x.s,invPowers,invBits],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshUnitAllRightBlocksBody 37 33)
      ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
        Nat.clog 4 x.p,fr,(stride : ℤ),walshNativeBlockCount x.n x.s,invPowers,invBits],μ⟩ σ' t r final ∧
      oracleLightWalshSpanInitialized (output : ℤ) (volume : ℤ) final := by
  intro layout stride volume cap hDesc hDst hPow hDescDst hDescSup hDescPow hSupDst hDstPow
    hCacheDesc hCacheSup hCacheDst hCachePow hWord hStride hCacheVal hCacheInit hRun
  let invResult (inverse : ℤ) (mem : ℕ → ℤ) :=
    0 ≤ inverse ∧ inverse < (x.p : ℤ) ∧
      ((2 : ℤ)^Nat.clog 4 x.p : ZMod x.p) * (inverse : ZMod x.p) = 1 ∧
      KeptBut μ mem fr invPowers invBits
  obtain ⟨final,hTracked,hOutput⟩ := oracleLightWalshUnitAllRight_withInverse
    (pPrepare := 37) (pAll := 33) (pNative := 32) (pPow := 9) (pInverse := 36)
    (pHalf := 35) (pMod := 4) (pQuot := 34)
    rfl rfl rfl rfl rfl rfl rfl hRun invResult (by
      intro prepared work hPrep
      have spec := walshTrialInversePrepare_meets
        (P := oracleLightCoefficientProcedures ++ suffix) (d := d+1)
        (entry := 37) (pPow := 9) (pInverse := 36) (pHalf := 35)
        (pMod := 4) (pQuot := 34) (μ := μ)
        rfl rfl rfl rfl rfl rfl (by omega) hOdd hpOne hHalf hInverseRegion
        hInvFit hInvWord hExp
      obtain ⟨body,hBody,hSpec⟩ := spec
      have hKnown : (oracleLightCoefficientProcedures ++ suffix)[37]? =
        some (walshTrialInversePrepareBody 9 36) := rfl
      rw [hKnown,Option.some.injEq] at hBody
      cases hBody
      obtain ⟨expected,spent,hExec,hTime,hPost⟩ := hSpec
      have hPrep' : Exec lim (oracleLightCoefficientProcedures ++ suffix) (d+1)
        (walshTrialInversePrepareBody 9 36)
        ⟨frame [x.p,Nat.clog 4 x.p,fr,invPowers,invBits],μ⟩ prepared work := by
        simpa [frame,Expr.val] using hPrep
      obtain ⟨rfl,_⟩ := oracleNativeExec_unique hExec hPrep'
      exact hPost) (by
      intro prepared after work ready hInv hKeep _ hScan
      obtain ⟨hNonneg,hReduced,hProduct,hFrame⟩ := hInv
      obtain ⟨unit,hUnit,hInverse⟩ := oracleUnitSide_runtime_unit hProduct
      have hAC : ∀ k < x.n*x.n, prepared.mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) := by
        intro k hk
        rw [hFrame (cache+k) ⟨by omega,by unfold Outside Apart at *; omega⟩]
        exact hCacheVal k hk
      have hScan' : Exec lim (oracleLightCoefficientProcedures ++ suffix) (d+1)
        (walshAllRightBlocksBody 32)
        ⟨frame [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,
          prepared.loc 0,fr,(stride : ℤ),walshNativeBlockCount x.n x.s],prepared.mem⟩ after work := by
        simpa [oracleLightWalshRightScanArgs,frame] using hScan
      obtain ⟨finish,hInit,hSpan⟩ := oracleLightLinkedAllRightBlocks_initialized
        hp hS (prepared.loc 0) unit hUnit hInverse hModPre ⟨hNonneg,hReduced⟩
        (by omega) hTwo hSpace hCache hSupport hFr hSW hDesc hDst hPow hDescDst hDescSup hDescPow
        hSupDst hDstPow hCacheDesc hCacheSup hCacheDst hCachePow hWord hStride hAC
        (fun i hi hend => hKeep (hCacheInit i hi hend)) hScan'
      refine ⟨finish,?_,?_⟩
      · simpa [oracleLightWalshRightScanArgs,frame,stride,layout] using hInit
      · simpa [frame,volume,stride,layout,Nat.cast_mul] using hSpan)
  exact ⟨final,hTracked,by simpa [frame,volume,Nat.cast_mul] using hOutput⟩

end APSPResearch

end

/-! ### merged from `OracleLightLinkedTrialInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1200000 in
/-- Run the linked table wrapper with the actual left scan and hand the
tracked state to its linked right scan. The left call preserves the AC cache
needed for that handoff. -/
theorem oracleLightLinkedTrialTables_fromRight_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cacheL cacheR base : ℕ} {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (hp : 0 < x.p) (hS : 0 < x.s) (hn : 0 < x.n)
    (hDepth : d+8 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBeforeL : cacheL+x.n*x.n ≤ base) (hBeforeR : cacheR+x.n*x.n ≤ base)
    (hBC : ∀ i < x.n*x.n, μ (cacheL+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ))
    (hBCLive : OracleWalshInitializedRange r cacheL ((x.n*x.n : ℕ) : ℤ))
    (hACLive : OracleWalshInitializedRange r cacheR ((x.n*x.n : ℕ) : ℤ)) :
    let q := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^q.outerBits
    let volume := x.n*x.p*stride
    let a := oracleLightCoefficientArena base x.n x.s x.p q.outerBits stride
    a.free ≤ lim.space →
    ((x.n*q.side+x.p : ℕ) : ℤ) ≤ lim.word →
    Exec lim oracleLightCoefficientProcedures d (walshTrialTablesBody 26 38)
      ⟨frame [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,q.outerBits,
        a.powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,a.free,a.inverse,
        Nat.size x.p],μ⟩ σ' t →
    (∀ {before after : State} {work : ℕ} {ready : Set ℤ},
      (∀ i < x.n*x.n, before.mem (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ)) →
      OracleWalshInitializedRange ready cacheR ((x.n*x.n : ℕ) : ℤ) →
      before.loc = frame [a.descriptor,0,x.n,x.s,x.p,cacheR,a.support,q.side,a.right,q.outerBits,
        a.powers,Nat.clog 4 x.p,a.free,(stride : ℤ),walshNativeBlockCount x.n x.s,a.inverse,
        Nat.size x.p] →
      Exec lim oracleLightCoefficientProcedures (d+1) (walshUnitAllRightBlocksBody 37 33)
        before after work →
      ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures (d+1)
        (walshUnitAllRightBlocksBody 37 33) before after work ready final ∧
        OracleWalshInitializedRange final a.right (volume : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (walshTrialTablesBody 26 38)
      ⟨frame [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,q.outerBits,
        a.powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,a.free,a.inverse,
        Nat.size x.p],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final a.left (volume : ℤ) ∧
      OracleWalshInitializedRange final a.right (volume : ℤ) := by
  intro q stride volume a hFit hWord hRun hRight
  let cap := 2*(min x.s x.n*x.p)
  have hCap : cap ≤ 2*(x.s*x.p) := Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ (min_le_left _ _))
  have hSP : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have hVol : stride ≤ volume := by
    have hNP : 1 ≤ x.n*x.p := Nat.mul_pos hn hp
    simpa [volume] using Nat.mul_le_mul_right stride hNP
  have hSW : (x.s : ℤ) ≤ lim.word := by
    change (base+2*(x.s*x.p)+x.n+q.outerBits+Nat.size x.p+volume+volume) ≤ lim.space at hFit
    omega
  have hStride : (stride : ℤ) ≤ lim.word := by
    change (base+2*(x.s*x.p)+x.n+q.outerBits+Nat.size x.p+volume+volume) ≤ lim.space at hFit
    omega
  have hLfit : a.left+volume ≤ lim.space := by
    dsimp [a,oracleLightCoefficientArena,volume] at hFit ⊢
    omega
  have hCache : cacheL+x.n*x.n ≤ lim.space := by dsimp [a,oracleLightCoefficientArena] at hFit; omega
  have hSup : a.support+x.n ≤ lim.space := by dsimp [a,oracleLightCoefficientArena] at hFit ⊢; omega
  have hDesc : a.descriptor+cap ≤ lim.space := by dsimp [a,oracleLightCoefficientArena] at hFit ⊢; omega
  have hPow : a.powers+q.outerBits ≤ lim.space := by dsimp [a,oracleLightCoefficientArena] at hFit ⊢; omega
  have hDL : Apart a.descriptor cap a.left volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hDS : Apart a.descriptor cap a.support x.n := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hDP : Apart a.descriptor cap a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hSL : Apart a.support x.n a.left volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hLP : Apart a.left volume a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCD : Apart cacheL (x.n*x.n) a.descriptor cap := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCS : Apart cacheL (x.n*x.n) a.support x.n := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCL : Apart cacheL (x.n*x.n) a.left volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCP : Apart cacheL (x.n*x.n) a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hSide : q.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have hLeftSpec := walshAllLeftBlocks_encoder_meets
    (P := oracleLightCoefficientProcedures) (d := d+1) (entry := 26) (pNative := 25)
    (pPrepare := 24) (pDesc := 23) (pBatch := 22) (pEncode := 21) (pRows := 20)
    (pRow := 19) (pSeed := 18) (pEmit := 17) (pDense := 16) (pFill := 14)
    (pScatter := 15) (pTransform := 13) (pPow := 9) (pLoop := 12) (pStage := 11) (pBlock := 10)
    (μ := μ) (source := source) (output := a.left) (powers := a.powers)
    hp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by omega) hTwo hSpace hS hSW hCache hSup hDesc hCD hCS hDS hBC
    ⟨hSide,hWord,hStride,hLfit,hPow,Or.symm hDL,Or.symm hSL,
      hLP,hCL,hCP,hDP⟩
  unfold walshTrialTablesBody at hRun ⊢
  cases hRun with
  | seq hL hR =>
    have hACAfter := oracleLightNativeCall_post hLeftSpec hL
    cases hL with
    | call hSafe hCode hCallDepth hExec =>
      have hLink : oracleLightCoefficientProcedures[26]? = some (walshAllLeftBlocksBody 25) := rfl
      rw [hLink,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨ready,hLTrack,hLeftOut⟩ := oracleLightLinkedAllLeftBlocks_initialized
        (source := source) hp hS (by omega) hTwo hSpace hCache hSup hSW hDesc hLfit
        hPow hDL hDS hDP hSL hLP hCD hCS hCL hCP hWord hStride hBC hBCLive hExec
      cases hR with
      | call hSafe' hCode' hCallDepth' hExec' =>
        have hLink' : oracleLightCoefficientProcedures[38]? = some (walshUnitAllRightBlocksBody 37 33) := rfl
        rw [hLink',Option.some.injEq] at hCode'
        cases hCode'
        obtain ⟨final,hRTrack,hRightOut⟩ := hRight (ready := ready) (by
          intro i hi
          have ha (z count : ℕ) (hz : base ≤ z) : Outside z count (cacheR+i) := by
            unfold Outside
            omega
          exact (hACAfter.2 _ (ha _ _ (by dsimp [a,oracleLightCoefficientArena]; omega))
            (ha _ _ (by dsimp [a,oracleLightCoefficientArena]; omega))
            (ha _ _ (by dsimp [a,oracleLightCoefficientArena]; omega))
            (ha _ _ (by dsimp [a,oracleLightCoefficientArena]; omega))).trans (hAC i hi))
          (hACLive.mono hLTrack.keeps)
          (by simp [frame,Expr.val,Function.update_of_ne]) hExec'
        refine ⟨final,.seq (.call hSafe ?_ hLink hCallDepth hLTrack)
          (.call hSafe' ?_ hLink' hCallDepth' hRTrack),hLeftOut.mono hRTrack.keeps,hRightOut⟩
        all_goals
          intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

set_option maxHeartbeats 1800000 in
/-- Track both linked coefficient tables after the authenticated arena has
been allocated. Both signed residue arrays are the ones in the input memory. -/
theorem oracleLightLinkedTrialTables_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cacheL cacheR base : ℕ} {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (hp : 0 < x.p) (hS : 0 < x.s) (hn : 0 < x.n) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    (hDepth : d+9 < lim.depth)
    (hBeforeL : cacheL+x.n*x.n ≤ base) (hBeforeR : cacheR+x.n*x.n ≤ base)
    (hBC : ∀ i < x.n*x.n, μ (cacheL+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ))
    (hBCLive : OracleWalshInitializedRange r cacheL ((x.n*x.n : ℕ) : ℤ))
    (hACLive : OracleWalshInitializedRange r cacheR ((x.n*x.n : ℕ) : ℤ))
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word) :
    let q := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^q.outerBits
    let volume := x.n*x.p*stride
    let a := oracleLightCoefficientArena base x.n x.s x.p q.outerBits stride
    Emod.Pre lim 2 x.p a.free →
    Emod.Pre lim x.p (x.p*x.p) a.free →
    Exec lim oracleLightCoefficientProcedures d (walshTrialTablesBody 26 38)
      ⟨frame [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,q.outerBits,
        a.powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,a.free,a.inverse,
        Nat.size x.p],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      (walshTrialTablesBody 26 38)
      ⟨frame [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,q.outerBits,
        a.powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,a.free,a.inverse,
        Nat.size x.p],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final a.left (volume : ℤ) ∧
      OracleWalshInitializedRange final a.right (volume : ℤ) := by
  intro q stride volume a hHalf hModPre hRun
  let cap := 2*(min x.s x.n*x.p)
  have hCap : cap ≤ 2*(x.s*x.p) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (min_le_left _ _))
  have hSpace := hModPre.space
  have hFit : a.free ≤ lim.space := hModPre.free.trans' (Nat.le_add_right ..)
  have hTwo : (2 : ℤ) ≤ lim.word := by have := hHalf.word; omega
  have hSum : base+2*(x.s*x.p)+x.n+q.outerBits+Nat.size x.p+volume+volume = a.free := rfl
  have hVol : x.n*x.p ≤ volume := Nat.le_mul_of_pos_right _ (by dsimp [stride]; positivity)
  have hSP : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have hpVol : x.p ≤ volume := (Nat.le_mul_of_pos_left _ hn).trans hVol
  have hSide : x.n*q.side ≤ volume :=
    (Nat.mul_le_mul_left x.n (oracleUnitSide_bounds hp).2.1).trans hVol
  have hStrideN : stride ≤ volume := by
    simpa [volume] using Nat.mul_le_mul_right stride (Nat.mul_pos hn hp)
  have hExpN : Nat.clog 4 x.p ≤ x.p :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).2 (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hWord : ((x.n*q.side+x.p : ℕ) : ℤ) ≤ lim.word := by omega
  have hStride : (stride : ℤ) ≤ lim.word := by omega
  have hExp : (Nat.clog 4 x.p : ℤ) ≤ lim.word := by omega
  have hSW : (x.s : ℤ) ≤ lim.word := by omega
  refine oracleLightLinkedTrialTables_fromRight_initialized hp hS hn (by omega) hTwo hSpace
    hBeforeL hBeforeR hBC hAC hBCLive hACLive hFit hWord hRun ?_
  intro before after time ready hValues hLive hLoc hRight
  have he : before = ⟨frame [a.descriptor,0,x.n,x.s,x.p,cacheR,a.support,q.side,a.right,q.outerBits,
      a.powers,Nat.clog 4 x.p,a.free,(stride : ℤ),walshNativeBlockCount x.n x.s,a.inverse,
      Nat.size x.p],before.mem⟩ := by
    cases before with
    | mk loc mem => exact congrArg (fun l => (⟨l,mem⟩ : State)) hLoc
  rw [he] at hRight ⊢
  have hh := (List.append_nil oracleLightCoefficientProcedures).symm ▸ hRight
  have hInvFit : x.p ≤ 2^Nat.size x.p := (Nat.lt_size_self x.p).le
  have hInvRegion : a.inverse+Nat.size x.p ≤ a.free := by dsimp [a,oracleLightCoefficientArena]; omega
  have hCacheInv : Apart cacheR (x.n*x.n) a.inverse (Nat.size x.p) := by
    unfold Apart
    dsimp [a,oracleLightCoefficientArena]
    omega
  have hCache : cacheR+x.n*x.n ≤ a.free := by omega
  have hSup : a.support+x.n ≤ a.free := by dsimp [a,oracleLightCoefficientArena]; omega
  have hDesc : a.descriptor+cap ≤ a.free := by dsimp [a,oracleLightCoefficientArena]; omega
  have hOut : a.right+volume ≤ a.free := by dsimp [a,oracleLightCoefficientArena,volume]; omega
  have hPow : a.powers+q.outerBits ≤ a.free := by dsimp [a,oracleLightCoefficientArena]; omega
  have hDO : Apart a.descriptor cap a.right volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hDS : Apart a.descriptor cap a.support x.n := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hDP : Apart a.descriptor cap a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hSO : Apart a.support x.n a.right volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hOP : Apart a.right volume a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCD : Apart cacheR (x.n*x.n) a.descriptor cap := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCS : Apart cacheR (x.n*x.n) a.support x.n := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCO : Apart cacheR (x.n*x.n) a.right volume := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hCP : Apart cacheR (x.n*x.n) a.powers q.outerBits := by unfold Apart; dsimp [a,oracleLightCoefficientArena]; omega
  have hTracked := oracleLightLinkedUnitAllRight_initialized (suffix := []) (source := source)
    hp hS hOdd hpOne hHalf hInvRegion hInvFit hInvWord hExp hCacheInv hModPre (by omega)
    hTwo hSpace hCache hSup hFit hSW hDesc hOut hPow hDO hDS hDP hSO hOP hCD hCS hCO hCP
    hWord hStride hValues hLive hh
  obtain ⟨final,hTrack,hRange⟩ := hTracked
  have hStrideEq : (2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) = stride := rfl
  refine ⟨final,?_,hRange⟩
  simpa only [List.append_nil,hStrideEq] using hTrack

set_option maxHeartbeats 2000000 in
/-- From the live packing record and signed residue arrays, track the
arena allocation, actual argument loads, and both coefficient tables. -/
theorem oracleLightLinkedCoefficientStage_initialized
    {x : OracleInst} [NeZero x.p] {lim : Limits}
    {d t cacheL cacheR packing base : ℕ} {μ source : ℕ → ℤ} {σ' : State} {r : Set ℤ}
    (hp : 0 < x.p) (hS : 0 < x.s) (hn : 0 < x.n) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    (hDepth : d+10 < lim.depth)
    (hPackingBase : 102 ≤ packing) (hCacheLBase : 102 ≤ cacheL) (hCacheRBase : 102 ≤ cacheR)
    (hPacking : packing+10 ≤ lim.space)
    (hBeforeL : cacheL+x.n*x.n ≤ base) (hBeforeR : cacheR+x.n*x.n ≤ base)
    (hBC : ∀ i < x.n*x.n, μ (cacheL+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ))
    (hExp : μ packing = Nat.clog 4 x.p)
    (hSide : μ (packing+2) = (oracleUnitPackedLayout x 0 hp).side)
    (hBits : μ (packing+3) = (oracleUnitPackedLayout x 0 hp).outerBits)
    (hStride : μ (packing+4) = ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ))
    (hBlocks : μ (packing+9) = walshNativeBlockCount x.n x.s)
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hPackLive : ∀ i : ℕ, i < 10 → (packing : ℤ)+i ∈ r)
    (hBCLive : OracleWalshInitializedRange r cacheL ((x.n*x.n : ℕ) : ℤ))
    (hACLive : OracleWalshInitializedRange r cacheR ((x.n*x.n : ℕ) : ℤ)) :
    let q := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^q.outerBits
    let volume := x.n*x.p*stride
    let a := oracleLightCoefficientArena base x.n x.s x.p q.outerBits stride
    Emod.Pre lim 2 x.p a.free →
    Emod.Pre lim x.p (x.p*x.p) a.free →
    Exec lim oracleLightCoefficientProcedures d oracleLightCoefficientStageBody
      ⟨frame [x.n,x.s,x.p,packing,cacheL,cacheR,base],μ⟩ σ' t →
    ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures d oracleLightCoefficientStageBody
      ⟨frame [x.n,x.s,x.p,packing,cacheL,cacheR,base],μ⟩ σ' t r final ∧
      OracleWalshInitializedRange final a.left (volume : ℤ) ∧
      OracleWalshInitializedRange final a.right (volume : ℤ) ∧
      (∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ final) := by
  intro q stride volume a hHalf hMod hRun
  have hFit : a.free ≤ lim.space := hMod.free.trans' (Nat.le_add_right ..)
  have hBitsWord : (2 : ℤ)^Nat.size x.p ≤ lim.word := by
    have : 0 ≤ (2 : ℤ)^Nat.size x.p := by positivity
    omega
  have hArenaSpec := oracleLightCoefficientArena_meets
    (lim := lim) (P := oracleLightCoefficientProcedures) (d := d+1) (entry := 8) (pBits := 7)
    rfl rfl (by omega) hMod.space (by omega) (by omega) hBits hStride
    (Nat.one_le_pow _ _ (by decide)) hn hp hBitsWord hFit
  refine oracleLightCoefficientStage_withOutput_initialized hRun
    (by simpa [frame] using hPackLive) ?_
  intro allocated before after ta work known hAlloc hTables hMem hLoc _ hKeep hArenaReady
  obtain ⟨hSeg,hPreserve⟩ := oracleLightNativeCall_post hArenaSpec hAlloc
  have hAfter (i : ℕ) (hi : 102 ≤ i) : allocated.mem i = μ i :=
    hPreserve _ (by unfold Outside; omega)
  have hBC' (i : ℕ) (hi : i < x.n*x.n) : allocated.mem (cacheL+i) = source (x.bc+i) % (x.p : ℤ) :=
    (hAfter _ (by omega)).trans (hBC i hi)
  have hAC' (i : ℕ) (hi : i < x.n*x.n) : allocated.mem (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ) :=
    (hAfter _ (by omega)).trans (hAC i hi)
  have h94 : allocated.mem 94 = (a.descriptor : ℤ) := hSeg 0 (by change 0 < 8; decide)
  have h95 : allocated.mem 95 = (a.support : ℤ) := hSeg 1 (by change 1 < 8; decide)
  have h96 : allocated.mem 96 = (a.powers : ℤ) := hSeg 2 (by change 2 < 8; decide)
  have h97 : allocated.mem 97 = (a.inverse : ℤ) := hSeg 3 (by change 3 < 8; decide)
  have h98 : allocated.mem 98 = (a.left : ℤ) := hSeg 4 (by change 4 < 8; decide)
  have h99 : allocated.mem 99 = (a.right : ℤ) := hSeg 5 (by change 5 < 8; decide)
  have h100 : allocated.mem 100 = (a.free : ℤ) := hSeg 6 (by change 6 < 8; decide)
  have h101 : allocated.mem 101 = (Nat.size x.p : ℤ) := hSeg 7 (by change 7 < 8; decide)
  have hr0 : allocated.mem packing = (Nat.clog 4 x.p : ℤ) := (hAfter _ hPackingBase).trans hExp
  have hAddress (i : ℕ) : ((packing : ℤ)+(i : ℤ)).toNat = packing+i := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hr2 : allocated.mem ((packing : ℤ)+2).toNat = (q.side : ℤ) := by
    simpa only [Nat.cast_ofNat] using (congrArg allocated.mem (hAddress 2)).trans
      ((hAfter _ (by omega)).trans hSide)
  have hr3 : allocated.mem ((packing : ℤ)+3).toNat = (q.outerBits : ℤ) := by
    simpa only [Nat.cast_ofNat] using (congrArg allocated.mem (hAddress 3)).trans
      ((hAfter _ (by omega)).trans hBits)
  have hr4 : allocated.mem ((packing : ℤ)+4).toNat = (stride : ℤ) := by
    simpa only [Nat.cast_ofNat] using (congrArg allocated.mem (hAddress 4)).trans
      ((hAfter _ (by omega)).trans hStride)
  have hr9 : allocated.mem ((packing : ℤ)+9).toNat = (walshNativeBlockCount x.n x.s : ℤ) := by
    simpa only [Nat.cast_ofNat] using (congrArg allocated.mem (hAddress 9)).trans
      ((hAfter _ (by omega)).trans hBlocks)
  have hl (i : ℕ) (hi : i ≠ 7) :
      allocated.loc i = frame [x.n,x.s,x.p,packing,cacheL,cacheR,base] i :=
    hAlloc.loc_eq_of_notMem_assigns (by simpa [Stmt.assigns] using hi)
  have hBefore : before = ⟨frame [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,
      a.right,q.outerBits,a.powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,
      a.free,a.inverse,Nat.size x.p],allocated.mem⟩ := by
    cases before
    simp at hMem hLoc
    simp [hMem,hLoc,oracleLightCoefficientArguments,Expr.val,Op.eval,hl,frame,
      h94,h95,h96,h97,h98,h99,h100,h101,hr0,hr2,hr3,hr4,hr9]
  rw [hBefore] at hTables ⊢
  obtain ⟨final,hTrack,hL,hR⟩ := oracleLightLinkedTrialTables_initialized hp hS hn hOdd hpOne (by omega) hBeforeL hBeforeR
    hBC' hAC' (hBCLive.mono hKeep) (hACLive.mono hKeep) hInvWord hHalf hMod hTables
  exact ⟨final,hTrack,hL,hR,fun i hi => hTrack.keeps (hArenaReady i hi)⟩

end APSPResearch

end

/-! ### merged from `OracleLightCoefficientRawInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam

/-- The lookup's scalar inputs and table pointers are initialized by the
same prefix that fills the two tables. -/
def oracleLightCoefficientLookupReady (packing : ℕ) (ready : Set ℤ) : Prop :=
  ({83,86,93,98,99} : Set ℤ) ⊆ ready ∧ (packing : ℤ)+4 ∈ ready

theorem oracleLightCoefficientLookupReady.mono {packing : ℕ} {r r' : Set ℤ}
    (h : oracleLightCoefficientLookupReady packing r) (hKeep : r ⊆ r') :
    oracleLightCoefficientLookupReady packing r' :=
  ⟨h.1.trans hKeep,hKeep h.2⟩

set_option maxHeartbeats 1800000 in
/-- Track the coefficient call immediately after the authenticated native
packing and cache prefix, on the execution used by the coefficient theorem. -/
theorem oracleLightCoefficientNative_initialized
    {W : ℕ} {x : OracleInst} [NeZero x.p] {mem : ℤ → BitVec W} {lim : Limits} {d : ℕ}
    (hp : 0 < x.p) (hw : 0 < W) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(W-1))
    (hDepth : d+11 < lim.depth) (hs : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hBCAddr : x.bc = 128+x.n*x.n) (hACAddr : x.ac = 128+2*(x.n*x.n))
    (hOdd : Odd x.p) (hpOne : 1 < x.p)
    (hCache : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)))
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hPre : let base := 128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)
      let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let a := oracleLightCoefficientArena base x.n x.s x.p bits (2^bits)
      Emod.Pre lim 2 x.p a.free ∧ Emod.Pre lim x.p (x.p*x.p) a.free) :
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    let ready := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let base := 128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)
    let bits := (oracleUnitPackedLayout x 0 hp).outerBits
    let stride : ℕ := 2^bits
    let a := oracleLightCoefficientArena base x.n x.s x.p bits stride
    ∃ out time final, time ≤ oracleLightCoefficientEntryTime x hp ∧
      OracleNativeInitializedExec lim oracleLightCoefficientProcedures d oracleLightCoefficientEntry
        ⟨frame [0,x.n,x.p],μ⟩ out time ready final ∧
      OracleLightCoefficientEntryResult x hs hp μ out ∧
      OracleWalshInitializedRange final a.left ((x.n*x.p*stride : ℕ) : ℤ) ∧
      OracleWalshInitializedRange final a.right ((x.n*x.p*stride : ℕ) : ℤ) ∧
      oracleLightCoefficientLookupReady (128+3*(x.n*x.n)+x.len) final := by
  intro μ ready base bits stride a
  let N := x.n*x.n
  let dst := 128+3*N+x.len
  let left := dst+10
  let right := left+N
  have hBase : right+N = base := by dsimp [base,right,left,dst,N]; omega
  have hInputLive : oracleLightInputCells x ⊆ ready := oracleWordStraightInitialized_mono _ _ _
  have hBCLive (i : ℕ) (hi : i < N) : ((128+N+i : ℕ) : ℤ) ∈ ready := by
    apply hInputLive
    refine Or.inl (Or.inr ⟨i,by rwa [hData.lenBC],?_⟩)
    push_cast
    rfl
  have hACLive (i : ℕ) (hi : i < N) : ((128+2*N+i : ℕ) : ℤ) ∈ ready := by
    apply hInputLive
    refine Or.inr ⟨i,by rwa [hData.lenAC],?_⟩
    push_cast
    rfl
  obtain ⟨cached,tc,rC,_,hPrefix,hCached,hPackLive,hLeftLive,hRightLive⟩ :=
    oracleLightCachePrefix_initialized (d := d) hp hw hInput hData hSigned (by omega)
      hs hSN hPN hWord hCache (oracleLightCacheBootstrapReady x mem) hBCLive hACLive
  have hWhole := oracleLightCoefficientEntry_ends (suffix := []) hp hw hInput hData hSigned
    hDepth hs hSN hPN hWord hBCAddr hACAddr hOdd hpOne hCache hInvWord hPre
  simp only [List.append_nil] at hWhole
  obtain ⟨out,time,hRun,hTime,hResult⟩ := hWhole
  unfold oracleLightCoefficientEntry at hRun ⊢
  cases hRun with
  | seq hCacheRun hStage =>
    obtain ⟨he,ht⟩ := oracleNativeExec_unique hPrefix.exec hCacheRun
    cases he
    cases ht
    rcases hCached with ⟨packed,hPack,hCaches⟩
    have hKeep : SameOutside μ packed.mem dst 10 := hPack.2.2.2.2.2.2.2.1
    have hLower (i : ℕ) (hi : i < dst) : packed.mem i = μ i :=
      hKeep _ (by unfold Outside; omega)
    have hCacheLower (i : ℕ) (hi : i < left) : cached.mem i = packed.mem i := by
      apply hCaches.2.2
      · simp only [right,left,dst,N] at *; omega
      all_goals unfold Outside; simp only [right,left,dst,N] at *; omega
    have hHeader (i : ℕ) (hi : i < dst) : cached.mem i = μ i :=
      (hCacheLower i (by dsimp [left]; omega)).trans (hLower i hi)
    have hBC (i : ℕ) (hi : i < N) : cached.mem (left+i) = μ (x.bc+i) % (x.p : ℤ) := by
      rw [hBCAddr, ← hLower _ (by dsimp [dst,N] at *; omega)]
      exact hCaches.1 i hi
    have hAC (i : ℕ) (hi : i < N) : cached.mem (right+i) = (-μ (x.ac+i)) % (x.p : ℤ) := by
      rw [hACAddr, ← hLower _ (by dsimp [dst,N] at *; omega)]
      exact hCaches.2.1 i hi
    have hInput' := oracleLightKernelBootstrap_preserves x mem hInput
    have hAddr := oracleLightKernelBootstrap_addresses hw hInput hSigned
    have h83 := (hHeader 83 (by dsimp [dst]; omega)).trans
      (show μ 83 = (x.n : ℤ) from hInput'.1 0 (by change _ < 6; omega))
    have h85 := (hHeader 85 (by dsimp [dst]; omega)).trans
      (show μ 85 = (x.s : ℤ) from hInput'.1 2 (by change _ < 6; omega))
    have h86 := (hHeader 86 (by dsimp [dst]; omega)).trans
      (show μ 86 = (x.p : ℤ) from hInput'.1 3 (by change _ < 6; omega))
    have h87 := (hHeader 87 (by dsimp [dst]; omega)).trans
      (show μ 87 = (N : ℤ) from hInput'.1 4 (by change _ < 6; omega))
    have h93 : cached.mem 93 = (dst : ℤ) :=
      (hHeader 93 (by dsimp [dst]; omega)).trans hAddr.2.2.2.2
    have hLiveHeader := (oracleLightCacheBootstrapReady x mem).trans hPrefix.keeps
    have hFitDst : dst+10 ≤ lim.space := by have := hCache.free; dsimp [dst,N]; omega
    have hPackReady (i : ℕ) (hi : i < 10) : (dst : ℤ)+i ∈ rC := by
      rw [← Nat.cast_add]
      exact hPackLive i hi
    have hL : OracleWalshInitializedRange rC left (N : ℤ) := by
      intro i hi hlo
      have hh := hLeftLive i.toNat (by omega)
      simpa [left,right,dst,N,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hi] using hh
    have hR : OracleWalshInitializedRange rC right (N : ℤ) := by
      intro i hi hlo
      have hh := hRightLive i.toNat (by omega)
      simpa [left,right,dst,N,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hi] using hh
    cases hStage with
    | call hSafe hCode hCallDepth hExec =>
      have hProc : oracleLightCoefficientProcedures[40]? = some oracleLightCoefficientStageBody := rfl
      rw [hProc,Option.some.injEq] at hCode
      cases hCode
      have hLeft : (dst : ℤ)+10 = (left : ℤ) := by simp [left]
      have hRight : (left : ℤ)+(N : ℤ) = (right : ℤ) := by simp [right]
      have hEnd : (right : ℤ)+(N : ℤ) = (base : ℤ) := by exact_mod_cast hBase
      have hArgs : [M (k 83),M (k 85),M (k 86),M (k 93),M (k 93) +' k 10,
          (M (k 93) +' k 10) +' M (k 87),((M (k 93) +' k 10) +' M (k 87)) +' M (k 87)].map
          (·.val cached) = [(x.n : ℤ),x.s,x.p,dst,left,right,base] := by
        simp [Expr.val,Op.eval,h83,h85,h86,h87,h93,hLeft,hRight,hEnd]
      rw [hArgs] at hExec
      obtain ⟨final,hTrack,hOutL,hOutR,hArenaReady⟩ := oracleLightLinkedCoefficientStage_initialized
        (source := μ) hp hs (hs.trans_le hSN) hOdd hpOne (by omega)
        (by dsimp [dst]; omega) (by dsimp [left,dst]; omega) (by dsimp [right,left,dst]; omega)
        hFitDst (by omega) hBase.le hBC hAC
        ((hCacheLower dst (by dsimp [left]; omega)).trans hPack.2.1)
        ((hCacheLower (dst+2) (by dsimp [left]; omega)).trans hPack.2.2.1)
        ((hCacheLower (dst+3) (by dsimp [left]; omega)).trans hPack.2.2.2.1)
        ((hCacheLower (dst+4) (by dsimp [left]; omega)).trans hPack.2.2.2.2.1)
        ((hCacheLower (dst+9) (by dsimp [left]; omega)).trans hPack.2.2.2.2.2.2.1)
        hInvWord hPackReady hL hR hPre.1 hPre.2 hExec
      refine ⟨_,_,final,hTime,.seq hPrefix (.call hSafe ?_ hProc hCallDepth ?_),hResult,hOutL,hOutR,?_⟩
      · have h83' := hLiveHeader (show (83 : ℤ) ∈ ({83,85,86,87,90,91,93} : Set ℤ) by simp)
        have h85' := hLiveHeader (show (85 : ℤ) ∈ ({83,85,86,87,90,91,93} : Set ℤ) by simp)
        have h86' := hLiveHeader (show (86 : ℤ) ∈ ({83,85,86,87,90,91,93} : Set ℤ) by simp)
        have h87' := hLiveHeader (show (87 : ℤ) ∈ ({83,85,86,87,90,91,93} : Set ℤ) by simp)
        have h93' := hLiveHeader (show (93 : ℤ) ∈ ({83,85,86,87,90,91,93} : Set ℤ) by simp)
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,h83',h85',h86',h87',h93']
      · rw [hArgs]
        exact hTrack
      · refine ⟨?_,hTrack.keeps (hPackReady 4 (by decide))⟩
        intro i hi
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl
        · exact hTrack.keeps (hLiveHeader (by simp))
        · exact hTrack.keeps (hLiveHeader (by simp))
        · exact hTrack.keeps (hLiveHeader (by simp))
        · exact hArenaReady 4 (by decide)
        · exact hArenaReady 5 (by decide)

set_option maxHeartbeats 1300000 in
/-- The fixed raw coefficient code has a checked initialization trace from
the input ABI to its exit, with both full coefficient intervals live. -/
theorem oracleLightCoefficientRaw_initialized
    {W : ℕ} {x : OracleInst} [NeZero x.p] {mem : ℤ → BitVec W} {lim : Limits} {d Q : ℕ}
    (hp : 0 < x.p) (hw : 0 < W) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(W-1))
    (hDepth : d+11 < lim.depth) (hs : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hBCAddr : x.bc = 128+x.n*x.n) (hACAddr : x.ac = 128+2*(x.n*x.n))
    (hOdd : Odd x.p) (hpOne : 1 < x.p)
    (hCache : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)))
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hPre : let base := 128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)
      let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let a := oracleLightCoefficientArena base x.n x.s x.p bits (2^bits)
      Emod.Pre lim 2 x.p a.free ∧ Emod.Pre lim x.p (x.p*x.p) a.free)
    (hFit : Fits W lim (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp Q)
    (hRoom : mainFrame+19+20*(lim.depth-d) ≤ Q)
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim) :
    let S := oracleCompilerSetting oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
      lim Q hFit oracleLightCoefficientDispatcherRoom oracleLightCoefficientFrameWidths.2
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    let base := 128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)
    let bits := (oracleUnitPackedLayout x 0 hp).outerBits
    let stride : ℕ := 2^bits
    let a := oracleLightCoefficientArena base x.n x.s x.p bits stride
    ∃ (out : ℤ → BitVec W) (t : ℕ) (ready : Set ℤ) (σ' : State),
      t ≤ oracleCompilerFuel oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
        (oracleLightCoefficientEntryTime x hp) ∧
      Steps oracleLightCoefficientRaw t ⟨0,mem⟩ ⟨oracleLightCoefficientRaw.length,out⟩ ∧
      OracleWordInitializationTrace oracleLightCoefficientRaw t ⟨0,mem⟩ (oracleLightInputCells x) ready ∧
      Rel S.toSizes σ' mainFrame out ∧ OracleLightCoefficientEntryResult x hs hp μ σ' ∧
      OracleWalshInitializedRange ready a.left ((x.n*x.p*stride : ℕ) : ℤ) ∧
      OracleWalshInitializedRange ready a.right ((x.n*x.p*stride : ℕ) : ℤ) ∧
      oracleLightCoefficientLookupReady (128+3*(x.n*x.n)+x.len) ready := by
  intro S μ base bits stride a
  obtain ⟨σ',nativeTime,nativeLive,hTime,hInit,hResult,hLeft,hRight,hMetadata⟩ :=
    oracleLightCoefficientNative_initialized hp hw hInput hData hSigned hDepth hs hSN hPN
      hWord hBCAddr hACAddr hOdd hpOne hCache hInvWord hPre
  have hComp := oracleLightCoefficientNative_tracked S rfl rfl (by decide) hInit
  have hPool : 2*mainFrame ≤ S.disp := by
    have hDisp : 40 ≤ S.disp := oracleLightCoefficientDispatcherRoom
    unfold mainFrame
    omega
  have hPos := oracleCompilerCode_positions oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
  have hBelow : 16+oracleLightCoefficientEntry.size 19 ≤ S.disp := by
    have h := oracleCompilerDisp_lower oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
    change oracleCompilerBodiesPos 19 oracleLightCoefficientEntry ≤ S.disp at h
    unfold oracleCompilerBodiesPos at h
    omega
  have hWidth : oracleLightCoefficientEntry.width ≤ S.F := oracleLightCoefficientFrameWidths.1
  have hWidth₀ : 3 ≤ S.F := by change 3 ≤ 19; decide
  obtain ⟨startRun,startTrace,B⟩ :=
    oracleLightCompilerBootstrap_main S d _ oracleLightCoefficientEntry hInput
      hWidth₀ hPool S.inRange_neg_one hPos.bootstrap hPos.enter hPos.startup hPos.startReturn
      hPos.mainAt hBelow hWidth hBounded hRoom
  obtain ⟨out,nSteps,ready,F,hTrace,hLive⟩ :=
    oracleCompilerTracked_afterBoot S hComp Set.Subset.rfl B
  have hNeg : cNEG ∈ ready := hLive (hInit.keeps (by
    simp [oracleLightKernelBootstrap,headStraight,oracleWordStraightInitialized,oracleWordInitializedAfter]))
  have hLeave := steps_jump hPos.leave F.rel.neg S.inRange_neg_one
  have hLeaveTrace : OracleWordInitializationTrace oracleLightCoefficientRaw 1
      ⟨16+oracleLightCoefficientEntry.size 19,out⟩ ready ready := by
    change OracleWordReadsInitialized out ready
        (oracleLightCoefficientRaw.getD (16+oracleLightCoefficientEntry.size 19) .reject) ∧ _
    unfold oracleLightCoefficientRaw
    rw [hPos.leave.head]
    exact ⟨hNeg,fun _ _ => rfl⟩
  have hRun := startRun.trans F.run
  refine ⟨out,_,ready,σ',?_,?_,(startTrace.trans startRun hTrace).trans hRun hLeaveTrace,
    F.rel,hResult,hLeft.mono hLive,hRight.mono hLive,hMetadata.mono hLive⟩
  · unfold oracleCompilerFuel
    exact Nat.add_le_add_right (Nat.add_le_add_left (F.le.trans (Nat.mul_le_mul_left _ hTime)) _) _
  · rw [show oracleLightCoefficientRaw.length = _ from hPos.exit]
    exact hRun.trans hLeave

end APSPResearch

end

/-! ### merged from `OracleLightCoefficientLookupInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam

/-- An initialized native prefix executes unchanged when more procedures
are linked after its own procedure table. -/
theorem OracleNativeInitializedExec.append
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') (tail : Program) :
    OracleNativeInitializedExec lim (P ++ tail) d s σ σ' t r r' := by
  induction h with
  | skip => exact .skip
  | set hs hr => exact .set hs hr
  | store ha hv ha' hRead hVal => exact .store ha hv ha' hRead hVal
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue hs hc hr _ ih => exact .iteTrue hs hc hr ih
  | iteFalse hs hc hr _ ih => exact .iteFalse hs hc hr ih
  | whileFalse hs hc hr => exact .whileFalse hs hc hr
  | whileTrue hs hc hr _ _ ih₁ ih₂ => exact .whileTrue hs hc hr ih₁ ih₂
  | call hs hr hp hd _ ih => exact .call hs hr (getElem?_append_of_eq_some hp tail) hd ih

/-- The coefficient prefix can run at the start of a larger compiled
kernel with additional linked procedures. The call certificate covers
only the procedures reached by the coefficient prefix. -/
theorem oracleLightCoefficientCompiler_prefix_tracked
    {W : ℕ} (S : Setting W) {suffix : Program}
    (hProgram : S.P = oracleLightCoefficientProcedures ++ suffix) (hWidth : S.F = 19)
    {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec S.lim oracleLightCoefficientProcedures d
      oracleLightCoefficientEntry σ σ' t r r') :
    OracleCompilerTrackedSimulates S d oracleLightCoefficientEntry σ σ' t r r' := by
  let allowed (p : ℕ) := decide (p < oracleLightCoefficientProcedures.length)
  have hBodies : oracleLightCoefficientProcedures.all (oracleCompilerCallsFit 19 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h.append suffix) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightCoefficientProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    rw [hWidth]
    exact List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb)
  · rw [hWidth]
    decide

/-- Tracking a table read requires only the actual live row range. The
padded branch reads no table cell. -/
theorem oracleLightWalshNativeLookup_initialized
    {lim : Limits} {P : Program} {d t base n p width vertex residue freq : ℕ}
    {mem : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hResidue : vertex < n → residue < p) (hFreq : freq < width)
    (hReady : OracleWalshInitializedRange r base ((n*p*width : ℕ) : ℤ))
    (h : Exec lim P d walshNativeLookupBody ⟨frame [base,n,p,width,vertex,residue,freq],mem⟩ out t) :
    OracleNativeInitializedExec lim P d walshNativeLookupBody
      ⟨frame [base,n,p,width,vertex,residue,freq],mem⟩ out t r r := by
  unfold walshNativeLookupBody at h ⊢
  cases h with
  | iteTrue hs hc hLoad =>
    cases hLoad with
    | set hSafe =>
      refine .iteTrue hs hc (by trivial) (.set hSafe ?_)
      have hv : vertex < n := by simpa [Cond.Holds,Expr.val,frame] using hc
      have hRow : vertex*p+residue < n*p := calc
        _ < vertex*p+p := Nat.add_lt_add_left (hResidue hv) _
        _ = (vertex+1)*p := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hv
      have hOff : (vertex*p+residue)*width+freq < n*p*width := calc
        _ < (vertex*p+residue)*width+width := Nat.add_lt_add_left hFreq _
        _ = (vertex*p+residue+1)*width := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hRow
      have hRead := hReady (((vertex*p+residue)*width+freq : ℕ) : ℤ) (by positivity) (by exact_mod_cast hOff)
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Nat.cast_add,Nat.cast_mul] using hRead
  | iteFalse hs hc hZero =>
    cases hZero with
    | set hSafe => exact .iteFalse hs hc (by trivial) (.set hSafe (by trivial))

set_option maxHeartbeats 1300000 in
/-- Track the actual coefficient lookup call, including the live arena and
packing words used to load its ABI, and reuse the existing value theorem. -/
theorem OracleLightCoefficientEntryResult.lookup_initialized
    {x : OracleInst} [NeZero x.p] {hs : 0 < x.s} {hp : 0 < x.p}
    {μ : ℕ → ℤ} {out : State} {lim : Limits} {d index : ℕ} {suffix : Program} {r : Set ℤ}
    (hReady : OracleLightCoefficientEntryResult x hs hp μ out)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth)
    (h83 : μ 83 = (x.n : ℤ)) (h86 : μ 86 = (x.p : ℤ))
    (h93 : μ 93 = ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ))
    (hMetadata : oracleLightCoefficientLookupReady (128+3*(x.n*x.n)+x.len) r)
    (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) :
    let layout := oracleUnitPackedLayout x index hp
    let width : ℕ := 2^layout.outerBits
    let a := oracleLightCoefficientArena (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n))
      x.n x.s x.p layout.outerBits width
    a.free ≤ lim.space → 0 < x.n →
    OracleWalshInitializedRange r (if right then a.right else a.left : ℕ) ((x.n*x.p*width : ℕ) : ℤ) →
    let vertex := (layout.middleDecode h).elim x.n (fun t => t.1.val)
    let residue := (layout.middleDecode h).elim 0 (fun t => t.2.val)
    ∃ σ t, t ≤ walshNativeLookupTime+30 ∧
      OracleNativeInitializedExec lim (oracleLightCoefficientLookupProcedures ++ suffix) d
        (oracleLightCoefficientLookupStmt right)
        ⟨frame [vertex,residue,(walshWordIndex layout.outerBits f).val],out.mem⟩ σ t r r ∧
      σ.loc 0 = ∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a) ∧
      σ.mem = out.mem := by
  intro layout width a hFree hn hTable vertex residue
  obtain ⟨σ,t,hRun,hTime,hVal,hMem⟩ :=
    hReady.lookup_ends (suffix := suffix) hSpace hDepth h83 h86 h93 right h f hFree hn
  let dst := 128+3*(x.n*x.n)+x.len
  have hLow (j : ℕ) (hj : j < 94) : out.mem j = μ j :=
    hReady.2.2.2.1 _ (by change j < dst; dsimp [dst]; omega) (by unfold Outside; omega)
  have h83' := (hLow 83 (by decide)).trans h83
  have h86' := (hLow 86 (by decide)).trans h86
  have h93' : out.mem 93 = (dst : ℤ) := (hLow 93 (by decide)).trans h93
  obtain ⟨packed,hPack,hKeep⟩ := hReady.2.2.2.2.1
  have hStride : out.mem ((dst : ℤ)+4).toNat = (width : ℤ) := by
    rw [show ((dst : ℤ)+4).toNat = dst+4 from by omega]
    exact (hKeep 4 (by decide)).trans hPack.2.2.2.2.1
  have h98 : out.mem 98 = (a.left : ℤ) := hReady.2.2.1 4 (by change 4 < 8; decide)
  have h99 : out.mem 99 = (a.right : ℤ) := hReady.2.2.1 5 (by change 5 < 8; decide)
  have hLink : (oracleLightCoefficientLookupProcedures ++ suffix)[41]? = some walshNativeLookupBody := rfl
  have hr (hv : vertex < x.n) : residue < x.p := by
    dsimp [vertex,residue] at *
    cases hd : layout.middleDecode h with
    | none => simp [hd] at hv
    | some t => exact ZMod.val_lt t.2
  have hFreq : (walshWordIndex layout.outerBits f).val < width :=
    (walshWordIndex layout.outerBits f).isLt
  have h83live : (83 : ℤ) ∈ r := hMetadata.1 (by simp)
  have h86live : (86 : ℤ) ∈ r := hMetadata.1 (by simp)
  have h93live : (93 : ℤ) ∈ r := hMetadata.1 (by simp)
  have h98live : (98 : ℤ) ∈ r := hMetadata.1 (by simp)
  have h99live : (99 : ℤ) ∈ r := hMetadata.1 (by simp)
  have hdLive : (dst : ℤ)+4 ∈ r := hMetadata.2
  refine ⟨σ,t,hTime,?_,hVal,hMem⟩
  unfold oracleLightCoefficientLookupStmt at hRun ⊢
  cases hRun with
  | call hSafe hCode hCallDepth hExec =>
    rw [hLink,Option.some.injEq] at hCode
    cases hCode
    refine .call hSafe ?_ hLink hCallDepth ?_
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · cases right
        · exact ⟨trivial,h98live⟩
        · exact ⟨trivial,h99live⟩
      all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,h83live,h86live,h93live,h93',hdLive]
    · let base := if right then a.right else a.left
      have hPtr : out.mem (if right then 99 else 98) = (base : ℤ) := by
        cases right
        · exact h98
        · exact h99
      have hMap : [M (k (if right then 99 else 98)),M (k 83),M (k 86),
          M (M (k 93) +' k 4),v 0,v 1,v 2].map
          (·.val ⟨frame [vertex,residue,(walshWordIndex layout.outerBits f).val],out.mem⟩) =
          [(base : ℤ),x.n,x.p,width,vertex,residue,(walshWordIndex layout.outerBits f).val] := by
        have he : (if right then (99 : ℤ) else 98).toNat = if right then 99 else 98 := by cases right <;> rfl
        simp [Expr.val,Op.eval,frame,hPtr,h83',h86',h93',hStride,he]
      rw [hMap] at hExec ⊢
      exact oracleLightWalshNativeLookup_initialized hr hFreq hTable hExec

/-- The tracked lookup call compiles at any certified call site of a
kernel that links the coefficient procedures and the table reader. -/
theorem oracleLightCoefficientCompiler_lookup_tracked
    {W : ℕ} (S : Setting W) {suffix : Program}
    (hProgram : S.P = oracleLightCoefficientLookupProcedures ++ suffix) (hWidth : S.F = 19)
    {d t : ℕ} {right : Bool} {σ σ' : State} {r : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightCoefficientLookupProcedures ++ suffix) d
      (oracleLightCoefficientLookupStmt right) σ σ' t r r) :
    OracleCompilerTrackedSimulates S d (oracleLightCoefficientLookupStmt right) σ σ' t r r := by
  let allowed (p : ℕ) := decide (p = 41)
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p = 41 := of_decide_eq_true hp
    have hl : (oracleLightCoefficientLookupProcedures ++ suffix)[41]? = some walshNativeLookupBody := rfl
    rw [hProgram,hp',hl,Option.some.injEq] at hb
    cases hb
    rw [hWidth]
    decide
  · rw [hWidth]
    cases right <;> decide

/-- Run the initialized coefficient prefix inside the generated code for a
larger kernel. The program counter at the end is the consumer's entry. -/
theorem oracleLightCoefficientRaw_prefixFor
    {W : ℕ} {x : OracleInst} {mem : ℤ → BitVec W} {lim : Limits}
    {d Q time : ℕ} {σ' : State} {nativeReady : Set ℤ}
    (suffix : Program) (consumer : Stmt)
    (hInput : OracleLightRawInput x mem)
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim)
    (hRoom : mainFrame+19+20*(lim.depth-d) ≤ Q)
    (hFit : Fits W lim (oracleCompilerLayout (oracleLightCoefficientProcedures ++ suffix) 19
      (oracleLightCoefficientEntry ;; consumer)).disp Q)
    (hOffsets : 40 ≤ (oracleCompilerLayout (oracleLightCoefficientProcedures ++ suffix) 19
      (oracleLightCoefficientEntry ;; consumer)).disp)
    (hWidths : ∀ b ∈ oracleLightCoefficientProcedures ++ suffix, b.width ≤ 19)
    (hNative : OracleNativeInitializedExec lim oracleLightCoefficientProcedures d oracleLightCoefficientEntry
      ⟨frame [0,x.n,x.p],fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt⟩ σ' time
      (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)) nativeReady) :
    let P := oracleLightCoefficientProcedures ++ suffix
    let main := oracleLightCoefficientEntry ;; consumer
    let S := oracleCompilerSetting P 19 main lim Q hFit hOffsets hWidths
    ∃ (out : ℤ → BitVec W) (t : ℕ) (ready : Set ℤ),
      t ≤ 16+(S.disp+19+9)+1+stepsPerStep S.disp*time ∧
      Steps S.code t ⟨0,mem⟩ ⟨16+oracleLightCoefficientEntry.size 19,out⟩ ∧
      OracleWordInitializationTrace S.code t ⟨0,mem⟩ (oracleLightInputCells x) ready ∧
      Rel S.toSizes σ' mainFrame out ∧ nativeReady ⊆ ready := by
  intro P main S
  have hPos := oracleCompilerCode_positions P 19 main
  have hCode : CodeAt S.code 16 (compileStmt S.toCodeLayout oracleLightCoefficientEntry 16) :=
    hPos.mainAt.left
  have hPool : 2*mainFrame ≤ S.disp := by
    have hDisp : 40 ≤ S.disp := hOffsets
    unfold mainFrame
    omega
  have hBelow : 16+oracleLightCoefficientEntry.size 19 ≤ S.disp := by
    have hh := oracleCompilerDisp_lower P 19 main
    change oracleCompilerBodiesPos 19 main ≤ S.disp at hh
    simp only [oracleCompilerBodiesPos,main,Stmt.size] at hh
    omega
  have hComp := oracleLightCoefficientCompiler_prefix_tracked S rfl rfl hNative
  obtain ⟨startRun,startTrace,B⟩ := oracleLightCompilerBootstrap_main S d _ oracleLightCoefficientEntry
    hInput (by change 3 ≤ 19; decide) hPool S.inRange_neg_one hPos.bootstrap hPos.enter hPos.startup hPos.startReturn
    hCode hBelow oracleLightCoefficientFrameWidths.1 hBounded hRoom
  obtain ⟨out,_,ready,F,hTrace,hLive⟩ := oracleCompilerTracked_afterBoot S hComp Set.Subset.rfl B
  exact ⟨out,_,ready,Nat.add_le_add_left F.le _,startRun.trans F.run,
    startTrace.trans startRun hTrace,F.rel,hLive⟩

end APSPResearch

end

/-! ### merged from `OracleLightRankedLookupInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1500000 in
/-- Track the actual ranked decoder. The live branch initializes remainder
scratch, reads the supplied binary powers, then reads the coefficient;
the padded branch returns without any heap access. -/
theorem oracleLightWalshRankedLookup_initialized
    {lim : Limits} {P : Program}
    {d t pMod pQuot pLookup base n p width start vertices rank freq fr powers bits V : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hl : P[pLookup]? = some walshNativeLookupBody)
    (hmod : Emod.Pre lim p V fr) (hRankBound : rank ≤ V)
    (hVertices : vertices ≤ 2^bits) (hMax : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hPowFit : powers+bits ≤ fr)
    (hPowLive : OracleWalshInitializedRange r powers bits)
    (hFreq : freq < width)
    (hTable : OracleWalshInitializedRange r base ((n*p*width : ℕ) : ℤ))
    (h : Exec lim P d (walshRankedNativeLookupBody pMod pQuot pLookup)
      ⟨frame [base,n,p,width,start,vertices,rank,freq,fr,powers,bits],μ⟩ out t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshRankedNativeLookupBody pMod pQuot pLookup)
      ⟨frame [base,n,p,width,start,vertices,rank,freq,fr,powers,bits],μ⟩ out t r r' := by
  unfold walshRankedNativeLookupBody at h ⊢
  cases h with
  | iteFalse hSafe hPad hZero =>
    cases hZero with
    | set hZeroSafe => exact ⟨r,.iteFalse hSafe hPad (by trivial) (.set hZeroSafe trivial)⟩
  | iteTrue hSafe hLive hRun =>
    have hRank : rank < vertices*p := by
      have hZ : (rank : ℤ) < (vertices : ℤ)*p := by simpa [Cond.Holds,Expr.val,Op.eval,frame] using hLive
      exact_mod_cast hZ
    have hp := hmod.mod_pos
    have hQuot : rank/p < 2^bits := ((Nat.div_lt_iff_lt_mul hp).mpr hRank).trans_le hVertices
    have hAbs : |(rank : ℤ)| ≤ (V : ℤ) := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hRankBound
    cases hRun with
    | seq hRem hTail =>
      have hRemPost := oracleLightNativeCall_post
        (emod_meets (μ := μ) (d := d+1) hm hmod hAbs) hRem
      cases hRem with
      | @call _ _ remOut _ _ _ _ _ hRemSafe hRemCode hRemDepth hRemRun =>
        rw [hm,Option.some.injEq] at hRemCode
        cases hRemCode
        obtain ⟨r',hRemTrack⟩ := oracleLightEmod_initialized (r := r) hRemRun
        have hRemValue : remOut.loc 0 = ((rank%p : ℕ) : ℤ) := by
          simpa [Function.update_self,Int.natCast_emod] using hRemPost.1
        have hKeep : Kept μ remOut.mem fr := hRemPost.2
        have hPow' : Seg remOut.mem powers (powList 2 bits) := by
          apply hPow.congr
          intro i hi
          rw [length_powList] at hi
          exact hKeep _ (by omega)
        have hSplit : (rank : ℤ)-((rank%p : ℕ) : ℤ) = (p : ℤ)*((rank/p : ℕ) : ℤ) := by
          have heq : (p : ℤ)*((rank/p : ℕ) : ℤ)+((rank%p : ℕ) : ℤ) = rank := by
            exact_mod_cast Nat.div_add_mod rank p
          omega
        have hSplitZ : (rank : ℤ)-(rank : ℤ)%(p : ℤ) = (p : ℤ)*((rank : ℤ)/(p : ℤ)) := by
          simpa only [Int.natCast_emod,Int.natCast_ediv] using hSplit
        have hQuotSpec := exactQuotient_meets (d := d+1) (scale := p) hq hp
          hQuot hPow' (by have := hmod.free; omega) hmod.space hMax
        cases hTail with
        | seq hDivide hLookup =>
          have hDividePost := oracleLightNativeCall_post (p := pQuot) (retSlot := 12)
            (by simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hRemValue,hSplit,hSplitZ] using hQuotSpec) hDivide
          cases hDivide with
          | @call _ _ quotOut _ _ _ _ _ hDivideSafe hDivideCode hDivideDepth hDivideRun =>
            rw [hq,Option.some.injEq] at hDivideCode
            cases hDivideCode
            have hQuotValue : quotOut.loc 0 = ((rank/p : ℕ) : ℤ) := by
              simpa only [Function.update_self,Int.natCast_ediv] using hDividePost.1
            have hQuotTrack := oracleLightExactQuotient_initialized (r := r') hDivideRun (by
              intro i hi hlt
              apply hRemTrack.keeps
              apply hPowLive i hi
              simpa [Expr.val,frame,Function.update_of_ne] using hlt)
            cases hLookup with
            | call hLookupSafe hLookupCode hLookupDepth hLookupRun =>
              rw [hl,Option.some.injEq] at hLookupCode
              cases hLookupCode
              have hLookupArgs :
                  [v 0,v 1,v 2,v 3,v 4 +' v 12,v 11,v 7].map (·.val
                    ⟨Function.update (Function.update (frame [base,n,p,width,start,vertices,rank,freq,fr,powers,bits])
                      11 (remOut.loc 0)) 12 (quotOut.loc 0),quotOut.mem⟩) =
                    [(base : ℤ),n,p,width,((start+rank/p : ℕ) : ℤ),((rank%p : ℕ) : ℤ),freq] := by
                simp [Expr.val,Op.eval,frame,Function.update_of_ne,hRemValue,hQuotValue,Nat.cast_add]
              rw [hLookupArgs] at hLookupRun
              have hLookupTrack := oracleLightWalshNativeLookup_initialized
                (fun _ => Nat.mod_lt _ hp) hFreq (hTable.mono hRemTrack.keeps) hLookupRun
              refine ⟨r',.iteTrue hSafe hLive (by trivial) (.seq
                (.call hRemSafe (by simp [OracleNativeExpressionReads]) hm hRemDepth hRemTrack)
                (.seq (.call hDivideSafe (by simp [OracleNativeExpressionReads]) hq hDivideDepth hQuotTrack)
                  (.call hLookupSafe (by simp [OracleNativeExpressionReads]) hl hLookupDepth ?_)))⟩
              rw [hLookupArgs]
              exact hLookupTrack

set_option maxHeartbeats 1400000 in
/-- Load the actual nine-word ranked lookup context and execute the decoder
with the live coefficient and power ranges supplied by the producer. -/
theorem oracleLightWalshRankedLookupContext_initialized
    {lim : Limits} {P : Program}
    {d t pRanked pMod pQuot pLookup ctx base n p width start vertices rank freq fr powers bits V : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hc : P[pRanked]? = some (walshRankedNativeLookupBody pMod pQuot pLookup))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hl : P[pLookup]? = some walshNativeLookupBody)
    (hFields : Seg μ ctx [base,n,p,width,start,vertices,fr,powers,bits])
    (hContext : OracleWalshInitializedRange r ctx 9)
    (hmod : Emod.Pre lim p V fr) (hRankBound : rank ≤ V)
    (hVertices : vertices ≤ 2^bits) (hMax : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hPowFit : powers+bits ≤ fr)
    (hPowLive : OracleWalshInitializedRange r powers bits)
    (hFreq : freq < width)
    (hTable : OracleWalshInitializedRange r base ((n*p*width : ℕ) : ℤ))
    (h : Exec lim P d (walshRankedLookupContextBody pRanked)
      ⟨frame [ctx,rank,freq],μ⟩ out t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshRankedLookupContextBody pRanked)
      ⟨frame [ctx,rank,freq],μ⟩ out t r r' := by
  unfold walshRankedLookupContextBody at h ⊢
  cases h with
  | call hSafe hCode hDepth hRun =>
    rw [hc,Option.some.injEq] at hCode
    cases hCode
    have hField0 : μ ctx = (base : ℤ) := hFields 0 (by change 0 < 9; decide)
    have hField1 : μ (ctx+1) = (n : ℤ) := hFields 1 (by change 1 < 9; decide)
    have hField2 : μ (ctx+2) = (p : ℤ) := hFields 2 (by change 2 < 9; decide)
    have hField3 : μ (ctx+3) = (width : ℤ) := hFields 3 (by change 3 < 9; decide)
    have hField4 : μ (ctx+4) = (start : ℤ) := hFields 4 (by change 4 < 9; decide)
    have hField5 : μ (ctx+5) = (vertices : ℤ) := hFields 5 (by change 5 < 9; decide)
    have hField6 : μ (ctx+6) = (fr : ℤ) := hFields 6 (by change 6 < 9; decide)
    have hField7 : μ (ctx+7) = (powers : ℤ) := hFields 7 (by change 7 < 9; decide)
    have hField8 : μ (ctx+8) = (bits : ℤ) := hFields 8 (by change 8 < 9; decide)
    have hAddr1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
    have hAddr2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
    have hAddr3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
    have hAddr4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
    have hAddr5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
    have hAddr6 : ((ctx : ℤ)+6).toNat = ctx+6 := by omega
    have hAddr7 : ((ctx : ℤ)+7).toNat = ctx+7 := by omega
    have hAddr8 : ((ctx : ℤ)+8).toNat = ctx+8 := by omega
    have hArgs :
        [M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
          M (v 0 +' k 4),M (v 0 +' k 5),v 1,v 2,M (v 0 +' k 6),M (v 0 +' k 7),M (v 0 +' k 8)].map
          (·.val ⟨frame [ctx,rank,freq],μ⟩) =
        [(base : ℤ),n,p,width,start,vertices,rank,freq,fr,powers,bits] := by
      simp [frame,Expr.val,Op.eval,hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,hAddr8,
        hField0,hField1,hField2,hField3,hField4,hField5,hField6,hField7,hField8]
    rw [hArgs] at hRun
    obtain ⟨r',hTrack⟩ := oracleLightWalshRankedLookup_initialized hm hq hl hmod
      hRankBound hVertices hMax hPow hPowFit hPowLive hFreq hTable hRun
    refine ⟨r',.call hSafe ?_ hc hDepth ?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals
        first
        | trivial
        | simpa [OracleNativeExpressionReads,Expr.val,frame] using hContext 0 (by decide) (by decide)
        | exact ⟨⟨trivial,trivial⟩,hContext _ (by norm_num [Expr.val]) (by norm_num [Expr.val])⟩
    · rw [hArgs]
      exact hTrack

end APSPResearch

end

/-! ### merged from `OracleLightLocatorRankInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def walshLocatorParityRound : Stmt :=
  .ite (M (v 1 +' v 5) =' v 3)
    (.ite (M (v 0 +' v 5) =' k 1) (.set 4 (k 1 -' v 4)) .skip) .skip

private theorem walshLocatorParityRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hWord : a.loc 1+a.loc 5 ∈ r) (hRow : a.loc 0+a.loc 5 ∈ r)
    (h : Exec lim P d walshLocatorParityRound a b t) :
    OracleNativeInitializedExec lim P d walshLocatorParityRound a b t r r ∧ b.mem = a.mem ∧
      ∀ i ≠ 4, b.loc i = a.loc i := by
  unfold walshLocatorParityRound at h ⊢
  cases h with
  | iteFalse hs hc hs' =>
    cases hs'
    exact ⟨.iteFalse hs hc (by exact ⟨⟨⟨trivial,trivial⟩,hWord⟩,trivial⟩) .skip,rfl,fun _ _ => rfl⟩
  | iteTrue hs hc h =>
    have hw : OracleNativeConditionReads a r (M (v 1 +' v 5) =' v 3) := by
      exact ⟨⟨⟨trivial,trivial⟩,hWord⟩,trivial⟩
    have hr : OracleNativeConditionReads a r (M (v 0 +' v 5) =' k 1) := by
      exact ⟨⟨⟨trivial,trivial⟩,hRow⟩,trivial⟩
    cases h with
    | iteFalse hs' hc' h =>
      cases h
      exact ⟨.iteTrue hs hc hw (.iteFalse hs' hc' hr .skip),rfl,fun _ _ => rfl⟩
    | iteTrue hs' hc' h =>
      cases h with
      | set hSet =>
        exact ⟨.iteTrue hs hc hw (.iteTrue hs' hc' hr (.set hSet (by trivial))),rfl,
          fun _ hi => Function.update_of_ne hi ..⟩

private theorem walshLocatorParityLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 5 <' v 2) (walshLocatorParityRound ;; .set 5 (v 5 +' k 1)))
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRow : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hIdx : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      have hi : before.loc 5 < before.loc 2 := hc
      obtain ⟨hCore',hMem,hLoc⟩ := walshLocatorParityRound_initialized
        (hWord _ hIdx hi) (hRow _ hIdx hi) hCore
      cases hInc with
      | set hSafe =>
        obtain ⟨hTail,hTailMem⟩ := ih rfl
          (by simpa [Function.update_of_ne,hLoc 1 (by decide),hLoc 2 (by decide)] using hWord)
          (by simpa [Function.update_of_ne,hLoc 0 (by decide),hLoc 2 (by decide)] using hRow)
          (by simp [Expr.val,Op.eval,hLoc 5 (by decide)]; omega)
        exact ⟨.whileTrue hs hc (by trivial) (.seq hCore' (.set hSafe (by trivial))) hTail,
          hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The parity loop reads its word and matrix row within the actual column
count and leaves all memory unchanged. -/
theorem oracleLightWalshLocatorParityRow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRow : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (h : Exec lim P d walshLocatorParityRowBody a b t) :
    OracleNativeInitializedExec lim P d walshLocatorParityRowBody a b t r r ∧ b.mem = a.mem := by
  unfold walshLocatorParityRowBody at h ⊢
  cases h with
  | seq hFor hFinish =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hSafe =>
        obtain ⟨hLoop',hMem⟩ := walshLocatorParityLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hWord)
          (by simpa [Function.update_of_ne] using hRow)
          (by simp [Expr.val])
        cases hFinish with
        | set hFin => exact ⟨.seq (.seq (.set hSafe (by trivial)) hLoop') (.set hFin (by trivial)),hMem⟩


private def walshLocatorRankRound (pRow : ℕ) : Stmt :=
  .call pRow [v 0 +' v 7 *' v 2,v 1,v 2,v 3] 8 ;;
  .set 5 (v 5 +' v 8 *' v 6) ;;
  .set 6 (v 6 +' v 6)

private theorem walshLocatorRankLoop_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (hLink : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 7 <' v 4) (walshLocatorRankRound pRow ;; .set 7 (v 7 +' k 1)))
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      OracleWalshInitializedRange r (a.loc 0+i*a.loc 2) (a.loc 2))
    (hIdx : 0 ≤ a.loc 7) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      unfold walshLocatorRankRound at hCore
      cases hCore with
      | seq hCall hTail =>
        cases hCall with
        | call hSafe hCode hDepth hRun =>
          rw [hLink,Option.some.injEq] at hCode
          cases hCode
          have hI : before.loc 7 < before.loc 4 := hc
          obtain ⟨hRow,hMem⟩ := oracleLightWalshLocatorParityRow_initialized
            (by simpa [frame,Expr.val] using hWord)
            (by simpa [frame,Expr.val,Op.eval] using hRows _ hIdx hI) hRun
          cases hTail with
          | seq hAcc hDouble =>
            cases hAcc with
            | set hAccSafe =>
              cases hDouble with
              | set hDoubleSafe =>
                cases hInc with
                | set hIncSafe =>
                  obtain ⟨hTail',hTailMem⟩ := ih rfl
                    (by simpa [Function.update_of_ne] using hWord)
                    (by simpa [Function.update_of_ne] using hRows)
                    (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
                  exact ⟨.whileTrue hs hc (by trivial) (.seq
                    (.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hLink hDepth hRow)
                      (.seq (.set hAccSafe (by trivial)) (.set hDoubleSafe (by trivial))))
                    (.set hIncSafe (by trivial))) hTail',hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- Every row in the actual rank scan reads from the same initialized raw
word and its own initialized matrix row. -/
theorem oracleLightWalshLocatorRank_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ}
    (hLink : P[pRow]? = some walshLocatorParityRowBody)
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      OracleWalshInitializedRange r (a.loc 0+i*a.loc 2) (a.loc 2))
    (h : Exec lim P d (walshLocatorRankBody pRow) a b t) :
    OracleNativeInitializedExec lim P d (walshLocatorRankBody pRow) a b t r r ∧ b.mem = a.mem := by
  unfold walshLocatorRankBody at h ⊢
  cases h with
  | seq hPower hTail =>
    cases hPower with
    | set hPowerSafe =>
      cases hTail with
      | seq hFor hFinish =>
        cases hFor with
        | seq hInit hLoop =>
          cases hInit with
          | set hSafe =>
            obtain ⟨hLoop',hMem⟩ := walshLocatorRankLoop_initialized hLink hLoop rfl
              (by simpa [Function.update_of_ne] using hWord)
              (by simpa [Function.update_of_ne] using hRows)
              (by simp [Expr.val])
            cases hFinish with
            | set hFin =>
              exact ⟨.seq (.set hPowerSafe (by trivial))
                (.seq (.seq (.set hSafe (by trivial)) hLoop') (.set hFin (by trivial))),hMem⟩

private theorem locatorRankCall_initialized
    {lim : Limits} {P : Program} {d t pRank pRow ret matrix ptr cols letter rows value time : ℕ}
    {a b : State} {r : Set ℤ} {args : List Expr}
    (hLink : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hArgs : args.map (·.val a) = [(matrix : ℤ),ptr,cols,letter,rows])
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads a r e)
    (hWord : OracleWalshInitializedRange r ptr cols)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < rows → OracleWalshInitializedRange r (matrix+i*cols) cols)
    (hSpec : Meets lim P pRank (d+1) [matrix,ptr,cols,letter,rows] a.mem time
      (fun ret out => ret = (value : ℤ) ∧ out = a.mem))
    (h : Exec lim P d (.call pRank args ret) a b t) :
    OracleNativeInitializedExec lim P d (.call pRank args ret) a b t r r ∧
      b.loc ret = (value : ℤ) ∧ b.mem = a.mem ∧ ∀ j ≠ ret, b.loc j = a.loc j := by
  have hPost := oracleLightNativeCall_post (hArgs.symm ▸ hSpec) h
  cases h with
  | call hSafe hProc hDepth hRun =>
    rw [hLink,Option.some.injEq] at hProc
    cases hProc
    rw [hArgs] at hRun
    obtain ⟨hTrack,_⟩ := oracleLightWalshLocatorRank_initialized hRow
      (by simpa [frame] using hWord) (by simpa [frame] using hRows) hRun
    refine ⟨.call hSafe hReads hLink hDepth ?_,hPost.1,hPost.2,?_⟩
    · rw [hArgs]
      exact hTrack
    · exact fun j hj => Function.update_of_ne hj ..

set_option maxHeartbeats 1700000 in
/-- The three locator scans are shared by the packed and physical routes.
The continuation receives their exact register values and unchanged memory. -/
theorem oracleLightWalshLocatorRankPrefix_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow gamma xi normal opposite M k ctx a b f fuelA fuelB fuelF : ℕ}
    {μ : ℕ → ℤ} {out : State} {tail : Stmt} {r : Set ℤ}
    (right : Bool)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hNormal : OracleWalshInitializedRange r normal ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r opposite ((M+k : ℕ) : ℤ))
    (hGamma : ∀ i : ℤ, 0 ≤ i → i < M →
      OracleWalshInitializedRange r (gamma+i*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ))
    (hXi : ∀ i : ℤ, 0 ≤ i → i < k →
      OracleWalshInitializedRange r (xi+i*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ))
    (hA : Meets lim P pRank (d+1) [gamma,normal,((M+k : ℕ) : ℤ),3,M] μ fuelA
      (fun ret mem => ret = (a : ℤ) ∧ mem = μ))
    (hB : Meets lim P pRank (d+1) [gamma,opposite,((M+k : ℕ) : ℤ),2,M] μ fuelB
      (fun ret mem => ret = (b : ℤ) ∧ mem = μ))
    (hF : Meets lim P pRank (d+1) [xi,opposite,((M+k : ℕ) : ℤ),1,k] μ fuelF
      (fun ret mem => ret = (f : ℤ) ∧ mem = μ))
    (h : Exec lim P d (.call pRank [v 0,v 2,v 6,Light.k 3,v 4] 10 ;;
      .call pRank [v 0,v 3,v 6,Light.k 2,v 4] 11 ;;
      .call pRank [v 1,v 3,v 6,Light.k 1,v 5] 12 ;; tail)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t)
    (hContinue : ∀ state work,
      state.mem = μ → state.loc 7 = (((2^M : ℕ) : ℤ)) →
      state.loc 8 = walshLocatorBitWord right → state.loc 9 = (ctx : ℤ) →
      state.loc 10 = (a : ℤ) → state.loc 11 = (b : ℤ) → state.loc 12 = (f : ℤ) →
      Exec lim P d tail state out work →
      ∃ final, OracleNativeInitializedExec lim P d tail state out work r final) :
    ∃ final, OracleNativeInitializedExec lim P d (.call pRank [v 0,v 2,v 6,Light.k 3,v 4] 10 ;;
      .call pRank [v 0,v 3,v 6,Light.k 2,v 4] 11 ;;
      .call pRank [v 1,v 3,v 6,Light.k 1,v 5] 12 ;; tail)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t r final := by
  cases h with
  | @seq _ _ afterA _ _ _ _ _ ha ht =>
    obtain ⟨ha',haVal,haMem,haLoc⟩ := locatorRankCall_initialized hRank hRow
      (by simp [Expr.val,frame]) (by simp [OracleNativeExpressionReads]) hNormal hGamma hA ha
    change afterA.mem = μ at haMem
    cases ht with
    | @seq _ _ afterB _ _ _ _ _ hb ht =>
      obtain ⟨hb',hbVal,hbMem,hbLoc⟩ := locatorRankCall_initialized (letter := 2) hRank hRow
        (by simp [Expr.val,frame,haLoc 0 (by decide),haLoc 3 (by decide),
          haLoc 6 (by decide),haLoc 4 (by decide)]) (by simp [OracleNativeExpressionReads])
        hOpposite hGamma (by simpa [haMem] using hB) hb
      have hMemB : afterB.mem = μ := hbMem.trans haMem
      have hLocB (j : ℕ) (h10 : j ≠ 10) (h11 : j ≠ 11) :=
        (hbLoc j h11).trans (haLoc j h10)
      cases ht with
      | @seq _ _ afterF _ _ branch _ tBranch hf hBranch =>
        obtain ⟨hf',hfVal,hfMem,hfLoc⟩ := locatorRankCall_initialized (letter := 1) hRank hRow
          (by simp [Expr.val,frame,hLocB 1 (by decide) (by decide),hLocB 3 (by decide) (by decide),
            hLocB 5 (by decide) (by decide),hLocB 6 (by decide) (by decide)])
          (by simp [OracleNativeExpressionReads]) hOpposite hXi (by simpa [hMemB] using hF) hf
        have hMem : afterF.mem = μ := hfMem.trans hMemB
        have hLoc (j : ℕ) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :=
          (hfLoc j h12).trans (hLocB j h10 h11)
        have h8 := hLoc 8 (by decide) (by decide) (by decide)
        have h9 := hLoc 9 (by decide) (by decide) (by decide)
        have h7 := hLoc 7 (by decide) (by decide) (by decide)
        have h10 := (hfLoc 10 (by decide)).trans ((hbLoc 10 (by decide)).trans haVal)
        have h11 := (hfLoc 11 (by decide)).trans hbVal
        obtain ⟨final,hTrack⟩ := hContinue _ _ hMem h7 h8 h9 h10 h11 hfVal hBranch
        exact ⟨final,.seq ha' (.seq hb' (.seq hf' hTrack))⟩

set_option maxHeartbeats 1700000 in
/-- Compose the three actual locator scans, selecting the live middle rank
with the branch's original ordering. The context consumes their exact
ranks, with its input memory untouched by the scans. -/
theorem oracleLightWalshBandLocatorRanks_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pSink pRanked gamma xi normal opposite M k ctx a b f fuelA fuelB fuelF : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hSink : P[pSink]? = some (walshRankedLookupContextBody pRanked))
    (hNormal : OracleWalshInitializedRange r normal ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r opposite ((M+k : ℕ) : ℤ))
    (hGamma : ∀ i : ℤ, 0 ≤ i → i < M →
      OracleWalshInitializedRange r (gamma+i*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ))
    (hXi : ∀ i : ℤ, 0 ≤ i → i < k →
      OracleWalshInitializedRange r (xi+i*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ))
    (hA : Meets lim P pRank (d+1) [gamma,normal,((M+k : ℕ) : ℤ),3,M] μ fuelA
      (fun ret mem => ret = (a : ℤ) ∧ mem = μ))
    (hB : Meets lim P pRank (d+1) [gamma,opposite,((M+k : ℕ) : ℤ),2,M] μ fuelB
      (fun ret mem => ret = (b : ℤ) ∧ mem = μ))
    (hF : Meets lim P pRank (d+1) [xi,opposite,((M+k : ℕ) : ℤ),1,k] μ fuelF
      (fun ret mem => ret = (f : ℤ) ∧ mem = μ))
    (h : Exec lim P d (walshBandLocatorRanksBody pRank pSink)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t)
    (hContinue : ∀ after time,
      let rank := if right then a+2^M*b else b+2^M*a
      Exec lim P (d+1) (walshRankedLookupContextBody pRanked) ⟨frame [ctx,rank,f],μ⟩ after time →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshRankedLookupContextBody pRanked)
        ⟨frame [ctx,rank,f],μ⟩ after time r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorRanksBody pRank pSink)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t r final := by
  unfold walshBandLocatorRanksBody at h ⊢
  refine oracleLightWalshLocatorRankPrefix_initialized right hRank hRow hNormal hOpposite
    hGamma hXi hA hB hF h ?_
  intro afterF tBranch hMem h7 h8 h9 h10 h11 h12 hBranch
  cases hBranch with
  | iteTrue hSafe hTrue hCall =>
    have hRight : right = true := by
      cases right <;> simp [Cond.Holds,Expr.val,frame,h8,walshLocatorBitWord] at hTrue ⊢
    cases hCall with
    | @call _ _ target _ _ _ _ time hArg hProc hDepth hRun =>
      rw [hSink,Option.some.injEq] at hProc
      cases hProc
      have hMap : [v 9,v 10 +' v 7 *' v 11,v 12].map (·.val afterF) =
          ([(ctx : ℤ),((a+2^M*b : ℕ) : ℤ),f] : List ℤ) := by
        simp [Expr.val,Op.eval,frame,h9,h7,h10,h11,h12,Nat.cast_add,Nat.cast_mul]
      have h := hContinue target time
      simp only [hRight,ite_true] at h
      obtain ⟨final,hTrack⟩ := h (by simpa only [hMap,hMem] using hRun)
      exact ⟨final,.iteTrue hSafe hTrue (by trivial)
        (.call hArg (by simp [OracleNativeExpressionReads]) hSink hDepth
          (by simpa only [hMap,hMem] using hTrack))⟩
  | iteFalse hSafe hFalse hCall =>
    have hRight : right = false := by
      cases right <;> simp [Cond.Holds,Expr.val,frame,h8,walshLocatorBitWord] at hFalse ⊢
    cases hCall with
    | @call _ _ target _ _ _ _ time hArg hProc hDepth hRun =>
      rw [hSink,Option.some.injEq] at hProc
      cases hProc
      have hMap : [v 9,v 11 +' v 7 *' v 10,v 12].map (·.val afterF) =
          ([(ctx : ℤ),((b+2^M*a : ℕ) : ℤ),f] : List ℤ) := by
        simp [Expr.val,Op.eval,frame,h9,h7,h10,h11,h12,Nat.cast_add,Nat.cast_mul]
      have h := hContinue target time
      simp only [hRight,Bool.false_eq_true,ite_false] at h
      obtain ⟨final,hTrack⟩ := h (by simpa only [hMap,hMem] using hRun)
      exact ⟨final,.iteFalse hSafe hFalse (by trivial)
        (.call hArg (by simp [OracleNativeExpressionReads]) hSink hDepth
          (by simpa only [hMap,hMem] using hTrack))⟩


set_option maxHeartbeats 2000000 in
/-- A complete native band query reads locator matrices and words, evaluates
their ranks, and then reads a live coefficient, or returns zero for padding. -/
theorem oracleLightWalshBandLookup_initialized
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hp : 0 < x.p) (right : Bool)
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRanked pMod pQuot pLookup gamma xi normalPtr oppositePtr ctx
      base fr powers bits : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := layout.outerBits
    let cols := M+k
    ∀ (Γ : Matrix (Fin M) (Fin cols) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin cols) (ZMod 2))
      (normal : Fin cols → Fin 4) (opposite : Fin cols → Fin 3),
    P[pRank]? = some (walshLocatorRankBody pRow) →
    P[pRow]? = some walshLocatorParityRowBody →
    P[pCtx]? = some (walshRankedLookupContextBody pRanked) →
    P[pRanked]? = some (walshRankedNativeLookupBody pMod pQuot pLookup) →
    P[pMod]? = some emodBody → P[pQuot]? = some exactQuotientBody →
    P[pLookup]? = some walshNativeLookupBody →
    d+1 < lim.depth →
    (∀ j : Fin cols, μ (normalPtr+j.val) = ((normal j).val : ℤ)) →
    (∀ j : Fin cols, μ (oppositePtr+j.val) = ((opposite j).val : ℤ)) →
    (∀ (i : Fin M) (j : Fin cols), μ (gamma+i.val*cols+j.val) = ((Γ i j).val : ℤ)) →
    (∀ (i : Fin k) (j : Fin cols), μ (xi+i.val*cols+j.val) = ((Ξ i j).val : ℤ)) →
    normalPtr+cols ≤ lim.space → oppositePtr+cols ≤ lim.space →
    gamma+M*cols ≤ lim.space → xi+k*cols ≤ lim.space →
    (4 : ℤ) ≤ lim.word → ((2^k : ℕ) : ℤ) ≤ lim.word →
    Emod.Pre lim x.p (2^M*2^M) fr →
    walshMiddleBlockVertices x index ≤ 2^bits → (x.p : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    Seg μ ctx [base,x.n,x.p,2^k,walshMiddleBlockStart x index,walshMiddleBlockVertices x index,fr,powers,bits] →
    OracleWalshInitializedRange r ctx 9 → OracleWalshInitializedRange r powers bits →
    OracleWalshInitializedRange r base ((x.n*x.p*2^k : ℕ) : ℤ) →
    OracleWalshInitializedRange r normalPtr cols → OracleWalshInitializedRange r oppositePtr cols →
    OracleWalshInitializedRange r gamma ((M*cols : ℕ) : ℤ) →
    OracleWalshInitializedRange r xi ((k*cols : ℕ) : ℤ) →
    Exec lim P d (walshBandLocatorRanksBody pRank pCtx)
      ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,(cols : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorRanksBody pRank pCtx)
      ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,(cols : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t r final := by
  intro layout M k cols Γ Ξ normal opposite hRank hRow hCtx hRanked hMod hQuot hLookup
    hDepth hN hO hΓ hΞ hNFit hOFit hΓFit hΞFit hFour hOuter hPre hVertices hMax hPow hPowFit
    hFields hContext hPowLive hTable hNormal hOpposite hGamma hXi hRun
  let a := (walshWordIndex M (walshRawAddress Γ normal 3)).val
  let b := (walshWordIndex M (walshRawAddress Γ opposite 2)).val
  let f := (walshWordIndex k (walshRawAddress Ξ opposite 1)).val
  have hInner : ((2^M : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^M ≤ (2 : ℕ)^M*2^M := Nat.le_mul_of_pos_right _ (by positivity)
    have hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word := by have := hPre.word; omega
    exact (Int.ofNat_le.mpr hh).trans hCap
  have hM : (M : ℤ) ≤ lim.word := by
    have hh : M ≤ 2^M := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact (Int.ofNat_le.mpr hh).trans hInner
  have hK : (k : ℤ) ≤ lim.word := by
    have hh : k ≤ 2^k := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact (Int.ofNat_le.mpr hh).trans hOuter
  have ha := walshLocatorRank_matvec_meets (d := d+1) normal Γ 3 hRank hRow (by omega)
    hN hΓ hFour hNFit hΓFit hPre.space hM hInner
  have hb := walshLocatorRank_matvec_meets (d := d+1) opposite Γ 2 hRank hRow (by omega)
    hO hΓ (by omega) hOFit hΓFit hPre.space hM hInner
  have hf := walshLocatorRank_matvec_meets (d := d+1) opposite Ξ 1 hRank hRow (by omega)
    hO hΞ (by omega) hOFit hΞFit hPre.space hK hOuter
  have hRowRange {m ptr : ℕ} (hGrid : OracleWalshInitializedRange r ptr ((m*cols : ℕ) : ℤ))
      (i : ℤ) (hi : 0 ≤ i) (hil : i < m) :
      OracleWalshInitializedRange r (ptr+i*(cols : ℤ)) cols := by
    intro j hj hjl
    have hm : (i+1)*(cols : ℤ) ≤ (m : ℤ)*cols :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hs : i*(cols : ℤ)+j < (m : ℤ)*cols := by rw [add_mul,one_mul] at hm; omega
    have hn := hGrid (i*(cols : ℤ)+j) (by positivity) (by exact_mod_cast hs)
    simpa only [add_assoc] using hn
  refine oracleLightWalshBandLocatorRanks_initialized (a := a) (b := b) (f := f)
    right hRank hRow hCtx hNormal hOpposite (hRowRange hGamma) (hRowRange hXi) ha hb hf hRun ?_
  intro after work
  dsimp only
  intro hRun'
  have hr : (if right then a+2^M*b else b+2^M*a) ≤ (2^M*2^M : ℕ) := by
    have hPair (u v : ℕ) (hu : u < 2^M) (hv : v < 2^M) : u+2^M*v ≤ (2^M*2^M : ℕ) := by
      have hh := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hv)
      rw [Nat.mul_succ] at hh
      omega
    have ha' : a < 2^M := (walshWordIndex M _).isLt
    have hb' : b < 2^M := (walshWordIndex M _).isLt
    cases right
    · exact hPair b a hb' ha'
    · exact hPair a b ha' hb'
  exact oracleLightWalshRankedLookupContext_initialized hRanked hMod hQuot hLookup hFields
    hContext hPre hr hVertices hMax hPow hPowFit hPowLive (walshWordIndex k _).isLt hTable hRun'

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Two side rows for the left cache and the negated right cache. -/
def walshDenseSweepSideTableBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (k 1) ;;
  .store (v 0 +' k 2) (v 2) ;;
  .store (v 0 +' k 3) (k 0 -' v 3) ;;
  .set 0 (k 0)

theorem walshDenseSweepSideTable_meets {lim : Limits} {P : Program}
    {d entry dst bc ac side : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some walshDenseSweepSideTableBody)
    (hDst : dst+4 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (_hBC : (bc : ℤ) ≤ lim.word) (_hAC : (ac : ℤ) ≤ lim.word)
    (hSide : (side : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,bc,ac,side] μ 45 (fun ret out =>
      ret = 0 ∧ out dst = (bc : ℤ) ∧ out (dst+1) = 1 ∧ out (dst+2) = (ac : ℤ) ∧
      out (dst+3) = -(side : ℤ) ∧ SameOutside μ out dst 4) := by
  apply Meets.of_body he
  unfold walshDenseSweepSideTableBody
  light_store dst (bc : ℤ)
  light_store (dst+1) (1 : ℤ)
  light_store (dst+2) (ac : ℤ)
  light_store (dst+3) (-(side : ℤ))
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro i hi
    unfold Outside at hi
    change Function.update
      (Function.update (Function.update (Function.update μ dst (bc : ℤ)) (dst+1) 1)
        (dst+2) (ac : ℤ)) (dst+3) (-(side : ℤ)) i = μ i
    simp only [Function.update_of_ne (by omega : i ≠ dst+3),
      Function.update_of_ne (by omega : i ≠ dst+2),Function.update_of_ne (by omega : i ≠ dst+1),
      Function.update_of_ne (by omega : i ≠ dst)]

/-- Emit the native start and truncated vertex count for each live block. -/
def walshDenseSweepBlockTableBody : Stmt :=
  .for 4 (v 3) (
    .set 5 (v 0 +' k 2 *' v 4) ;;
    .set 6 (v 4 *' v 2) ;;
    .set 7 (v 1 -' v 6) ;;
    .store (v 5) (v 6) ;;
    .ite (v 7 <' v 2)
      (.store (v 5 +' k 1) (v 7))
      (.store (v 5 +' k 1) (v 2))) ;;
  .set 0 (v 3)

def walshDenseSweepBlockTableTime (blocks : ℕ) : ℕ := 80*blocks+20

theorem walshDenseSweepBlockTable_meets {lim : Limits} {P : Program}
    {d entry dst n s blocks : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some walshDenseSweepBlockTableBody)
    (hLive : ∀ b < blocks, b*s < n)
    (hDst : dst+2*blocks ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hN : (n : ℤ) ≤ lim.word) (_hS : (s : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,n,s,blocks] μ (walshDenseSweepBlockTableTime blocks)
      (fun ret out => ret = (blocks : ℤ) ∧
        (∀ b < blocks, out (dst+2*b) = ((b*s : ℕ) : ℤ) ∧
          out (dst+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) ∧
        SameOutside μ out dst (2*blocks)) := by
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, mem (dst+2*b) = ((b*s : ℕ) : ℤ) ∧
      mem (dst+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) ∧
    SameOutside μ mem dst (2*blocks)
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold walshDenseSweepBlockTableBody walshDenseSweepBlockTableTime
  refine Ends.next (80*blocks+10) (Ends.forScratch [5,6,7] Inv blocks 65
    ⟨by simp,SameOn.refl⟩ ?_ ?_ ?_ (by simp) (by simp) hBlocks ?_) ?_
  · intro j loc mem hj hInv
    have hJ := hLive j hj
    let addr := dst+2*j
    let start := j*s
    let rem := n-start
    have hStart : start < n := hJ
    have hSub : (rem : ℤ) = (n : ℤ)-(start : ℤ) := Nat.cast_sub hStart.le
    have hNext : Inv (j+1)
        (Function.update (Function.update mem addr (start : ℤ)) (addr+1) ((min s rem : ℕ) : ℤ)) := by
      obtain ⟨hRows,hFrame⟩ := hInv
      refine ⟨?_,?_⟩
      · intro b hb
        by_cases hEq : b = j
        · subst b
          exact ⟨by simp [addr,start],
            by simp [addr,start,rem]⟩
        · have hl : b < j := by omega
          obtain ⟨h0,h1⟩ := hRows b hl
          have ht : dst+2*b+1 < addr := by dsimp [addr]; omega
          exact ⟨by rw [Function.update_of_ne (by omega : dst+2*b ≠ addr+1),
              Function.update_of_ne (by omega : dst+2*b ≠ addr),h0],
            by rw [Function.update_of_ne (by omega : dst+2*b+1 ≠ addr+1),
              Function.update_of_ne (by omega : dst+2*b+1 ≠ addr),h1]⟩
      · intro x hx
        unfold Outside at hx
        rw [Function.update_of_ne (by dsimp [addr]; omega : x ≠ addr+1),
          Function.update_of_ne (by dsimp [addr]; omega : x ≠ addr)]
        exact hFrame x hx
    light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
    light_set (start : ℤ) using start,Nat.cast_mul
    light_set (rem : ℤ) using hSub
    light_store addr (start : ℤ)
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hh
      have hl : rem < s := by
        exact_mod_cast (show (rem : ℤ) < (s : ℤ) from by
          simpa [Cond.Holds,Expr.val,frame,setLocal] using hh)
      refine Ends.storeTo (addr+1) (rem : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      simpa only [min_eq_right hl.le] using hNext
    · intro hh
      have hl : s ≤ rem := by
        have hn : ¬ (rem : ℤ) < (s : ℤ) := by
          simpa [Cond.Holds,Expr.val,frame,setLocal] using hh
        exact_mod_cast (le_of_not_gt hn)
      refine Ends.storeTo (addr+1) (s : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      simpa only [min_eq_left hl] using hNext
  · intro loc mem hh
    exact Ends.setTo (blocks : ℤ) ⟨rfl,hh⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

/-- Build both tables and compute the exact number of live middle blocks. -/
def walshDenseSweepTablesBody (pCount pSide pBlock : ℕ) : Stmt :=
  .call pCount [v 0,v 1] 7 ;;
  .call pSide [v 5,v 3,v 4,v 2] 8 ;;
  .call pBlock [v 6,v 0,v 1,v 7] 0

def walshDenseSweepTablesTime (blocks : ℕ) : ℕ :=
  walshRuntimeBlockCountTime blocks+45+walshDenseSweepBlockTableTime blocks+100

theorem walshDenseSweepTables_meets {lim : Limits} {P : Program}
    {d entry pCount pSide pBlock n s side bc ac sideTable blockTable : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hs : 0 < s) (hN : (n : ℤ) ≤ lim.word) (hS : (s : ℤ) ≤ lim.word)
    (hBC : (bc : ℤ) ≤ lim.word) (hAC : (ac : ℤ) ≤ lim.word)
    (hDigit : (side : ℤ) ≤ lim.word)
    (hSideFit : sideTable+4 ≤ lim.space)
    (hBlockFit : blockTable+2*walshNativeBlockCount n s ≤ lim.space)
    (hSep : Apart sideTable 4 blockTable (2*walshNativeBlockCount n s))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hDepth : d < lim.depth) :
    let blocks := walshNativeBlockCount n s
    Meets lim P entry d [n,s,side,bc,ac,sideTable,blockTable] μ (walshDenseSweepTablesTime blocks)
      (fun ret out => ret = (blocks : ℤ) ∧
        out sideTable = (bc : ℤ) ∧ out (sideTable+1) = 1 ∧ out (sideTable+2) = (ac : ℤ) ∧
        out (sideTable+3) = -(side : ℤ) ∧
        (∀ b < blocks, out (blockTable+2*b) = ((b*s : ℕ) : ℤ) ∧
          out (blockTable+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) ∧
        SameOutside2 μ out sideTable 4 blockTable (2*blocks)) := by
  dsimp only
  let blocks := walshNativeBlockCount n s
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold walshDenseSweepTablesBody walshDenseSweepTablesTime
  refine Ends.callToThen (walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hCount hs hN hS)
    ?_ (by light_side) hDepth (by light_time)
  rintro _ counted ⟨rfl,hCountFrame⟩
  subst counted
  refine Ends.callToThen (walshDenseSweepSideTable_meets (d := d+1) (μ := μ)
    hSide hSideFit hSpace hThree hBC hAC hDigit) ?_ (by light_side) hDepth (by light_time)
  rintro _ mid ⟨rfl,hBCRow,hLShift,hACRow,hRShift,hSideFrame⟩
  refine Ends.callTo (walshDenseSweepBlockTable_meets (d := d+1) (μ := mid) hBlock
    (walshNativeBlockCount_live hs).1 hBlockFit hSpace (by omega) hN hS)
    ?_ (by light_side) hDepth (by light_time)
  rintro _ out ⟨hRet,hRows,hBlockFrame⟩
  have hK (i : ℕ) (hi : i < 4) : out (sideTable+i) = mid (sideTable+i) :=
    hBlockFrame _ (by unfold Apart at hSep; unfold Outside; omega)
  refine ⟨hRet,?_,(hK 1 (by decide)).trans hLShift,(hK 2 (by decide)).trans hACRow,
    (hK 3 (by decide)).trans hRShift,hRows,?_⟩
  · simpa using (hK 0 (by decide)).trans (by simpa using hBCRow)
  · intro i hi
    exact (hBlockFrame i hi.2).trans (hSideFrame i hi.1)

/-- Block-table rows agree with the native block-major OracleInst index. -/
theorem walshDenseSweepBlockTable_native {x : Light.Filter2.OracleInst} (hn : 0 < x.n)
    (b : ℕ) :
    walshMiddleBlockStart x (b*(x.n*x.n)) = b*x.s ∧
      walshMiddleBlockVertices x (b*(x.n*x.n)) = min x.s (x.n-b*x.s) := by
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hStart : walshMiddleBlockStart x (b*(x.n*x.n)) = b*x.s := by
    unfold walshMiddleBlockStart
    rw [Nat.mul_div_cancel _ hnn]
  exact ⟨hStart,by simp [walshMiddleBlockVertices,hStart]⟩

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Prepare side and block tables, then put their addresses and the computed
block count into the native dense sweep context. -/
def walshDenseSweepSetupBody (pTables pContext : ℕ) : Stmt :=
  .call pTables [v 1,v 2,v 3,v 4,v 5,v 6,v 7] 24 ;;
  .call pContext [v 0,v 8,v 9,v 10,v 24,v 11,v 12,v 13,v 14,v 3,v 1,v 15,v 16,
    v 17,v 18,v 19,v 20,v 6,v 7,v 21,v 22,v 23] 25 ;;
  .set 0 (v 24)

def walshDenseSweepSetupTime (blocks : ℕ) : ℕ :=
  walshDenseSweepTablesTime blocks+walshDenseSweepContextTime+100

theorem walshDenseSweepSetup_meets {lim : Limits} {P : Program}
    {d entry pTables pContext pCount pSide pBlock context n s digitSide bc ac sideTable blockTable
      slices middleCap bands fr powers bits decodeDst p encPowers encBits tmp width k walshPowers
      bandWidth encDst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hs : 0 < s) (hS : (s : ℤ) ≤ lim.word)
    (hBC : (bc : ℤ) ≤ lim.word) (hAC : (ac : ℤ) ≤ lim.word)
    (hSideFit : sideTable+4 ≤ lim.space)
    (hBlockFit : blockTable+2*walshNativeBlockCount n s ≤ lim.space)
    (hContextFit : context+21 ≤ lim.space)
    (hSideBlock : Apart sideTable 4 blockTable (2*walshNativeBlockCount n s))
    (hContextSide : Apart context 21 sideTable 4)
    (hContextBlock : Apart context 21 blockTable (2*walshNativeBlockCount n s))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hDepth : d+1 < lim.depth) :
    let blocks := walshNativeBlockCount n s
    let words := walshDenseSweepContextWords slices middleCap bands blocks fr powers bits decodeDst
      digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst
    (∀ z ∈ words, |z| ≤ lim.word) →
    Meets lim P entry d [context,n,s,digitSide,bc,ac,sideTable,blockTable,slices,middleCap,bands,fr,
      powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,bandWidth,encDst] μ
      (walshDenseSweepSetupTime blocks) (fun ret out =>
        ret = (blocks : ℤ) ∧
        (∀ i < 21, out (context+i) = words[i]!) ∧
        (out sideTable = (bc : ℤ) ∧ out (sideTable+1) = 1 ∧ out (sideTable+2) = (ac : ℤ) ∧
          out (sideTable+3) = -(digitSide : ℤ)) ∧
        (∀ b < blocks, out (blockTable+2*b) = ((b*s : ℕ) : ℤ) ∧
          out (blockTable+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) ∧
        (∀ i, Outside context 21 i → Outside sideTable 4 i → Outside blockTable (2*blocks) i →
          out i = μ i)) := by
  intro blocks words hFit
  have hW (z : ℤ) (hz : z ∈ words) := abs_le.mp (hFit z hz)
  have hN : (n : ℤ) ≤ lim.word := (hW n (by simp [words,walshDenseSweepContextWords])).2
  have hDigit : (digitSide : ℤ) ≤ lim.word :=
    (hW digitSide (by simp [words,walshDenseSweepContextWords])).2
  have hSlices := hW slices (by simp [words,walshDenseSweepContextWords])
  have hMiddleCap := hW middleCap (by simp [words,walshDenseSweepContextWords])
  have hBands := hW bands (by simp [words,walshDenseSweepContextWords])
  have hFr := hW fr (by simp [words,walshDenseSweepContextWords])
  have hPowers := hW powers (by simp [words,walshDenseSweepContextWords])
  have hBits := hW bits (by simp [words,walshDenseSweepContextWords])
  have hDecodeDst := hW decodeDst (by simp [words,walshDenseSweepContextWords])
  have hp := hW p (by simp [words,walshDenseSweepContextWords])
  have hEncPowers := hW encPowers (by simp [words,walshDenseSweepContextWords])
  have hEncBits := hW encBits (by simp [words,walshDenseSweepContextWords])
  have hTmp := hW tmp (by simp [words,walshDenseSweepContextWords])
  have hWidth := hW width (by simp [words,walshDenseSweepContextWords])
  have hk := hW k (by simp [words,walshDenseSweepContextWords])
  have hWalshPowers := hW walshPowers (by simp [words,walshDenseSweepContextWords])
  have hBandWidth := hW bandWidth (by simp [words,walshDenseSweepContextWords])
  have hEncDst := hW encDst (by simp [words,walshDenseSweepContextWords])
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold walshDenseSweepSetupBody walshDenseSweepSetupTime
  refine Ends.callToThen (walshDenseSweepTables_meets (d := d+1) (μ := μ)
    hTables hCount hSide hBlock hs hN hS hBC hAC hDigit hSideFit hBlockFit hSideBlock
    hSpace hThree (by omega)) ?_ (by light_side) (by omega) (by light_time [blocks])
  rintro _ mid ⟨rfl,hBCRow,hLShift,hACRow,hRShift,hRows,hTableFrame⟩
  have hRun := walshDenseSweepContext_meets (d := d+1) (μ := mid) hContext hContextFit hSpace hFit
  refine Ends.callToThen hRun ?_ (by light_side [words,walshDenseSweepContextWords]) (by omega) (by light_time [blocks])
  rintro _ out ⟨hFields,hCtxFrame⟩
  have hSFrame (i : ℕ) (hi : i < 4) : out (sideTable+i) = mid (sideTable+i) :=
    hCtxFrame _ (by unfold Outside; unfold Apart at hContextSide; omega)
  have hBFrame (i : ℕ) (hi : i < 2*blocks) : out (blockTable+i) = mid (blockTable+i) :=
    hCtxFrame _ (by unfold Outside; unfold Apart at hContextBlock; omega)
  refine Ends.setTo (blocks : ℤ) ?_ (by light_side) (by light_time [blocks])
  refine ⟨rfl,hFields,⟨?_,(hSFrame 1 (by decide)).trans hLShift,
    (hSFrame 2 (by decide)).trans hACRow,(hSFrame 3 (by decide)).trans hRShift⟩,?_,?_⟩
  · simpa using (hSFrame 0 (by decide)).trans (by simpa using hBCRow)
  · intro b hb
    obtain ⟨h0,h1⟩ := hRows b hb
    exact ⟨(hBFrame _ (by omega)).trans h0,by
      simpa only [Nat.add_assoc] using (hBFrame (2*b+1) (by omega)).trans (by simpa [Nat.add_assoc] using h1)⟩
  · intro i hc hs hb
    exact (hCtxFrame i hc).trans (hTableFrame i ⟨hs,hb⟩)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepPowers` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Construct both binary quotient power tables from the published sweep
context. The decoder and the dense encoder may use different bit counts. -/
def walshDenseSweepPowersBody (pPow : ℕ) : Stmt :=
  .call pPow [M (v 0 +' k 5),M (v 0 +' k 6),k 2] 1 ;;
  .call pPow [M (v 0 +' k 11),M (v 0 +' k 12),k 2] 0

def walshDenseSweepPowersTime (bits encBits : ℕ) : ℕ :=
  powTableTime bits+powTableTime encBits+65

theorem walshDenseSweepPowers_meets {lim : Limits} {P : Program}
    {d entry pPow context powers bits encPowers encBits : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshDenseSweepPowersBody pPow))
    (hp : P[pPow]? = some powTableBody) (hDepth : d < lim.depth)
    (hContext : context+21 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 12 ≤ lim.word)
    (hPowPtr : μ (context+5) = (powers : ℤ)) (hPowBits : μ (context+6) = (bits : ℤ))
    (hEncPtr : μ (context+11) = (encPowers : ℤ)) (hEncBits : μ (context+12) = (encBits : ℤ))
    (hPowFit : powers+bits ≤ lim.space) (hEncFit : encPowers+encBits ≤ lim.space)
    (hPowCtx : Apart powers bits context 21) (hSep : Apart powers bits encPowers encBits)
    (hPowBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) (hEncBound : ((2^encBits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [context] μ (walshDenseSweepPowersTime bits encBits)
      (fun _ out => Seg out powers (powList 2 bits) ∧ Seg out encPowers (powList 2 encBits) ∧
        SameOutside2 μ out powers bits encPowers encBits) := by
  have hA (i : ℤ) (hi : 0 ≤ i) : ((context : ℤ)+i).toNat = context+i.toNat := by omega
  have hBound (j L : ℕ) (hj : j ≤ L) (h : ((2^L : ℕ) : ℤ) ≤ lim.word) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans h
  apply Meets.of_body he
  unfold walshDenseSweepPowersBody walshDenseSweepPowersTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (b := 2) hp hSpace hPowFit
    (fun j hj => hBound j bits hj hPowBound)) ?_
    (by light_side [hPowPtr,hPowBits,hA _ (by decide : (0 : ℤ) ≤ 5),hA _ (by decide : (0 : ℤ) ≤ 6)])
    hDepth (by light_time)
  rintro _ mid ⟨hP,hMid⟩
  have hEncPtr' : mid (context+11) = (encPowers : ℤ) :=
    (hMid _ (by unfold Outside; unfold Apart at hPowCtx; omega)).trans hEncPtr
  have hEncBits' : mid (context+12) = (encBits : ℤ) :=
    (hMid _ (by unfold Outside; unfold Apart at hPowCtx; omega)).trans hEncBits
  refine Ends.callTo (powTable_meets (d := d+1) (μ := mid) (b := 2) hp hSpace hEncFit
    (fun j hj => hBound j encBits hj hEncBound)) ?_
    (by light_side [hEncPtr',hEncBits',hA _ (by decide : (0 : ℤ) ≤ 11),hA _ (by decide : (0 : ℤ) ≤ 12)])
    hDepth (by light_time)
  rintro _ out ⟨hE,hFrame⟩
  refine ⟨?_,hE,?_⟩
  · apply hP.congr
    intro i hi
    rw [length_powList] at hi
    exact hFrame _ (by unfold Outside; unfold Apart at hSep; omega)
  · intro i hi
    exact (hFrame i hi.2).trans (hMid i hi.1)

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPowersInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem denseSweep_mem_of_not_ready
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ out : State}
    {ready next : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ out t ready next)
    (i : ℤ) (hi : 0 ≤ i) (hn : i ∉ next) :
    out.mem i.toNat = σ.mem i.toNat := by
  induction h with
  | skip | set | whileFalse => rfl
  | @store _ state a _ _ _ _ ha _ _ =>
    have he : i ≠ a.val state := fun hEq => hn (hEq ▸ Set.mem_insert _ _)
    exact Function.update_of_ne (by
      have hAddr := ha.1
      omega) _ _
  | seq _ hB ihA ihB | whileTrue _ _ _ _ hB ihA ihB =>
    exact (ihB hn).trans (ihA (fun hMem => hn (hB.keeps hMem)))
  | iteTrue _ _ _ _ ih | iteFalse _ _ _ _ ih | call _ _ _ _ _ ih => exact ih hn

private theorem oracleLightDenseSweepPowerCall_loc0
    {lim : Limits} {P : Program} {d t p : ℕ} {args : List Expr} {σ mid : State}
    (h : Exec lim P d (.call p args 1) σ mid t) :
    mid.loc 0 = σ.loc 0 := by
  cases h
  simp

private theorem denseSweepPowerCall_frame
    {lim : Limits} {P : Program} {d t pPow : ℕ} {σ out : State}
    (hPow : P[pPow]? = some powTableBody)
    (h : Exec lim P d (.call pPow [M (v 0 +' k 5),M (v 0 +' k 6),k 2] 1) σ out t)
    (hDest : 0 ≤ σ.mem (σ.loc 0+5).toNat) (hCount : 0 ≤ σ.mem (σ.loc 0+6).toNat)
    (i : ℤ) (hi : 0 ≤ i)
    (hOutside : i < σ.mem (σ.loc 0+5).toNat ∨
      σ.mem (σ.loc 0+5).toNat + σ.mem (σ.loc 0+6).toNat ≤ i) :
    out.mem i.toNat = σ.mem i.toNat := by
  cases h with
  | call _ hBody _ hRun =>
    rw [hPow,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨next,hTrack,_,hRange⟩ := oracleNativePowerTable_initialized
      (r := ∅) hRun (by exact hDest) (by exact hCount)
    apply denseSweep_mem_of_not_ready hTrack i hi
    intro hMem
    have hd := hRange hMem
    change i ∈ (∅ : Set ℤ) ∪ {j | σ.mem (σ.loc 0+5).toNat ≤ j ∧
      j < σ.mem (σ.loc 0+5).toNat + σ.mem (σ.loc 0+6).toNat} at hd
    simp only [Set.empty_union,Set.mem_ofPred_eq] at hd
    omega

private theorem denseSweepPowerCall_initialized
    {lim : Limits} {P : Program} {d t pPow retSlot : ℕ} {ptrOffset lenOffset : ℕ}
    {σ out : State} {ready : Set ℤ}
    (hPow : P[pPow]? = some powTableBody)
    (h : Exec lim P d
      (.call pPow [M (v 0 +' k ptrOffset),M (v 0 +' k lenOffset),k 2] retSlot) σ out t)
    (hPtr : σ.loc 0+ptrOffset ∈ ready) (hLen : σ.loc 0+lenOffset ∈ ready)
    (hDest : 0 ≤ σ.mem (σ.loc 0+ptrOffset).toNat)
    (hCount : 0 ≤ σ.mem (σ.loc 0+lenOffset).toNat) :
    ∃ next, OracleNativeInitializedExec lim P d
      (.call pPow [M (v 0 +' k ptrOffset),M (v 0 +' k lenOffset),k 2] retSlot) σ out t ready next ∧
      ∀ j : ℕ, (j : ℤ) < σ.mem (σ.loc 0+lenOffset).toNat →
        σ.mem (σ.loc 0+ptrOffset).toNat+j ∈ next := by
  cases h with
  | call hSafe hBody hDepth hRun =>
    rw [hPow,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨next,hTrack,hCells,_⟩ := oracleNativePowerTable_initialized
      (r := ready) hRun (by exact hDest) (by exact hCount)
    refine ⟨next,.call hSafe ?_ hPow hDepth hTrack,fun j hj => (hCells j hj).1⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨⟨trivial,trivial⟩,hPtr⟩
    · exact ⟨⟨trivial,trivial⟩,hLen⟩
    · trivial

/-- The sweep uses live pointers and lengths from the initialized context.
Both quotient tables become readable before the first sweep job. -/
theorem oracleLightDenseSweepPowers_initialized
    {lim : Limits} {P : Program} {d t pPow : ℕ} {σ out : State} {ready : Set ℤ}
    (hPow : P[pPow]? = some powTableBody)
    (h : Exec lim P d (walshDenseSweepPowersBody pPow) σ out t)
    (hContext : ∀ i ∈ ([5,6,11,12] : List ℤ), σ.loc 0+i ∈ ready)
    (hDest : 0 ≤ σ.mem (σ.loc 0+5).toNat)
    (hCount : 0 ≤ σ.mem (σ.loc 0+6).toNat)
    (hBase : 0 ≤ σ.loc 0)
    (hSecond : ∀ offset ∈ ([11,12] : List ℤ),
      0 ≤ σ.mem (σ.loc 0+offset).toNat ∧
      (σ.loc 0+offset < σ.mem (σ.loc 0+5).toNat ∨
       σ.mem (σ.loc 0+5).toNat + σ.mem (σ.loc 0+6).toNat ≤ σ.loc 0+offset)) :
    ∃ next, OracleNativeInitializedExec lim P d (walshDenseSweepPowersBody pPow) σ out t ready next ∧
      (∀ j : ℕ, (j : ℤ) < σ.mem (σ.loc 0+6).toNat →
        σ.mem (σ.loc 0+5).toNat+j ∈ next) ∧
      (∀ j : ℕ, (j : ℤ) < σ.mem (σ.loc 0+12).toNat →
        σ.mem (σ.loc 0+11).toNat+j ∈ next) := by
  unfold walshDenseSweepPowersBody at h ⊢
  cases h with
  | seq hFirst hLast =>
    obtain ⟨inter,hTrack,hFirstCells⟩ := denseSweepPowerCall_initialized hPow hFirst
      (hContext 5 (by simp)) (hContext 6 (by simp)) hDest hCount
    obtain ⟨hDest',hOutsideDest⟩ := hSecond 11 (by simp)
    obtain ⟨hCount',hOutsideCount⟩ := hSecond 12 (by simp)
    have hDestEq := denseSweepPowerCall_frame hPow hFirst hDest hCount (σ.loc 0+11)
      (by omega) hOutsideDest
    have hCountEq := denseSweepPowerCall_frame hPow hFirst hDest hCount (σ.loc 0+12)
      (by omega) hOutsideCount
    have hLoc : _ := oracleLightDenseSweepPowerCall_loc0 hFirst
    obtain ⟨next,hTrack',hLastCells⟩ := denseSweepPowerCall_initialized hPow hLast
      (by rw [hLoc]; exact hTrack.keeps (hContext 11 (by simp)))
      (by rw [hLoc]; exact hTrack.keeps (hContext 12 (by simp)))
      (by simpa [hLoc,hDestEq] using hDest') (by simpa [hLoc,hCountEq] using hCount')
    refine ⟨next,.seq hTrack hTrack',fun j hj => hTrack'.keeps (hFirstCells j hj),?_⟩
    intro j hj
    have hCell := hLastCells j (by simpa [hLoc,hCountEq] using hj)
    simpa [hLoc,hDestEq] using hCell

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepSetupInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def oracleLightDenseSpan (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r

theorem oracleLightArenaEmit_initialized
    {lim : Limits} {P : Program} {d t start : ℕ} {a b : State} {r : Set ℤ}
    {es : List Expr}
    (h : Exec lim P d (selectorArenaEmit (v 0) start es) a b t)
    (hTerms : ∀ e ∈ es, oracleNativeRegisterExpr e = true) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorArenaEmit (v 0) start es) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0+start) es.length := by
  induction es generalizing t start a b r with
  | nil =>
    cases h with
    | set hs => exact ⟨r,.set hs trivial,by intro i hi he; simp at he; omega⟩
  | cons e es ih =>
    unfold selectorArenaEmit at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store ha he hAddr =>
        obtain ⟨r',hTail',hSpan⟩ := ih (r := insert (a.loc 0+start) r) hTail (fun f hf => hTerms f (List.mem_cons_of_mem _ hf))
        have hRead : OracleNativeExpressionReads a r e := by
          have ht := hTerms e List.mem_cons_self
          clear hTerms he hTail hTail' hSpan
          induction e <;> simp_all [oracleNativeRegisterExpr,OracleNativeExpressionReads]
        refine ⟨r',.seq (.store ha he hAddr ⟨trivial,trivial⟩ hRead) hTail',?_⟩
        intro i hi hEnd
        by_cases hZero : i = 0
        · subst i
          apply hTail'.keeps
          simp
        · have h := hSpan (i-1) (by omega) (by simp at hEnd; omega)
          convert h using 1
          simp
          omega

theorem walshDenseSweepContext_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshDenseSweepContextBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshDenseSweepContextBody a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) 21 := by
  obtain ⟨r',hExec,hSpan⟩ := oracleLightArenaEmit_initialized (r := r) h (by decide)
  change oracleLightDenseSpan r' (a.loc 0+0) 21 at hSpan
  exact ⟨r',hExec,by simpa using hSpan⟩

theorem walshDenseSweepSideTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshDenseSweepSideTableBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshDenseSweepSideTableBody a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) 4 := by
  unfold walshDenseSweepSideTableBody at h ⊢
  cases h with | seq h0 rest =>
  cases rest with | seq h1 rest =>
  cases rest with | seq h2 rest =>
  cases rest with | seq h3 hOut =>
  cases h0 with | store ha0 he0 hAddr0 =>
  cases h1 with | store ha1 he1 hAddr1 =>
  cases h2 with | store ha2 he2 hAddr2 =>
  cases h3 with | store ha3 he3 hAddr3 =>
  cases hOut with | set hSafe =>
  refine ⟨_,.seq (.store ha0 he0 hAddr0 trivial trivial)
    (.seq (.store ha1 he1 hAddr1 ⟨trivial,trivial⟩ trivial)
      (.seq (.store ha2 he2 hAddr2 ⟨trivial,trivial⟩ trivial)
        (.seq (.store ha3 he3 hAddr3 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩)
          (.set hSafe trivial)))),?_⟩
  intro i hi hEnd
  simp only [Expr.val,Op.eval,Set.mem_insert_iff]
  omega


private def denseBlockRound : Stmt :=
  .set 5 (v 0 +' k 2 *' v 4) ;;
  .set 6 (v 4 *' v 2) ;;
  .set 7 (v 1 -' v 6) ;;
  .store (v 5) (v 6) ;;
  .ite (v 7 <' v 2) (.store (v 5 +' k 1) (v 7)) (.store (v 5 +' k 1) (v 2))

private def denseBlockLoop : Stmt :=
  .while (v 4 <' v 3) (.seq denseBlockRound (.set 4 (v 4 +' k 1)))

private theorem denseBlockRound_effect
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq denseBlockRound (.set 4 (v 4 +' k 1))) a b t r r') :
    r' = insert (a.loc 0+2*a.loc 4+1) (insert (a.loc 0+2*a.loc 4) r) ∧
      b.loc 0 = a.loc 0 ∧ b.loc 3 = a.loc 3 ∧ b.loc 4 = a.loc 4+1 := by
  unfold denseBlockRound at h
  cases h with | seq hRound hInc =>
  cases hRound with | seq h5 hRound =>
  cases hRound with | seq h6 hRound =>
  cases hRound with | seq h7 hRound =>
  cases hRound with | seq hStore hLast =>
  cases h5
  cases h6
  cases h7
  cases hStore
  cases hInc
  cases hLast with
  | iteTrue _ _ _ hBranch =>
    cases hBranch
    simp [Expr.val,Op.eval,Function.update_of_ne]
  | iteFalse _ _ _ hBranch =>
    cases hBranch
    simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem denseBlockLoop_effect
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s a b t r r') (hCode : s = denseBlockLoop) :
    ∀ j : ℤ, a.loc 4 ≤ j → j < a.loc 3 →
      a.loc 0+2*j ∈ r' ∧ a.loc 0+2*j+1 ∈ r' := by
  unfold denseBlockLoop at hCode
  induction h with
  | whileFalse _ hStop =>
    cases hCode
    change ¬ _ < _ at hStop
    intro j hj hEnd
    exact (hStop (lt_of_le_of_lt hj hEnd)).elim
  | @whileTrue _ a mid _ _ _ _ _ _ _ _ _ _ _ hStep hTail _ ihTail =>
    cases hCode
    obtain ⟨hReady,hBase,hCount,hInc⟩ := denseBlockRound_effect hStep
    intro j hj hEnd
    by_cases hEq : j = a.loc 4
    · subst j
      exact ⟨hTail.keeps (hReady.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        hTail.keeps (hReady.symm ▸ Set.mem_insert _ _)⟩
    · rw [← hBase]
      exact ihTail rfl j (by omega) (by omega)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem walshDenseSweepBlockTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshDenseSweepBlockTableBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshDenseSweepBlockTableBody a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) (2*a.loc 3) := by
  obtain ⟨r',h'⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) h (by simp) (by decide) r
  refine ⟨r',h',?_⟩
  change OracleNativeInitializedExec lim P d
    (.seq (.seq (.set 4 (k 0)) denseBlockLoop) (.set 0 (v 3))) a b t r r' at h'
  cases h' with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit
  cases hOut
  intro i hi hEnd
  have hIndex := denseBlockLoop_effect hLoop rfl (i/2) (by simp [Expr.val]; omega)
    (by simp [Function.update_of_ne]; omega)
  change a.loc 0+2*(i/2) ∈ r' ∧ a.loc 0+2*(i/2)+1 ∈ r' at hIndex
  have hSplit : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  rcases hSplit with h0 | h1
  · exact (congrArg (a.loc 0 + ·) h0).symm ▸ hIndex.1
  · have he : a.loc 0+i = a.loc 0+2*(i/2)+1 := by omega
    exact he.symm ▸ hIndex.2


theorem walshDenseSweepTables_initialized
    {lim : Limits} {P : Program} {d t pCount pSide pBlock n s : ℕ}
    {a b : State} {r : Set ℤ}
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hn : a.loc 0 = n) (hs : a.loc 1 = s)
    (hsPos : 0 < s) (hnFit : (n : ℤ) ≤ lim.word) (hsFit : (s : ℤ) ≤ lim.word)
    (h : Exec lim P d (walshDenseSweepTablesBody pCount pSide pBlock) a b t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshDenseSweepTablesBody pCount pSide pBlock) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 5) 4 ∧
      oracleLightDenseSpan r' (a.loc 6) (2*(walshNativeBlockCount n s : ℤ)) := by
  unfold walshDenseSweepTablesBody at h ⊢
  cases h with | seq hRunCount hRest =>
  have hPost := oracleLightNativeCall_post
    (by simpa [Expr.val,hn,hs] using
      walshRuntimeBlockCount_meets (d := d+1) (μ := a.mem) hCount hsPos hnFit hsFit) hRunCount
  cases hRunCount with | @call _ _ counted _ _ _ _ _ hsCount heCount hdCount hCountExec =>
  rw [hCount,Option.some.injEq] at heCount
  subst_vars
  obtain ⟨rCount,hCount'⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hCountExec (by simp) (by decide) r
  cases hRest with | seq hRunSide hRunBlock =>
  cases hRunSide with | call hsSide heSide hdSide hSideExec =>
  rw [hSide,Option.some.injEq] at heSide
  subst_vars
  obtain ⟨rSide,hSide',hSideSpan⟩ := walshDenseSweepSideTable_initialized (r := rCount) hSideExec
  cases hRunBlock with | call hsBlock heBlock hdBlock hBlockExec =>
  rw [hBlock,Option.some.injEq] at heBlock
  subst_vars
  obtain ⟨rBlock,hBlock',hBlockSpan⟩ := walshDenseSweepBlockTable_initialized (r := rSide) hBlockExec
  refine ⟨rBlock,.seq (.call hsCount (by simp [OracleNativeExpressionReads]) hCount hdCount hCount')
    (.seq (.call hsSide (by simp [OracleNativeExpressionReads]) hSide hdSide hSide')
      (.call hsBlock (by simp [OracleNativeExpressionReads]) hBlock hdBlock hBlock')),?_,?_⟩
  · intro i hi he
    apply hBlock'.keeps
    apply hSideSpan i hi he
  · intro i hi he
    apply hBlockSpan i hi
    have hRet : counted.loc 0 = (walshNativeBlockCount n s : ℤ) := by
      simpa using hPost.1
    simpa [Expr.val,frame,Function.update_of_ne,hRet] using he


theorem walshDenseSweepSetup_initialized
    {lim : Limits} {P : Program} {d t pTables pContext pCount pSide pBlock n s : ℕ}
    {a b : State} {r : Set ℤ}
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hn : a.loc 1 = n) (hs : a.loc 2 = s)
    (hsPos : 0 < s) (hnFit : (n : ℤ) ≤ lim.word) (hsFit : (s : ℤ) ≤ lim.word)
    (h : Exec lim P d (walshDenseSweepSetupBody pTables pContext) a b t) :
    ∃ r', OracleNativeInitializedExec lim P d (walshDenseSweepSetupBody pTables pContext) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) 21 ∧
      oracleLightDenseSpan r' (a.loc 6) 4 ∧
      oracleLightDenseSpan r' (a.loc 7) (2*(walshNativeBlockCount n s : ℤ)) := by
  unfold walshDenseSweepSetupBody at h ⊢
  cases h with | seq hRunTables hRest =>
  cases hRunTables with | call hsTables heTables hdTables hTablesExec =>
  rw [hTables,Option.some.injEq] at heTables
  subst_vars
  obtain ⟨rTables,hTables',hSideSpan,hBlockSpan⟩ := walshDenseSweepTables_initialized
    (r := r) hCount hSide hBlock hn hs hsPos hnFit hsFit hTablesExec
  cases hRest with | seq hRunContext hOut =>
  cases hRunContext with | call hsContext heContext hdContext hContextExec =>
  rw [hContext,Option.some.injEq] at heContext
  subst_vars
  obtain ⟨rContext,hContext',hContextSpan⟩ := walshDenseSweepContext_initialized (r := rTables) hContextExec
  cases hOut with | set hSafe =>
  refine ⟨rContext,.seq (.call hsTables (by simp [OracleNativeExpressionReads]) hTables hdTables hTables')
    (.seq (.call hsContext (by simp [OracleNativeExpressionReads]) hContext hdContext hContext')
       (.set hSafe trivial)),?_,?_,?_⟩
  · intro i hi he
    exact hContextSpan i hi he
  · intro i hi he
    exact hContext'.keeps (hSideSpan i hi he)
  · intro i hi he
    exact hContext'.keeps (hBlockSpan i hi he)

end APSPResearch

end

/-! ### merged from `OracleWalshFactorialScale` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Multiply the supplied Walsh scale by the redistribution factorial.
The accumulator starts at the scale, so its final word bounds every step. -/
def walshFactorialScaleBody : Stmt :=
  .for 2 (v 0) (.set 1 (v 1 *' (v 2 +' k 1))) ;;
  .set 0 (v 1)

def walshFactorialScaleTime (H : ℕ) : ℕ := 15*H+15

theorem walshFactorialScale_meets {lim : Limits} {P : Program} {entry d H scale : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some walshFactorialScaleBody)
    (hH : (H : ℤ) ≤ lim.word)
    (hmax : (scale : ℤ)*(H.factorial : ℤ) ≤ lim.word) :
    Meets lim P entry d [H,scale] μ (walshFactorialScaleTime H)
      (fun ret out => ret = (scale : ℤ)*(H.factorial : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let value (j : ℕ) : ℤ := (scale : ℤ)*(j.factorial : ℤ)
  have hword (j : ℕ) (hj : j ≤ H) : value j ≤ lim.word := by
    have hf : (j.factorial : ℤ) ≤ H.factorial := by exact_mod_cast Nat.factorial_le hj
    exact (mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℤ) ≤ scale)).trans hmax
  let Inv (j : ℕ) (σ : State) : Prop := σ = ⟨frame [H,value j,j],μ⟩
  unfold walshFactorialScaleBody walshFactorialScaleTime
  have hLoop : Ends lim P d (.for 2 (v 0) (.set 1 (v 1 *' (v 2 +' k 1))))
      ⟨frame [H,scale],μ⟩ (15*H+6) (Inv H) := by
    refine Ends.for Inv H 6 ?_ ?_ ?_ ?_ hH ?_
    · simp [Inv,value,update_frame_setLocal]
    · intro j σ hj hjloc hinv
      subst σ
      have hp : (0 : ℤ) ≤ value j := by unfold value; positivity
      have hp' : (0 : ℤ) ≤ value (j+1) := by unfold value; positivity
      have hjW : (j : ℤ)+1 ≤ lim.word := by omega
      have heq : value j*((j : ℤ)+1) = value (j+1) := by
        simp only [value,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        ring
      have hStep := hword (j+1) (by omega)
      light_set (value (j+1)) using heq,hStep
      simp [Inv, setLocal, Nat.cast_add]
      rw [update_frame_setLocal]
      rfl
    · intro σ _ h
      exact h
    · rintro j σ hj _ rfl
      light_side
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  rintro σ rfl
  have hp : (0 : ℤ) ≤ value H := by unfold value; positivity
  have hLast := hword H le_rfl
  light_set (value H) using hLast
  exact ⟨rfl,rfl⟩

/-- Compute the redistribution factorial times the Walsh scale and use
that exact divisor in the existing normalizer. -/
def walshPrepareRedistributedCountsBody (pFactorial pPrepare : ℕ) : Stmt :=
  .call pFactorial [v 7,v 4] 8 ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 8,v 5,v 6] 0

def walshPrepareRedistributedCountsTime (len s H : ℕ) : ℕ :=
  walshFactorialScaleTime H + prepareFoldedNormalizeTime len s + 24

theorem walshPrepareRedistributedCounts_meets
    {lim : Limits} {P : Program} {entry pEntry pFactorial pBits pPow pNorm pQuot d fr lo hi powers H scale : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (he : P[entry]? = some (walshPrepareRedistributedCountsBody pFactorial pEntry))
    (hfEntry : P[pFactorial]? = some walshFactorialScaleBody)
    (hH : (H : ℤ) ≤ lim.word)
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (hscale : 0 < scale)
    (hscaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      ((scale : ℤ)*H.factorial) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : ((scale : ℤ)*H.factorial)*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P entry d [fr,lo,hi,x.len,scale,powers,x.s,H] μ
      (walshPrepareRedistributedCountsTime x.len x.s H)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  apply Meets.of_body he
  have hp : (1 : ℤ) ≤ 2^Nat.size x.s := one_le_pow₀ (by decide)
  have hFact : (1 : ℤ) ≤ H.factorial := by exact_mod_cast Nat.factorial_pos H
  have hcombined : (scale : ℤ)*H.factorial ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hp).trans hmax
  have hscaleW : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hFact).trans hcombined
  have hscale' : 0 < scale*H.factorial := Nat.mul_pos hscale (Nat.factorial_pos _)
  have hs1 : (1 : ℤ) ≤ (scale : ℤ)*H.factorial := by exact_mod_cast hscale'
  have hsize : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) hs1).trans hmax
  have hsW : (x.s : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self x.s).le :
      (x.s : ℤ) ≤ (2 : ℤ)^Nat.size x.s).trans hsize
  have hF := walshFactorialScale_meets (d := d+1) (μ := μ) hfEntry hH hcombined
  unfold walshPrepareRedistributedCountsBody walshPrepareRedistributedCountsTime
  light_call hF with ret mem hpost
  obtain ⟨rfl,rfl⟩ := hpost
  have hN := prepareFoldedNormalizeScaled_meets (scale := scale*H.factorial)
    hentry hbitsEntry hpowEntry hnormEntry hquotEntry (by omega) hscale'
    (by simpa only [Nat.cast_mul] using hscaled) hdst hlo hhi hpows
    hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock (by simpa only [Nat.cast_mul] using hmax) hkept
  simp only [Nat.cast_mul] at hN
  exact Ends.callTo hN (fun _ _ h => h) (by light_side) (by omega) (by light_time)

/-- Scale the low accumulator in place and divide the combined low and
redistributed high numerator by the common exact denominator. -/
def walshNormalizeRedistributedBody (pFactorial pLow pPrepare : ℕ) : Stmt :=
  .call pFactorial [v 7,k 1] 8 ;;
  .call pLow [v 1,v 3,v 8] 9 ;;
  .set 8 (v 4 *' v 8) ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 8,v 5,v 6] 0

def walshNormalizeRedistributedTime (len s H : ℕ) : ℕ :=
  walshFactorialScaleTime H + walshScaleLowTime len + prepareFoldedNormalizeTime len s + 44

theorem walshNormalizeRedistributed_meets
    {lim : Limits} {P : Program} {entry pEntry pFactorial pLow pBits pPow pNorm pQuot d fr lo hi powers H scale : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (he : P[entry]? = some (walshNormalizeRedistributedBody pFactorial pLow pEntry))
    (hfEntry : P[pFactorial]? = some walshFactorialScaleBody)
    (hLowEntry : P[pLow]? = some walshScaleLowBody)
    (hH : (H : ℤ) ≤ lim.word)
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (hscale : 0 < scale)
    (hscaled : ∀ i < x.len, (H.factorial : ℤ)*μ (lo+i) + μ (hi+i) =
      ((scale : ℤ)*H.factorial) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hprod : ∀ i < x.len, |(H.factorial : ℤ)*μ (lo+i)| ≤ lim.word)
    (hLowHigh : Apart lo x.len hi x.len) (hLowFr : fr ≤ lo)
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : ((scale : ℤ)*H.factorial)*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P entry d [fr,lo,hi,x.len,scale,powers,x.s,H] μ
      (walshNormalizeRedistributedTime x.len x.s H)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  apply Meets.of_body he
  have hp : (1 : ℤ) ≤ 2^Nat.size x.s := one_le_pow₀ (by decide)
  have hFact : (1 : ℤ) ≤ H.factorial := by exact_mod_cast Nat.factorial_pos H
  have hcombined : (scale : ℤ)*H.factorial ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hp).trans hmax
  have hscaleW : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hFact).trans hcombined
  have hscale' : 0 < scale*H.factorial := Nat.mul_pos hscale (Nat.factorial_pos _)
  have hsOne : (1 : ℤ) ≤ scale := by exact_mod_cast hscale
  have hfW : (H.factorial : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) hsOne).trans hcombined
  have hsize : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) (show (1 : ℤ) ≤ (scale : ℤ)*H.factorial by
      exact_mod_cast hscale')).trans hmax
  have hsW : (x.s : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self x.s).le :
      (x.s : ℤ) ≤ (2 : ℤ)^Nat.size x.s).trans hsize
  have hF := walshFactorialScale_meets (d := d+1) (μ := μ) (scale := 1)
    hfEntry hH (by simpa using hfW)
  unfold walshNormalizeRedistributedBody walshNormalizeRedistributedTime
  light_call hF with ret mem hpost
  obtain ⟨hret,hmem⟩ := hpost
  subst mem
  simp only [Nat.cast_one, one_mul] at hret
  subst ret
  have hL := walshScaleLow_factorial_meets (d := d+1) (H := H) (μ := μ)
    (fun i => μ (lo+i)) hLowEntry hlo hwords hfW (fun _ _ => rfl) hprod
  light_call hL with r out hpost
  obtain ⟨rfl,hValues,hOutside⟩ := hpost
  have hcombinedPos : (0 : ℤ) ≤ (scale : ℤ)*H.factorial := by positivity
  light_set ((scale : ℤ)*H.factorial)
  have hnew (i : ℕ) (hi' : i < x.len) : out (lo+i) + out (hi+i) =
      ((scale : ℤ)*H.factorial) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
    rw [hValues i hi', hOutside _ (by rcases hLowHigh with h | h <;> omega)]
    exact hscaled i hi'
  have hpost : Kept μ₀ out fr := fun i hi => (hOutside i (Or.inl (by omega))).trans (hkept i hi)
  have hN := prepareFoldedNormalizeScaled_meets (scale := scale*H.factorial)
    hentry hbitsEntry hpowEntry hnormEntry hquotEntry (by omega) hscale'
    (by simpa only [Nat.cast_mul] using hnew) hdst hlo hhi hpows
    hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock (by simpa only [Nat.cast_mul] using hmax) hpost
  simp only [Nat.cast_mul] at hN
  exact Ends.callTo hN (fun _ _ h => h) (by light_side) (by omega) (by light_time)

/-- A shift-only upper bound for the signed divisor and the largest
quotient-test multiple used by the normalizer. -/
theorem walshRedistributionScale_wordBound (H depth bits : ℕ) :
    4^depth * H.factorial * 2^bits ≤ 2^(2*depth+H*Nat.size H+bits) := by
  have hFactorial : H.factorial ≤ 2^(H*Nat.size H) := calc
    _ ≤ H^H := Nat.factorial_le_pow H
    _ ≤ (2^Nat.size H)^H := Nat.pow_le_pow_left (Nat.lt_size_self H).le H
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
  calc
    _ ≤ 4^depth * 2^(H*Nat.size H) * 2^bits :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFactorial)
    _ = _ := by
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]

end APSPResearch

end

/-! ### merged from `OracleWalshTrialNormalize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler Filter APSP.PriceCertificate

/-- Decode the two tracked arrays returned by the scheduled dispatcher.
The high accumulator starts at zero, while the schedule never targets low. -/
theorem selectorTileDecodeAccumulators {w len lo hi total : ℕ} (hw : 0 < w)
    (jobs : ℕ → SelectorTileScheduledJob w) (before after : ℤ → BitVec w) (tracked : Set ℤ)
    (low high : ℕ → ℤ)
    (hTrack : ∀ i < len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i < len, before (lo+i : ℕ) = BitVec.ofInt w (low i))
    (hHighZero : ∀ i < len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i < len, (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) = high i)
    (hWord : ∀ i < len, |low i| < (2 : ℤ)^(w-1) ∧ |high i| < (2 : ℤ)^(w-1))
    (hDispatch : ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
      (∑ j ∈ Finset.range total, (jobs j).contribution z)) :
    ∀ i < len, (after (lo+i : ℕ)).toInt = low i ∧ (after (hi+i : ℕ)).toInt = high i := by
  intro i hi'
  obtain ⟨htL,htH⟩ := hTrack i hi'
  obtain ⟨hwL,hwH⟩ := hWord i hi'
  have hzero : (∑ j ∈ Finset.range total, (jobs j).contribution (lo+i : ℕ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact (jobs j).contribution_eq_zero _ (hNoLowScatter i hi' j (Finset.mem_range.mp hj))
  have hretL : (after (lo+i : ℕ)).toInt = low i := by
    have hzeroWord : BitVec.ofInt w 0 = 0 := by simp [BitVec.ofInt]
    rw [hDispatch _ htL, hzero, hLow i hi', hzeroWord]
    change ((BitVec.ofInt w (low i)) + 0#w).toInt = _
    rw [BitVec.add_zero]
    exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hwL).1.le (abs_lt.mp hwL).2
  have hretH : (after (hi+i : ℕ)).toInt = high i := by
    rw [hDispatch _ htH, hHigh i hi', hHighZero i hi']
    change ((0#w + BitVec.ofInt w (high i))).toInt = _
    rw [BitVec.zero_add]
    exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hwH).1.le (abs_lt.mp hwH).2
  exact ⟨hretL,hretH⟩

/-- Read the exact signed outputs of the high tile dispatcher at the
normalizer's paired-array addresses. The high array starts at zero, and
the low array is tracked by the same scatter frame. -/
theorem selectorTileHigh_scaledCounts {w : ℕ} {x : OracleInst} [NeZero x.p]
    {m k lo hi total threshold : ℕ} (hw : 0 < w) (factor : ℕ)
    (jobs : ℕ → SelectorTileScheduledJob w) (before after : ℤ → BitVec w) (tracked : Set ℤ)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (side : ℕ) (hside : 0 < side) (harea : x.p ≤ side*side)
    (hRep : ∀ i (h : i < x.len), (req i h).Represents x i side)
    (hTrack : ∀ i < x.len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i (h : i < x.len), before (lo+i : ℕ) = BitVec.ofInt w ((factor : ℤ)*((req i h).low threshold)))
    (hHighZero : ∀ i < x.len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < x.len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i (h : i < x.len), (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) =
      (factor : ℤ)*((req i h).high threshold))
    (hWord : ∀ i (h : i < x.len), |(factor : ℤ)*(req i h).low threshold| < (2 : ℤ)^(w-1) ∧
      |(factor : ℤ)*(req i h).high threshold| < (2 : ℤ)^(w-1))
    (hDispatch : ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
      (∑ j ∈ Finset.range total, (jobs j).contribution z)) :
    ∀ i < x.len, (after (lo+i : ℕ)).toInt + (after (hi+i : ℕ)).toInt =
      ((factor : ℤ)*4^(m+k))*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
  let low (i : ℕ) := if h : i < x.len then (factor : ℤ)*(req i h).low threshold else 0
  let high (i : ℕ) := if h : i < x.len then (factor : ℤ)*(req i h).high threshold else 0
  have hdecode := selectorTileDecodeAccumulators hw jobs before after tracked low high
    hTrack (fun i h => by simpa only [low,dif_pos h] using hLow i h) hHighZero hNoLowScatter
    (fun i h => by simpa only [high,dif_pos h] using hHigh i h)
    (fun i h => by simpa only [low,high,dif_pos h] using hWord i h) hDispatch
  intro i hi'
  obtain ⟨hretL,hretH⟩ := hdecode i hi'
  have hcount := (req i hi').selected_eq_count x i threshold side side (by exact_mod_cast hside)
    (by exact_mod_cast harea) (hRep i hi')
  rw [hretL,hretH]
  simp only [low,high,dif_pos hi']
  rw [← mul_add,hcount,mul_assoc]

/-- Match the normalizer ABI before it has scaled the low accumulator
by the common redistribution factorial. -/
theorem selectorTileHigh_redistributedCounts {w : ℕ} {x : OracleInst} [NeZero x.p]
    {m k lo hi total threshold : ℕ} (hw : 0 < w) (factor : ℕ)
    (jobs : ℕ → SelectorTileScheduledJob w) (before after : ℤ → BitVec w) (tracked : Set ℤ)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (side : ℕ) (hside : 0 < side) (harea : x.p ≤ side*side)
    (hRep : ∀ i (h : i < x.len), (req i h).Represents x i side)
    (hTrack : ∀ i < x.len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i (h : i < x.len), before (lo+i : ℕ) = BitVec.ofInt w ((req i h).low threshold))
    (hHighZero : ∀ i < x.len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < x.len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i (h : i < x.len), (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) =
      (factor : ℤ)*((req i h).high threshold))
    (hWord : ∀ i (h : i < x.len), |(req i h).low threshold| < (2 : ℤ)^(w-1) ∧
      |(factor : ℤ)*(req i h).high threshold| < (2 : ℤ)^(w-1))
    (hDispatch : ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
      (∑ j ∈ Finset.range total, (jobs j).contribution z)) :
    ∀ i (h : i < x.len), (after (lo+i : ℕ)).toInt = (req i h).low threshold ∧
      (factor : ℤ)*(after (lo+i : ℕ)).toInt + (after (hi+i : ℕ)).toInt =
      ((factor : ℤ)*4^(m+k))*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
  let low (i : ℕ) := if h : i < x.len then (req i h).low threshold else 0
  let high (i : ℕ) := if h : i < x.len then (factor : ℤ)*(req i h).high threshold else 0
  have hdecode := selectorTileDecodeAccumulators hw jobs before after tracked low high
    hTrack (fun i h => by simpa only [low,dif_pos h] using hLow i h) hHighZero hNoLowScatter
    (fun i h => by simpa only [high,dif_pos h] using hHigh i h)
    (fun i h => by simpa only [low,high,dif_pos h] using hWord i h) hDispatch
  intro i hi'
  obtain ⟨hretL,hretH⟩ := hdecode i hi'
  have hcount := (req i hi').selected_eq_count x i threshold side side (by exact_mod_cast hside)
    (by exact_mod_cast harea) (hRep i hi')
  refine ⟨by simpa only [low,dif_pos hi'] using hretL,?_⟩
  rw [hretL,hretH]
  simp only [low,high,dif_pos hi']
  rw [← mul_add,hcount,mul_assoc]

/-- Restoring the borrowed machine cells preserves the two authenticated
numerator arrays and reconstructs the unchanged input prefix. -/
theorem selectorTileNormalize_afterRestore {w : ℕ} {x : OracleInst} {fr lo hi scale : ℕ}
    (μ₀ : ℕ → ℤ) (original raw restored : ℤ → BitVec w)
    (hlo : 81 ≤ lo) (hhi : 81 ≤ hi)
    (hrestoreLow : ∀ i : ℕ, i < 81 → restored i = original i)
    (hrestoreHigh : ∀ i : ℕ, 81 ≤ i → restored i = raw i)
    (horiginal : Kept μ₀ (fun i => (original i).toInt) fr)
    (hraw : ∀ i : ℕ, 81 ≤ i → i < fr → raw i = original i)
    (hscaled : ∀ i < x.len, (raw (lo+i : ℕ)).toInt + (raw (hi+i : ℕ)).toInt =
      (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ)) :
    Kept μ₀ (fun i => (restored i).toInt) fr ∧
      ∀ i < x.len, (restored (lo+i : ℕ)).toInt + (restored (hi+i : ℕ)).toInt =
        (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
  constructor
  · intro i hif
    by_cases h : i < 81
    · simpa only [hrestoreLow i h] using horiginal i hif
    · simpa only [hrestoreHigh i (by omega), hraw i (by omega) hif] using horiginal i hif
  · intro i hi'
    rw [hrestoreHigh (lo+i) (by omega), hrestoreHigh (hi+i) (by omega)]
    exact hscaled i hi'

/-- Run the existing checked quotient normalizer directly on the signed
decoding of the actual tile output heap. -/
theorem selectorTileHigh_normalize_meets {w : ℕ} {lim : Limits} {P : Program}
    {pEntry pBits pPow pNorm pQuot d fr powers : ℕ} {μ₀ : ℕ → ℤ} {x : OracleInst} [NeZero x.p]
    {m k lo hi total threshold : ℕ} (hw : 0 < w) (factor : ℕ) (hfactor : 0 < factor)
    (jobs : ℕ → SelectorTileScheduledJob w) (before after : ℤ → BitVec w) (tracked : Set ℤ)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (side : ℕ) (hside : 0 < side) (harea : x.p ≤ side*side)
    (hRep : ∀ i (h : i < x.len), (req i h).Represents x i side)
    (hTrack : ∀ i < x.len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i (h : i < x.len), before (lo+i : ℕ) = BitVec.ofInt w ((factor : ℤ)*(req i h).low threshold))
    (hHighZero : ∀ i < x.len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < x.len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i (h : i < x.len), (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) =
      (factor : ℤ)*(req i h).high threshold)
    (hWord : ∀ i (h : i < x.len), |(factor : ℤ)*(req i h).low threshold| < (2 : ℤ)^(w-1) ∧
      |(factor : ℤ)*(req i h).high threshold| < (2 : ℤ)^(w-1))
    (hDispatch : ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
      (∑ j ∈ Finset.range total, (jobs j).contribution z))
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : ((factor : ℤ)*4^(m+k))*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ (fun i => (after i).toInt) fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,((factor : ℤ)*4^(m+k)),powers,x.s] (fun i => (after i).toInt)
      (prepareFoldedNormalizeTime x.len x.s)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  have hscaled := selectorTileHigh_scaledCounts hw factor jobs before after tracked req side hside harea
    hRep hTrack hLow hHighZero hNoLowScatter hHigh hWord hDispatch
  have hscale : 0 < factor*4^(m+k) := by positivity
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (prepareFoldedNormalizeScaled_meets hentry hbitsEntry hpowEntry hnormEntry hquotEntry hdepth
    hscale (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hscaled) hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmax) hkept)

/-- Execute the protected raw tile and use its restored heap as the
input to the checked normalizer. The raw proof supplies the signed
numerators and preservation of the original prefix above the registers. -/
theorem selectorTileNormalize_continue {w : ℕ} {sizes : Sizes w} {state : State}
    {P : Program} {x : OracleInst} {q d pEntry pBits pPow pNorm pQuot fr lo hi powers scale : ℕ}
    (body : ℕ → List EndStatement.Instr) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (μ₀ : ℕ → ℤ) (ptr : ℤ) (fuel t : ℕ)
    (hFrame : Framed sizes state q m) (hw : 0 < w) (hp : 81 ≤ ptr)
    (hend : ptr+81 < (2 : ℤ)^(w-1))
    (hptr : m (cT 0) = BitVec.ofInt w ptr) (hzero : m cZERO = 0) (hone : m cONE = 1)
    (hscale : 0 < scale)
    (hLoReg : 81 ≤ lo) (hHiReg : 81 ≤ hi)
    (horiginal : Kept μ₀ (fun i => (m i).toInt) fr)
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < sizes.lim.depth)
    (hdst : fr+x.len ≤ sizes.lim.space)
    (hlo : lo+x.len ≤ sizes.lim.space) (hhi : hi+x.len ≤ sizes.lim.space)
    (hpows : powers+Nat.size x.s ≤ sizes.lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (sizes.lim.space : ℤ) ≤ sizes.lim.word) (hblock : 0 < x.s)
    (hmax : (scale : ℤ)*(2 : ℤ)^Nat.size x.s ≤ sizes.lim.word)
    (hbody :
      let pc := before.length+163
      let machine := before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after
      let saved := oracleSaveHeapState (Function.update m cADDR (BitVec.ofInt w ptr)) ptr oracleBorrowedCells
      ∃ mid, EndStatement.exec machine (t+163+fuel) pc saved =
        EndStatement.exec machine (t+163) (pc+(body pc).length) mid ∧
        ((∀ i : ℕ, 81 ≤ i → i < fr → mid i = m i) ∧
          (∀ i < x.len, (mid (lo+i : ℕ)).toInt + (mid (hi+i : ℕ)).toInt =
            (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))) ∧
        (∀ z, ptr ≤ z → z < ptr+81 → mid z = saved z) ∧
        (∀ z, z < 0 → z ≠ cADDR → mid z = m z)) :
    let pc := before.length+163
    let machine := before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after
    ∃ next, EndStatement.exec machine (t+163+fuel+163) before.length m =
      EndStatement.exec machine t (pc+(body pc).length+163) next ∧
      Framed sizes {state with mem := fun i => (next i).toInt} q next ∧
      Meets sizes.lim P pEntry d [fr,lo,hi,x.len,(scale : ℤ),powers,x.s] (fun i => (next i).toInt)
        (prepareFoldedNormalizeTime x.len x.s) (foldedScratchOracleTask.Post x μ₀ fr) := by
  obtain ⟨next,mid,hexec,⟨hraw,hscaled⟩,hNext,hRestoredLow,hRestoredHigh⟩ :=
    oracleProtectTileHeap_continue body before after m ptr fuel t hFrame hw hp hend hptr hzero hone _ hbody
  obtain ⟨hkept,houtput⟩ := selectorTileNormalize_afterRestore μ₀ m mid next hLoReg hHiReg
    hRestoredLow hRestoredHigh horiginal hraw hscaled
  exact ⟨next,hexec,hNext,prepareFoldedNormalizeScaled_meets hentry hbitsEntry hpowEntry hnormEntry hquotEntry
    hdepth hscale houtput hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept⟩

/-- The real normalization code uses one quotient per block-major pair,
plus setup of the shared denominator powers. -/
theorem walshWitnessNormalizeFuel_log_le {x : OracleInst} (hn : 1 ≤ x.n)
    (hs : x.s = fullFoldWitnessBlock x.n) :
    (prepareFoldedNormalizeTime x.len x.s : ℝ) ≤
      214*(Nat.log 2 x.n+1 : ℝ)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let L := Nat.log 2 x.n+1
  let rate := 3-fullFoldWitnessBlockExponent
  let B := (x.n : ℝ)^rate
  have hL : 1 ≤ L := by unfold L; omega
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast hn) (by unfold rate fullFoldWitnessBlockExponent; norm_num)
  have hsize : Nat.size x.s ≤ L := (Nat.size_le_size (hs ▸ (fullFoldWitnessBlock_bounds hn).2.2.2)).trans
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hlen : (x.len : ℝ) ≤ 2*B := by
    unfold OracleInst.len
    rw [hs,show (x.n+fullFoldWitnessBlock x.n-1)/fullFoldWitnessBlock x.n*(x.n*x.n) =
      walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n by unfold walshNativeBlockCount; ring]
    exact selectorWitnessBlockMajorRequests_le hn
  have hexact : prepareFoldedNormalizeTime x.len x.s = x.len*(29*Nat.size x.s+35)+37*Nat.size x.s+49 := by
    unfold prepareFoldedNormalizeTime blockBitsTime powTableTime normalizePairedCountsTime exactQuotientTime
    ring
  have hbound : prepareFoldedNormalizeTime x.len x.s ≤ x.len*(64*L)+86*L := by
    rw [hexact]
    have h₁ := Nat.mul_le_mul_left x.len (show 29*Nat.size x.s+35 ≤ 64*L by omega)
    omega
  calc
    _ ≤ (x.len : ℝ)*(64*(L : ℝ))+86*(L : ℝ) := by exact_mod_cast hbound
    _ ≤ (2*B)*(64*(L : ℝ))+86*(L : ℝ) := by gcongr
    _ ≤ _ := by
      have hLB := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ L by positivity)
      have hcast : (L : ℝ) = (Nat.log 2 x.n : ℝ)+1 := by simp [L]
      rw [← hcast]
      change 2*B*(64*(L : ℝ))+86*(L : ℝ) ≤ 214*(L : ℝ)*B
      nlinarith only [hLB]

/-- The common redistribution private count is bounded by the ambient
two-sided packed site count. -/
theorem walshUnitRedistributionPrivateCount_le {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (query : Fin (oracleUnitPackedLayout x index hp).outerBits ⊕
      Fin (oracleUnitPackedLayout x index hp).outerBits → Option (Bool × Bool)) :
    Fintype.card (alignedBasePrivateSites query) ≤ 6*(Nat.log 2 x.n+1) := by
  have hOuter := (walshUnitLocatorDim_le (index := index) hp hn hs hpn).2
  have hPrivate := Finset.card_le_univ (alignedBasePrivateSites query)
  simp only [Fintype.card_sum, Fintype.card_fin] at hPrivate
  rw [Fintype.card_coe]
  omega

/-- The denominator, including the largest power-of-two quotient probe,
fits with a logarithmic times log-log allowance for the factorial. -/
theorem walshUnitRedistributionWordBound {x : OracleInst} {index H : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (hH : H ≤ 6*(Nat.log 2 x.n+1)) :
    let layout := oracleUnitPackedLayout x index hp
    let L := Nat.log 2 x.n+1
    (4 : ℤ)^(layout.middleBits+layout.outerBits)*H.factorial*(2 : ℤ)^Nat.size x.s ≤
      (2 : ℤ)^(13*L+6*L*Nat.size (6*L)) := by
  intro layout L
  obtain ⟨hM,hK⟩ := walshUnitLocatorDim_le (index := index) hp hn hs hpn
  have hSize : Nat.size x.s ≤ L := (Nat.size_le_size hs).trans
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hFact : H*Nat.size H ≤ 6*L*Nat.size (6*L) :=
    Nat.mul_le_mul hH (Nat.size_le_size hH)
  have hScale := walshRedistributionScale_wordBound H (layout.middleBits+layout.outerBits) (Nat.size x.s)
  have hExponent : 2*(layout.middleBits+layout.outerBits)+H*Nat.size H+Nat.size x.s ≤
      13*L+6*L*Nat.size (6*L) := by
    change layout.middleBits ≤ 3*L at hM
    change layout.outerBits ≤ 3*L at hK
    omega
  exact_mod_cast hScale.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hExponent)

/-- Charge the factorial computation and in-place low scaling as part
of the trial's actual normalization routine. -/
theorem walshWitnessRedistributedNormalizeFuel_log_le {x : OracleInst} {H : ℕ} (hn : 1 ≤ x.n)
    (hs : x.s = fullFoldWitnessBlock x.n) (hH : H ≤ 6*(Nat.log 2 x.n+1)) :
    (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤
      443*(Nat.log 2 x.n+1 : ℝ)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let L : ℝ := (Nat.log 2 x.n : ℝ)+1
  let B : ℝ := (x.n : ℝ)^(3-fullFoldWitnessBlockExponent)
  have hL : 1 ≤ L := by
    unfold L
    have hlog : (0 : ℝ) ≤ Nat.log 2 x.n := by positivity
    linarith only [hlog]
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast hn) (by
    unfold fullFoldWitnessBlockExponent
    norm_num)
  have hLB₁ : L ≤ L*B := le_mul_of_one_le_right (by linarith) hB
  have hLB₂ : B ≤ L*B := le_mul_of_one_le_left (by linarith) hL
  have hH' : (H : ℝ) ≤ 6*L := by unfold L; exact_mod_cast hH
  have hLen : (x.len : ℝ) ≤ 2*B := by
    unfold OracleInst.len
    rw [hs,show (x.n+fullFoldWitnessBlock x.n-1)/fullFoldWitnessBlock x.n*(x.n*x.n) =
      walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n by
      unfold walshNativeBlockCount
      ring]
    exact selectorWitnessBlockMajorRequests_le hn
  have hNorm := walshWitnessNormalizeFuel_log_le hn hs
  have hExact : walshNormalizeRedistributedTime x.len x.s H =
      15*H+30*x.len+prepareFoldedNormalizeTime x.len x.s+79 := by
    unfold walshNormalizeRedistributedTime walshScaleLowTime walshFactorialScaleTime
    ring
  have hOne : (1 : ℝ) ≤ L*B := hL.trans hLB₁
  change (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤ 443*L*B
  rw [hExact]
  push_cast
  change (prepareFoldedNormalizeTime x.len x.s : ℝ) ≤ 214*L*B at hNorm
  linarith only [hH',hLen,hNorm,hLB₁,hLB₂,hOne]

/-- The actual quotient-normalization fuel fits the normalization term of
the saved phase ledger. -/
theorem walshWitnessNormalizeFuel_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (phase : ℝ) (H : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
      (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  let δ : ℝ := 1/10^13
  let K : ℝ := 443*(2/Real.log 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 1 (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (2 : ℕ)] with n hlog hn
  intro x phase H hx hs hH
  have hnX : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ := by
    have hnonneg : 0 ≤ (n : ℝ)^δ := by positivity
    apply (le_abs_self _).trans
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hlog
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have h := walshWitnessRedistributedNormalizeFuel_log_le hnX (by simpa only [hx] using hs)
    (by simpa only [hx] using hH)
  rw [hx] at h
  calc
    _ ≤ _ := h
    _ ≤ K*((n : ℝ)^δ*(n : ℝ)^(3-fullFoldWitnessBlockExponent)) := by
      unfold K
      rw [show 443 * (2 / Real.log 2) * ((n : ℝ)^δ * (n : ℝ)^(3-fullFoldWitnessBlockExponent)) =
        443 * (2 / Real.log 2 * (n : ℝ)^δ) * (n : ℝ)^(3-fullFoldWitnessBlockExponent) by ring]
      gcongr
      exact hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
    _ ≤ _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [savedFullFoldPhaseSavings]
      norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]

end APSPResearch

end

/-! ### merged from `OracleProtectedSelectorSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler EndStatement

private theorem oracleSaveHeapCells_len (regs : List ℤ) :
    (oracleSaveHeapCells regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp only [oracleSaveHeapCells,List.length_append,List.length_cons,List.length_nil,ih]
    omega

/-- Run the fixed packed selector schedule in a Light compiler frame.
The backup is counted among the stable caller cells and receives no
scatter contributions. The continuation sees the decoded signed heap. -/
theorem oracleProtectedSelectorSchedule_continue
    {w : ℕ} {sizes : Sizes w} {state : Light.State} {q : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total t : ℕ)
    (tracked : Set ℤ) (before after : List Instr) (m : ℤ → BitVec w)
    (ptr baseCell countCell : ℤ)
    (layout : SelectorTileScheduledLayout jobs base total (tracked ∪ Set.Ico ptr (ptr+81)))
    (hFrame : Framed sizes state q m) (hw : 0 < w)
    (hPtrLow : 81 ≤ ptr) (hPtrEnd : ptr+81 < (2 : ℤ)^(w-1))
    (hPtr : m (cT 0) = BitVec.ofInt w ptr) (hZero : m cZERO = 0) (hOne : m cONE = 1)
    (hBaseCell : 81 ≤ baseCell) (hCountCell : 81 ≤ countCell)
    (hb : m baseCell = BitVec.ofInt w base) (hc : m countCell = BitVec.ofInt w total)
    (hBaseApart : baseCell < ptr ∨ ptr+81 ≤ baseCell)
    (hCountApart : countCell < ptr ∨ ptr+81 ≤ countCell)
    (prepared : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hReadApart : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      z < ptr ∨ ptr+81 ≤ z)
    (hTrackedApart : ∀ z ∈ tracked, z < ptr ∨ ptr+81 ≤ z)
    (hBackupTargets : ∀ j < total, ∀ i < (jobs j).b.count,
      (jobs j).scatter.base+(jobs j).request i < ptr ∨
        ptr+81 ≤ (jobs j).scatter.base+(jobs j).request i) :
    let body := fun e => selectorTileScheduledDispatch e baseCell countCell
    let P := before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after
    let fuel := 7+∑ j ∈ Finset.range total,
      selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ next, exec P (t+163+fuel+163) before.length m =
      exec P t (before.length+163+1083+163) next ∧
      Framed sizes { state with mem := fun i => (next i).toInt } q next ∧
      (∀ z ∈ tracked, next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ i : ℕ, i < 81 → next i = m i) := by
  let body := fun e => selectorTileScheduledDispatch e baseCell countCell
  let fuel := 7+∑ j ∈ Finset.range total,
    selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
  let pre := before ++ [oracleBackupCursor] ++ oracleSaveHeapCells oracleBorrowedCells
  let post := [oracleBackupCursor] ++ oracleRestoreHeapCells oracleBorrowedCells ++ after
  let saved := oracleSaveHeapState (Function.update m cADDR (BitVec.ofInt w ptr)) ptr oracleBorrowedCells
  let Q (mid : ℤ → BitVec w) := ∀ z ∈ tracked, mid z = m z + BitVec.ofInt w
    (∑ j ∈ Finset.range total, (jobs j).contribution z)
  have hPreLen : pre.length = before.length+163 := by
    simp [pre,oracleSaveHeapCells_len]
  have hSaved (z : ℤ) (hne : z ≠ cADDR) (h : z < ptr ∨ ptr+81 ≤ z) : saved z = m z := by
    exact (oracleSaveHeapState_frame _ _ z _ hne (by simpa using h)).trans
      (Function.update_of_ne hne ..)
  have hSched : ∃ mid, exec (pre ++ body pre.length ++ post) (t+163+fuel)
      pre.length saved = exec (pre ++ body pre.length ++ post) (t+163) (pre.length+1083) mid ∧
      (∀ z ∈ tracked ∪ Set.Ico ptr (ptr+81), mid z = saved z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → mid z = saved z) := by
    obtain ⟨mid,he,_,hTrack,hNeg⟩ := selectorTileScheduledDispatch_fromCells jobs base total (t+163)
      (tracked ∪ Set.Ico ptr (ptr+81)) layout pre post saved baseCell countCell hw
      (Or.inr (by omega)) (Or.inr (by omega))
      ((hSaved baseCell (by unfold cADDR; omega) hBaseApart).trans hb)
      ((hSaved countCell (by unfold cADDR; omega) hCountApart).trans hc)
      (fun j hj => (prepared j hj).transport fun z hz =>
        hSaved z (by have h := layout.futureHigh j hj z hz; unfold cADDR; omega)
          (hReadApart j hj z hz))
    exact ⟨mid,by simpa only [fuel,Nat.add_assoc,body] using he,hTrack,hNeg⟩
  have hP : pre ++ body pre.length ++ post =
      before ++ oracleProtectHeap oracleBorrowedCells body before.length ++ after := by
    simp [pre,post,oracleSaveHeapCells_len,oracleProtectHeap,List.append_assoc]
  obtain ⟨mid,hExec,hTrack,hNeg⟩ := hSched
  rw [hP,hPreLen] at hExec
  have hQ : Q mid := by
    intro z hz
    have hzLow := layout.trackedHigh z (Or.inl hz)
    rw [hTrack z (Or.inl hz),hSaved z (by unfold cADDR; omega) (hTrackedApart z hz)]
  have hBackup (z : ℤ) (hlo : ptr ≤ z) (hhi : z < ptr+81) : mid z = saved z := by
    have hSum : (∑ j ∈ Finset.range total, (jobs j).contribution z) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply SelectorTileScheduledJob.contribution_eq_zero
      intro i hi
      have hApart := hBackupTargets j (Finset.mem_range.mp hj) i hi
      omega
    rw [hTrack z (Or.inr ⟨hlo,hhi⟩),hSum]
    simp
  obtain ⟨next,mid',he,hmid,hReturn,hLow,hHigh⟩ :=
    oracleProtectTileHeap_continue body before after m ptr fuel t hFrame hw hPtrLow hPtrEnd hPtr hZero hOne Q
      ⟨mid,by simpa [body] using hExec,hQ,hBackup,
        fun z hz hne => (hNeg z hz).trans (hSaved z hne (Or.inl (by omega)))⟩
  refine ⟨next,by simpa [body] using he,hReturn,?_,hLow⟩
  intro z hz
  have hzLow := layout.trackedHigh z (Or.inl hz)
  have hzNat : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hKeep := hHigh z.toNat (by omega)
  rw [hzNat] at hKeep
  exact hKeep.trans (hmid z hz)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheMailboxWrite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOwnerCacheMailboxExprs : List Expr :=
  [k 1,k 0,(k 0 -' k 1),k 0 -' v 8,v 3 +' v 8 -' k 1,v 7,v 4,k 0 -' v 9,
    v 1,k 0 -' v 10,v 2,v 5,v 6,v 2,k 0 -' v 10]

/-- Materialize the signed raw sampler mailbox in the shared Light heap. -/
def selectorHighOwnerCacheMailboxWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerCacheMailboxExprs

theorem selectorHighOwnerCacheMailboxWrite_meets {lim : Limits} {P : Program}
    {d entry mailbox source factors table base denominator rate depth scan width count : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighOwnerCacheMailboxWriteBody)
    (hFit : mailbox+15 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hTable : (table : ℤ)+scan ≤ lim.word)
    (hWords : ∀ z ∈ selectorHighOwnerCacheMailboxWords source factors table base denominator rate
      depth scan width count, |z| ≤ lim.word) :
    Meets lim P entry d [mailbox,source,factors,table,base,denominator,rate,((2 : ℕ)^depth : ℕ),
      scan,width,count] μ 120 (fun _ out =>
      Seg out mailbox (selectorHighOwnerCacheMailboxWords source factors table base denominator rate
        depth scan width count) ∧ SameOutside μ out mailbox 15) := by
  let args : List ℤ :=
    [mailbox,source,factors,table,base,denominator,rate,((2 : ℕ)^depth : ℕ),scan,width,count]
  let words := selectorHighOwnerCacheMailboxWords source factors table base denominator rate depth scan width count
  have hSource := hWords source (by simp [selectorHighOwnerCacheMailboxWords])
  have hFactors := hWords factors (by simp [selectorHighOwnerCacheMailboxWords])
  have hBase := hWords base (by simp [selectorHighOwnerCacheMailboxWords])
  have hDen := hWords denominator (by simp [selectorHighOwnerCacheMailboxWords])
  have hRate := hWords rate (by simp [selectorHighOwnerCacheMailboxWords])
  have hRadix := hWords ((2^depth : ℕ) : ℤ) (by simp [selectorHighOwnerCacheMailboxWords])
  have hScan := hWords (-(scan : ℤ)) (by simp [selectorHighOwnerCacheMailboxWords])
  have hWidth := hWords (-(width : ℤ)) (by simp [selectorHighOwnerCacheMailboxWords])
  have hCount := hWords (-(count : ℤ)) (by simp [selectorHighOwnerCacheMailboxWords])
  have hLast := hWords ((table : ℤ)+scan-1) (by simp [selectorHighOwnerCacheMailboxWords])
  rw [abs_neg,abs_of_nonneg (by positivity)] at hScan hWidth hCount
  apply Meets.of_body he
  unfold selectorHighOwnerCacheMailboxWriteBody
  have hRun := selectorArenaEmit_ends (P := P) (d := d) args (v 0) mailbox 0
    selectorHighOwnerCacheMailboxExprs words μ rfl (by simpa [selectorHighOwnerCacheMailboxExprs] using hFit)
    hSpace (fun mem => by light_side [args]) ?_
  · exact hRun.mono (by decide) (fun _ h => by
      simpa [selectorHighOwnerCacheMailboxExprs,words] using h)
  · intro i hi mem
    have hi' : i < 15 := hi
    interval_cases i <;>
      light_side [selectorHighOwnerCacheMailboxExprs,selectorHighOwnerCacheMailboxWords,args,words]

end APSPResearch

end

-- ported by pkg/scripts/port.py

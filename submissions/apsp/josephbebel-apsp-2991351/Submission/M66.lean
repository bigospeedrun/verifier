import Submission.M32
import Submission.M33
import Submission.M38
import Submission.M4
import Submission.M65

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleCompiledContinuation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- A checked compiler run of a single statement can be placed before any
subsequent continuation, without requiring that it already has a verdict. -/
theorem oracleSteps_continue {w : ℕ} {code : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} (h : Steps code n first last) (t : ℕ) :
    EndStatement.exec code (t+n) first.pc first.mem =
      EndStatement.exec code t last.pc last.mem := by
  induction n generalizing first with
  | zero =>
    obtain rfl := h
    rfl
  | succ n ih =>
    obtain ⟨mid,hstep,hchain⟩ := h
    rw [Nat.add_succ,exec_succ_of_step hstep]
    exact ih hchain

/-- Splice compiled Light code onto a preceding raw execution. The Light
state and machine memory at the join are shared by both proofs. -/
theorem oracleCompiledContinuation
    {w : ℕ} (S : Setting w) {depth frame entry pos rawFuel T : ℕ}
    {stmt : Stmt} {state : State} {initial mid : ℤ → BitVec w} {Q : State → Prop}
    (hprefix : ∀ t, EndStatement.exec S.code (t+rawFuel) entry initial =
      EndStatement.exec S.code t pos mid)
    (hStart : Start S depth stmt state pos frame mid)
    (hLight : Ends S.lim S.P depth stmt state T Q) :
    ∃ (last : ℤ → BitVec w) (out : State) (n : ℕ),
      n ≤ stepsPerStep S.disp*T ∧ Q out ∧ Framed S.toSizes out frame last ∧
      ∀ t, EndStatement.exec S.code (t+(rawFuel+n)) entry initial =
        EndStatement.exec S.code t (pos+stmt.size S.F) last := by
  obtain ⟨out,c,hrun,hc,hq⟩ := hLight
  obtain ⟨last,n,hFinish⟩ := sim S hrun pos frame mid hStart
  refine ⟨last,out,n,hFinish.le.trans (Nat.mul_le_mul_left _ hc),hq,
    ⟨hFinish.rel,hStart.low,hStart.high⟩,?_⟩
  intro t
  have hEq : t+(rawFuel+n) = (t+n)+rawFuel := by omega
  rw [hEq, hprefix (t+n)]
  exact oracleSteps_continue hFinish.run t

/-- Reserve the compiler's full budget before choosing the raw join
state. Any unused compiled budget is passed to the suffix, so the raw
proof need only supply a join for this single reserved tail fuel. -/
theorem oracleCompiledContinuation_reserved
    {w : ℕ} (S : Setting w) {depth frame entry pos rawFuel T t : ℕ}
    {stmt : Stmt} {state : State} {initial mid : ℤ → BitVec w} {Q : State → Prop}
    (hprefix : EndStatement.exec S.code ((t+stepsPerStep S.disp*T)+rawFuel) entry initial =
      EndStatement.exec S.code (t+stepsPerStep S.disp*T) pos mid)
    (hStart : Start S depth stmt state pos frame mid)
    (hLight : Ends S.lim S.P depth stmt state T Q) :
    ∃ (last : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*T ∧ Q out ∧ Framed S.toSizes out frame last ∧
      EndStatement.exec S.code ((t+stepsPerStep S.disp*T)+rawFuel) entry initial =
        EndStatement.exec S.code (t+slack) (pos+stmt.size S.F) last := by
  obtain ⟨out,c,hrun,hc,hq⟩ := hLight
  obtain ⟨last,n,hFinish⟩ := sim S hrun pos frame mid hStart
  have hn := hFinish.le.trans (Nat.mul_le_mul_left _ hc)
  let slack := stepsPerStep S.disp*T - n
  refine ⟨last,out,slack,by dsimp [slack]; omega,hq,
    ⟨hFinish.rel,hStart.low,hStart.high⟩,?_⟩
  rw [hprefix,show t+stepsPerStep S.disp*T = (t+slack)+n by dsimp [slack]; omega]
  exact oracleSteps_continue hFinish.run (t+slack)

/-- Compile a preparation phase that precedes raw code. The reserve
passed to the raw entry is its requested fuel plus unused compilation
steps, with the prepared heap and compiler frame at that entry. -/
theorem oracleCompiledPrefix_reserved
    {w : ℕ} (S : Setting w) {depth frame pos T t : ℕ}
    {stmt : Stmt} {state : State} {initial : ℤ → BitVec w} {Q : State → Prop}
    (hStart : Start S depth stmt state pos frame initial)
    (hLight : Ends S.lim S.P depth stmt state T Q) :
    ∃ (mid : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*T ∧ Q out ∧ Framed S.toSizes out frame mid ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*T) pos initial =
        EndStatement.exec S.code (t+slack) (pos+stmt.size S.F) mid := by
  obtain ⟨out,c,hRun,hc,hOut⟩ := hLight
  obtain ⟨mid,n,hFinish⟩ := sim S hRun pos frame initial hStart
  have hN := hFinish.le.trans (Nat.mul_le_mul_left _ hc)
  let slack := stepsPerStep S.disp*T-n
  refine ⟨mid,out,slack,by dsimp [slack]; omega,hOut,⟨hFinish.rel,hStart.low,hStart.high⟩,?_⟩
  rw [show t+stepsPerStep S.disp*T = (t+slack)+n by dsimp [slack]; omega]
  exact oracleSteps_continue hFinish.run (t+slack)

end APSPResearch

end

/-! ### merged from `OracleBoundedRawHeap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The Light compiler represents the signed raw heap only below its
space limit. Outside that range the logical memory can be zero. -/
def oracleBoundedRawHeap {w : ℕ} (lim : Limits) (raw : ℤ → BitVec w) (i : ℕ) : ℤ :=
  if i < lim.space then (raw i).toInt else 0

@[simp] theorem oracleBoundedRawHeap_read {w : ℕ} {lim : Limits} {raw : ℤ → BitVec w}
    {i : ℕ} (hi : i < lim.space) : oracleBoundedRawHeap lim raw i = (raw i).toInt :=
  if_pos hi

theorem oracleBoundedRawHeap_framed
    {w : ℕ} {sizes : Sizes w} {state : State} {q : ℕ} {raw : ℤ → BitVec w}
    (h : Framed sizes { state with mem := fun i => (raw i).toInt } q raw) :
    Framed sizes { state with mem := oracleBoundedRawHeap sizes.lim raw } q raw := by
  refine ⟨{h.rel with mem := ?_},h.low,h.high⟩
  intro i hi
  exact (h.rel.mem i hi).trans (by simp only [oracleBoundedRawHeap_read hi])

theorem oracleBoundedRawHeap_bounded
    {w : ℕ} {lim : Limits} {state : State} {raw : ℤ → BitVec w}
    (hLoc : ∀ i, |state.loc i| ≤ lim.word)
    (hMem : ∀ i < lim.space, |(raw (i : ℤ)).toInt| ≤ lim.word) :
    ({state with mem := oracleBoundedRawHeap lim raw}).Bounded lim := by
  refine ⟨hLoc,?_⟩
  intro i
  change |oracleBoundedRawHeap lim raw i| ≤ lim.word
  by_cases hi : i < lim.space
  · rw [oracleBoundedRawHeap_read hi]
    exact hMem i hi
  · simpa [oracleBoundedRawHeap,hi] using (abs_nonneg (state.loc 0)).trans (hLoc 0)

/-- Reenter a compiled statement after raw code using the preserved locals
and the decoded caller heap. Bounds are needed only for cells the Light
program can address. -/
theorem oracleBoundedRawHeap_start
    {w : ℕ} (S : Setting w) {state : State} {q depth pc : ℕ}
    {s : Stmt} {raw : ℤ → BitVec w}
    (h : Framed S.toSizes { state with mem := fun i => (raw i).toInt } q raw)
    (hCode : ThreeSumApsp.WordRam.CodeAt S.code pc (compileStmt S.toCodeLayout s pc))
    (hBelow : pc+s.size S.F ≤ S.disp) (hWidth : s.width ≤ S.F)
    (hRoom : q+S.F+(S.F+1)*(S.lim.depth-depth) ≤ S.Q)
    (hLoc : ∀ i, |state.loc i| ≤ S.lim.word)
    (hMem : ∀ i < S.lim.space, |(raw (i : ℤ)).toInt| ≤ S.lim.word) :
    Start S depth s { state with mem := oracleBoundedRawHeap S.lim raw } pc q raw where
  toFramed := oracleBoundedRawHeap_framed h
  codeAt := hCode
  below := hBelow
  width := hWidth
  bounded := oracleBoundedRawHeap_bounded hLoc hMem
  room := hRoom

/-- The initial signed decode is exact when the frame holds bounded Light
words. This is useful for restored cells and untouched caller tables. -/
theorem oracleBoundedRawHeap_initial
    {w : ℕ} {sizes : Sizes w} {state : State} {q i : ℕ} {raw : ℤ → BitVec w}
    (h : Framed sizes state q raw) (hi : i < sizes.lim.space) (hword : |state.mem i| ≤ sizes.lim.word) :
    (raw (i : ℤ)).toInt = state.mem i := by
  rw [h.rel.mem i hi]
  exact ThreeSumApsp.WordRam.toInt_wd (sizes.fits.inRange hword)

/-- Two compiler phases may share the same code and local frame while
using different heap limits. Restricting the logical heap does not copy
or rewrite any raw memory. -/
theorem oracleBoundedRawHeap_restrict
    {w : ℕ} {old new : Sizes w} {state : State} {q : ℕ} {raw : ℤ → BitVec w}
    (h : Framed old { state with mem := fun i => (raw i).toInt } q raw)
    (hSpace : new.lim.space ≤ old.lim.space)
    (hWidth : new.F = old.F) (hPool : new.disp ≤ old.disp) (hStack : old.Q ≤ new.Q) :
    Framed new { state with mem := oracleBoundedRawHeap new.lim raw } q raw := by
  refine ⟨⟨h.rel.one,h.rel.zero,h.rel.neg,?_,h.rel.fp,?_,?_⟩,h.low,?_⟩
  · intro n hn
    exact h.rel.pool n (hn.trans hPool)
  · intro x hx
    rw [hWidth] at hx
    exact h.rel.loc x hx
  · intro i hi
    exact (h.rel.mem i (hi.trans_le hSpace)).trans (by simp only [oracleBoundedRawHeap_read hi])
  · rw [hWidth]
    exact h.high.trans hStack

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedBucketRanks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Invert one stable bucket to original source IDs. The value stored
for each source is its consecutive rank within the occupied group. -/
def selectorLowGroupedBucketRanksBody : Stmt :=
  .for 4 (v 3) (.store (v 0 +' M (v 2 +' v 4)) (v 4)) ;;
  .set 0 (k 0)

def selectorLowGroupedBucketRanksTime (count : ℕ) : ℕ := 35*count+20

theorem selectorLowGroupedBucketRanks_meets {lim : Limits} {P : Program}
    {d entry output group ids count sources : ℕ} {μ : ℕ → ℤ}
    (id : ℕ → ℕ)
    (he : P[entry]? = some selectorLowGroupedBucketRanksBody)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+count ≤ lim.space) (hOut : output+sources ≤ lim.space)
    (hSep : Apart ids count output sources)
    (hId : ∀ j < count, id j < sources ∧ μ (ids+j) = (id j : ℤ))
    (hUnique : ∀ i < count, ∀ j < count, id i = id j → i = j) :
    Meets lim P entry d [output,group,ids,count] μ (selectorLowGroupedBucketRanksTime count)
      (fun _ out => (∀ j < count, out (output+id j) = (j : ℤ)) ∧
        ∀ z, (∀ j < count, z ≠ output+id j) → out z = μ z) := by
  let W (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (output+id i) = (i : ℤ)) ∧
    ∀ z, (∀ i < j, z ≠ output+id i) → mem z = μ z
  apply Meets.of_body he
  unfold selectorLowGroupedBucketRanksBody selectorLowGroupedBucketRanksTime
  refine Ends.next (35*count+10) (Ends.forScratch [] W count 25
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj h
    obtain ⟨hDone,hKeep⟩ := h
    obtain ⟨hjId,hjWord⟩ := hId j hj
    have hi : mem (ids+j) = (id j : ℤ) := by
      rw [hKeep _ (fun i hi => by have := (hId i (hi.trans hj)).1; unfold Apart at hSep; omega),hjWord]
    have hiZ : mem ((ids : ℤ)+(j : ℤ)).toNat = (id j : ℤ) := by
      rw [show ((ids : ℤ)+(j : ℤ)).toNat = ids+j by omega,hi]
    refine Ends.storeTo (output+id j) (j : ℤ) ?_ (by light_side [hi,hiZ]) (by light_time)
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases e : i = j
      · subst i
        exact Function.update_self _ _ _
      · have hi' : i < j := by omega
        have hn : output+id i ≠ output+id j := by
          intro he
          exact e (hUnique i (by omega) j hj (by omega))
        rw [Function.update_of_ne hn,hDone i hi']
    · intro z hz
      exact (Function.update_of_ne (hz j (by omega)) _ _).trans (hKeep z (fun i hi => hz i (by omega)))
  · intro loc out h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- This is the order of the already sorted bucket, including the
stable order of repeated group keys. -/
def selectorLowGroupedRankOf (key : ℕ → ℕ) (n i : ℕ) : ℕ :=
  sortPos key n i - cntLt key (key i) n

theorem selectorLowGroupedRankOf_lt (key : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    selectorLowGroupedRankOf key n i < cntEq key (key i) n := by
  have h := sortPos_lt_cntLt_succ (kf := key) hi
  rw [cntLt_succ_left] at h
  have hn : cntLt key (key i) n ≤ sortPos key n i := by unfold sortPos; omega
  unfold selectorLowGroupedRankOf
  omega

set_option maxHeartbeats 1800000 in
/-- Produce the group-local rank column from the exact sorted source IDs
and prefix directory. This is one pass over the occupied entries of each
bucket, without re-sorting any requests. -/
theorem selectorLowGroupedRanks_meets {lim : Limits} {P : Program}
    {d entry pRank buckets ptr ids output n : ℕ} {μ : ℕ → ℤ}
    (key : ℕ → ℕ)
    (he : P[entry]? = some (selectorVisitBucketsBody pRank))
    (hRank : P[pRank]? = some selectorLowGroupedBucketRanksBody)
    (hKey : ∀ i < n, key i < buckets)
    (hStarts : ∀ j ≤ buckets, μ (ptr+j) = (cntLt key j n : ℤ))
    (hSorted : ∀ i < n, μ (ids+sortPos key n i) = (i : ℤ))
    (hPtr : ptr+buckets+1 ≤ lim.space) (hIds : ids+n ≤ lim.space)
    (hOut : output+n ≤ lim.space)
    (hSepPtr : Apart ptr (buckets+1) output n) (hSepIds : Apart ids n output n)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [buckets,ptr,ids,output] μ
      (selectorVisitBucketsTime buckets (fun i => cntLt key i n)
        (fun i => selectorLowGroupedBucketRanksTime (cntEq key i n)))
      (fun _ out => (∀ i < n, out (output+i) = (selectorLowGroupedRankOf key n i : ℤ)) ∧
        SameOutside μ out output n) := by
  let Inv (b : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, key i < b → mem (output+i) = (selectorLowGroupedRankOf key n i : ℤ)) ∧
    SameOutside μ mem output n
  refine (selectorVisitSortedBuckets_meets key
    (fun i => selectorLowGroupedBucketRanksTime (cntEq key i n)) Inv he
    ⟨by omega,fun _ _ => rfl⟩ hKey ?_ ?_ hPtr hIds hw hDepth ?_ ?_).mono le_rfl ?_
  · intro b hb mem hm i hi
    rw [hm.2 _ (by unfold Outside Apart at *; omega),hStarts i hi]
  · intro b hb mem hm i hi
    have hPos := sortPos_lt key hi
    rw [hm.2 _ (by unfold Outside Apart at *; omega),hSorted i hi]
  · intro b hb mem hm heq
    refine ⟨?_,hm.2⟩
    intro i hi hk
    have hR := selectorLowGroupedRankOf_lt key hi
    have hf : key i < b := by
      by_contra hn
      have hh : key i = b := by omega
      rw [hh,heq] at hR
      omega
    exact hm.1 i hi hf
  · intro b hb mem hm hPositive hBucket
    classical
    let count := cntEq key b n
    let id (j : ℕ) := if hj : j < count then Classical.choose (hBucket j hj).exists else 0
    have hAt (j : ℕ) (hj : j < count) :
        id j < n ∧ key (id j) = b ∧
          sortPos key n (id j) = cntLt key b n+j ∧
          mem (ids+(cntLt key b n+j)) = (id j : ℤ) := by
      simpa only [id,dif_pos hj] using Classical.choose_spec (hBucket j hj).exists
    have hCount : cntLt key b n+count ≤ n := by rw [← cntLt_succ_left]; apply cntLt_le
    have hFit : ids+cntLt key b n+count ≤ lim.space := by omega
    have hUnique (i : ℕ) (hi : i < count) (j : ℕ) (hj : j < count) (he : id i = id j) : i = j := by
      have hI := (hAt i hi).2.2.1
      have hJ := (hAt j hj).2.2.1
      rw [he,hJ] at hI
      omega
    refine (selectorLowGroupedBucketRanks_meets (group := b) (μ := mem) id hRank hw hFit hOut
      (by unfold Apart at *; omega)
      (fun j hj => ⟨(hAt j hj).1,by rw [Nat.add_assoc]; exact (hAt j hj).2.2.2⟩)
      hUnique).mono le_rfl ?_
    intro _ out ⟨hout,hKeep⟩
    refine ⟨?_,fun z hz => (hKeep z (by
      intro j hj
      have := (hAt j hj).1
      unfold Outside at hz
      omega)).trans (hm.2 z hz)⟩
    intro i hi hB
    by_cases hk : key i = b
    · let j := selectorLowGroupedRankOf key n i
      have hj : j < count := by simpa only [j,hk] using selectorLowGroupedRankOf_lt key hi
      have hPos : sortPos key n i = cntLt key b n+j := by
        have hh : cntLt key b n ≤ sortPos key n i := by rw [← hk]; unfold sortPos; omega
        unfold j selectorLowGroupedRankOf
        rw [hk]
        omega
      have hEq : id j = i := eq_of_sortPos_eq (kf := key) (hAt j hj).1 hi
        ((hAt j hj).2.2.1.trans hPos.symm)
      simpa only [hEq] using hout j hj
    · have hOld : key i < b := by omega
      rw [hKeep _ (by
        intro j hj hh
        have hEq : i = id j := by omega
        exact hk (hEq ▸ (hAt j hj).2.1)),hm.1 i hi hOld]
  · intro _ out h
    exact ⟨fun i hi => h.1 i hi (hKey i hi),h.2⟩

end APSPResearch

end

/-! ### merged from `SamplerRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Branch mass accumulation clears carry and loads working pointers from
the persistent accumulator base, term base, and negative digit count. -/
def samplerAddSetup : List EndStatement.Instr :=
  [.add 1 5 5, .add 18 9 5, .add 19 10 5, .add 20 11 5]

def samplerAddReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 11 else if z = 19 then m 10 else
  if z = 18 then m 9 else if z = 1 then 0 else m z

theorem samplerAddSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hzero : m 5 = 0) (t : ℕ) :
    let P := before ++ samplerAddSetup ++ after
    EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+4) (samplerAddReady m) := by
  dsimp only
  let P := before ++ samplerAddSetup ++ after
  have h₀ : P.getD before.length .reject = .add 1 5 5 := by simp [P, samplerAddSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 18 9 5 := by simp [P, samplerAddSetup]
  have h₂ : P.getD (before.length+2) .reject = .add 19 10 5 := by simp [P, samplerAddSetup]
  have h₃ : P.getD (before.length+3) .reject = .add 20 11 5 := by simp [P, samplerAddSetup]
  change EndStatement.exec P (t+4) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, Int.reduceEq, ite_false, hzero]
  have hz (u : BitVec w) : u + 0 = u := by simp
  simp only [hz]
  rfl

def samplerAddBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerAddSetup ++ radixWordAddLoop (entry+4)

/-- An accumulator call runs directly from persistent call registers. It
adds one disjoint term buffer, leaves that buffer intact, and can be
called again with the same home registers. -/
theorem samplerAddBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (radix t : ℕ) (xs ys : List ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ ys, b < radix)
    (hl : 21 ≤ left) (hp : 21 ≤ right)
    (hle : left+xs.length < (2 : ℤ)^(w-1)) (hpe : right+ys.length < (2 : ℤ)^(w-1))
    (hsep : left+xs.length ≤ right ∨ right+ys.length ≤ left)
    (ml : m 9 = BitVec.ofInt w left) (mp : m 10 = BitVec.ofInt w right)
    (mn : m 11 = BitVec.ofInt w (-(xs.length : ℤ))) (mr : m 4 = BitVec.ofInt w radix)
    (mz : m 5 = 0) (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0)
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+j) = BitVec.ofInt w ys[j]) :
    let P := before ++ samplerAddBlock before.length ++ after
    let sum := radixAdd radix xs ys 0
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 15*xs.length+6 ∧
      EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+20) result ∧
      result 1 = BitVec.ofInt w sum.2 ∧
      (∀ j (hj : j < sum.1.length), result (left+j) = BitVec.ofInt w sum.1[j]) ∧
      (∀ j (hj : j < ys.length), result (right+j) = BitVec.ofInt w ys[j]) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 →
        (z < left ∨ left+xs.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerAddSetup
  have hpre : pre.length = before.length+4 := by simp [pre, samplerAddSetup]
  have hmem (z : ℤ) (hz : 21 ≤ z) : samplerAddReady m z = m z := by
    unfold samplerAddReady
    split_ifs <;> first | rfl | omega
  obtain ⟨result, steps, hsteps, hexec, carry, _, _, _, hout, hframe⟩ :=
    radixWordAddLoop_continue pre after (samplerAddReady m) left right radix 0 t xs ys
      hw hwidth hr (by omega) hlen hx hy hl hp hle hpe (Or.inr hsep)
      (by simpa [samplerAddReady] using ml) (by simpa [samplerAddReady] using mp)
      (by simp [samplerAddReady]) (by simpa [samplerAddReady] using mr)
      (by simpa [samplerAddReady] using mz) (by simpa [samplerAddReady] using mone)
      (by simpa [samplerAddReady] using mj) (by simpa [samplerAddReady] using mn)
      (fun j hj => (hmem _ (by omega)).trans (mx j hj))
      (fun j hj => (hmem _ (by omega)).trans (my j hj))
  dsimp only at hexec ⊢
  rw [hpre] at hexec
  have hsetup := samplerAddSetup_continue before
    (radixWordAddLoop (before.length+4) ++ after) m mz (t+steps)
  dsimp only at hsetup
  have hprogram : before ++ samplerAddBlock before.length ++ after =
      pre ++ radixWordAddLoop (before.length+4) ++ after := by
    simp [pre, samplerAddBlock, List.append_assoc]
  rw [hprogram]
  refine ⟨result, steps+4, by omega, ?_, carry, hout, ?_, ?_⟩
  · rw [show t+(steps+4) = t+steps+4 by omega]
    rw [← List.append_assoc] at hsetup
    change EndStatement.exec (pre ++ radixWordAddLoop (before.length+4) ++ after)
      (t+steps+4) before.length m = _ at hsetup
    exact hsetup.trans hexec
  · intro j hj
    have houtside : right+(j : ℤ) < left ∨ left+xs.length ≤ right+j := by omega
    exact (hframe _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) houtside).trans
        ((hmem _ (by omega)).trans (my j hj))
  · intro z h0 h1 h2 h3 h6 h18 h19 h20 hz
    exact (hframe z h0 h1 h2 h3 h6 h18 h19 h20 hz).trans
      (by simp [samplerAddReady, h1, h18, h19, h20])

/-- The fixed-length accumulator represents the exact branch mass when the
sum fits its reserved digit width. -/
theorem samplerAddBranch_exact (radix : ℕ) (xs ys : List ℕ)
    (hr : 0 < radix) (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ ys, b < radix)
    (hfit : radixDigitsValue radix xs + radixDigitsValue radix ys < radix^xs.length) :
    let sum := radixAdd radix xs ys 0
    sum.1.length = xs.length ∧ (∀ d ∈ sum.1, d < radix) ∧ sum.2 = 0 ∧
      radixDigitsValue radix sum.1 = radixDigitsValue radix xs + radixDigitsValue radix ys := by
  obtain ⟨hlen', hb, hdigits, hvalue⟩ := radixAdd_spec radix hr xs ys 0 hlen (by omega) hx hy
  dsimp only at hlen' hb hdigits hvalue ⊢
  have hcarry : (radixAdd radix xs ys 0).2 = 0 := by
    rcases (show (radixAdd radix xs ys 0).2 = 0 ∨ (radixAdd radix xs ys 0).2 = 1 by omega)
      with h | h
    · exact h
    · rw [h, Nat.mul_one, Nat.add_zero] at hvalue
      omega
  refine ⟨hlen', hdigits, hcarry, ?_⟩
  simpa [hcarry] using hvalue

/-- Dispatch from the two encoded sums in the same direction as the
integer sampler. The comparison is read-only on both sum arrays. -/
theorem radixWordCompareSamplingStep_continue {C : Type*} {n w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (skipTarget takeTarget : ℕ) (left right : ℤ) (radix t : ℕ) (xs ys : List ℕ)
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ) (c : C) (current : Vector ℕ n)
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
    (my : ∀ j (hj : j < ys.length), m (right+ys.length-1-j) = BitVec.ofInt w ys[j])
    (hvalues :
      let skip := Vector.ofFn fun e =>
        current.get e / (denominator - takeRate + takeRate * take e c)
      let chosen := Vector.ofFn fun e => skip.get e * take e c
      radixDigitsValue radix xs.reverse = skip.toList.sum ∧
        radixDigitsValue radix ys.reverse = chosen.toList.sum) :
    let P := before ++ radixWordCompareLoop before.length skipTarget takeTarget ++ after
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    let target := if skip.toList.sum ≤ chosen.toList.sum then skipTarget else takeTarget
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 11*xs.length+2 ∧
      EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target result ∧
      (∀ z, z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 → result z = m z) := by
  obtain ⟨result, steps, hsteps, hexec, hframe⟩ :=
    radixWordCompareLoop_continue before after m skipTarget takeTarget left right radix t xs ys
      hw hr hwidth hlen hx hy hl hp hle hpe ml mp mone mj mn mx my
  obtain ⟨hskip, hchosen⟩ := hvalues
  refine ⟨result, steps, hsteps, ?_, hframe⟩
  simpa only [hskip, hchosen] using hexec

/-- Load the high-end comparison pointers from two home bases and
the common negative digit count. -/
def samplerCompareSetup : List EndStatement.Instr :=
  [.sub 18 21 23, .sub 18 18 7, .sub 19 25 23, .sub 19 19 7, .add 20 23 5]

def samplerCompareReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 23 else
  if z = 19 then m 25 - m 23 - m 7 else
  if z = 18 then m 21 - m 23 - m 7 else m z

theorem samplerCompareSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hzero : m 5 = 0) (t : ℕ) :
    let P := before ++ samplerCompareSetup ++ after
    EndStatement.exec P (t+5) before.length m =
      EndStatement.exec P t (before.length+5) (samplerCompareReady m) := by
  let P := before ++ samplerCompareSetup ++ after
  have h₀ : P.getD before.length .reject = .sub 18 21 23 := by simp [P, samplerCompareSetup]
  have h₁ : P.getD (before.length+1) .reject = .sub 18 18 7 := by simp [P, samplerCompareSetup]
  have h₂ : P.getD (before.length+2) .reject = .sub 19 25 23 := by simp [P, samplerCompareSetup]
  have h₃ : P.getD (before.length+3) .reject = .sub 19 19 7 := by simp [P, samplerCompareSetup]
  have h₄ : P.getD (before.length+4) .reject = .add 20 23 5 := by simp [P, samplerCompareSetup]
  change EndStatement.exec P (t+5) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, Int.reduceEq, ite_false, ite_true, hzero]
  have hz (u : BitVec w) : u + 0 = u := by simp
  simp only [hz]
  change EndStatement.exec P t (before.length+5) _ =
    EndStatement.exec P t (before.length+5) (samplerCompareReady m)
  congr 1
  funext z
  by_cases h20 : z = 20 <;> by_cases h19 : z = 19 <;> by_cases h18 : z = 18 <;>
    simp [samplerCompareReady, h20, h19, h18]

theorem samplerCompareReady_pointers {w : ℕ} (m : ℤ → BitVec w)
    (left right : ℤ) (count : ℕ)
    (ml : m 21 = BitVec.ofInt w left) (mp : m 25 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(count : ℤ))) (mone : m 7 = BitVec.ofInt w 1) :
    samplerCompareReady m 18 = BitVec.ofInt w (left+count-1) ∧
      samplerCompareReady m 19 = BitVec.ofInt w (right+count-1) ∧
      samplerCompareReady m 20 = BitVec.ofInt w (-(count : ℤ)) := by
  simp only [samplerCompareReady, Int.reduceEq, ite_false, if_pos, ml, mp, mn, mone,
    BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.neg_neg, sub_eq_add_neg,
    and_self]

/-- Compare two branch accumulators directly from their home registers. -/
def samplerCompareBlock (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerCompareSetup ++ radixWordCompareLoop (entry+5) skipTarget takeTarget

theorem samplerCompareBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (skipTarget takeTarget : ℕ) (left right : ℤ)
    (radix t : ℕ) (xs ys : List ℕ) (hw : 0 < w) (hr : 0 < radix)
    (hwidth : (radix : ℤ) ≤ (2 : ℤ)^(w-1)) (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < radix) (hy : ∀ y ∈ ys, y < radix)
    (hl : 21 ≤ left) (hp : 21 ≤ right)
    (hle : left+xs.length ≤ (2 : ℤ)^(w-1)) (hpe : right+ys.length ≤ (2 : ℤ)^(w-1))
    (ml : m 21 = BitVec.ofInt w left) (mp : m 25 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(xs.length : ℤ))) (hzero : m 5 = 0)
    (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0)
    (mx : ∀ j (hj : j < xs.length), m (left+xs.length-1-j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+ys.length-1-j) = BitVec.ofInt w ys[j]) :
    let P := before ++ samplerCompareBlock before.length skipTarget takeTarget ++ after
    let target := if radixDigitsValue radix xs.reverse ≤ radixDigitsValue radix ys.reverse
      then skipTarget else takeTarget
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 11*xs.length+7 ∧
      EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target result ∧
      (∀ z, z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 → result z = m z) := by
  let pre := before ++ samplerCompareSetup
  let P := pre ++ radixWordCompareLoop pre.length skipTarget takeTarget ++ after
  have hpre : pre.length = before.length+5 := by simp [pre, samplerCompareSetup]
  have hp' : before ++ samplerCompareBlock before.length skipTarget takeTarget ++ after = P := by
    simp [P, hpre, pre, samplerCompareBlock, List.append_assoc, samplerCompareSetup]
  obtain ⟨hleft, hright, hcount⟩ := samplerCompareReady_pointers m left right xs.length ml mp mn mone
  have readyFrame (z : ℤ) (h18 : z ≠ 18) (h19 : z ≠ 19) (h20 : z ≠ 20) :
      samplerCompareReady m z = m z := by simp [samplerCompareReady, h18, h19, h20]
  obtain ⟨result, steps, hsteps, hrun, hframe⟩ :=
    radixWordCompareLoop_continue pre after (samplerCompareReady m) skipTarget takeTarget
      left right radix t xs ys hw hr hwidth hlen hx hy hl hp hle hpe hleft (hlen ▸ hright)
      (by simpa [samplerCompareReady] using mone) (by simpa [samplerCompareReady] using mj)
      hcount
      (fun j hj => (readyFrame _ (by omega) (by omega) (by omega)).trans (mx j hj))
      (fun j hj => (readyFrame _ (by omega) (by omega) (by omega)).trans (my j hj))
  have hsetup := samplerCompareSetup_continue before
    (radixWordCompareLoop pre.length skipTarget takeTarget ++ after) m hzero (t+steps)
  dsimp only
  rw [hp']
  refine ⟨result, steps+5, by omega, ?_, ?_⟩
  · rw [← Nat.add_assoc]
    have hs : EndStatement.exec P ((t+steps)+5) before.length m =
        EndStatement.exec P (t+steps) pre.length (samplerCompareReady m) := by
      simpa only [P, pre, hpre, List.append_assoc] using hsetup
    exact hs.trans hrun
  · intro z h2 h3 h6 h18 h19 h20
    exact (hframe z h2 h3 h6 h18 h19 h20).trans (readyFrame z h18 h19 h20)

/-- Initialize the divider for a cache slot. The home radix, slot
base and negative digit count occupy registers 24, 22 and 23. -/
def samplerDivideSetup : List EndStatement.Instr :=
  [.add 1 5 5, .add 2 16 5, .add 10 24 5,
    .sub 13 22 23, .sub 13 13 4, .add 17 23 5]

def samplerDivideReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 17 then m 23 else
  if z = 13 then m 22 - m 23 - m 4 else
  if z = 10 then m 24 else
  if z = 2 then m 16 else
  if z = 1 then 0 else m z

theorem samplerDivideSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hzero : m 5 = 0) (t : ℕ) :
    let P := before ++ samplerDivideSetup ++ after
    EndStatement.exec P (t+6) before.length m =
      EndStatement.exec P t (before.length+6) (samplerDivideReady m) := by
  let P := before ++ samplerDivideSetup ++ after
  have h₀ : P.getD before.length .reject = .add 1 5 5 := by simp [P, samplerDivideSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 2 16 5 := by simp [P, samplerDivideSetup]
  have h₂ : P.getD (before.length+2) .reject = .add 10 24 5 := by simp [P, samplerDivideSetup]
  have h₃ : P.getD (before.length+3) .reject = .sub 13 22 23 := by simp [P, samplerDivideSetup]
  have h₄ : P.getD (before.length+4) .reject = .sub 13 13 4 := by simp [P, samplerDivideSetup]
  have h₅ : P.getD (before.length+5) .reject = .add 17 23 5 := by simp [P, samplerDivideSetup]
  change EndStatement.exec P (t+6) before.length m = _
  have hz (u : BitVec w) : u + 0 = u := by simp
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, Int.reduceEq, ite_false, ite_true, hzero, hz]
  change EndStatement.exec P t (before.length+6) _ =
    EndStatement.exec P t (before.length+6) (samplerDivideReady m)
  congr 1
  funext z
  by_cases h17 : z = 17 <;> by_cases h13 : z = 13 <;>
    simp [samplerDivideReady, h17, h13]

/-- A complete cache-slot skip call, including setup for the divider. -/
def samplerDivideBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerDivideSetup ++ radixWordLoop (entry+6)

theorem samplerDivideBlock_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base : ℤ) (denominator takeRate cap bound weight depth bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ) (digits : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 24 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 25 ≤ base) (hend : base+digits.length ≤ (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (mone : m 4 = BitVec.ofInt w 1) (mzero : m 5 = 0) (mjump : (m 8).toInt < 0)
    (mdepth : m 14 = BitVec.ofInt w (-(depth : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+depth-1))
    (mdiv : m 16 = BitVec.ofInt w ((denominator-takeRate+takeRate*take c : ℕ) : ℤ))
    (mradix : m 24 = BitVec.ofInt w ((2:ℕ)^depth : ℕ))
    (mbase : m 22 = BitVec.ofInt w base)
    (mlen : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerDivideBlock before.length ++ after
    ∃ (result : ℤ → BitVec w) (quotient : List ℕ),
      EndStatement.exec P (t+((16*depth+20)*digits.length+8)) before.length m =
      EndStatement.exec P t (before.length+43) result ∧
      quotient.length = digits.length ∧ (∀ digit ∈ quotient, digit < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse =
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take ∧
      result 1 = 0 ∧ result 13 = BitVec.ofInt w (base-1) ∧ result 17 = 0 ∧
      (∀ j (hj : j < quotient.length),
        result (base+digits.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 10 → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 17 →
        (z < table ∨ table+depth ≤ z) → (z < base ∨ base+digits.length ≤ z) →
        result z = m z) := by
  let pre := before ++ samplerDivideSetup
  let P := pre ++ radixWordLoop pre.length ++ after
  let ready := samplerDivideReady m
  have hpre : pre.length = before.length+6 := by simp [pre, samplerDivideSetup]
  have hprog : before ++ samplerDivideBlock before.length ++ after = P := by
    simp only [P, samplerDivideBlock, hpre, pre, List.append_assoc]
  have hreg : RadixWordRegisters ready table (denominator-takeRate+takeRate*take c) (2^depth) depth :=
    ⟨by simpa [ready, samplerDivideReady] using mdiv,
      by simpa [ready, samplerDivideReady] using mone,
      by simpa [ready, samplerDivideReady] using mzero,
      by simpa [ready, samplerDivideReady] using mjump,
      by simpa [ready, samplerDivideReady] using mradix,
      by simpa [ready, samplerDivideReady] using mdepth,
      by simpa [ready, samplerDivideReady] using mtable,
      by simpa [ready, samplerDivideReady] using mdiv⟩
  have hptr : ready 13 = BitVec.ofInt w (base+digits.length-1) := by
    simp only [ready, samplerDivideReady, Int.reduceEq, ite_false, ite_true, mbase, mlen, mone,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.neg_neg, sub_eq_add_neg]
  have hnextArray (j : ℕ) (hj : j < digits.length) :
      ready (base+digits.length-1-j) = BitVec.ofInt w digits[j] := by
    have hz : 25 ≤ base+(digits.length : ℤ)-1-j := by omega
    simp [ready, samplerDivideReady, show base+(digits.length : ℤ)-1-j ≠ 17 by omega,
      show base+(digits.length : ℤ)-1-j ≠ 13 by omega,
      show base+(digits.length : ℤ)-1-j ≠ 10 by omega,
      show base+(digits.length : ℤ)-1-j ≠ 2 by omega,
      show base+(digits.length : ℤ)-1-j ≠ 1 by omega, harray j hj]
  obtain ⟨result, quotient, hrun, hlen, hwidth, hquot, hrem, hptr', hcount, hvals, hframe⟩ :=
    radixWordLoop_samplingCache_continue pre after ready table base denominator takeRate cap bound
      weight depth bits t remaining c hc take digits rate htake hden hw hn (by omega) ha'
      (by omega) hend hsep hreg (by simp [ready, samplerDivideReady]) hptr
      (by simpa [ready, samplerDivideReady] using mlen) hdigits hvalue hnextArray
  let fuel := t+((16*depth+20)*digits.length+2)
  have hsetup : EndStatement.exec P (fuel+6) before.length m =
      EndStatement.exec P fuel pre.length ready := by
    simpa only [P, pre, hpre, ready, List.append_assoc] using
      samplerDivideSetup_continue before (radixWordLoop pre.length ++ after) m mzero fuel
  dsimp only
  rw [hprog]
  refine ⟨result, quotient, ?_, hlen, hwidth, hquot, hrem, hptr', hcount, hvals, ?_⟩
  · rw [show t+((16*depth+20)*digits.length+8) = fuel+6 by dsimp [fuel]; omega]
    exact hsetup.trans (by simpa only [P, hpre, Nat.add_assoc] using hrun)
  · intro z hz h10 h11 h12 h13 h17 hout hslot
    exact (hframe z hz h11 h12 h13 h17 hout hslot).trans (by
      simp [ready, samplerDivideReady, h17, h13, h10, show z ≠ 2 by omega, show z ≠ 1 by omega])

end APSPResearch

end

/-! ### merged from `SamplerAccumulate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Move from the divider's register convention to the accumulator's.
Cells 21–23 hold the persistent accumulator base, quotient base and
negative digit width. Cell 24 holds the radix. -/
def samplerBranchHome (chosen : Bool) : ℤ := if chosen then 25 else 21

def samplerQuotientSetup (chosen : Bool := false) : List EndStatement.Instr :=
  [.sub 5 5 5, .add 4 24 5, .one 7, .add 9 (samplerBranchHome chosen) 5, .add 10 22 5, .add 11 23 5]

def samplerQuotientReady {w : ℕ} (m : ℤ → BitVec w) (chosen : Bool) (z : ℤ) : BitVec w :=
  if z = 11 then m 23 else if z = 10 then m 22 else if z = 9 then m (samplerBranchHome chosen) else
  if z = 7 then 1 else if z = 4 then m 24 else if z = 5 then 0 else m z

theorem samplerQuotientSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (chosen : Bool) :
    let P := before ++ samplerQuotientSetup chosen ++ after
    EndStatement.exec P (t+6) before.length m =
      EndStatement.exec P t (before.length+6) (samplerQuotientReady m chosen) := by
  dsimp only
  let P := before ++ samplerQuotientSetup chosen ++ after
  have h₀ : P.getD before.length .reject = .sub 5 5 5 := by simp [P, samplerQuotientSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 4 24 5 := by simp [P, samplerQuotientSetup]
  have h₂ : P.getD (before.length+2) .reject = .one 7 := by simp [P, samplerQuotientSetup]
  have h₃ : P.getD (before.length+3) .reject = .add 9 (samplerBranchHome chosen) 5 := by simp [P, samplerQuotientSetup]
  have h₄ : P.getD (before.length+4) .reject = .add 10 22 5 := by simp [P, samplerQuotientSetup]
  have h₅ : P.getD (before.length+5) .reject = .add 11 23 5 := by simp [P, samplerQuotientSetup]
  change EndStatement.exec P (t+6) before.length m = _
  have hz (u : BitVec w) : u + 0 = u := by simp
  have hsub (u : BitVec w) : u - u = 0 := by simp
  cases chosen <;> simp only [samplerBranchHome, Bool.false_eq_true, ite_false, ite_true,
      EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, Int.reduceEq, hsub, hz] <;> rfl

/-- The divider scans most significant first but stores the least
significant digit at the base address, as required by addition. -/
theorem samplerReverseRead {w : ℕ} (m : ℤ → BitVec w) (base : ℤ) (quotient : List ℕ)
    (hread : ∀ j (hj : j < quotient.length),
      m (base+quotient.length-1-j) = BitVec.ofInt w quotient[j]) :
    ∀ j (hj : j < quotient.reverse.length),
      m (base+j) = BitVec.ofInt w quotient.reverse[j] := by
  intro j hj
  have hj' : j < quotient.length := by simpa using hj
  have hi : quotient.length - 1 - j < quotient.length := by omega
  rw [List.getElem_reverse]
  simpa only [show base + (quotient.length : ℤ) - 1 - (↑(quotient.length - 1 - j) : ℤ) =
    base + j by omega] using hread (quotient.length-1-j) hi

def samplerQuotientAdd (entry : ℕ) (chosen : Bool := false) : List EndStatement.Instr :=
  samplerQuotientSetup chosen ++ samplerAddBlock (entry+6)

/-- Starting directly from a divider output, accumulate its quotient
into the branch mass. The quotient buffer is preserved. -/
theorem samplerQuotientAdd_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (radix t : ℕ)
    (xs quotient : List ℕ) (chosen : Bool)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hlen : xs.length = quotient.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ quotient, b < radix)
    (hfit : radixDigitsValue radix xs + radixDigitsValue radix quotient.reverse < radix^xs.length)
    (hl : 25 ≤ left) (hp : 25 ≤ right)
    (hle : left+xs.length < (2 : ℤ)^(w-1)) (hpe : right+quotient.length < (2 : ℤ)^(w-1))
    (hsep : left+xs.length ≤ right ∨ right+quotient.length ≤ left)
    (ml : m (samplerBranchHome chosen) = BitVec.ofInt w left) (mp : m 22 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(xs.length : ℤ))) (mr : m 24 = BitVec.ofInt w radix)
    (mj : (m 8).toInt < 0)
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < quotient.length),
      m (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) :
    let P := before ++ samplerQuotientAdd before.length chosen ++ after
    ∃ (result : ℤ → BitVec w) (out : List ℕ) (steps : ℕ),
      steps ≤ 15*xs.length+12 ∧
      EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+26) result ∧
      out.length = xs.length ∧ (∀ a ∈ out, a < radix) ∧ result 1 = 0 ∧
      radixDigitsValue radix out = radixDigitsValue radix xs +
        radixDigitsValue radix quotient.reverse ∧
      (∀ j (hj : j < out.length), result (left+j) = BitVec.ofInt w out[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) → (z < left ∨ left+xs.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerQuotientSetup chosen
  have hpre : pre.length = before.length+6 := by simp [pre, samplerQuotientSetup]
  have hmem (z : ℤ) (hz : 25 ≤ z) : samplerQuotientReady m chosen z = m z := by
    unfold samplerQuotientReady
    split_ifs <;> first | rfl | omega
  have hlen' : xs.length = quotient.reverse.length := by simpa using hlen
  have hy' : ∀ b ∈ quotient.reverse, b < radix := by simpa using hy
  have my' := samplerReverseRead m right quotient my
  obtain ⟨result, steps, hs, hexec, hcarry, hout, hkeep, hframe⟩ :=
    samplerAddBlock_continue pre after (samplerQuotientReady m chosen) left right radix t xs
      quotient.reverse hw hwidth hr hlen' hx hy' (by omega) (by omega) hle
      (by simpa using hpe) (by simpa using hsep)
      (by simpa [samplerQuotientReady] using ml) (by simpa [samplerQuotientReady] using mp)
      (by simpa [samplerQuotientReady] using mn) (by simpa [samplerQuotientReady] using mr)
      (by simp [samplerQuotientReady]) (by simp [samplerQuotientReady])
      (by simpa [samplerQuotientReady] using mj)
      (fun j hj => (hmem _ (by omega)).trans (mx j hj))
      (fun j hj => (hmem _ (by omega)).trans (my' j hj))
  obtain ⟨houtLen, houtDigits, hzero, hvalue⟩ :=
    samplerAddBranch_exact radix xs quotient.reverse hr hlen' hx hy' hfit
  dsimp only at hexec ⊢
  rw [hpre] at hexec
  have hsetup := samplerQuotientSetup_continue before
    (samplerAddBlock (before.length+6) ++ after) m (t+steps) chosen
  dsimp only at hsetup
  have hprogram : before ++ samplerQuotientAdd before.length chosen ++ after =
      pre ++ samplerAddBlock (before.length+6) ++ after := by
    simp [pre, samplerQuotientAdd, List.append_assoc]
  rw [hprogram]
  refine ⟨result, (radixAdd radix xs quotient.reverse 0).1, steps+6, by omega,
    ?_, houtLen, houtDigits, ?_, hvalue, hout, ?_, ?_⟩
  · rw [show t+(steps+6) = t+steps+6 by omega]
    rw [← List.append_assoc] at hsetup
    change EndStatement.exec (pre ++ samplerAddBlock (before.length+6) ++ after)
      (t+steps+6) before.length m = _ at hsetup
    exact hsetup.trans hexec
  · simpa [hzero] using hcarry
  · intro j hj
    have haddr : 25 ≤ right+(quotient.length : ℤ)-1-j := by omega
    have houtside : right+(quotient.length : ℤ)-1-j < left ∨
        left+xs.length ≤ right+(quotient.length : ℤ)-1-j := by omega
    exact (hframe _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) houtside).trans
      ((hmem _ haddr).trans (my j hj))

  · intro z hz houtside
    exact (hframe z (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) houtside).trans (by
      unfold samplerQuotientReady
      split_ifs <;> first | rfl | omega)

/-- Once execution returns a result, increasing fuel preserves it. -/
theorem samplerExec_mono {w : ℕ} (P : List EndStatement.Instr) {t extra pc : ℕ}
    {m : ℤ → BitVec w} {out : Bool × (ℤ → BitVec w)}
    (h : EndStatement.exec P t pc m = some out) :
    EndStatement.exec P (t+extra) pc m = some out := by
  induction t generalizing pc m with
  | zero => simp [EndStatement.exec] at h
  | succ t ih =>
    rw [show t+1+extra = (t+extra)+1 by omega]
    simp only [EndStatement.exec] at h ⊢
    cases hi : P.getD pc .reject <;> simp only [hi] at h ⊢ <;> first | exact h | exact ih h

/-- A sampler event divides its cache entry and immediately accumulates
the exact erased term. The fuel budget covers both blocks. Any terminating
continuation at the exit has the same result when started at the entrance. -/
theorem samplerDivideAdd_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base left : ℤ) (denominator takeRate cap bound weight depth bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ)
    (digits xs : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hwidth : (2 : ℤ) * ((2 : ℕ)^depth : ℕ) ≤ (2 : ℤ)^(w-1))
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 24 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 25 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (hl : 25 ≤ left) (hle : left+xs.length < (2 : ℤ)^(w-1))
    (hlsep : left+xs.length ≤ base ∨ base+digits.length ≤ left)
    (hltable : left+xs.length ≤ table ∨ table+depth ≤ left)
    (hlen : xs.length = digits.length)
    (mone : m 4 = BitVec.ofInt w 1) (mzero : m 5 = 0) (mjump : (m 8).toInt < 0)
    (mdepth : m 14 = BitVec.ofInt w (-(depth : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+depth-1))
    (mdiv : m 16 = BitVec.ofInt w ((denominator-takeRate+takeRate*take c : ℕ) : ℤ))
    (mradix : m 24 = BitVec.ofInt w ((2:ℕ)^depth : ℕ))
    (mleft : m 21 = BitVec.ofInt w left) (mbase : m 22 = BitVec.ofInt w base)
    (mlen : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hx : ∀ digit ∈ xs, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (hfit : radixDigitsValue (2^depth) xs +
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^xs.length)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j])
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j]) :
    let pre := before ++ samplerDivideBlock before.length
    let P := pre ++ samplerQuotientAdd pre.length ++ after
    let cost := ((16*depth+20)*digits.length+8) + (15*xs.length+12)
    ∃ (result : ℤ → BitVec w) (out quotient : List ℕ),
      (∀ exitResult,
        EndStatement.exec P t (pre.length+26) result = some exitResult →
          EndStatement.exec P (t+cost) before.length m = some exitResult) ∧
      out.length = xs.length ∧ (∀ a ∈ out, a < 2^depth) ∧ result 1 = 0 ∧
      radixDigitsValue (2^depth) out = radixDigitsValue (2^depth) xs +
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take ∧
      quotient.length = digits.length ∧ (∀ q ∈ quotient, q < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse =
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take ∧
      (∀ j (hj : j < out.length), result (left+j) = BitVec.ofInt w out[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (base+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) →
        (z < left ∨ left+xs.length ≤ z) → (z < table ∨ table+depth ≤ z) →
        (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerDivideBlock before.length
  have hpre : pre.length = before.length+43 := by
    simp [pre, samplerDivideBlock, samplerDivideSetup, radixWordLoop, radixWordLoopHead,
      radixWordIteration_length, radixWordLoopTail]
  let tail := samplerQuotientAdd pre.length ++ after
  let addCost := 15*xs.length+12
  obtain ⟨mid, quotient, hdivide, hquotLen, hquotDigits, hquotValue, _, _, _, hquotRead, hframe⟩ :=
    samplerDivideBlock_continue before tail m table base denominator takeRate cap bound weight
      depth bits (t+addCost) remaining c hc take digits rate htake hden hw hn ha ha'
      hbase (le_of_lt hend) hsep mone mzero mjump mdepth mtable mdiv mradix mbase mlen
      hdigits hvalue harray
  have hkeep (z : ℤ) (hz : z = 8 ∨ z = 21 ∨ z = 22 ∨ z = 23 ∨ z = 24) : mid z = m z := by
    apply hframe <;> omega
  have hread (j : ℕ) (hj : j < xs.length) : mid (left+j) = BitVec.ofInt w xs[j] := by
    rw [hframe] <;> first | exact mx j hj | omega
  obtain ⟨result, out, steps, hsteps, hadd, houtLen, houtDigits, hzero, houtValue,
    houtRead, hquotOut, haddFrame⟩ :=
    samplerQuotientAdd_continue pre after mid left base (2^depth) t xs quotient false
      (by omega) hwidth (by positivity) (hlen.trans hquotLen.symm) hx hquotDigits
      (by rwa [hquotValue]) hl hbase hle (by rwa [hquotLen]) (by rwa [hquotLen])
      ((hkeep 21 (by decide)).trans mleft) ((hkeep 22 (by decide)).trans mbase)
      (by rw [hkeep 23 (by decide), hlen]; exact mlen)
      ((hkeep 24 (by decide)).trans mradix) (by rwa [hkeep 8 (by decide)])
      hread (fun j hj => by simpa only [hquotLen] using hquotRead j hj)
  dsimp only at hdivide hadd ⊢
  refine ⟨result, out, quotient, ?_, houtLen, houtDigits, hzero,
    houtValue.trans (by rw [hquotValue]), hquotLen, hquotDigits, hquotValue, houtRead, hquotOut, ?_⟩
  rotate_left
  · intro z hz hleft htable hbase
    exact (haddFrame z hz hleft).trans (hframe z (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) htable hbase)
  intro exitResult hexit
  have hdone := hadd.trans hexit
  have hdone' := samplerExec_mono _ (extra := addCost-steps) hdone
  have hcost : t+steps+(addCost-steps) = t+addCost := by dsimp [addCost] at *; omega
  rw [hcost] at hdone'
  rw [← hpre] at hdivide
  change EndStatement.exec (pre ++ tail) _ _ _ = EndStatement.exec (pre ++ tail) _ _ _ at hdivide
  rw [List.append_assoc]
  change EndStatement.exec (pre ++ tail) _ _ _ = _
  rw [show t+((16*depth+20)*digits.length+8+(15*xs.length+12)) =
    (t+addCost)+((16*depth+20)*digits.length+8) by dsimp [addCost]; omega]
  exact hdivide.trans (by simpa only [tail, List.append_assoc] using hdone')

/-- Repeat a take-accumulation instruction block, with absolute branch
addresses in each copy. The sampler uses at most two copies. -/
def samplerTakeAdd (entry : ℕ) : ℕ → List EndStatement.Instr
  | 0 => []
  | n+1 => samplerQuotientAdd entry true ++ samplerTakeAdd (entry+26) n

theorem samplerQuotientAdd_length (entry : ℕ) (chosen : Bool) :
    (samplerQuotientAdd entry chosen).length = 26 := by
  simp [samplerQuotientAdd, samplerQuotientSetup, samplerAddBlock, samplerAddSetup,
    radixWordAddLoop, radixWordAddAtPointers, radixWordAddDigit]

/-- Each take copy preserves the cache and adds its quotient exactly.
The zero-copy program contributes zero work and leaves the state intact. -/
theorem samplerTakeAdd_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (radix t n : ℕ) (xs quotient : List ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hlen : xs.length = quotient.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ quotient, b < radix)
    (hfit : radixDigitsValue radix xs + n * radixDigitsValue radix quotient.reverse < radix^xs.length)
    (hl : 26 ≤ left) (hp : 26 ≤ right)
    (hle : left+xs.length < (2 : ℤ)^(w-1)) (hpe : right+quotient.length < (2 : ℤ)^(w-1))
    (hsep : left+xs.length ≤ right ∨ right+quotient.length ≤ left)
    (ml : m 25 = BitVec.ofInt w left) (mp : m 22 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(xs.length : ℤ))) (mr : m 24 = BitVec.ofInt w radix)
    (mj : (m 8).toInt < 0)
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < quotient.length),
      m (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) :
    let P := before ++ samplerTakeAdd before.length n ++ after
    ∃ (result : ℤ → BitVec w) (out : List ℕ),
      (∀ exitResult, EndStatement.exec P t (before.length+26*n) result = some exitResult →
        EndStatement.exec P (t+(15*xs.length+12)*n) before.length m = some exitResult) ∧
      out.length = xs.length ∧ (∀ a ∈ out, a < radix) ∧
      radixDigitsValue radix out =
        radixDigitsValue radix xs + n * radixDigitsValue radix quotient.reverse ∧
      (∀ j (hj : j < out.length), result (left+j) = BitVec.ofInt w out[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) → (z < left ∨ left+xs.length ≤ z) → result z = m z) := by
  induction n generalizing before m xs with
  | zero =>
    exact ⟨m, xs, by simp, rfl, hx, by simp, mx, my, fun _ _ _ => rfl⟩
  | succ n ih =>
    let pre := before ++ samplerQuotientAdd before.length true
    have hpre : pre.length = before.length+26 := by simp [pre, samplerQuotientAdd_length]
    let afterFirst := samplerTakeAdd pre.length n ++ after
    let cost := 15*xs.length+12
    have hfit1 : radixDigitsValue radix xs + radixDigitsValue radix quotient.reverse <
        radix^xs.length := by rw [Nat.succ_mul] at hfit; omega
    obtain ⟨mid, partialSum, steps, hsteps, hadd, hpartialLen, hpartialDigits, _, hpartialValue,
      hpartialRead, hquotRead, hframe⟩ :=
      samplerQuotientAdd_continue before afterFirst m left right radix (t+cost*n)
        xs quotient true hw hwidth hr hlen hx hy hfit1 (by omega) (by omega) hle hpe hsep
        ml mp mn mr mj mx my
    have hkeep (z : ℤ) (hz : z = 8 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 25) :
        mid z = m z := hframe z (by omega) (by omega)
    have hfitRest : radixDigitsValue radix partialSum + n * radixDigitsValue radix quotient.reverse <
        radix^partialSum.length := by
      rw [hpartialValue, hpartialLen, Nat.succ_mul] at *
      omega
    obtain ⟨result, out, hrest, houtLen, houtDigits, houtValue, hout, hq, hkeepRest⟩ :=
      ih pre mid partialSum (hpartialLen.trans hlen) hpartialDigits hfitRest
        (by rwa [hpartialLen]) (by rwa [hpartialLen])
        ((hkeep 25 (by decide)).trans ml) ((hkeep 22 (by decide)).trans mp)
        (by rw [hkeep 23 (by decide), hpartialLen]; exact mn)
        ((hkeep 24 (by decide)).trans mr) (by rwa [hkeep 8 (by decide)])
        hpartialRead hquotRead
    dsimp only at hadd hrest ⊢
    have hprog : before ++ samplerTakeAdd before.length (n+1) ++ after = pre ++ afterFirst := by
      simp only [samplerTakeAdd, afterFirst, pre, hpre, List.append_assoc]
    rw [hprog]
    refine ⟨result, out, ?_, houtLen.trans hpartialLen, houtDigits, ?_, hout, hq, ?_⟩
    · intro exitResult hexit
      have hdone := hrest exitResult (by simpa only [afterFirst, hpre, List.append_assoc,
        Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hexit)
      rw [hpartialLen] at hdone
      rw [← hpre] at hadd
      change EndStatement.exec (pre ++ afterFirst) _ _ _ =
        EndStatement.exec (pre ++ afterFirst) _ _ _ at hadd
      have hrun := hadd.trans (by simpa only [afterFirst, cost, List.append_assoc] using hdone)
      have hextra := samplerExec_mono _ (extra := cost-steps) hrun
      have hbudget : t+cost*n+steps+(cost-steps) = t+(15*xs.length+12)*(n+1) := by
        rw [Nat.mul_succ]
        dsimp [cost] at *
        omega
      rwa [hbudget] at hextra
    · rw [houtValue, hpartialValue, Nat.succ_mul]
      omega
    · intro z hz ho
      exact (hkeepRest z hz (by rwa [hpartialLen])).trans (hframe z hz ho)

end APSPResearch

end

/-! ### merged from `SamplerEvent` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Run the skip update and add its quotient zero, one, or two times to
the take sum, according to the statically routed take multiplicity. -/
theorem samplerEvent_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base left right : ℤ) (denominator takeRate cap bound weight depth bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ)
    (digits xs ys : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hwidth : (2 : ℤ) * ((2 : ℕ)^depth : ℕ) ≤ (2 : ℤ)^(w-1))
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 25 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 26 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (hl : 26 ≤ left) (hle : left+xs.length < (2 : ℤ)^(w-1))
    (hlsep : left+xs.length ≤ base ∨ base+digits.length ≤ left)
    (hltable : left+xs.length ≤ table ∨ table+depth ≤ left)
    (hlen : xs.length = digits.length) (hyLen : ys.length = digits.length)
    (hRight : 26 ≤ right) (hRightEnd : right+ys.length < (2 : ℤ)^(w-1))
    (hRightLeft : right+ys.length ≤ left ∨ left+xs.length ≤ right)
    (hRightBase : right+ys.length ≤ base ∨ base+digits.length ≤ right)
    (hRightTable : right+ys.length ≤ table ∨ table+depth ≤ right)
    (mone : m 4 = BitVec.ofInt w 1) (mzero : m 5 = 0) (mjump : (m 8).toInt < 0)
    (mdepth : m 14 = BitVec.ofInt w (-(depth : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+depth-1))
    (mdiv : m 16 = BitVec.ofInt w ((denominator-takeRate+takeRate*take c : ℕ) : ℤ))
    (mradix : m 24 = BitVec.ofInt w ((2:ℕ)^depth : ℕ))
    (mleft : m 21 = BitVec.ofInt w left) (mbase : m 22 = BitVec.ofInt w base)
    (mlen : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mright : m 25 = BitVec.ofInt w right)
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hx : ∀ digit ∈ xs, digit < 2 ^ depth)
    (hy : ∀ digit ∈ ys, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (hfit : radixDigitsValue (2^depth) xs +
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^xs.length)
    (hfitTake : radixDigitsValue (2^depth) ys +
        take c * alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^ys.length)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j])
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+j) = BitVec.ofInt w ys[j]) :
    let pre := before ++ samplerDivideBlock before.length
    let takePrefix := pre ++ samplerQuotientAdd pre.length
    let P := takePrefix ++ samplerTakeAdd takePrefix.length (take c) ++ after
    let term := alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
    let cost := ((16*depth+20)*digits.length+8) + (15*xs.length+12) + (15*ys.length+12)*take c
    ∃ (result : ℤ → BitVec w) (skipOut takeOut quotient : List ℕ),
      (∀ exitResult,
        EndStatement.exec P t (takePrefix.length+26*take c) result = some exitResult →
          EndStatement.exec P (t+cost) before.length m = some exitResult) ∧
      skipOut.length = xs.length ∧ (∀ a ∈ skipOut, a < 2^depth) ∧
      takeOut.length = ys.length ∧ (∀ a ∈ takeOut, a < 2^depth) ∧
      radixDigitsValue (2^depth) skipOut = radixDigitsValue (2^depth) xs + term ∧
      radixDigitsValue (2^depth) takeOut = radixDigitsValue (2^depth) ys + take c * term ∧
      quotient.length = digits.length ∧ (∀ a ∈ quotient, a < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse = term ∧
      (∀ j (hj : j < skipOut.length), result (left+j) = BitVec.ofInt w skipOut[j]) ∧
      (∀ j (hj : j < takeOut.length), result (right+j) = BitVec.ofInt w takeOut[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (base+quotient.length-1-j) = BitVec.ofInt w quotient[j]) := by
  let pre := before ++ samplerDivideBlock before.length
  let takePrefix := pre ++ samplerQuotientAdd pre.length
  have hPrefix : takePrefix.length = pre.length+26 := by
    simp [takePrefix, samplerQuotientAdd_length]
  let tail := samplerTakeAdd takePrefix.length (take c) ++ after
  let takeCost := (15*ys.length+12)*take c
  obtain ⟨mid, skipOut, quotient, hskipRun, hskipLen, hskipDigits, _, hskipValue,
    hqLen, hqDigits, hqValue, hskipRead, hqRead, hframe⟩ :=
    samplerDivideAdd_continue before tail m table base left denominator takeRate cap bound
      weight depth bits (t+takeCost) remaining c hc take digits xs rate htake hden hw
      hwidth hn (by omega) ha' (by omega) hend hsep (by omega) hle hlsep hltable hlen
      mone mzero mjump mdepth mtable mdiv mradix mleft mbase mlen hdigits hx hvalue hfit harray mx
  have hkeep (z : ℤ) (hz : z = 8 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 25) : mid z = m z := by
    apply hframe <;> omega
  have htakeRead (j : ℕ) (hj : j < ys.length) : mid (right+j) = BitVec.ofInt w ys[j] := by
    rw [hframe] <;> first | exact my j hj | omega
  obtain ⟨result, takeOut, htakeRun, htakeLen, htakeDigits, htakeValue, houtTake, hquotOut, htakeFrame⟩ :=
    samplerTakeAdd_continue takePrefix after mid right base (2^depth) t (take c) ys quotient
      (by omega) hwidth (by positivity) (hyLen.trans hqLen.symm) hy hqDigits
      (by rwa [hqValue]) hRight hbase hRightEnd (by rwa [hqLen]) (by rwa [hqLen])
      ((hkeep 25 (by decide)).trans mright) ((hkeep 22 (by decide)).trans mbase)
      (by rw [hkeep 23 (by decide), hyLen]; exact mlen)
      ((hkeep 24 (by decide)).trans mradix) (by rwa [hkeep 8 (by decide)])
      htakeRead hqRead
  dsimp only at hskipRun htakeRun ⊢
  refine ⟨result, skipOut, takeOut, quotient, ?_, hskipLen, hskipDigits, htakeLen, htakeDigits,
    hskipValue, htakeValue.trans (by rw [hqValue]), hqLen, hqDigits, hqValue, ?_, houtTake, hquotOut⟩
  · intro exitResult hexit
    have hdone := htakeRun exitResult hexit
    have hcont : EndStatement.exec (takePrefix ++ tail) (t+takeCost)
        (pre.length+26) mid = some exitResult := by
      rw [← hPrefix]
      simpa only [tail, takeCost, List.append_assoc] using hdone
    have hrun := hskipRun exitResult (by simpa only [pre, takePrefix, tail, List.append_assoc] using hcont)
    simpa only [pre, takePrefix, tail, takeCost, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using hrun
  · intro j hj
    exact (htakeFrame _ (by omega) (by omega)).trans (hskipRead j hj)

end APSPResearch

end

/-! ### merged from `SamplerEventLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A sampler event uses register 26 for its encoded take multiplicity.
Register 4 is one, register 8 is negative, and register 3 is scratch.
Each route retains the complete event input outside scratch. -/
def samplerEventDispatch (zeroTarget oneTarget twoTarget : ℕ) : List EndStatement.Instr :=
  [.sub 3 26 4, .bltz 3 zeroTarget, .sub 3 3 4, .bltz 3 oneTarget, .bltz 8 twoTarget]

/-- The runtime dispatcher selects exactly the stored multiplicity in at
most five instructions. It changes only the routing scratch register. -/
theorem samplerEventDispatch_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (zeroTarget oneTarget twoTarget count t : ℕ)
    (hw : 3 ≤ w) (hcount : count ≤ 2)
    (mcount : m 26 = BitVec.ofInt w count) (mone : m 4 = BitVec.ofInt w 1)
    (mjump : (m 8).toInt < 0) :
    let P := before ++ samplerEventDispatch zeroTarget oneTarget twoTarget ++ after
    let target := if count = 0 then zeroTarget else if count = 1 then oneTarget else twoTarget
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 5 ∧
      EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target result ∧
      (∀ z, z ≠ 3 → result z = m z) := by
  let P := before ++ samplerEventDispatch zeroTarget oneTarget twoTarget ++ after
  have h₀ : P.getD before.length .reject = .sub 3 26 4 := by simp [P, samplerEventDispatch]
  have h₁ : P.getD (before.length+1) .reject = .bltz 3 zeroTarget := by simp [P, samplerEventDispatch]
  have h₂ : P.getD (before.length+2) .reject = .sub 3 3 4 := by simp [P, samplerEventDispatch]
  have h₃ : P.getD (before.length+3) .reject = .bltz 3 oneTarget := by simp [P, samplerEventDispatch]
  have h₄ : P.getD (before.length+4) .reject = .bltz 8 twoTarget := by simp [P, samplerEventDispatch]
  have hs : (4 : ℤ) ≤ (2 : ℤ)^(w-1) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
      (show 2 ≤ w-1 by omega))
  have hneg (a : ℤ) (ha : -2 ≤ a) (hb : a ≤ 2) :
      (BitVec.ofInt w a).toInt = a :=
    BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)
  let state (a : ℤ) (z : ℤ) := if z = 3 then BitVec.ofInt w a else m z
  have hwrite : m 26 - m 4 = BitVec.ofInt w ((count : ℤ)-1) := by
    rw [mcount, mone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hwrite₂ : BitVec.ofInt w ((count : ℤ)-1) - m 4 =
      BitVec.ofInt w ((count : ℤ)-2) := by
    rw [mone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    congr 1
    omega
  change ∃ result steps, steps ≤ 5 ∧
    EndStatement.exec P (t+steps) before.length m = _ ∧ _
  have hcases : count = 0 ∨ count = 1 ∨ count = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨state (-1), 2, by decide, ?_, fun z hz => if_neg hz⟩
    simp only [EndStatement.exec, h₀, h₁, hwrite, ite_true, Nat.cast_zero,
      zero_sub, hneg (-1) (by decide) (by decide), Int.reduceLT, state]
    rfl
  · refine ⟨state (-1), 4, by decide, ?_, fun z hz => if_neg hz⟩
    have hh₁ : ¬ (BitVec.ofInt w ((1 : ℤ)-1)).toInt < 0 := by
      rw [hneg _ (by decide) (by decide)]
      decide
    have hh₂ : (BitVec.ofInt w ((1 : ℤ)-2)).toInt < 0 := by
      rw [hneg _ (by decide) (by decide)]
      decide
    simp only [Nat.cast_one] at hwrite₂
    simp only [EndStatement.exec, h₀, h₁, h₂, h₃, hwrite, Int.reduceEq, ite_true, ite_false,
      Nat.cast_one, hh₁, hh₂, hwrite₂, state]
    change EndStatement.exec P t oneTarget _ = EndStatement.exec P t oneTarget _
    congr 1
    funext z
    by_cases hz : z = 3 <;> simp [hz]
  · refine ⟨state 0, 5, by decide, ?_, fun z hz => if_neg hz⟩
    have hh₁ : ¬ (BitVec.ofInt w ((2 : ℤ)-1)).toInt < 0 := by
      rw [hneg _ (by decide) (by decide)]
      decide
    have hh₂ : ¬ (BitVec.ofInt w ((2 : ℤ)-2)).toInt < 0 := by
      rw [hneg _ (by decide) (by decide)]
      decide
    simp only [Nat.cast_ofNat] at hwrite₂
    simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, hwrite, Int.reduceEq, ite_true, ite_false,
      Nat.cast_ofNat, hh₁, hh₂, hwrite₂, mjump, state]
    change EndStatement.exec P t twoTarget _ = EndStatement.exec P t twoTarget _
    congr 1
    funext z
    by_cases hz : z = 3 <;> simp [hz]

/-- Share two addition copies across all three runtime paths. Dispatch to
the beginning of the suffix of length equal to the multiplicity. -/
def samplerRuntimeTake (entry : ℕ) : List EndStatement.Instr :=
  [.one 4] ++ samplerEventDispatch (entry+58) (entry+32) (entry+6) ++
    samplerTakeAdd (entry+6) 2

/-- Lay out the live suffix as a take program of the selected size. -/
private theorem samplerRuntimeTake_layout (entry count : ℕ) (hc : count ≤ 2) :
    ∃ skipped : List EndStatement.Instr,
      skipped.length = 58-26*count ∧
      samplerRuntimeTake entry = skipped ++ samplerTakeAdd (entry+skipped.length) count := by
  let head := [.one 4] ++ samplerEventDispatch (entry+58) (entry+32) (entry+6)
  have hcases : count = 0 ∨ count = 1 ∨ count = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨samplerRuntimeTake entry, by
      simp [samplerRuntimeTake, samplerEventDispatch, samplerTakeAdd, samplerQuotientAdd_length],
      by simp [samplerTakeAdd]⟩
  · refine ⟨head ++ samplerQuotientAdd (entry+6) true, ?_, ?_⟩
    · simp [head, samplerEventDispatch, samplerQuotientAdd_length]
    · simp [head, samplerRuntimeTake, samplerEventDispatch, samplerTakeAdd,
        samplerQuotientAdd_length]
  · exact ⟨head, rfl, rfl⟩

/-- Runtime take accumulation uses the stored count, performs at most two
copies, and preserves the quotient. A zero count skips the entire add suffix. -/
theorem samplerRuntimeTake_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (radix t count : ℕ) (xs quotient : List ℕ)
    (hw : 3 ≤ w) (hc : count ≤ 2) (mcount : m 26 = BitVec.ofInt w count)
    (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hlen : xs.length = quotient.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ quotient, b < radix)
    (hfit : radixDigitsValue radix xs + count * radixDigitsValue radix quotient.reverse < radix^xs.length)
    (hl : 27 ≤ left) (hp : 27 ≤ right)
    (hle : left+xs.length < (2 : ℤ)^(w-1)) (hpe : right+quotient.length < (2 : ℤ)^(w-1))
    (hsep : left+xs.length ≤ right ∨ right+quotient.length ≤ left)
    (ml : m 25 = BitVec.ofInt w left) (mp : m 22 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(xs.length : ℤ))) (mr : m 24 = BitVec.ofInt w radix)
    (mj : (m 8).toInt < 0)
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < quotient.length),
      m (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) :
    let P := before ++ samplerRuntimeTake before.length ++ after
    ∃ (result : ℤ → BitVec w) (out : List ℕ),
      (∀ exitResult, EndStatement.exec P t (before.length+58) result = some exitResult →
        EndStatement.exec P (t+(15*xs.length+12)*count+6) before.length m = some exitResult) ∧
      out.length = xs.length ∧ (∀ a ∈ out, a < radix) ∧
      radixDigitsValue radix out =
        radixDigitsValue radix xs + count * radixDigitsValue radix quotient.reverse ∧
      (∀ j (hj : j < out.length), result (left+j) = BitVec.ofInt w out[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (right+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) → (z < left ∨ left+xs.length ≤ z) → result z = m z) := by
  let e := before.length
  let program := before ++ samplerRuntimeTake e ++ after
  let onePrefix := before ++ [.one 4]
  let oneState := fun z => if z = (4 : ℤ) then (1 : BitVec w) else m z
  let tail := samplerTakeAdd (e+6) 2 ++ after
  let addBudget := t+(15*xs.length+12)*count
  have honePrefix : onePrefix.length = e+1 := by simp [onePrefix, e]
  have hprogram :
      onePrefix ++ samplerEventDispatch (e+58) (e+32) (e+6) ++ tail = program := by
    simp [onePrefix, tail, program, samplerRuntimeTake, List.append_assoc]
  obtain ⟨mid, steps, hsteps, hroute, hframe⟩ :=
    samplerEventDispatch_continue onePrefix tail oneState (e+58) (e+32) (e+6)
      count addBudget hw hc (by simpa [oneState] using mcount) (by simp [oneState])
      (by simpa [oneState] using mj)
  have hkeep (z : ℤ) (hz : z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) : mid z = m z :=
    (hframe z (by omega)).trans (by simp [oneState, show z ≠ 4 by omega])
  obtain ⟨skipped, hpLen, hpCode⟩ := samplerRuntimeTake_layout e count hc
  let pre := before ++ skipped
  have hpre : pre.length = e+(58-26*count) := by simp [pre, hpLen, e]
  have hsplit : program = pre ++ samplerTakeAdd pre.length count ++ after := by
    simp only [program, hpCode, pre, e, List.length_append, List.append_assoc]
  obtain ⟨result, out, hrun, houtLen, houtDigits, houtValue, hout, hquot, hkeepRest⟩ :=
    samplerTakeAdd_continue pre after mid left right radix t count xs quotient
      (by omega) hwidth hr hlen hx hy hfit (by omega) (by omega) hle hpe hsep
      ((hkeep 25 (by decide)).trans ml) ((hkeep 22 (by decide)).trans mp)
      ((hkeep 23 (by decide)).trans mn) ((hkeep 24 (by decide)).trans mr)
      (by rwa [hkeep 8 (by decide)])
      (fun j hj => (hkeep _ (by omega)).trans (mx j hj))
      (fun j hj => (hkeep _ (by omega)).trans (my j hj))
  dsimp only at hroute hrun ⊢
  refine ⟨result, out, ?_, houtLen, houtDigits, houtValue, hout, hquot, ?_⟩
  · intro exitResult hexit
    rw [← hsplit] at hrun
    have hend : pre.length+26*count = before.length+58 := by rw [hpre]; dsimp [e]; omega
    rw [hend] at hrun
    have hdone := hrun exitResult hexit
    rw [hprogram, honePrefix] at hroute
    have htarget : (if count = 0 then e+58 else if count = 1 then e+32 else e+6) =
        pre.length := by
      rw [hpre]
      have hcases : count = 0 ∨ count = 1 ∨ count = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp
    rw [htarget] at hroute
    have hd : EndStatement.exec program (addBudget+steps) (e+1) oneState =
        some exitResult := hroute.trans hdone
    have hi : program.getD e .reject = .one 4 := by
      simp [program, e, samplerRuntimeTake, List.append_assoc]
    have hstart : EndStatement.exec program (addBudget+steps+1) e m = some exitResult := by
      simpa only [EndStatement.exec, hi] using hd
    have hfull := samplerExec_mono _ (extra := 5-steps) hstart
    have hcost : addBudget+steps+1+(5-steps) = t+(15*xs.length+12)*count+6 := by
      dsimp [addBudget]
      omega
    rwa [hcost] at hfull
  · intro z hz ho
    exact (hkeepRest z hz ho).trans (hkeep z hz)

/-- Divide and compute both branch updates for the multiplicity loaded
in register 26. All three cases use the same divider and skip program. -/
theorem samplerRuntimeEvent_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base left right : ℤ) (denominator takeRate cap bound weight depth bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ)
    (digits xs ys : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hwidth : (2 : ℤ) * ((2 : ℕ)^depth : ℕ) ≤ (2 : ℤ)^(w-1))
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 26 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 27 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (hl : 27 ≤ left) (hle : left+xs.length < (2 : ℤ)^(w-1))
    (hlsep : left+xs.length ≤ base ∨ base+digits.length ≤ left)
    (hltable : left+xs.length ≤ table ∨ table+depth ≤ left)
    (hlen : xs.length = digits.length) (hyLen : ys.length = digits.length)
    (hRight : 27 ≤ right) (hRightEnd : right+ys.length < (2 : ℤ)^(w-1))
    (hRightLeft : right+ys.length ≤ left ∨ left+xs.length ≤ right)
    (hRightBase : right+ys.length ≤ base ∨ base+digits.length ≤ right)
    (hRightTable : right+ys.length ≤ table ∨ table+depth ≤ right)
    (mone : m 4 = BitVec.ofInt w 1) (mzero : m 5 = 0) (mjump : (m 8).toInt < 0)
    (mdepth : m 14 = BitVec.ofInt w (-(depth : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+depth-1))
    (mdiv : m 16 = BitVec.ofInt w ((denominator-takeRate+takeRate*take c : ℕ) : ℤ))
    (mradix : m 24 = BitVec.ofInt w ((2:ℕ)^depth : ℕ))
    (mleft : m 21 = BitVec.ofInt w left) (mbase : m 22 = BitVec.ofInt w base)
    (mlen : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mright : m 25 = BitVec.ofInt w right) (mcount : m 26 = BitVec.ofInt w (take c))
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hx : ∀ digit ∈ xs, digit < 2 ^ depth)
    (hy : ∀ digit ∈ ys, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (hfit : radixDigitsValue (2^depth) xs +
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^xs.length)
    (hfitTake : radixDigitsValue (2^depth) ys +
        take c * alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^ys.length)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j])
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+j) = BitVec.ofInt w ys[j]) :
    let pre := before ++ samplerDivideBlock before.length
    let takePrefix := pre ++ samplerQuotientAdd pre.length
    let P := takePrefix ++ samplerRuntimeTake takePrefix.length ++ after
    let term := alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
    let cost := ((16*depth+20)*digits.length+8) + (15*xs.length+12) + ((15*ys.length+12)*take c+6)
    ∃ (result : ℤ → BitVec w) (skipOut takeOut quotient : List ℕ),
      (∀ exitResult,
        EndStatement.exec P t (takePrefix.length+58) result = some exitResult →
          EndStatement.exec P (t+cost) before.length m = some exitResult) ∧
      skipOut.length = xs.length ∧ (∀ a ∈ skipOut, a < 2^depth) ∧
      takeOut.length = ys.length ∧ (∀ a ∈ takeOut, a < 2^depth) ∧
      radixDigitsValue (2^depth) skipOut = radixDigitsValue (2^depth) xs + term ∧
      radixDigitsValue (2^depth) takeOut = radixDigitsValue (2^depth) ys + take c * term ∧
      quotient.length = digits.length ∧ (∀ a ∈ quotient, a < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse = term ∧
      (∀ j (hj : j < skipOut.length), result (left+j) = BitVec.ofInt w skipOut[j]) ∧
      (∀ j (hj : j < takeOut.length), result (right+j) = BitVec.ofInt w takeOut[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (base+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ 21 ≤ z) →
        (z < left ∨ left+xs.length ≤ z) → (z < right ∨ right+ys.length ≤ z) →
        (z < table ∨ table+depth ≤ z) →
        (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerDivideBlock before.length
  let takePrefix := pre ++ samplerQuotientAdd pre.length
  have hPrefix : takePrefix.length = pre.length+26 := by
    simp [takePrefix, samplerQuotientAdd_length]
  let tail := samplerRuntimeTake takePrefix.length ++ after
  let takeCost := ((15*ys.length+12)*take c+6)
  obtain ⟨mid, skipOut, quotient, hskipRun, hskipLen, hskipDigits, _, hskipValue,
    hqLen, hqDigits, hqValue, hskipRead, hqRead, hframe⟩ :=
    samplerDivideAdd_continue before tail m table base left denominator takeRate cap bound
      weight depth bits (t+takeCost) remaining c hc take digits xs rate htake hden hw
      hwidth hn (by omega) ha' (by omega) hend hsep (by omega) hle hlsep hltable hlen
      mone mzero mjump mdepth mtable mdiv mradix mleft mbase mlen hdigits hx hvalue hfit harray mx
  have hkeep (z : ℤ) (hz : z = 8 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ z = 26) : mid z = m z := by
    apply hframe <;> omega
  have htakeRead (j : ℕ) (hj : j < ys.length) : mid (right+j) = BitVec.ofInt w ys[j] := by
    rw [hframe] <;> first | exact my j hj | omega
  obtain ⟨result, takeOut, htakeRun, htakeLen, htakeDigits, htakeValue, houtTake, hquotOut, htakeFrame⟩ :=
    samplerRuntimeTake_continue takePrefix after mid right base (2^depth) t (take c) ys quotient
      (by omega) htake ((hkeep 26 (by decide)).trans mcount) hwidth (by positivity) (hyLen.trans hqLen.symm) hy hqDigits
      (by rwa [hqValue]) hRight hbase hRightEnd (by rwa [hqLen]) (by rwa [hqLen])
      ((hkeep 25 (by decide)).trans mright) ((hkeep 22 (by decide)).trans mbase)
      (by rw [hkeep 23 (by decide), hyLen]; exact mlen)
      ((hkeep 24 (by decide)).trans mradix) (by rwa [hkeep 8 (by decide)])
      htakeRead hqRead
  dsimp only at hskipRun htakeRun ⊢
  refine ⟨result, skipOut, takeOut, quotient, ?_, hskipLen, hskipDigits, htakeLen, htakeDigits,
    hskipValue, htakeValue.trans (by rw [hqValue]), hqLen, hqDigits, hqValue, ?_, houtTake, hquotOut, ?_⟩
  · intro exitResult hexit
    have hdone := htakeRun exitResult hexit
    have hcont : EndStatement.exec (takePrefix ++ tail) (t+takeCost)
        (pre.length+26) mid = some exitResult := by
      rw [← hPrefix]
      simpa only [tail, takeCost, Nat.add_assoc, List.append_assoc] using hdone
    have hrun := hskipRun exitResult (by simpa only [pre, takePrefix, tail, List.append_assoc] using hcont)
    simpa only [pre, takePrefix, tail, takeCost, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using hrun
  · intro j hj
    exact (htakeFrame _ (by omega) (by omega)).trans (hskipRead j hj)
  · intro z hz hleft hright htable hcache
    exact (htakeFrame z hz hright).trans (hframe z hz hleft htable hcache)

end APSPResearch

end

/-! ### merged from `SamplerEventTraversal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Record cursor 27 addresses a three-word record: cache base, divisor
and take multiplicity. The loader advances directly to the next record. -/
def samplerEventRecordLoad : List EndStatement.Instr :=
  [.one 4, .sub 5 5 5, .load 22 27, .add 27 27 4, .load 16 27,
    .add 27 27 4, .load 26 27, .add 27 27 4]

def samplerEventRecordReady {w : ℕ} (m : ℤ → BitVec w) (record : ℤ) (z : ℤ) : BitVec w :=
  if z = 27 then BitVec.ofInt w (record+3) else
  if z = 26 then m (record+2) else
  if z = 16 then m (record+1) else
  if z = 22 then m record else
  if z = 5 then 0 else if z = 4 then 1 else m z

set_option maxHeartbeats 600000 in
/-- Load one physical event record in eight steps. The record table can
share memory with the program's other disjoint buffers. -/
theorem samplerEventRecordLoad_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (record : ℤ) (t : ℕ) (hw : 0 < w)
    (hlo : 29 ≤ record) (hhi : record+3 < (2 : ℤ)^(w-1))
    (hcursor : m 27 = BitVec.ofInt w record) :
    let P := before ++ samplerEventRecordLoad ++ after
    EndStatement.exec P (t+8) before.length m =
      EndStatement.exec P t (before.length+8) (samplerEventRecordReady m record) := by
  dsimp only
  let P := before ++ samplerEventRecordLoad ++ after
  have h₀ : P.getD before.length .reject = .one 4 := by simp [P, samplerEventRecordLoad]
  have h₁ : P.getD (before.length+1) .reject = .sub 5 5 5 := by simp [P, samplerEventRecordLoad]
  have h₂ : P.getD (before.length+2) .reject = .load 22 27 := by simp [P, samplerEventRecordLoad]
  have h₃ : P.getD (before.length+3) .reject = .add 27 27 4 := by simp [P, samplerEventRecordLoad]
  have h₄ : P.getD (before.length+4) .reject = .load 16 27 := by simp [P, samplerEventRecordLoad]
  have h₅ : P.getD (before.length+5) .reject = .add 27 27 4 := by simp [P, samplerEventRecordLoad]
  have h₆ : P.getD (before.length+6) .reject = .load 26 27 := by simp [P, samplerEventRecordLoad]
  have h₇ : P.getD (before.length+7) .reject = .add 27 27 4 := by simp [P, samplerEventRecordLoad]
  have hp (d : ℤ) (hd : 0 ≤ d) (hd' : d ≤ 2) :
      (BitVec.ofInt w (record+d)).toInt = record+d :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hp0 : (BitVec.ofInt w record).toInt = record := by simpa using hp 0 (by decide) (by decide)
  have hp1 := hp 1 (by decide) (by decide)
  have hp2 := hp 2 (by decide) (by decide)
  have hsub (u : BitVec w) : u - u = 0 := by simp
  have hadd (a : ℤ) : BitVec.ofInt w a + (1 : BitVec w) = BitVec.ofInt w (a+1) := by
    change BitVec.ofInt w a + BitVec.ofInt w 1 = _
    exact (BitVec.ofInt_add a 1).symm
  have hr1 : record+1+1 = record+2 := by omega
  have hr2 : record+2+1 = record+3 := by omega
  change EndStatement.exec P (t+8) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    Int.reduceEq, ite_false, ite_true, hcursor, hsub, hadd, hp0, hp1, hp2, hr1, hr2,
    show record ≠ 4 by omega, show record ≠ 5 by omega,
    show record+1 ≠ 4 by omega, show record+1 ≠ 5 by omega, show record+1 ≠ 22 by omega,
    show record+1 ≠ 27 by omega, show record+2 ≠ 4 by omega, show record+2 ≠ 5 by omega,
    show record+2 ≠ 22 by omega, show record+2 ≠ 27 by omega, show record+2 ≠ 16 by omega]
  change EndStatement.exec P t (before.length+8) _ =
    EndStatement.exec P t (before.length+8) _
  congr 1
  funext z
  unfold samplerEventRecordReady
  split_ifs <;> simp_all

/-- The traversal keeps a negative count in register 28. Its tail updates
the count and branches directly to the common event entry while it is negative. -/
def samplerEventLoopTail (entry : ℕ) : List EndStatement.Instr :=
  [.one 4, .add 28 28 4, .bltz 28 entry]

theorem samplerEventLoopTail_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (entry remaining t : ℕ) (hw : 0 < w)
    (hpos : 0 < remaining) (hbound : (remaining : ℤ) ≤ (2 : ℤ)^(w-1))
    (hcount : m 28 = BitVec.ofInt w (-(remaining : ℤ))) :
    let P := before ++ samplerEventLoopTail entry ++ after
    let next := fun z => if z = (28 : ℤ) then BitVec.ofInt w (-(remaining : ℤ)+1)
      else if z = 4 then (1 : BitVec w) else m z
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (if 1 < remaining then entry else before.length+3) next := by
  dsimp only
  let P := before ++ samplerEventLoopTail entry ++ after
  have h₀ : P.getD before.length .reject = .one 4 := by simp [P, samplerEventLoopTail]
  have h₁ : P.getD (before.length+1) .reject = .add 28 28 4 := by simp [P, samplerEventLoopTail]
  have h₂ : P.getD (before.length+2) .reject = .bltz 28 entry := by simp [P, samplerEventLoopTail]
  have hadd : m 28 + (1 : BitVec w) = BitVec.ofInt w (-(remaining : ℤ)+1) := by
    rw [hcount]
    change BitVec.ofInt w (-(remaining : ℤ)) + BitVec.ofInt w 1 = _
    exact (BitVec.ofInt_add _ _).symm
  have hs : (BitVec.ofInt w (-(remaining : ℤ)+1)).toInt = -(remaining : ℤ)+1 :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by
      have hp : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
      omega)
  have hlt : -(remaining : ℤ)+1 < 0 ↔ 1 < remaining := by omega
  change EndStatement.exec P (t+3) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, Int.reduceEq, ite_false, ite_true, hadd, hs, hlt]
  rfl

/-- A fixed-size loop body loads one record and branches back to its entry
after the shared divide, skip and take code. -/
def samplerEventLoopBody (pc entry : ℕ) : List EndStatement.Instr :=
  samplerEventRecordLoad ++ samplerDivideBlock (pc+8) ++
    samplerQuotientAdd (pc+51) ++ samplerRuntimeTake (pc+77) ++ samplerEventLoopTail entry

private theorem samplerEventBody_length (pc entry : ℕ) :
    (samplerEventLoopBody pc entry).length = 138 := by
  simp [samplerEventLoopBody, samplerEventRecordLoad, samplerDivideBlock, samplerDivideSetup,
    radixWordLoop, radixWordLoopHead, radixWordLoopTail, radixWordIteration_length,
    samplerQuotientAdd_length, samplerRuntimeTake, samplerEventDispatch, samplerTakeAdd,
    samplerEventLoopTail]

/-- Load, process, and advance one record in a fixed-size instruction
body. The state at the next event contains both updated sums, the updated
cache, the advanced table cursor, and the decremented remaining count. -/
theorem samplerEventLoopBody_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base left right record : ℤ) (denominator takeRate cap bound weight depth bits entry number t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ)
    (digits xs ys : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hwidth : (2 : ℤ) * ((2 : ℕ)^depth : ℕ) ≤ (2 : ℤ)^(w-1))
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 28 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 29 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (hl : 29 ≤ left) (hle : left+xs.length < (2 : ℤ)^(w-1))
    (hlsep : left+xs.length ≤ base ∨ base+digits.length ≤ left)
    (hltable : left+xs.length ≤ table ∨ table+depth ≤ left)
    (hlen : xs.length = digits.length) (hyLen : ys.length = digits.length)
    (hRight : 29 ≤ right) (hRightEnd : right+ys.length < (2 : ℤ)^(w-1))
    (hRightLeft : right+ys.length ≤ left ∨ left+xs.length ≤ right)
    (hRightBase : right+ys.length ≤ base ∨ base+digits.length ≤ right)
    (hRightTable : right+ys.length ≤ table ∨ table+depth ≤ right)
    (hrecord : 29 ≤ record) (hrecordEnd : record+3 < (2 : ℤ)^(w-1))
    (hcPos : 0 < number) (hcBound : (number : ℤ) ≤ (2 : ℤ)^(w-1))
    (mjump : (m 8).toInt < 0)
    (mdepth : m 14 = BitVec.ofInt w (-(depth : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+depth-1))
    (mdiv : m (record+1) = BitVec.ofInt w ((denominator-takeRate+takeRate*take c : ℕ) : ℤ))
    (mradix : m 24 = BitVec.ofInt w ((2:ℕ)^depth : ℕ))
    (mleft : m 21 = BitVec.ofInt w left) (mbase : m record = BitVec.ofInt w base)
    (mlen : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mright : m 25 = BitVec.ofInt w right) (mcount : m (record+2) = BitVec.ofInt w (take c))
    (mcursor : m 27 = BitVec.ofInt w record)
    (mnumber : m 28 = BitVec.ofInt w (-(number : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hx : ∀ digit ∈ xs, digit < 2 ^ depth)
    (hy : ∀ digit ∈ ys, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (hfit : radixDigitsValue (2^depth) xs +
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^xs.length)
    (hfitTake : radixDigitsValue (2^depth) ys +
        take c * alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
      < (2^depth)^ys.length)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j])
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+j) = BitVec.ofInt w ys[j]) :
    let P := before ++ samplerEventLoopBody before.length entry ++ after
    let term := alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take
    let cost := ((16*depth+20)*digits.length+8) + (15*xs.length+12) +
      ((15*ys.length+12)*take c+6) + 11
    let target := if 1 < number then entry else before.length+138
    ∃ (result : ℤ → BitVec w) (skipOut takeOut quotient : List ℕ),
      (∀ exitResult,
        EndStatement.exec P t target result = some exitResult →
          EndStatement.exec P (t+cost) before.length m = some exitResult) ∧
      skipOut.length = xs.length ∧ (∀ a ∈ skipOut, a < 2^depth) ∧
      takeOut.length = ys.length ∧ (∀ a ∈ takeOut, a < 2^depth) ∧
      radixDigitsValue (2^depth) skipOut = radixDigitsValue (2^depth) xs + term ∧
      radixDigitsValue (2^depth) takeOut = radixDigitsValue (2^depth) ys + take c * term ∧
      quotient.length = digits.length ∧ (∀ a ∈ quotient, a < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse = term ∧
      (∀ j (hj : j < skipOut.length), result (left+j) = BitVec.ofInt w skipOut[j]) ∧
      (∀ j (hj : j < takeOut.length), result (right+j) = BitVec.ofInt w takeOut[j]) ∧
      (∀ j (hj : j < quotient.length),
        result (base+quotient.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      result 27 = BitVec.ofInt w (record+3) ∧ result 28 = BitVec.ofInt w (-(number : ℤ)+1) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) →
        (z < left ∨ left+xs.length ≤ z) → (z < right ∨ right+ys.length ≤ z) →
        (z < table ∨ table+depth ≤ z) →
        (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pc := before.length
  let loaded := samplerEventRecordReady m record
  let pre := before ++ samplerEventRecordLoad
  let divPre := pre ++ samplerDivideBlock pre.length
  let takePre := divPre ++ samplerQuotientAdd divPre.length
  let loopPre := takePre ++ samplerRuntimeTake takePre.length
  let tail := samplerEventLoopTail entry ++ after
  have hpre : pre.length = pc+8 := by simp [pre, pc, samplerEventRecordLoad]
  have hdivPre : divPre.length = pc+51 := by
    simp [divPre, hpre, samplerDivideBlock, samplerDivideSetup, radixWordLoop,
      radixWordLoopHead, radixWordLoopTail, radixWordIteration_length]
  have htakePre : takePre.length = pc+77 := by simp [takePre, hdivPre, samplerQuotientAdd_length]
  have hloopPre : loopPre.length = pc+135 := by
    simp [loopPre, htakePre, samplerRuntimeTake, samplerEventDispatch, samplerTakeAdd,
      samplerQuotientAdd_length]
  have hloaded (z : ℤ) (hz : z ≠ 27) (h26 : z ≠ 26) (h16 : z ≠ 16)
      (h22 : z ≠ 22) (h5 : z ≠ 5) (h4 : z ≠ 4) : loaded z = m z := by
    simp [loaded, samplerEventRecordReady, hz, h26, h16, h22, h5, h4]
  have hmem (z : ℤ) (hz : 29 ≤ z) : loaded z = m z :=
    hloaded z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨mid, skipOut, takeOut, quotient, hevent, hskipLen, hskipDigits, htakeLen, htakeDigits,
    hskipValue, htakeValue, hqLen, hqDigits, hqValue, hskipRead, htakeRead, hqRead, hframe⟩ :=
    samplerRuntimeEvent_continue pre tail loaded table base left right denominator takeRate cap bound
      weight depth bits (t+3) remaining c hc take digits xs ys rate htake hden hw hwidth hn
      (by omega) ha' (by omega) hend hsep (by omega) hle hlsep hltable hlen hyLen
      (by omega) hRightEnd hRightLeft hRightBase hRightTable
      (by simp [loaded, samplerEventRecordReady])
      (by simp [loaded, samplerEventRecordReady])
      (by simpa [loaded, samplerEventRecordReady] using mjump)
      (by simpa [loaded, samplerEventRecordReady] using mdepth)
      (by simpa [loaded, samplerEventRecordReady] using mtable)
      (by simpa [loaded, samplerEventRecordReady] using mdiv)
      (by simpa [loaded, samplerEventRecordReady] using mradix)
      (by simpa [loaded, samplerEventRecordReady] using mleft)
      (by simpa [loaded, samplerEventRecordReady] using mbase)
      (by simpa [loaded, samplerEventRecordReady] using mlen)
      (by simpa [loaded, samplerEventRecordReady] using mright)
      (by simpa [loaded, samplerEventRecordReady] using mcount)
      hdigits hx hy hvalue hfit hfitTake
      (fun j hj => (hmem _ (by omega)).trans (harray j hj))
      (fun j hj => (hmem _ (by omega)).trans (mx j hj))
      (fun j hj => (hmem _ (by omega)).trans (my j hj))
  have hkeep (z : ℤ) (hz : z = 27 ∨ z = 28) : mid z = loaded z :=
    hframe z (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmidCount : mid 28 = BitVec.ofInt w (-(number : ℤ)) := by
    rw [hkeep 28 (by decide)]
    simpa [loaded, samplerEventRecordReady] using mnumber
  let result := fun z => if z = (28 : ℤ) then BitVec.ofInt w (-(number : ℤ)+1)
    else if z = 4 then (1 : BitVec w) else mid z
  have hresult (z : ℤ) (h28 : z ≠ 28) (h4 : z ≠ 4) : result z = mid z := by
    simp [result, h28, h4]
  have htail := samplerEventLoopTail_continue loopPre after mid entry number t
    (by omega) hcPos hcBound hmidCount
  dsimp only at hevent htail ⊢
  let fuel := t+3+(((16*depth+20)*digits.length+8) + (15*xs.length+12) +
    ((15*ys.length+12)*take c+6))
  have hload := samplerEventRecordLoad_continue before
    (samplerDivideBlock pre.length ++ samplerQuotientAdd divPre.length ++
      samplerRuntimeTake takePre.length ++ tail) m record fuel (by omega) hrecord hrecordEnd mcursor
  dsimp only at hload
  have hprogram : before ++ samplerEventLoopBody pc entry ++ after = loopPre ++ tail := by
    unfold loopPre
    rw [htakePre]
    unfold takePre
    rw [hdivPre]
    unfold divPre
    rw [hpre]
    simp only [samplerEventLoopBody, pre, tail, List.append_assoc]
  rw [hprogram]
  refine ⟨result, skipOut, takeOut, quotient, ?_, hskipLen, hskipDigits, htakeLen, htakeDigits,
    hskipValue, htakeValue, hqLen, hqDigits, hqValue, ?_, ?_, ?_, ?_, by simp [result], ?_⟩
  · intro exitResult hexit
    have hdone : EndStatement.exec (loopPre ++ tail) (t+3) loopPre.length mid = some exitResult := by
      rw [← List.append_assoc]
      apply htail.trans
      simpa only [hloopPre, pc, result, tail, List.append_assoc, Nat.add_assoc] using hexit
    have hbody := hevent exitResult (by
      change EndStatement.exec (loopPre ++ tail) (t+3) (takePre.length+58) mid = some exitResult
      rw [htakePre, show pc+77+58 = pc+135 by omega, ← hloopPre]
      exact hdone)
    have hloadedRun : EndStatement.exec (loopPre ++ tail) fuel pre.length loaded = some exitResult := by
      simpa only [fuel, loopPre, takePre, divPre, List.append_assoc] using hbody
    have hrun : EndStatement.exec (loopPre ++ tail) (fuel+8) pc m = some exitResult := by
      apply Eq.trans _ hloadedRun
      simpa only [pc, pre, loopPre, takePre, divPre, tail, hpre, loaded, List.append_assoc] using hload
    rw [show fuel+8 = t+(((16*depth+20)*digits.length+8) + (15*xs.length+12) +
      ((15*ys.length+12)*take c+6) + 11) by dsimp [fuel]; omega] at hrun
    exact hrun
  · intro j hj
    exact (hresult _ (by omega) (by omega)).trans (hskipRead j hj)
  · intro j hj
    exact (hresult _ (by omega) (by omega)).trans (htakeRead j hj)
  · intro j hj
    exact (hresult _ (by omega) (by omega)).trans (hqRead j hj)
  · rw [hresult 27 (by decide) (by decide), hkeep 27 (by decide)]
    simp [loaded, samplerEventRecordReady]
  · intro z hz hleft hright htable hbase
    exact (hresult z (by omega) (by omega)).trans
      ((hframe z (by omega) hleft hright htable hbase).trans
        (hloaded z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

/-- The observable state at an event boundary. Its digit-list
interpretations are discharged by the loop-body theorem. -/
structure SamplerTraversalState (w : ℕ) where
  memory : ℤ → BitVec w
  skipMass : ℕ
  takeMass : ℕ

/-- Fuel and the two increments contributed by a recorded event. -/
structure SamplerTraversalCharge where
  fuel : ℕ
  skip : ℕ
  take : ℕ

/-- Per-record execution and representation certificates for the same
fixed RAM body. Every iteration uses the unique backedge, except the
last, whose target is the exit. -/
inductive SamplerTraversalTrace {w : ℕ} (P : List EndStatement.Instr)
    (entry exit t : ℕ) :
    List SamplerTraversalCharge → SamplerTraversalState w → SamplerTraversalState w → Prop
  | done (state : SamplerTraversalState w) :
      SamplerTraversalTrace P entry exit t [] state state
  | step (charge : SamplerTraversalCharge) (tail : List SamplerTraversalCharge)
      (current next final : SamplerTraversalState w)
      (run : ∀ output,
        EndStatement.exec P (t+(tail.map SamplerTraversalCharge.fuel).sum)
          (if tail.isEmpty then exit else entry) next.memory = some output →
        EndStatement.exec P
          (t+((charge :: tail).map SamplerTraversalCharge.fuel).sum) entry current.memory =
          some output)
      (skip : next.skipMass = current.skipMass + charge.skip)
      (take : next.takeMass = current.takeMass + charge.take)
      (rest : SamplerTraversalTrace P entry exit t tail next final) :
      SamplerTraversalTrace P entry exit t (charge :: tail) current final

/-- Compose every verified backedge in a single fixed-size program. The
runtime fuel and both branch sums add across all recorded events. -/
theorem SamplerTraversalTrace.run {w : ℕ} {P : List EndStatement.Instr}
    {entry exit t : ℕ} {charges : List SamplerTraversalCharge}
    {first final : SamplerTraversalState w}
    (trace : SamplerTraversalTrace P entry exit t charges first final) :
    (∀ output, EndStatement.exec P t exit final.memory = some output →
      EndStatement.exec P (t+(charges.map SamplerTraversalCharge.fuel).sum)
        (if charges.isEmpty then exit else entry) first.memory = some output) ∧
    final.skipMass = first.skipMass + (charges.map SamplerTraversalCharge.skip).sum ∧
    final.takeMass = first.takeMass + (charges.map SamplerTraversalCharge.take).sum := by
  induction trace with
  | done state => simp
  | step charge tail current next final run skip take rest ih =>
    obtain ⟨ihRun, ihSkip, ihTake⟩ := ih
    refine ⟨fun output hout => run output (ihRun output hout), ?_, ?_⟩
    · simpa [skip, Nat.add_assoc] using ihSkip
    · simpa [take, Nat.add_assoc] using ihTake

/-- The public entry checks for an empty record table before the first
load. All nonempty runs revisit the same 138-instruction loop body. -/
def samplerEventTraversal (pc : ℕ) : List EndStatement.Instr :=
  [.bltz 28 (pc+2), .bltz 8 (pc+140)] ++ samplerEventLoopBody (pc+2) (pc+2)

theorem samplerEventTraversal_length (pc : ℕ) : (samplerEventTraversal pc).length = 140 := by
  simp [samplerEventTraversal, samplerEventBody_length]

/-- Enter an audited traversal through the actual empty-table guard.
The guard adds at most two steps to the per-event fuel sum. -/
theorem samplerEventTraversal_continue {w : ℕ} (before after : List EndStatement.Instr)
    (first final : SamplerTraversalState w) (charges : List SamplerTraversalCharge) (t : ℕ)
    (hw : 0 < w) (hbound : (charges.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (mcount : first.memory 28 = BitVec.ofInt w (-(charges.length : ℤ)))
    (mjump : (first.memory 8).toInt < 0)
    (trace : SamplerTraversalTrace (before ++ samplerEventTraversal before.length ++ after)
      (before.length+2) (before.length+140) t charges first final) :
    let P := before ++ samplerEventTraversal before.length ++ after
    (∀ output, EndStatement.exec P t (before.length+140) final.memory = some output →
      EndStatement.exec P (t+(charges.map SamplerTraversalCharge.fuel).sum+2)
        before.length first.memory = some output) ∧
    final.skipMass = first.skipMass + (charges.map SamplerTraversalCharge.skip).sum ∧
    final.takeMass = first.takeMass + (charges.map SamplerTraversalCharge.take).sum := by
  let pc := before.length
  let P := before ++ samplerEventTraversal pc ++ after
  have h₀ : P.getD pc .reject = .bltz 28 (pc+2) := by
    simp [P, pc, samplerEventTraversal, List.append_assoc]
  have h₁ : P.getD (pc+1) .reject = .bltz 8 (pc+140) := by
    simp [P, pc, samplerEventTraversal, List.append_assoc]
  have hcount : (first.memory 28).toInt = -(charges.length : ℤ) := by
    rw [mcount, BitVec.toInt_ofInt_eq_self hw (by omega) (by
      have hp : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
      omega)]
  obtain ⟨hrun, hskip, htake⟩ := trace.run
  refine ⟨?_, hskip, htake⟩
  intro output hout
  let fuel := t+(charges.map SamplerTraversalCharge.fuel).sum
  cases charges with
  | nil =>
    have hdone : EndStatement.exec P fuel (pc+140) first.memory = some output :=
      hrun output hout
    have hnot : ¬ (first.memory 28).toInt < 0 := by simp [hcount]
    change EndStatement.exec P (fuel+2) pc first.memory = some output
    simpa only [EndStatement.exec, h₀, h₁, hnot, ite_false, mjump, ite_true] using hdone
  | cons charge charges =>
    have hdone : EndStatement.exec P fuel (pc+2) first.memory = some output :=
      hrun output hout
    have hneg : (first.memory 28).toInt < 0 := by rw [hcount]; simp only [List.length_cons]; omega
    have hstarted : EndStatement.exec P (fuel+1) pc first.memory = some output := by
      simpa only [EndStatement.exec, h₀, hneg, ite_true] using hdone
    exact samplerExec_mono P (extra := 1) hstarted

end APSPResearch

end

/-! ### merged from `SamplerTraversalInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- One event's RAM cache and the data determining both branch weights. -/
structure SamplerCacheEvent (C : Type*) where
  base : ℤ
  digits : List ℕ
  weight : ℕ
  take : C → ℕ

/-- Fixed digit width and disjoint persistent regions. The records and
caches follow the two accumulators and the divider's scratch space. -/
structure SamplerTraversalLayout where
  left : ℤ
  right : ℤ
  table : ℤ
  cacheStart : ℤ
  width : ℕ
  depth : ℕ
  leftStart : 29 ≤ left
  leftEnd : left+width ≤ right
  rightEnd : right+width ≤ table
  tableEnd : table+depth ≤ cacheStart

def SamplerCacheEvent.read {w : ℕ} {C : Type*} (event : SamplerCacheEvent C)
    (m : ℤ → BitVec w) (digits : List ℕ) : Prop :=
  ∀ j (hj : j < digits.length),
    m (event.base+digits.length-1-j) = BitVec.ofInt w digits[j]

def samplerCacheRecords {w : ℕ} {C : Type*} (denominator rate : ℕ) (c : C)
    (m : ℤ → BitVec w) (record : ℤ) : List (SamplerCacheEvent C) → Prop
  | [] => True
  | event :: tail =>
    (m record = BitVec.ofInt w event.base ∧
      m (record+1) = BitVec.ofInt w ((denominator-rate+rate*event.take c : ℕ) : ℤ) ∧
      m (record+2) = BitVec.ofInt w (event.take c) ∧ event.read m event.digits) ∧
    samplerCacheRecords denominator rate c m (record+3) tail

def samplerErasedMass {C : Type*} [DecidableEq C] (remaining : Finset C) (c : C)
    (denominator rate cap bound : ℕ) (event : SamplerCacheEvent C) : ℕ :=
  alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound event.weight event.take

def samplerEventCharge {C : Type*} [DecidableEq C] (layout : SamplerTraversalLayout)
    (remaining : Finset C) (c : C) (denominator rate cap bound : ℕ)
    (event : SamplerCacheEvent C) : SamplerTraversalCharge :=
  let mass := samplerErasedMass remaining c denominator rate cap bound event
  ⟨((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
    ((15*layout.width+12)*event.take c+6) + 11, mass, event.take c*mass⟩

/-- All cache blocks are disjoint in the order of their event records.
The scratch table and accumulator buffers are geometrically disjoint. -/
def samplerCacheGeometry {C : Type*} (layout : SamplerTraversalLayout) (limit : ℤ) :
    List (SamplerCacheEvent C) → Prop
  | [] => True
  | event :: tail =>
    layout.cacheStart ≤ event.base ∧ event.base+layout.width < limit ∧
      (∀ later ∈ tail, event.base+layout.width ≤ later.base) ∧
      samplerCacheGeometry layout limit tail

theorem samplerCacheRecords_mono {w : ℕ} {C : Type*} (denominator rate : ℕ) (c : C)
    (m next : ℤ → BitVec w) (record : ℤ) (events : List (SamplerCacheEvent C))
    (h : samplerCacheRecords denominator rate c m record events)
    (hrecords : ∀ z, record ≤ z → z < record+3*(events.length : ℤ) → next z = m z)
    (hcache : ∀ event ∈ events, ∀ z, event.base ≤ z →
      z < event.base+event.digits.length → next z = m z) :
    samplerCacheRecords denominator rate c next record events := by
  induction events generalizing record with
  | nil => trivial
  | cons event tail ih =>
    obtain ⟨⟨hbase, hdiv, htake, hread⟩, htail⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ih (record+3) htail ?_ ?_⟩
    · exact (hrecords _ (by omega) (by simp)).trans hbase
    · exact (hrecords _ (by omega) (by simp; omega)).trans hdiv
    · exact (hrecords _ (by omega) (by simp; omega)).trans htake
    · intro j hj
      exact (hcache event (by simp) _ (by omega) (by omega)).trans (hread j hj)
    · intro z hlo hhi
      apply hrecords z
      · omega
      · simp only [List.length_cons, Nat.cast_succ]; omega
    · intro event he
      exact hcache event (by simp [he])

/-- Construct the traversal certificate from the initialized RAM arrays.
Each cached input is divided exactly once and remains readable at the end. -/
theorem samplerTraversalCertify {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (m : ℤ → BitVec w) (record : ℤ) (xs ys : List ℕ)
    (events : List (SamplerCacheEvent C))
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ) ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧ event.take c ≤ 2 ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (hxs : xs.length = layout.width) (hys : ys.length = layout.width)
    (hxd : ∀ d ∈ xs, d < 2^layout.depth) (hyd : ∀ d ∈ ys, d < 2^layout.depth)
    (hReadX : ∀ j (hj : j < xs.length), m (layout.left+j) = BitVec.ofInt w xs[j])
    (hReadY : ∀ j (hj : j < ys.length), m (layout.right+j) = BitVec.ofInt w ys[j])
    (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (hFitX : radixDigitsValue (2^layout.depth) xs +
      (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).skip).sum
        < (2^layout.depth)^layout.width)
    (hFitY : radixDigitsValue (2^layout.depth) ys +
      (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum
        < (2^layout.depth)^layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let P := before ++ samplerEventTraversal before.length ++ after
    ∃ (final : ℤ → BitVec w) (outX outY : List ℕ),
      SamplerTraversalTrace P (before.length+2) (before.length+140) t (events.map charge)
        ⟨m, radixDigitsValue (2^layout.depth) xs, radixDigitsValue (2^layout.depth) ys⟩
        ⟨final, radixDigitsValue (2^layout.depth) outX, radixDigitsValue (2^layout.depth) outY⟩ ∧
      outX.length = layout.width ∧ outY.length = layout.width ∧
      (∀ d ∈ outX, d < 2^layout.depth) ∧ (∀ d ∈ outY, d < 2^layout.depth) ∧
      (∀ j (hj : j < outX.length), final (layout.left+j) = BitVec.ofInt w outX[j]) ∧
      (∀ j (hj : j < outY.length), final (layout.right+j) = BitVec.ofInt w outY[j]) ∧
      (∃ quotients, List.Forall₂ (fun event digits =>
        event.read final digits ∧ digits.length = layout.width ∧
        (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
          samplerErasedMass remaining c denominator rate cap bound event) events quotients) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → final z = m z) := by
  let pre := before ++ [.bltz 28 (before.length+2), .bltz 8 (before.length+140)]
  have hpre : pre.length = before.length+2 := by simp [pre]
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let radix := (2 : ℕ)^layout.depth
  let limit := (2 : ℤ)^(w-1)
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  induction events generalizing m record xs ys with
  | nil =>
    exact ⟨m, xs, ys, .done _, hxs, hys, hxd, hyd, hReadX, hReadY, ⟨[], .nil⟩,
      fun _ _ _ _ _ _ => rfl⟩
  | cons event tail ih =>
    obtain ⟨hBase, hEnd, hSep, hTailGeom⟩ := hGeom
    obtain ⟨⟨hBaseRead, hDivRead, hTakeRead, hInputRead⟩, hTailRecords⟩ := hRecords
    obtain ⟨hDigitsLen, hDigits, hTake, hValue⟩ := hData event (by simp)
    have hCacheAfter' : record+3*((tail.length : ℤ)+1) ≤ event.base := by
      simpa using hCacheAfter event (by simp)
    have hRecordEnd' : record+3*((tail.length : ℤ)+1) < limit := by simpa [limit] using hRecordEnd
    let tailBudget := ((tail.map charge).map SamplerTraversalCharge.fuel).sum
    have hxfit : radixDigitsValue radix xs + (charge event).skip < radix^xs.length := by
      rw [hxs]
      simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at hFitX
      exact lt_of_le_of_lt (Nat.le_add_right ..) hFitX
    have hyfit : radixDigitsValue radix ys + (charge event).take < radix^ys.length := by
      rw [hys]
      simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at hFitY
      exact lt_of_le_of_lt (Nat.le_add_right ..) hFitY
    obtain ⟨next, xNext, yNext, q, hRun, hNextX, hdNextX, hNextY, hdNextY, hValueX, hValueY,
      hqLen, hqDigits, hqValue, hNextReadX, hNextReadY, hqRead, hCursor, hCount, hFrame⟩ :=
      samplerEventLoopBody_continue pre after m layout.table event.base layout.left layout.right record
        denominator rate cap bound event.weight layout.depth bits (before.length+2) (event :: tail).length
        (t+tailBudget) remaining c hc event.take event.digits xs ys hRate hTake hDen hw hWidth hDepth
        (by omega) (by omega) (by omega) (by rwa [hDigitsLen]) (Or.inr (by omega)) hLeft
        (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (hxs.trans hDigitsLen.symm)
        (hys.trans hDigitsLen.symm) (by omega) (by omega) (Or.inr (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by simp) hNum
        hJump mDepth mTable hDivRead mRadix mLeft hBaseRead (by rwa [hDigitsLen])
        mRight hTakeRead mCursor mCount hDigits hxd hyd hValue hxfit hyfit hInputRead hReadX hReadY
    have hKeepReg (z : ℤ) (hz : z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25) :
        next z = m z := hFrame z (by tauto) (by omega) (by omega) (by omega) (by omega)
    have hAfter (event' : SamplerCacheEvent C) (he : event' ∈ tail) :
        record+3+3*(tail.length : ℤ) ≤ event'.base := by
      have hh := hCacheAfter event' (List.mem_cons_of_mem _ he)
      simp only [List.length_cons, Nat.cast_succ] at hh
      omega
    have hTailData (event' : SamplerCacheEvent C) (he : event' ∈ tail) :=
      hData event' (List.mem_cons_of_mem _ he)
    have hNewRecords : samplerCacheRecords denominator rate c next (record+3) tail := by
      apply samplerCacheRecords_mono denominator rate c m next (record+3) tail hTailRecords
      · intro z hz hz'
        apply hFrame <;> omega
      · intro event' he z hz hz'
        have hSep' := hSep event' he
        have hAfter' := hAfter event' he
        apply hFrame <;> omega
    have hNewFitX : radixDigitsValue radix xNext +
        (tail.map fun e => (charge e).skip).sum < radix^layout.width := by
      rw [hValueX]
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, charge, samplerEventCharge,
        samplerErasedMass, radix] using hFitX
    have hNewFitY : radixDigitsValue radix yNext +
        (tail.map fun e => (charge e).take).sum < radix^layout.width := by
      rw [hValueY]
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, charge, samplerEventCharge,
        samplerErasedMass, radix] using hFitY
    have hCounter : next 28 = BitVec.ofInt w (-(tail.length : ℤ)) := by
      convert hCount using 2
      simp
    obtain ⟨final, outX, outY, hRest, hfX, hfY, hfdX, hfdY, hfrX, hfrY, ⟨qs,hqs⟩, hfFrame⟩ :=
      ih next (record+3) xNext yNext (by simp at hNum; omega) (by omega)
        (by omega) hTailGeom hAfter hTailData hNewRecords (hNextX.trans hxs) (hNextY.trans hys)
        hdNextX hdNextY hNextReadX hNextReadY (by rwa [hKeepReg 8 (by decide)])
        ((hKeepReg 14 (by decide)).trans mDepth) ((hKeepReg 15 (by decide)).trans mTable)
        ((hKeepReg 24 (by decide)).trans mRadix) ((hKeepReg 21 (by decide)).trans mLeft)
        ((hKeepReg 25 (by decide)).trans mRight) ((hKeepReg 23 (by decide)).trans mWidth)
        hCursor hCounter hNewFitX hNewFitY
    refine ⟨final, outX, outY, ?_, hfX, hfY, hfdX, hfdY, hfrX, hfrY,
      ⟨q :: qs, .cons ?_ hqs⟩, ?_⟩
    · refine SamplerTraversalTrace.step _ _ _ ⟨next, radixDigitsValue radix xNext,
        radixDigitsValue radix yNext⟩ _ ?_ hValueX hValueY hRest
      intro output hout
      dsimp only at hRun ⊢
      have hP : pre ++ samplerEventLoopBody pre.length (before.length+2) ++ after =
          before ++ samplerEventTraversal before.length ++ after := by
        simp only [hpre, pre, samplerEventTraversal, List.append_assoc]
      rw [hP] at hRun
      have hTarget : (if 1 < (event :: tail).length then before.length+2 else pre.length+138)
          = (if (tail.map charge).isEmpty then before.length+140 else before.length+2) := by
        rw [hpre]
        cases tail <;> simp
      rw [hTarget, hpre] at hRun
      have hDone := hRun output hout
      have hBudget : t+tailBudget+
          (((16*layout.depth+20)*event.digits.length+8) + (15*xs.length+12) +
          ((15*ys.length+12)*event.take c+6) + 11)
          = t+(((event :: tail).map charge).map SamplerTraversalCharge.fuel).sum := by
        rw [hDigitsLen, hxs, hys]
        simp only [List.map_cons, List.sum_cons, charge, samplerEventCharge, tailBudget]
        omega
      rwa [hBudget] at hDone
    · refine ⟨?_, hqLen.trans hDigitsLen, hqDigits, hqValue⟩
      intro j hj
      have hAddr : event.base ≤ event.base+(q.length : ℤ)-1-j := by omega
      exact (hfFrame _ (by omega) (by omega) (by omega) (by omega)
        (fun later he => Or.inl (by have := hSep later he; omega))).trans (hqRead j hj)
    · intro z hz hx hy ht hb
      exact (hfFrame z hz hx hy ht (fun e he => hb e (List.mem_cons_of_mem _ he))).trans
        (hFrame z hz (by rwa [hxs]) (by rwa [hys]) ht (by rw [hDigitsLen]; exact hb event (by simp)))

end APSPResearch

end

/-! ### merged from `SamplerReset` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Clear the two sum buffers in one pass. The pointers are in registers
18 and 19, and register 20 holds the negative remaining length. -/
def samplerResetLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 (entry+8), .store 18 5, .store 19 5,
    .add 18 18 7, .add 19 19 7, .add 20 20 7, .bltz 8 entry]

set_option maxHeartbeats 800000 in
theorem samplerResetLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (count t : ℕ)
    (hw : 0 < w) (hl : 21 ≤ left) (hr : 21 ≤ right)
    (hle : left+count < (2 : ℤ)^(w-1)) (hre : right+count < (2 : ℤ)^(w-1))
    (hsep : left+count ≤ right ∨ right+count ≤ left)
    (ml : m 18 = BitVec.ofInt w left) (mr : m 19 = BitVec.ofInt w right)
    (mn : m 20 = BitVec.ofInt w (-(count : ℤ)))
    (hzero : m 5 = 0) (hone : m 7 = BitVec.ofInt w 1) (hjump : (m 8).toInt < 0) :
    let P := before ++ samplerResetLoop before.length ++ after
    ∃ result, EndStatement.exec P (t+(7*count+2)) before.length m =
      EndStatement.exec P t (before.length+8) result ∧
      (∀ j < count, result (left+j) = 0 ∧ result (right+j) = 0) ∧
      (∀ z, z ≠ 18 → z ≠ 19 → z ≠ 20 →
        (z < left ∨ left+count ≤ z) → (z < right ∨ right+count ≤ z) → result z = m z) := by
  let e := before.length
  let P := before ++ samplerResetLoop e ++ after
  have lookup (i : ℕ) (hi : i < 8) :
      P.getD (e+i) .reject = (samplerResetLoop e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length+i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [samplerResetLoop] using hi)]
  have h₀ : P.getD e .reject = .bltz 20 (e+2) := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+8) := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .store 18 5 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .store 19 5 := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .add 18 18 7 := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .add 19 19 7 := lookup 5 (by decide)
  have h₆ : P.getD (e+6) .reject = .add 20 20 7 := lookup 6 (by decide)
  have h₇ : P.getD (e+7) .reject = .bltz 8 e := lookup 7 (by decide)
  change ∃ result, EndStatement.exec P _ e m = EndStatement.exec P t (e+8) result ∧ _
  clear_value P
  induction count generalizing m left right with
  | zero =>
    refine ⟨m, ?_, by simp, fun _ _ _ _ _ _ => rfl⟩
    have hz : m 20 = 0 := by simpa using mn
    have hn : ¬ (m 20).toInt < 0 := by rw [hz]; simp
    change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+8) m
    simp only [EndStatement.exec, h₀, h₁, hn, hjump, ite_false, ite_true]
  | succ count ih =>
    have mla : (m 18).toInt = left := by
      rw [ml, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have mra : (m 19).toInt = right := by
      rw [mr, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hn : (m 20).toInt < 0 := by
      rw [mn, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    let next : ℤ → BitVec w := fun z =>
      if z = 20 then BitVec.ofInt w (-(count : ℤ))
      else if z = 19 then BitVec.ofInt w (right+1)
      else if z = 18 then BitVec.ofInt w (left+1)
      else if z = right then 0 else if z = left then 0 else m z
    have hstep (fuel : ℕ) : EndStatement.exec P (fuel+7) e m =
        EndStatement.exec P fuel e next := by
      have hm : (BitVec.ofInt w left).toInt = left := ml ▸ mla
      have hp : (BitVec.ofInt w right).toInt = right := mr ▸ mra
      have hneg : (BitVec.ofInt w (-(↑(count+1) : ℤ))).toInt < 0 := mn ▸ hn
      have hcount : -(↑(count+1) : ℤ)+1 = -(count : ℤ) := by simp <;> omega
      simp only [EndStatement.exec, h₀, h₂, h₃, h₄, h₅, h₆, h₇, hn, hneg, hcount, ite_true, ite_false,
        Int.reduceEq, ml, mr, hm, hp, hzero, hone, mn, hjump, next, ← BitVec.ofInt_add,
        show (5 : ℤ) ≠ left by omega, show (5 : ℤ) ≠ right by omega,
        show (7 : ℤ) ≠ left by omega, show (7 : ℤ) ≠ right by omega,
        show (8 : ℤ) ≠ left by omega, show (8 : ℤ) ≠ right by omega,
        show (18 : ℤ) ≠ left by omega, show (18 : ℤ) ≠ right by omega,
        show (19 : ℤ) ≠ left by omega, show (19 : ℤ) ≠ right by omega,
        show (20 : ℤ) ≠ left by omega, show (20 : ℤ) ≠ right by omega]
    have nextOutside (z : ℤ) (h18 : z ≠ 18) (h19 : z ≠ 19) (h20 : z ≠ 20)
        (hl' : z ≠ left) (hr' : z ≠ right) : next z = m z := by
      simp [next, h18, h19, h20, hl', hr']
    have hsep' : left+1+count ≤ right+1 ∨ right+1+count ≤ left+1 := by
      rcases hsep with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨result, hrun, hcleared, hframe⟩ :=
      ih next (left+1) (right+1) (by omega) (by omega) (by omega) (by omega) hsep'
        (by simp [next]) (by simp [next]) (by simp [next])
        ((nextOutside 5 (by decide) (by decide) (by decide) (by omega) (by omega)).trans hzero)
        ((nextOutside 7 (by decide) (by decide) (by decide) (by omega) (by omega)).trans hone)
        (by rw [nextOutside 8 (by decide) (by decide) (by decide) (by omega) (by omega)]; exact hjump)
    refine ⟨result, ?_, ?_, ?_⟩
    · have htime : t+(7*(count+1)+2) = (t+(7*count+2))+7 := by omega
      exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans
        ((hstep _).trans hrun)
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        have hx : left < right+1 ∨ right+1+count ≤ left := by omega
        have hy : right < left+1 ∨ left+1+count ≤ right := by omega
        constructor
        · rw [hframe left (by omega) (by omega) (by omega) (Or.inl (by omega)) hx]
          simp [next, show left ≠ 18 by omega, show left ≠ 19 by omega, show left ≠ 20 by omega]
        · rw [hframe right (by omega) (by omega) (by omega) hy (Or.inl (by omega))]
          simp [next, show right ≠ 18 by omega, show right ≠ 19 by omega, show right ≠ 20 by omega]
      | succ j =>
        have h := hcleared j (by omega)
        simpa [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using h
    · intro z h18 h19 h20 hleft hright
      exact (hframe z h18 h19 h20 (by omega) (by omega)).trans
        (nextOutside z h18 h19 h20 (by omega) (by omega))

/-- Set up the two reset pointers from the sampler's persistent branch
homes and negative digit width. -/
def samplerResetSetup : List EndStatement.Instr :=
  [.add 18 21 5, .add 19 25 5, .add 20 23 5]

def samplerResetReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 23 else if z = 19 then m 25 else if z = 18 then m 21 else m z

theorem samplerResetSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hzero : m 5 = 0) (t : ℕ) :
    let P := before ++ samplerResetSetup ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+3) (samplerResetReady m) := by
  let P := before ++ samplerResetSetup ++ after
  have h₀ : P.getD before.length .reject = .add 18 21 5 := by simp [P, samplerResetSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 19 25 5 := by simp [P, samplerResetSetup]
  have h₂ : P.getD (before.length+2) .reject = .add 20 23 5 := by simp [P, samplerResetSetup]
  change EndStatement.exec P (t+3) before.length m = _
  have hz (u : BitVec w) : u + 0 = u := by simp
  simp only [EndStatement.exec, h₀, h₁, h₂, Int.reduceEq, ite_false, hzero, hz]
  rfl

def samplerResetBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerResetSetup ++ samplerResetLoop (entry+3)

theorem samplerResetBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (count t : ℕ)
    (hw : 0 < w) (hl : 21 ≤ left) (hr : 21 ≤ right)
    (hle : left+count < (2 : ℤ)^(w-1)) (hre : right+count < (2 : ℤ)^(w-1))
    (hsep : left+count ≤ right ∨ right+count ≤ left)
    (ml : m 21 = BitVec.ofInt w left) (mr : m 25 = BitVec.ofInt w right)
    (mn : m 23 = BitVec.ofInt w (-(count : ℤ)))
    (hzero : m 5 = 0) (hone : m 7 = BitVec.ofInt w 1) (hjump : (m 8).toInt < 0) :
    let P := before ++ samplerResetBlock before.length ++ after
    ∃ result, EndStatement.exec P (t+(7*count+5)) before.length m =
      EndStatement.exec P t (before.length+11) result ∧
      (∀ j < count, result (left+j) = 0 ∧ result (right+j) = 0) ∧
      (∀ z, z ≠ 18 → z ≠ 19 → z ≠ 20 →
        (z < left ∨ left+count ≤ z) → (z < right ∨ right+count ≤ z) → result z = m z) := by
  let pre := before ++ samplerResetSetup
  let P := pre ++ samplerResetLoop pre.length ++ after
  have hpre : pre.length = before.length+3 := by simp [pre, samplerResetSetup]
  have hprogram : before ++ samplerResetBlock before.length ++ after = P := by
    simp only [P, samplerResetBlock, hpre, pre, List.append_assoc]
  obtain ⟨result, hrun, hcleared, hframe⟩ := samplerResetLoop_continue pre after
    (samplerResetReady m) left right count t hw hl hr hle hre hsep
    (by simpa [samplerResetReady] using ml) (by simpa [samplerResetReady] using mr)
    (by simpa [samplerResetReady] using mn) (by simpa [samplerResetReady] using hzero)
    (by simpa [samplerResetReady] using hone) (by simpa [samplerResetReady] using hjump)
  have hs : EndStatement.exec P ((t+(7*count+2))+3) before.length m =
      EndStatement.exec P (t+(7*count+2)) pre.length (samplerResetReady m) := by
    simpa only [P, pre, hpre, List.append_assoc] using
      samplerResetSetup_continue before (samplerResetLoop pre.length ++ after) m hzero (t+(7*count+2))
  dsimp only
  rw [hprogram]
  refine ⟨result, ?_, hcleared, ?_⟩
  · rw [show t+(7*count+5) = (t+(7*count+2))+3 by omega]
    exact hs.trans (by simpa only [P, hpre, Nat.add_assoc] using hrun)
  · intro z h18 h19 h20 hz hz'
    exact (hframe z h18 h19 h20 hz hz').trans (by simp [samplerResetReady, h18, h19, h20])

end APSPResearch

end

/-! ### merged from `SamplerDecision` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Restore comparison constants even if the traversal took the empty
path or skipped its final take addition. -/
def samplerDecisionCompare (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  [.sub 5 5 5, .one 7] ++ samplerCompareBlock (entry+2) skipTarget takeTarget

def samplerDecisionCompareReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 7 then 1 else if z = 5 then 0 else m z

theorem samplerDecisionCompareInit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) :
    let P := before ++ [.sub 5 5 5, .one 7] ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) (samplerDecisionCompareReady m) := by
  dsimp only
  let P := before ++ [.sub 5 5 5, .one 7] ++ after
  have h₀ : P.getD before.length .reject = .sub 5 5 5 := by simp [P]
  have h₁ : P.getD (before.length+1) .reject = .one 7 := by simp [P]
  have hsub (u : BitVec w) : u-u = 0 := by simp
  change EndStatement.exec P (t+2) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, hsub]
  rfl

private theorem samplerDecision_readReverse {w : ℕ} (m : ℤ → BitVec w) (base : ℤ)
    (digits : List ℕ)
    (hread : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    ∀ j (hj : j < digits.reverse.length),
      m (base+digits.reverse.length-1-j) = BitVec.ofInt w digits.reverse[j] := by
  intro j hj
  have hj' : j < digits.length := by simpa using hj
  have hi : digits.length - 1 - j < digits.length := by omega
  rw [List.getElem_reverse, List.length_reverse]
  simpa only [show base + (↑(digits.length-1-j) : ℤ) = base+digits.length-1-j by omega] using
    hread (digits.length-1-j) hi

private theorem samplerDecision_zeroValue (radix n : ℕ) :
    radixDigitsValue radix (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, radixDigitsValue, ih]

/-- One candidate decision resets the two branch accumulators, traverses
all event records, and branches by the numerical comparison of the sums. -/
def samplerDecisionBlock (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerResetBlock entry ++ samplerEventTraversal (entry+11) ++
    samplerDecisionCompare (entry+151) skipTarget takeTarget

private theorem samplerDecision_resetLength (entry : ℕ) : (samplerResetBlock entry).length = 11 := by
  simp [samplerResetBlock, samplerResetSetup, samplerResetLoop]

/-- Starting from initialized caches and records, the RAM chooses the
same skip/take branch as the exact sum comparison. Cache updates and
the two branch sums are retained for the continuation. -/
theorem samplerDecisionBlock_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t skipTarget takeTarget : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (m : ℤ → BitVec w) (record : ℤ)
    (events : List (SamplerCacheEvent C))
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ) ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧ event.take c ≤ 2 ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1)
    (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (hFitX : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).skip).sum
        < (2^layout.depth)^layout.width)
    (hFitY : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum
        < (2^layout.depth)^layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let P := before ++ samplerDecisionBlock before.length skipTarget takeTarget ++ after
    let cost := (7*layout.width+5) +
      (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let target := if skipSum ≤ takeSum then skipTarget else takeTarget
    ∃ (result : ℤ → BitVec w) (outX outY : List ℕ),
      (∀ output, EndStatement.exec P t target result = some output →
        EndStatement.exec P (t+cost) before.length m = some output) ∧
      outX.length = layout.width ∧ outY.length = layout.width ∧
      radixDigitsValue (2^layout.depth) outX = skipSum ∧
      radixDigitsValue (2^layout.depth) outY = takeSum ∧
      (∀ j (hj : j < outX.length), result (layout.left+j) = BitVec.ofInt w outX[j]) ∧
      (∀ j (hj : j < outY.length), result (layout.right+j) = BitVec.ofInt w outY[j]) ∧
      (∃ quotients, List.Forall₂ (fun event digits =>
        event.read result digits ∧ digits.length = layout.width ∧
        (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
          samplerErasedMass remaining c denominator rate cap bound event) events quotients) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → result z = m z) := by
  let pc := before.length
  let pre := before ++ samplerResetBlock pc
  let cmpPre := pre ++ samplerEventTraversal pre.length
  let cmpInit := cmpPre ++ [.sub 5 5 5, .one 7]
  let cmp := samplerDecisionCompare cmpPre.length skipTarget takeTarget
  let P := cmpPre ++ cmp ++ after
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let cmpCost := 11*layout.width+9
  let traversalCost := ((events.map charge).map SamplerTraversalCharge.fuel).sum+2
  let zeroes := List.replicate layout.width 0
  let radix := (2 : ℕ)^layout.depth
  have hzLen : zeroes.length = layout.width := List.length_replicate
  have hzVal : radixDigitsValue (2^layout.depth) zeroes = 0 := samplerDecision_zeroValue _ _
  have hpre : pre.length = pc+11 := by simp [pre, pc, samplerDecision_resetLength]
  have hcmpPre : cmpPre.length = pc+151 := by
    simp [cmpPre, hpre, samplerEventTraversal_length]
  have hcmpInit : cmpInit.length = cmpPre.length+2 := by simp [cmpInit]
  have hprogram : before ++ samplerDecisionBlock pc skipTarget takeTarget ++ after = P := by
    unfold P cmp
    rw [hcmpPre]
    unfold cmpPre
    rw [hpre]
    simp only [samplerDecisionBlock, pre, List.append_assoc]
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  have hLeftBound : layout.left+layout.width < (2 : ℤ)^(w-1) := by omega
  have hRightBound : layout.right+layout.width < (2 : ℤ)^(w-1) := by omega
  obtain ⟨cleared, hresetRun, hcleared, hresetFrame⟩ :=
    samplerResetBlock_continue before (samplerEventTraversal pre.length ++ cmp ++ after) m
      layout.left layout.right layout.width (t+cmpCost+traversalCost)
      (by omega) (by omega) (by omega) hLeftBound hRightBound (Or.inl hRight)
      mLeft mRight mWidth hZero hOne hJump
  have hcleanReg (z : ℤ) (hz : z < 18 ∨ 21 ≤ z) (hz' : z ≤ 28) : cleared z = m z :=
    hresetFrame z (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcleanRecords : samplerCacheRecords denominator rate c cleared record events := by
    apply samplerCacheRecords_mono denominator rate c m cleared record events hRecords
    · intro z hz hz'
      apply hresetFrame <;> omega
    · intro event he z hz hz'
      have hb := hCacheAfter event he
      apply hresetFrame <;> omega
  have hdigit (d : ℕ) (hd : d ∈ zeroes) : d < radix := by
    have hzero : d = 0 := (List.mem_replicate.mp hd).2
    rw [hzero]
    exact Nat.pow_pos (by decide)
  have hx (j : ℕ) (hj : j < zeroes.length) :
      cleared (layout.left+j) = BitVec.ofInt w zeroes[j] := by
    have hh := (hcleared j (by simpa [hzLen] using hj)).1
    simpa [zeroes] using hh
  have hy (j : ℕ) (hj : j < zeroes.length) :
      cleared (layout.right+j) = BitVec.ofInt w zeroes[j] := by
    have hh := (hcleared j (by simpa [hzLen] using hj)).2
    simpa [zeroes] using hh
  obtain ⟨summed, outX, outY, htrace, houtX, houtY, hNormX, hNormY, hReadX, hReadY,
    ⟨quotients,hQuot⟩, hsumFrame⟩ :=
    samplerTraversalCertify pre (cmp ++ after) layout denominator rate cap bound bits (t+cmpCost)
      remaining c hc cleared record zeroes zeroes events hRate hDen hw hWidth hDepth hNum
      hRecord hRecordEnd hGeom hCacheAfter hData hcleanRecords hzLen hzLen hdigit hdigit hx hy
      (by rwa [hcleanReg 8 (by decide) (by decide)])
      ((hcleanReg 14 (by decide) (by decide)).trans mDepth)
      ((hcleanReg 15 (by decide) (by decide)).trans mTable)
      ((hcleanReg 24 (by decide) (by decide)).trans mRadix)
      ((hcleanReg 21 (by decide) (by decide)).trans mLeft)
      ((hcleanReg 25 (by decide) (by decide)).trans mRight)
      ((hcleanReg 23 (by decide) (by decide)).trans mWidth)
      ((hcleanReg 27 (by decide) (by decide)).trans mCursor)
      ((hcleanReg 28 (by decide) (by decide)).trans mCount)
      (by simpa only [hzVal, zero_add] using hFitX) (by simpa only [hzVal, zero_add] using hFitY)
  have htraverse := samplerEventTraversal_continue pre (cmp ++ after)
    ⟨cleared, radixDigitsValue radix zeroes, radixDigitsValue radix zeroes⟩
    ⟨summed, radixDigitsValue radix outX, radixDigitsValue radix outY⟩
    (events.map charge) (t+cmpCost) (by omega) (by simpa) (by
      simpa using (hcleanReg 28 (by decide) (by decide)).trans mCount)
    (by simpa [hcleanReg 8 (by decide) (by decide)] using hJump) htrace
  dsimp only at htraverse
  obtain ⟨htraverseRun, hValueX, hValueY⟩ := htraverse
  have hzVal' : radixDigitsValue radix zeroes = 0 := hzVal
  simp only [hzVal', zero_add, List.map_map, Function.comp_def] at hValueX hValueY
  have hsumReg (z : ℤ) (hz : z = 8 ∨ z = 21 ∨ z = 23 ∨ z = 25) : summed z = m z := by
    refine (hsumFrame z (by omega) (by omega) (by omega) (by omega) ?_).trans
      (hcleanReg z (by omega) (by omega))
    intro event he
    have hb := hCacheAfter event he
    omega
  let ready := samplerDecisionCompareReady summed
  have hcompareFrame (z : ℤ) (h7 : z ≠ 7) (h5 : z ≠ 5) : ready z = summed z := by
    simp [ready, samplerDecisionCompareReady, h7, h5]
  have hRadixFit : (radix : ℤ) ≤ (2 : ℤ)^(w-1) := by
    have hp : (0 : ℤ) ≤ (radix : ℤ) := Int.natCast_nonneg _
    change 2 * (radix : ℤ) ≤ _ at hWidth
    omega
  obtain ⟨result, steps, hcmpCost, hcmpRun, hcmpFrame⟩ :=
    samplerCompareBlock_continue cmpInit after ready skipTarget takeTarget layout.left layout.right
      radix t outX.reverse outY.reverse (by omega) (by positivity) hRadixFit
      (by simp [houtX, houtY]) (by simpa using hNormX) (by simpa using hNormY)
      (by omega) (by omega) (by simpa [houtX] using hLeftBound.le) (by simpa [houtY] using hRightBound.le)
      ((hcompareFrame 21 (by decide) (by decide)).trans ((hsumReg 21 (by decide)).trans mLeft))
      ((hcompareFrame 25 (by decide) (by decide)).trans ((hsumReg 25 (by decide)).trans mRight))
      (by simpa only [List.length_reverse, houtX] using
        (hcompareFrame 23 (by decide) (by decide)).trans ((hsumReg 23 (by decide)).trans mWidth))
      (by simp [ready, samplerDecisionCompareReady]) (by simp [ready, samplerDecisionCompareReady])
      (by simpa only [hcompareFrame 8 (by decide) (by decide), hsumReg 8 (by decide)] using hJump)
      (samplerDecision_readReverse ready _ outX (fun j hj =>
        (hcompareFrame _ (by omega) (by omega)).trans (hReadX j hj)))
      (samplerDecision_readReverse ready _ outY (fun j hj =>
        (hcompareFrame _ (by omega) (by omega)).trans (hReadY j hj)))
  have hcmpProgram : cmpInit ++ samplerCompareBlock cmpInit.length skipTarget takeTarget ++ after = P := by
    rw [hcmpInit]
    simp only [P, cmpInit, cmp, samplerDecisionCompare, List.append_assoc]
  dsimp only at hcmpRun ⊢
  rw [hcmpProgram] at hcmpRun
  simp only [List.reverse_reverse, hValueX, hValueY] at hcmpRun
  have hmFrameAll (z : ℤ) (hz : z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) :
      result z = summed z :=
    (hcmpFrame z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hcompareFrame z (by omega) (by omega))
  have hmFrame (z : ℤ) (hz : 29 ≤ z) : result z = summed z := hmFrameAll z (by omega)
  rw [hprogram]
  refine ⟨result, outX, outY, ?_, houtX, houtY, hValueX, hValueY, ?_, ?_, ⟨quotients, ?_⟩, ?_⟩
  · intro output hout
    have hdone := hcmpRun.trans hout
    have hcmpSetup := samplerDecisionCompareInit_continue cmpPre
      (samplerCompareBlock cmpInit.length skipTarget takeTarget ++ after) summed (t+steps)
    dsimp only at hcmpSetup
    rw [← List.append_assoc, hcmpProgram, ← hcmpInit] at hcmpSetup
    have hcmpExec : EndStatement.exec P (t+steps+2) cmpPre.length summed = some output :=
      hcmpSetup.trans hdone
    have hcmpExec' := samplerExec_mono _ (extra := cmpCost-(steps+2)) hcmpExec
    have hstepBound : steps+2 ≤ cmpCost := by
      simp only [List.length_reverse, houtX] at hcmpCost
      dsimp [cmpCost]
      omega
    have heq : t+steps+2+(cmpCost-(steps+2)) = t+cmpCost := by omega
    rw [heq] at hcmpExec'
    have htraverseExec := htraverseRun output (by
      have hcmpOffset : cmpPre.length = pre.length+140 := by
        simp [cmpPre, samplerEventTraversal_length]
      rw [hcmpOffset] at hcmpExec'
      simpa only [P, cmpPre, List.append_assoc] using hcmpExec' )
    have htraverseExec' : EndStatement.exec P (t+cmpCost+traversalCost) pre.length cleared =
        some output := by
      simpa only [P, cmpPre, traversalCost, List.append_assoc, Nat.add_assoc] using htraverseExec
    have hresetProgram : before ++ samplerResetBlock before.length ++
        (samplerEventTraversal pre.length ++ cmp ++ after) = P := by
      simp only [P, cmpPre, pre, pc, List.append_assoc]
    rw [hresetProgram] at hresetRun
    rw [← hpre] at hresetRun
    have hrun := hresetRun.trans htraverseExec'
    have hbudget : t+cmpCost+traversalCost+(7*layout.width+5) =
        t+((7*layout.width+5)+traversalCost+cmpCost) := by omega
    rw [hbudget] at hrun
    exact hrun
  · intro j hj
    exact (hmFrame _ (by omega)).trans (hReadX j hj)
  · intro j hj
    exact (hmFrame _ (by omega)).trans (hReadY j hj)
  · have hTransport : ∀ es qs, (∀ event ∈ es, 29 ≤ event.base) →
        List.Forall₂ (fun event digits =>
          event.read summed digits ∧ digits.length = layout.width ∧
          (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
            samplerErasedMass remaining c denominator rate cap bound event) es qs →
        List.Forall₂ (fun event digits =>
          event.read result digits ∧ digits.length = layout.width ∧
          (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
            samplerErasedMass remaining c denominator rate cap bound event) es qs := by
      intro es qs hBases hall
      induction hall with
      | nil => exact .nil
      | @cons event digits es qs h _ ih =>
        obtain ⟨hRead, hLen, hNorm, hVal⟩ := h
        refine .cons ⟨?_, hLen, hNorm, hVal⟩ (ih (fun event he => hBases event (by simp [he])))
        intro j hj
        have := hBases event (by simp)
        exact (hmFrame _ (by omega)).trans (hRead j hj)
    exact hTransport events quotients (fun event he => by have := hCacheAfter event he; omega) hQuot

  · intro z hz hl hr ht hc
    exact (hmFrameAll z hz).trans ((hsumFrame z hz hl hr ht hc).trans
      (hresetFrame z (by omega) (by omega) (by omega) hl hr))

end APSPResearch

end

/-! ### merged from `SamplerInitialize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Multiply an array of little-endian radix digits by a single factor,
keeping the final carry separately. -/
def samplerRadixMultiply (radix factor : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], carry => ([], carry)
  | digit :: rest, carry =>
    let current := digit*factor+carry
    let tail := samplerRadixMultiply radix factor rest (current / radix)
    (current % radix :: tail.1, tail.2)

theorem samplerRadixMultiply_spec (radix factor : ℕ) (hr : 0 < radix)
    (digits : List ℕ) (carry : ℕ) (hc : carry < factor)
    (valid : ∀ digit ∈ digits, digit < radix) :
    let result := samplerRadixMultiply radix factor digits carry
    result.1.length = digits.length ∧ result.2 < factor ∧
      (∀ digit ∈ result.1, digit < radix) ∧
      radixDigitsValue radix result.1 + radix ^ digits.length * result.2 =
        radixDigitsValue radix digits * factor + carry := by
  induction digits generalizing carry with
  | nil => simp [samplerRadixMultiply, radixDigitsValue, hc]
  | cons digit rest ih =>
    let current := digit*factor+carry
    have hcur : current < factor * radix := by
      simpa [current, Nat.mul_comm, Nat.add_comm] using
        radixDivide_current_lt factor radix carry digit hc (valid digit List.mem_cons_self)
    have hnext : current / radix < factor := (Nat.div_lt_iff_lt_mul hr).2 hcur
    obtain ⟨hlen, hcarry, hwidth, hvalue⟩ := ih (current / radix) hnext
      (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    let tail := samplerRadixMultiply radix factor rest (current / radix)
    change (current % radix :: tail.1).length = (digit :: rest).length ∧ tail.2 < factor ∧ _
    refine ⟨by simpa [tail] using hlen, hcarry, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with hd | hd
      · rw [hd]
        exact Nat.mod_lt _ hr
      · exact hwidth d hd
    · change radixDigitsValue radix (current % radix :: tail.1) +
          radix ^ (digit :: rest).length * tail.2 =
          radixDigitsValue radix (digit :: rest) * factor + carry
      change radixDigitsValue radix tail.1 + radix ^ rest.length * tail.2 =
        radixDigitsValue radix rest * factor + current / radix at hvalue
      simp only [radixDigitsValue, List.length_cons, pow_succ]
      calc
        _ = current % radix + radix *
            (radixDigitsValue radix tail.1 + radix ^ rest.length * tail.2) := by ring
        _ = _ := by
          rw [hvalue]
          calc
            _ = (current % radix + radix * (current / radix)) +
                radix * radixDigitsValue radix rest * factor := by ring
            _ = _ := by rw [Nat.mod_add_div]; dsimp [current]; ring

/-- Multiplication fits the same fixed-width layout when the exact
product is smaller than its capacity. -/
theorem samplerRadixMultiply_exact (radix factor : ℕ) (hr : 0 < radix)
    (hd : 0 < factor) (digits : List ℕ) (valid : ∀ digit ∈ digits, digit < radix)
    (fits : radixDigitsValue radix digits * factor < radix ^ digits.length) :
    let result := samplerRadixMultiply radix factor digits 0
    result.1.length = digits.length ∧ result.2 = 0 ∧
      (∀ digit ∈ result.1, digit < radix) ∧
      radixDigitsValue radix result.1 = radixDigitsValue radix digits * factor := by
  let result := samplerRadixMultiply radix factor digits 0
  obtain ⟨hlen, _, hvalid, hval⟩ := samplerRadixMultiply_spec radix factor hr digits 0 hd valid
  change radixDigitsValue radix result.1 + radix ^ digits.length * result.2 =
    radixDigitsValue radix digits * factor + 0 at hval
  have hz : result.2 = 0 := by
    by_contra hne
    have hmul := Nat.mul_le_mul_left (radix ^ digits.length) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [Nat.mul_one] at hmul
    omega
  exact ⟨hlen, hz, hvalid, by simpa [hz] using hval⟩

/-- Fold positive word-sized factors into an existing radix array. -/
def samplerRadixProduct {C : Type*} (radix : ℕ) (factor : C → ℕ)
    (schedule : List C) (initial : List ℕ) : List ℕ :=
  schedule.foldl (fun digits c => (samplerRadixMultiply radix (factor c) digits 0).1) initial

theorem samplerRadixProduct_spec {C : Type*} (radix : ℕ) (hr : 0 < radix)
    (factor : C → ℕ) (schedule : List C) (initial : List ℕ)
    (hpositive : ∀ c ∈ schedule, 0 < factor c)
    (hvalid : ∀ digit ∈ initial, digit < radix)
    (hfit : radixDigitsValue radix initial * (schedule.map factor).prod < radix ^ initial.length) :
    let output := samplerRadixProduct radix factor schedule initial
    output.length = initial.length ∧ (∀ digit ∈ output, digit < radix) ∧
      radixDigitsValue radix output = radixDigitsValue radix initial * (schedule.map factor).prod := by
  induction schedule generalizing initial with
  | nil => simpa [samplerRadixProduct] using hvalid
  | cons c rest ih =>
    have hc := hpositive c List.mem_cons_self
    have hrest (x : C) (hx : x ∈ rest) := hpositive x (List.mem_cons_of_mem _ hx)
    have hpos : 0 < (rest.map factor).prod := by
      apply List.prod_pos
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hrest x hx
    have hfit' : radixDigitsValue radix initial * factor c * (rest.map factor).prod <
        radix ^ initial.length := by simpa [Nat.mul_assoc] using hfit
    have hone : radixDigitsValue radix initial * factor c * 1 ≤
        radixDigitsValue radix initial * factor c * (rest.map factor).prod :=
      Nat.mul_le_mul_left _ hpos
    rw [Nat.mul_one] at hone
    let next := (samplerRadixMultiply radix (factor c) initial 0).1
    obtain ⟨hlen, _, hwidth, hvalue⟩ :=
      samplerRadixMultiply_exact radix (factor c) hr hc initial hvalid (hone.trans_lt hfit')
    change next.length = initial.length at hlen
    change radixDigitsValue radix next = radixDigitsValue radix initial * factor c at hvalue
    have hfitNext : radixDigitsValue radix next * (rest.map factor).prod < radix ^ next.length := by
      rw [hvalue, hlen]
      exact hfit'
    obtain ⟨hout, hdigits, hterm⟩ := ih next hrest hwidth hfitNext
    change (samplerRadixProduct radix factor rest next).length = initial.length ∧
      (∀ digit ∈ samplerRadixProduct radix factor rest next, digit < radix) ∧ _
    refine ⟨hout.trans hlen, hdigits, ?_⟩
    change radixDigitsValue radix (samplerRadixProduct radix factor rest next) = _
    rw [hterm, hvalue]
    simp [Nat.mul_assoc]

/-- Initialize one event's cache using the Bernoulli factors in schedule
order, in the same radix layout as the RAM update routines. -/
theorem samplerRadixInitialize_correct {C : Type*} [DecidableEq C]
    (radix denominator takeRate cap bound weight : ℕ) (schedule : List C)
    (take : C → ℕ) (digits : List ℕ) (unique : schedule.Nodup) (hr : 0 < radix)
    (rate : takeRate < denominator) (valid : ∀ digit ∈ digits, digit < radix)
    (initial : radixDigitsValue radix digits = 2^(cap-bound)*weight)
    (fits : alignedSamplingIntegerTerm schedule.toFinset denominator takeRate cap bound weight take <
      radix ^ digits.length) :
    let output := samplerRadixProduct radix (fun c => denominator-takeRate+takeRate*take c) schedule digits
    output.length = digits.length ∧ (∀ digit ∈ output, digit < radix) ∧
      radixDigitsValue radix output =
        alignedSamplingIntegerTerm schedule.toFinset denominator takeRate cap bound weight take := by
  have heq : alignedSamplingIntegerTerm schedule.toFinset denominator takeRate cap bound weight take =
      radixDigitsValue radix digits * (schedule.map (fun c => denominator-takeRate+takeRate*take c)).prod := by
    rw [alignedSamplingIntegerTerm, initial, List.prod_toFinset _ unique]
  rw [heq] at fits
  rw [heq]
  exact samplerRadixProduct_spec radix hr _ schedule digits
    (fun _ _ => Nat.add_pos_left (Nat.sub_pos_of_lt rate) _) valid fits

/-- The multiply-add feeder is the same one used by division, with
the carry already in register 1. Here the machine divider divides by
the radix, so register 0 holds the next carry and register 1 its digit. -/
theorem samplerWordMultiplyDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (radix factor digit carry n t : ℕ)
    (hw : 0 < w) (hd : digit < radix) (hcarr : carry < factor)
    (hfactor : factor ≤ 2^n) (hword : radix*factor ≤ 2^(w-1))
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w carry)
    (hdv : m 2 = BitVec.ofInt w radix) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable radix n, (x : ℤ) < (2 : ℤ)^(w-1))
    (mf : m 10 = BitVec.ofInt w factor) (md : m 11 = BitVec.ofInt w digit) :
    let pre := before ++ radixWordDividend
    let P := pre ++ wordDivisionUnsigned pre.length ++ after
    let current := digit*factor+carry
    ∃ result, EndStatement.exec P (t+(16*n+8)) before.length m =
      EndStatement.exec P t (before.length+24) result ∧
      result 0 = BitVec.ofInt w (current / radix : ℕ) ∧
      result 1 = BitVec.ofInt w (current % radix : ℕ) ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 12 → (z < table ∨ table+n ≤ z) → result z = m z) := by
  obtain ⟨result, hexec, hcarry, hdigit, h4, h5, hframe⟩ :=
    radixWordDivideDigit_continue before after m table radix factor carry digit n t
      hw hcarr hd hfactor (by simpa [Nat.mul_comm] using hword)
      hq hr hdv hs h₁ h₀ hc hp hj hn ha ha' hfit mf md
  refine ⟨result, hexec, ?_, ?_, h4, h5, hframe⟩
  · simpa only [Nat.add_comm, Nat.mul_comm] using hcarry
  · simpa only [Nat.add_comm, Nat.mul_comm] using hdigit

/-- Prepare for one cache multiplication digit. Register 0 contains
the carry, 22 points to the digit, and 24 stores the radix. -/
def samplerMultiplyLoad : List EndStatement.Instr :=
  [.add 1 0 5, .sub 0 5 5, .add 2 24 5, .add 3 14 5,
    .add 6 14 5, .add 7 15 5, .load 11 22]

def samplerMultiplyReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 11 then m (m 22).toInt else
  if z = 7 then m 15 else if z = 6 ∨ z = 3 then m 14 else
  if z = 2 then m 24 else if z = 0 then 0 else if z = 1 then m 0 else m z

theorem samplerMultiplyLoad_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (hz : m 5 = 0) (haddr : 29 ≤ (m 22).toInt) :
    let P := before ++ samplerMultiplyLoad ++ after
    EndStatement.exec P (t+7) before.length m =
      EndStatement.exec P t (before.length+7) (samplerMultiplyReady m) := by
  let P := before ++ samplerMultiplyLoad ++ after
  have h₀ : P.getD before.length .reject = .add 1 0 5 := by simp [P, samplerMultiplyLoad]
  have h₁ : P.getD (before.length+1) .reject = .sub 0 5 5 := by simp [P, samplerMultiplyLoad]
  have h₂ : P.getD (before.length+2) .reject = .add 2 24 5 := by simp [P, samplerMultiplyLoad]
  have h₃ : P.getD (before.length+3) .reject = .add 3 14 5 := by simp [P, samplerMultiplyLoad]
  have h₄ : P.getD (before.length+4) .reject = .add 6 14 5 := by simp [P, samplerMultiplyLoad]
  have h₅ : P.getD (before.length+5) .reject = .add 7 15 5 := by simp [P, samplerMultiplyLoad]
  have h₆ : P.getD (before.length+6) .reject = .load 11 22 := by simp [P, samplerMultiplyLoad]
  change EndStatement.exec P (t+7) before.length m = _
  have hadd (x : BitVec w) : x + 0 = x := by simp
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, h₆, Int.reduceEq, ite_false, ite_true,
    hz, hadd, BitVec.sub_self, show (m 22).toInt ≠ 0 by omega, show (m 22).toInt ≠ 1 by omega,
    show (m 22).toInt ≠ 2 by omega, show (m 22).toInt ≠ 3 by omega,
    show (m 22).toInt ≠ 6 by omega, show (m 22).toInt ≠ 7 by omega]
  change EndStatement.exec P t (before.length+7) _ =
    EndStatement.exec P t (before.length+7) (samplerMultiplyReady m)
  congr 1
  funext z
  by_cases h6 : z = 6 <;> by_cases h3 : z = 3 <;> simp_all [samplerMultiplyReady]

/-- Write the digit returned in register 1 and advance the cache cursor.
The next multiplication carry remains in register 0. -/
def samplerMultiplyStore : List EndStatement.Instr := [.store 22 1, .add 22 22 4]

theorem samplerMultiplyStore_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (address : ℤ)
    (hsource : (m 22).toInt = address) (haddr : 29 ≤ address)
    (hone : m 4 = BitVec.ofInt w 1) :
    let P := before ++ samplerMultiplyStore ++ after
    let result : ℤ → BitVec w := fun z =>
      if z = 22 then BitVec.ofInt w (address+1)
      else if z = address then m 1 else m z
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) result := by
  let P := before ++ samplerMultiplyStore ++ after
  have h₀ : P.getD before.length .reject = .store 22 1 := by simp [P, samplerMultiplyStore]
  have h₁ : P.getD (before.length+1) .reject = .add 22 22 4 := by simp [P, samplerMultiplyStore]
  have hp : m 22 = BitVec.ofInt w address := by rw [← hsource, BitVec.ofInt_toInt]
  have hround : (BitVec.ofInt w address).toInt = address := hp ▸ hsource
  change EndStatement.exec P (t+2) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, hround, show (22 : ℤ) ≠ address by omega,
    show (4 : ℤ) ≠ address by omega, ite_false, hone, hp, ← BitVec.ofInt_add]
  rfl

/-- Perform an in-place multiplication step on the cache slot. -/
def samplerMultiplyAtPointer (entry : ℕ) : List EndStatement.Instr :=
  samplerMultiplyLoad ++ radixWordDividend ++ wordDivisionUnsigned (entry+9) ++ samplerMultiplyStore

theorem samplerMultiplyAtPointer_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table address : ℤ) (radix factor digit carry n t : ℕ)
    (hw : 0 < w) (hd : digit < radix) (hcarr : carry < factor)
    (hfactor : factor ≤ 2^n) (hword : radix*factor ≤ 2^(w-1))
    (haddr : 29 ≤ address) (ha : 28 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable radix n, (x : ℤ) < (2 : ℤ)^(w-1))
    (hzero : m 5 = 0) (hone : m 4 = BitVec.ofInt w 1) (hjump : (m 8).toInt < 0)
    (hcarry : m 0 = BitVec.ofInt w carry) (mfactor : m 10 = BitVec.ofInt w factor)
    (mdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (mpointer : m 15 = BitVec.ofInt w (table+n-1))
    (mcursor : (m 22).toInt = address) (mradix : m 24 = BitVec.ofInt w radix)
    (minput : m address = BitVec.ofInt w digit) :
    let P := before ++ samplerMultiplyAtPointer before.length ++ after
    let current := digit*factor+carry
    ∃ result, EndStatement.exec P (t+(16*n+17)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧
      result 0 = BitVec.ofInt w (current / radix : ℕ) ∧
      result address = BitVec.ofInt w (current % radix : ℕ) ∧
      result 22 = BitVec.ofInt w (address+1) ∧
      result 4 = m 4 ∧ result 5 = m 5 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 22 → z ≠ address →
        (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ samplerMultiplyLoad
  let divPre := pre ++ radixWordDividend
  let mid := divPre ++ wordDivisionUnsigned divPre.length
  let P := mid ++ samplerMultiplyStore ++ after
  let ready := samplerMultiplyReady m
  have hpre : pre.length = before.length+7 := by simp [pre, samplerMultiplyLoad]
  have hdivPre : divPre.length = before.length+9 := by simp [divPre, hpre, radixWordDividend]
  have hmid : mid.length = before.length+31 := by
    simp [mid, hdivPre, wordDivisionUnsigned, wordDivisionBuildBlock,
      wordDivisionRewind, wordDivisionLoopBlock, Nat.add_assoc]
  have hprogram : before ++ samplerMultiplyAtPointer before.length ++ after = P := by
    simp [P, mid, divPre, pre, samplerMultiplyAtPointer, List.append_assoc,
      samplerMultiplyLoad, radixWordDividend]
  obtain ⟨split, hrun, hq, hr, h4, h5, hframe⟩ :=
    samplerWordMultiplyDigit_continue pre (samplerMultiplyStore ++ after)
      ready table radix factor digit carry n (t+2) hw hd hcarr hfactor hword
      (by simp [ready, samplerMultiplyReady]) (by simpa [ready, samplerMultiplyReady] using hcarry)
      (by simpa [ready, samplerMultiplyReady] using mradix)
      (by simpa [ready, samplerMultiplyReady] using mdepth)
      (by simpa [ready, samplerMultiplyReady] using hone)
      (by simpa [ready, samplerMultiplyReady] using hzero)
      (by simpa [ready, samplerMultiplyReady] using mdepth)
      (by simpa [ready, samplerMultiplyReady] using mpointer)
      (by simpa [ready, samplerMultiplyReady] using hjump) hn (by omega) ha' hfit
      (by simpa [ready, samplerMultiplyReady] using mfactor)
      (by simpa [ready, samplerMultiplyReady, mcursor] using minput)
  have hfirst : EndStatement.exec P (t+(16*n+17)) before.length m =
      EndStatement.exec P (t+2) mid.length split := by
    let fuel := t+2+(16*n+8)
    have hload : EndStatement.exec P (fuel+7) before.length m =
        EndStatement.exec P fuel pre.length ready := by
      simpa only [P, mid, divPre, pre, hpre, ready, List.append_assoc] using
        samplerMultiplyLoad_continue before (radixWordDividend ++ wordDivisionUnsigned divPre.length ++
          samplerMultiplyStore ++ after) m fuel hzero (mcursor.symm ▸ haddr)
    have htime : t+(16*n+17) = fuel+7 := by dsimp [fuel]; omega
    rw [htime, hload, hmid]
    simpa only [P, mid, divPre, hpre, fuel, Nat.add_assoc, List.append_assoc] using hrun
  have hcursor : (split 22).toInt = address := by
    rw [hframe 22 (by decide) (by decide) (Or.inl (by omega))]
    simpa [ready, samplerMultiplyReady] using mcursor
  have hconst : split 4 = m 4 := h4.trans (by simp [ready, samplerMultiplyReady])
  have hzero' : split 5 = m 5 := h5.trans (by simp [ready, samplerMultiplyReady])
  have hstore := samplerMultiplyStore_continue mid after split t address hcursor haddr
    (hconst.trans hone)
  let result : ℤ → BitVec w := fun z =>
    if z = 22 then BitVec.ofInt w (address+1) else if z = address then split 1 else split z
  dsimp only
  rw [hprogram]
  refine ⟨result, ?_, ?_, ?_, by simp [result], ?_, ?_, ?_⟩
  · exact hfirst.trans (by simpa [hmid, P, result, Nat.add_assoc] using hstore)
  · simpa [result, show (0 : ℤ) ≠ address by omega] using hq
  · simpa [result, show address ≠ 22 by omega] using hr
  · simpa [result, show (4 : ℤ) ≠ address by omega] using hconst
  · simpa [result, show (5 : ℤ) ≠ address by omega] using hzero'
  · intro z hz h11 h12 h22 haddr' hout
    exact (by
      rw [show result z = split z by simp [result, h22, haddr']]
      exact (hframe z hz h12 hout).trans (by
        simp [ready, samplerMultiplyReady, h11, show z ≠ 7 by omega,
          show z ≠ 6 by omega, show z ≠ 3 by omega, show z ≠ 2 by omega,
          show z ≠ 0 by omega, show z ≠ 1 by omega]))

/-- Registers that are held throughout a cache multiplication pass. -/
structure SamplerMultiplyRegisters {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (radix factor n : ℕ) : Prop where
  one : m 4 = BitVec.ofInt w 1
  zero : m 5 = 0
  jump : (m 8).toInt < 0
  multiplier : m 10 = BitVec.ofInt w factor
  depth : m 14 = BitVec.ofInt w (-(n : ℤ))
  pointer : m 15 = BitVec.ofInt w (table+n-1)
  base : m 24 = BitVec.ofInt w radix

/-- The fixed-size low-to-high multiplication loop uses register 29
as a negative digit count and register 22 as the cache cursor. -/
def samplerMultiplyLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 29 (entry+2), .bltz 8 (entry+37)] ++ samplerMultiplyAtPointer (entry+2) ++
    [.add 29 29 4, .bltz 8 entry]

theorem samplerMultiplyAtPointer_length (entry : ℕ) :
    (samplerMultiplyAtPointer entry).length = 33 := by
  simp [samplerMultiplyAtPointer, samplerMultiplyLoad, radixWordDividend, wordDivisionUnsigned,
    wordDivisionBuildBlock, wordDivisionRewind, wordDivisionLoopBlock, samplerMultiplyStore]

set_option maxHeartbeats 800000 in
/-- Full fixed-width cache multiplication, with an explicit carry and
frame for the subsequent Bernoulli factor. -/
theorem samplerMultiplyLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table base : ℤ) (radix factor n t carry : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hr : 0 < radix) (hcarry : carry < factor)
    (hfactor : factor ≤ 2^n) (hword : radix*factor ≤ 2^(w-1))
    (ha : 29 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable radix n, (x : ℤ) < (2 : ℤ)^(w-1))
    (hbase : 30 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+n ≤ base)
    (hreg : SamplerMultiplyRegisters m table radix factor n)
    (hmcarry : m 0 = BitVec.ofInt w carry) (hptr : m 22 = BitVec.ofInt w base)
    (hcount : m 29 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < radix)
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerMultiplyLoop before.length ++ after
    let spec := samplerRadixMultiply radix factor digits carry
    ∃ result, EndStatement.exec P (t+((16*n+20)*digits.length+2)) before.length m =
      EndStatement.exec P t (before.length+37) result ∧
      result 0 = BitVec.ofInt w spec.2 ∧
      result 22 = BitVec.ofInt w (base+digits.length) ∧ result 29 = 0 ∧
      SamplerMultiplyRegisters result table radix factor n ∧
      (∀ j (hj : j < spec.1.length), result (base+j) = BitVec.ofInt w spec.1[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 22 → z ≠ 29 →
        (z < table ∨ table+n ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let e := before.length
  let head : List EndStatement.Instr := [.bltz 29 (e+2), .bltz 8 (e+37)]
  let pre := before ++ head
  let mid := pre ++ samplerMultiplyAtPointer (e+2)
  let tail := [.add 29 29 4, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, head, e]
  have hmid : mid.length = e+35 := by simp [mid, hpre, samplerMultiplyAtPointer_length]
  have hprogram : before ++ samplerMultiplyLoop before.length = mid ++ [.add 29 29 4, .bltz 8 e] := by
    simp [mid, pre, head, e, samplerMultiplyLoop, List.append_assoc]
  have hprog : before ++ samplerMultiplyLoop before.length ++ after = P := by
    rw [hprogram]
    simp [P, tail, List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 29 (e+2) := by
    rw [← hprog]
    simp [e, samplerMultiplyLoop, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+37) := by
    rw [← hprog]
    simp [e, samplerMultiplyLoop, List.append_assoc]
  have h₃₅ : P.getD mid.length .reject = .add 29 29 4 := by simp [P, tail]
  have h₃₆ : P.getD (mid.length+1) .reject = .bltz 8 e := by simp [P, tail]
  induction digits generalizing m base carry with
  | nil =>
    have hz : m 29 = 0 := by simpa using hcount
    have hstop : ¬ (m 29).toInt < 0 := by rw [hz]; simp
    refine ⟨m, ?_, hmcarry, by simpa using hptr, hz, hreg, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
    · rw [hprog]
      change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+37) m
      simp only [EndStatement.exec, h₀, h₁, hstop, hreg.jump, ite_false, ite_true]
    · intro j hj
      simp [samplerRadixMultiply] at hj
  | cons digit rest ih =>
    let current := digit*factor+carry
    let fuel := t+((16*n+20)*rest.length+2)
    have hd := hdigits digit List.mem_cons_self
    have hcross : current < factor*radix := by
      simpa [current, Nat.add_comm, Nat.mul_comm] using
        radixDivide_current_lt factor radix carry digit hcarry hd
    have hnextCarry : current / radix < factor := (Nat.div_lt_iff_lt_mul hr).2 hcross
    have hcnt : (m 29).toInt < 0 := by
      rw [hcount, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      simp <;> omega
    have hsrc : (m 22).toInt = base := by
      rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hin : m base = BitVec.ofInt w digit := by
      have h := harray 0 (by simp)
      rw [Nat.cast_zero, add_zero] at h
      exact h
    obtain ⟨written, hbody, hcarry', hwritten, hptr', hfour, hzero, hframe⟩ :=
      samplerMultiplyAtPointer_continue pre tail m table base radix factor digit carry n (fuel+2)
        hw hd hcarry hfactor hword (by omega) (by omega) ha' hn hfit hreg.zero hreg.one hreg.jump
        hmcarry hreg.multiplier hreg.depth hreg.pointer hsrc hreg.base hin
    have preserve (z : ℤ) (hz : 8 ≤ z) (hu : z ≤ 29) (h11 : z ≠ 11)
        (h12 : z ≠ 12) (h22 : z ≠ 22) : written z = m z :=
      hframe z (Or.inr hz) h11 h12 h22 (by omega) (Or.inl (by omega))
    have h8 := preserve 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h10 := preserve 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 := preserve 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h15 := preserve 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h24 := preserve 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h29 := preserve 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    let next : ℤ → BitVec w := fun z => if z = 29 then written 29 + written 4 else written z
    have hback : EndStatement.exec P (fuel+2) mid.length written = EndStatement.exec P fuel e next := by
      have hneg : (written 8).toInt < 0 := by rw [h8]; exact hreg.jump
      simp only [EndStatement.exec, h₃₅, h₃₆, Int.reduceEq, ite_false, ite_true, hneg, next]
    have hreg' : SamplerMultiplyRegisters next table radix factor n :=
      ⟨by simpa [next, hfour] using hreg.one, by simpa [next, hzero] using hreg.zero,
        by simpa [next, h8] using hreg.jump, by simpa [next, h10] using hreg.multiplier,
        by simpa [next, h14] using hreg.depth, by simpa [next, h15] using hreg.pointer,
        by simpa [next, h24] using hreg.base⟩
    have hcount' : next 29 = BitVec.ofInt w (-(rest.length : ℤ)) := by
      simp only [next, if_pos rfl, h29, hfour, hcount, hreg.one, ← BitVec.ofInt_add]
      congr 1
      simp
    have hsep' : base+1+(rest.length : ℤ) ≤ table ∨ table+n ≤ base+1 := by
      rcases hsep with h | h
      · left; simp at h; omega
      · right; omega
    have harray' (j : ℕ) (hj : j < rest.length) :
        next (base+1+j) = BitVec.ofInt w rest[j] := by
      have hz : 30 < base+1+(j : ℤ) := by omega
      have hout : base+1+(j : ℤ) < table ∨ table+n ≤ base+1+j := by
        rcases hsep' with h | h
        · left; omega
        · right; omega
      simp only [next, show base+1+(j : ℤ) ≠ 29 by omega, ite_false]
      rw [hframe _ (by omega) (by omega) (by omega) (by omega) (by omega) hout]
      convert harray (j+1) (by simpa using hj) using 2 <;> simp <;> omega
    obtain ⟨result, hrun, hfinal, hlast, hcnt', hfinalreg, hvalues, hkeep⟩ :=
      ih next (base+1) (current / radix) hnextCarry (by omega) (by simp at hend; omega)
        hsep' hreg' (by simpa [next, current] using hcarry') (by simpa [next] using hptr') hcount'
        (fun x hx => hdigits x (List.mem_cons_of_mem _ hx)) harray'
    refine ⟨result, ?_, hfinal, ?_, hcnt', hfinalreg, ?_, ?_⟩
    · rw [hprog] at hrun ⊢
      have htime : t+((16*n+20)*(digit :: rest).length+2) = ((fuel+2)+(16*n+17))+1 := by
        simp only [fuel, List.length_cons, Nat.mul_succ]; omega
      have hbranch (remainingFuel : ℕ) :
          EndStatement.exec P (remainingFuel+1) e m =
            EndStatement.exec P remainingFuel (e+2) m := by
        simp only [EndStatement.exec, h₀, hcnt, ite_true]
      have hactual : EndStatement.exec P ((fuel+2)+(16*n+17)) (e+2) m =
          EndStatement.exec P (fuel+2) mid.length written := by
        simpa only [P, mid, hpre, hmid, Nat.add_assoc] using hbody
      exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans
        ((hbranch _).trans (hactual.trans (hback.trans hrun)))
    · convert hlast using 2 <;> simp <;> omega
    · intro j hj
      cases j with
      | zero =>
        have hbaseTable : base < table ∨ table+n ≤ base := by
          rcases hsep with h | h
          · left
            simp at h
            omega
          · exact Or.inr h
        have hcell := hkeep base (by omega) (by omega) (by omega) (by omega) (by omega)
          hbaseTable (Or.inl (by omega))
        have hfinalDigit : next base = BitVec.ofInt w (current % radix : ℕ) := by
          simpa [next, current, show base ≠ 29 by omega] using hwritten
        simpa [samplerRadixMultiply, current] using hcell.trans hfinalDigit
      | succ j =>
        have hj' : j < (samplerRadixMultiply radix factor rest (current / radix)).1.length := by
          simpa [samplerRadixMultiply, current] using hj
        convert hvalues j hj' using 2 <;> simp [samplerRadixMultiply, current] <;> omega
    · intro z hz h11 h12 h22 h29' hout hslot
      have hout' : z < base+1 ∨ base+1+rest.length ≤ z := by
        rcases hslot with h | h
        · exact Or.inl (by omega)
        · right; simp at h; omega
      have hne : z ≠ base := by
        rcases hslot with h | h
        · omega
        · simp at h; omega
      exact (hkeep z hz h11 h12 h22 h29' hout hout').trans
        (by simpa [next, h29'] using hframe z hz h11 h12 h22 hne hout)

/-- Read the next factor from its table and reset the carry, cache
cursor, and negative limb count. -/
def samplerFactorSetup : List EndStatement.Instr :=
  [.load 10 32, .add 22 30 5, .add 29 31 5, .sub 0 5 5]

def samplerFactorReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 0 then 0 else if z = 29 then m 31 else if z = 22 then m 30
  else if z = 10 then m (m 32).toInt else m z

theorem samplerFactorSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (hzero : m 5 = 0) :
    let P := before ++ samplerFactorSetup ++ after
    EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+4) (samplerFactorReady m) := by
  let P := before ++ samplerFactorSetup ++ after
  have h₀ : P.getD before.length .reject = .load 10 32 := by simp [P, samplerFactorSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 22 30 5 := by simp [P, samplerFactorSetup]
  have h₂ : P.getD (before.length+2) .reject = .add 29 31 5 := by simp [P, samplerFactorSetup]
  have h₃ : P.getD (before.length+3) .reject = .sub 0 5 5 := by simp [P, samplerFactorSetup]
  change EndStatement.exec P (t+4) before.length m = _
  have hadd (x : BitVec w) : x + 0 = x := by simp
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, Int.reduceEq, ite_false, ite_true, hzero,
    hadd, BitVec.sub_self]
  rfl

/-- Read one factor, multiply the entire cache slot, and advance the
factor pointer. The slot base and width remain in their home registers. -/
def samplerApplyFactor (entry : ℕ) : List EndStatement.Instr :=
  samplerFactorSetup ++ samplerMultiplyLoop (entry+4) ++ [.add 32 32 4]

theorem samplerApplyFactor_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table base pointer : ℤ) (radix factor n t : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hr : 0 < radix) (hf : 0 < factor)
    (hfactor : factor ≤ 2^n) (hword : radix*factor ≤ 2^(w-1))
    (ha : 33 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable radix n, (x : ℤ) < (2 : ℤ)^(w-1))
    (hbase : 34 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+n ≤ base)
    (hptr : 34 ≤ pointer) (hptrTable : pointer < table ∨ table+n ≤ pointer)
    (hptrCache : pointer < base ∨ base+digits.length ≤ pointer)
    (hone : m 4 = BitVec.ofInt w 1) (hzero : m 5 = 0) (hjump : (m 8).toInt < 0)
    (hdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (htable : m 15 = BitVec.ofInt w (table+n-1)) (hradix : m 24 = BitVec.ofInt w radix)
    (mbase : m 30 = BitVec.ofInt w base)
    (mcount : m 31 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mpointer : (m 32).toInt = pointer) (mvalue : m pointer = BitVec.ofInt w factor)
    (hdigits : ∀ digit ∈ digits, digit < radix)
    (hproduct : radixDigitsValue radix digits * factor < radix ^ digits.length)
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerApplyFactor before.length ++ after
    ∃ (result : ℤ → BitVec w) (output : List ℕ),
      EndStatement.exec P (t+((16*n+20)*digits.length+7)) before.length m =
        EndStatement.exec P t (before.length+42) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < radix) ∧
      radixDigitsValue radix output = radixDigitsValue radix digits * factor ∧
      result 0 = 0 ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      result 32 = BitVec.ofInt w (pointer+1) ∧
      (∀ j (hj : j < output.length), result (base+j) = BitVec.ofInt w output[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 10 → z ≠ 11 → z ≠ 12 → z ≠ 22 → z ≠ 29 → z ≠ 32 →
        (z < table ∨ table+n ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerFactorSetup
  let mid := pre ++ samplerMultiplyLoop pre.length
  let tail := [.add 32 32 4] ++ after
  let P := mid ++ tail
  let ready := samplerFactorReady m
  have hpre : pre.length = before.length+4 := by simp [pre, samplerFactorSetup]
  have hmid : mid.length = before.length+41 := by
    simp [mid, hpre, samplerMultiplyLoop, samplerMultiplyAtPointer_length, Nat.add_assoc]
  have hprogram : before ++ samplerApplyFactor before.length ++ after = P := by
    simp only [P, mid, pre, tail, samplerApplyFactor, hpre, List.append_assoc]
  have hreg : SamplerMultiplyRegisters ready table radix factor n :=
    ⟨by simpa [ready, samplerFactorReady] using hone,
      by simpa [ready, samplerFactorReady] using hzero,
      by simpa [ready, samplerFactorReady] using hjump,
      by simpa [ready, samplerFactorReady, mpointer] using mvalue,
      by simpa [ready, samplerFactorReady] using hdepth,
      by simpa [ready, samplerFactorReady] using htable,
      by simpa [ready, samplerFactorReady] using hradix⟩
  have hreadyFrame (z : ℤ) (hz : z < 0 ∨ 8 ≤ z) (h10 : z ≠ 10) (h22 : z ≠ 22) (h29 : z ≠ 29) :
      ready z = m z := by simp [ready, samplerFactorReady, h10, h22, h29, show z ≠ 0 by omega]
  have harray' (j : ℕ) (hj : j < digits.length) :
      ready (base+j) = BitVec.ofInt w digits[j] := by
    rw [hreadyFrame _ (by omega) (by omega) (by omega) (by omega), harray j hj]
  obtain ⟨written, hrun, hcarry, _, _, hreg', hvals, hframe⟩ :=
    samplerMultiplyLoop_continue pre tail ready table base radix factor n (t+1) 0 digits
      hw hr hf hfactor hword (by omega) ha' hn hfit (by omega) hend hsep hreg
      (by simp [ready, samplerFactorReady])
      (by simpa [ready, samplerFactorReady] using mbase)
      (by simpa [ready, samplerFactorReady] using mcount) hdigits harray'
  obtain ⟨hlen, hcarryZero, hvalid, hvalue⟩ :=
    samplerRadixMultiply_exact radix factor hr hf digits hdigits hproduct
  let fuel := (t+1)+((16*n+20)*digits.length+2)
  have hsetup : EndStatement.exec P (fuel+4) before.length m =
      EndStatement.exec P fuel pre.length ready := by
    simpa only [P, mid, pre, hpre, ready, List.append_assoc] using
      samplerFactorSetup_continue before (samplerMultiplyLoop pre.length ++ tail) m fuel hzero
  have hupdate : P.getD mid.length .reject = .add 32 32 4 := by simp [P, tail]
  have h32 : written 32 = BitVec.ofInt w pointer := by
    rw [hframe 32 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))
      (Or.inl (by omega)), hreadyFrame 32 (by decide) (by decide) (by decide) (by decide),
      ← mpointer, BitVec.ofInt_toInt]
  let result : ℤ → BitVec w := fun z => if z = 32 then BitVec.ofInt w (pointer+1) else written z
  have hfinish : EndStatement.exec P (t+1) mid.length written =
      EndStatement.exec P t (before.length+42) result := by
    rw [EndStatement.exec, hupdate]
    simp only [h32, hreg'.one, ← BitVec.ofInt_add, result, hmid, Nat.add_assoc]
  dsimp only
  rw [hprogram]
  refine ⟨result, (samplerRadixMultiply radix factor digits 0).1, ?_,
    hlen, hvalid, hvalue, ?_, ?_, ?_, by simp [result], ?_, ?_⟩
  · rw [show t+((16*n+20)*digits.length+7) = fuel+4 by dsimp [fuel]; omega]
    have hm : EndStatement.exec P fuel pre.length ready =
        EndStatement.exec P (t+1) mid.length written := by
      rw [hmid]
      simpa only [P, mid, fuel, hpre, Nat.add_assoc] using hrun
    exact hsetup.trans (hm.trans hfinish)
  · simpa [result, hcarryZero] using hcarry
  · simpa [result, ready, samplerFactorReady] using hreg'.one.trans hone.symm
  · simpa [result, ready, samplerFactorReady, hzero] using hreg'.zero
  · intro j hj
    simpa [result, show base+(j : ℤ) ≠ 32 by omega] using hvals j hj
  · intro z hz h10 h11 h12 h22 h29 h32' hout hslot
    simpa [result, h32'] using (hframe z hz h11 h12 h22 h29 hout hslot).trans (hreadyFrame z hz h10 h22 h29)

/-- Fixed-size loop over the runtime factor table. Register 33
contains the negative number of unprocessed factors. -/
def samplerApplyFactors (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2), .bltz 8 (entry+46)] ++ samplerApplyFactor (entry+2) ++
    [.add 33 33 4, .bltz 8 entry]

theorem samplerApplyFactor_length (entry : ℕ) : (samplerApplyFactor entry).length = 42 := by
  simp [samplerApplyFactor, samplerFactorSetup, samplerMultiplyLoop, samplerMultiplyAtPointer_length]

set_option maxHeartbeats 1000000 in
/-- Initialize one cache entry from its contiguous factor table. The
final capacity bound also suffices for every intermediate product since
all factors are positive integers. -/
theorem samplerApplyFactors_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table base pointer : ℤ) (radix n t : ℕ) (digits factors : List ℕ)
    (hw : 0 < w) (hr : 0 < radix)
    (hwidth : ∀ factor ∈ factors, 0 < factor ∧ factor ≤ 2^n ∧ radix*factor ≤ 2^(w-1))
    (ha : 33 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable radix n, (x : ℤ) < (2 : ℤ)^(w-1))
    (hbase : 34 ≤ base) (hend : base+digits.length < (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+n ≤ base)
    (hptr : 34 ≤ pointer) (hptrEnd : pointer+factors.length < (2 : ℤ)^(w-1))
    (hptrTable : pointer+factors.length ≤ table ∨ table+n ≤ pointer)
    (hptrCache : pointer+factors.length ≤ base ∨ base+digits.length ≤ pointer)
    (hone : m 4 = BitVec.ofInt w 1) (hzero : m 5 = 0) (hjump : (m 8).toInt < 0)
    (hdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (htable : m 15 = BitVec.ofInt w (table+n-1)) (hradix : m 24 = BitVec.ofInt w radix)
    (mbase : m 30 = BitVec.ofInt w base)
    (mcount : m 31 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mpointer : m 32 = BitVec.ofInt w pointer)
    (mfcount : m 33 = BitVec.ofInt w (-(factors.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < radix)
    (hproduct : radixDigitsValue radix digits * factors.prod < radix ^ digits.length)
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j])
    (hfactors : ∀ j (hj : j < factors.length), m (pointer+j) = BitVec.ofInt w factors[j]) :
    let P := before ++ samplerApplyFactors before.length ++ after
    ∃ (result : ℤ → BitVec w) (output : List ℕ),
      EndStatement.exec P (t+(((16*n+20)*digits.length+10)*factors.length+2)) before.length m =
      EndStatement.exec P t (before.length+46) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < radix) ∧
      radixDigitsValue radix output = radixDigitsValue radix digits * factors.prod ∧
      result 32 = BitVec.ofInt w (pointer+factors.length) ∧ result 33 = 0 ∧
      (∀ j (hj : j < output.length), result (base+j) = BitVec.ofInt w output[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 10 → z ≠ 11 → z ≠ 12 → z ≠ 22 → z ≠ 29 → z ≠ 32 → z ≠ 33 →
        (z < table ∨ table+n ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let e := before.length
  let head : List EndStatement.Instr := [.bltz 33 (e+2), .bltz 8 (e+46)]
  let pre := before ++ head
  let mid := pre ++ samplerApplyFactor (e+2)
  let tail := [.add 33 33 4, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, head, e]
  have hmid : mid.length = e+44 := by simp [mid, hpre, samplerApplyFactor_length]
  have hprog : before ++ samplerApplyFactors before.length ++ after = P := by
    simp [P, mid, pre, head, tail, e, samplerApplyFactors, List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 33 (e+2) := by
    rw [← hprog]
    simp [e, samplerApplyFactors, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+46) := by
    rw [← hprog]
    simp [e, samplerApplyFactors, List.append_assoc]
  have h₄₄ : P.getD mid.length .reject = .add 33 33 4 := by simp [P, tail]
  have h₄₅ : P.getD (mid.length+1) .reject = .bltz 8 e := by simp [P, tail]
  induction factors generalizing m pointer digits with
  | nil =>
    have hz : m 33 = 0 := by simpa using mfcount
    have hstop : ¬ (m 33).toInt < 0 := by rw [hz]; simp
    refine ⟨m, digits, ?_, rfl, hdigits, by simp,
      by simpa using mpointer, hz, harray, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    · rw [hprog]
      change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+46) m
      simp only [EndStatement.exec, h₀, h₁, hstop, hjump, ite_false, ite_true]
  | cons factor rest ih =>
    obtain ⟨hpos, hfactor, hword⟩ := hwidth factor List.mem_cons_self
    have hrestPos : 0 < rest.prod :=
      List.prod_pos (fun f hf => (hwidth f (List.mem_cons_of_mem _ hf)).1)
    have hfull : radixDigitsValue radix digits * factor * rest.prod < radix ^ digits.length := by
      simpa [Nat.mul_assoc] using hproduct
    have honeFit : radixDigitsValue radix digits * factor < radix ^ digits.length := by
      have h := Nat.mul_le_mul_left (radixDigitsValue radix digits * factor) hrestPos
      rw [Nat.mul_one] at h
      exact h.trans_lt hfull
    have hcnt : (m 33).toInt < 0 := by
      rw [mfcount, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      simp <;> omega
    have hreadPtr : (m 32).toInt = pointer := by
      rw [mpointer, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hreadVal : m pointer = BitVec.ofInt w factor := by
      have h := hfactors 0 (by simp)
      rw [Nat.cast_zero, add_zero] at h
      exact h
    have hpt : pointer < table ∨ table+n ≤ pointer := by
      rcases hptrTable with h | h
      · left; simp at h; omega
      · exact Or.inr h
    have hpc : pointer < base ∨ base+digits.length ≤ pointer := by
      rcases hptrCache with h | h
      · left; simp at h; omega
      · exact Or.inr h
    let tick := (16*n+20)*digits.length+10
    let fuel := t+(tick*rest.length+2)
    obtain ⟨written, intermediate, hbody, hlen, hvalid, hvalue, _, h4, h5, hptr', hvals, hframe⟩ :=
      samplerApplyFactor_continue pre tail m table base pointer radix factor n (fuel+2) digits
        hw hr hpos hfactor hword ha ha' hn hfit hbase hend hsep hptr hpt hpc hone hzero hjump
        hdepth htable hradix mbase mcount hreadPtr hreadVal hdigits honeFit harray
    have preserve (z : ℤ) (hz : 8 ≤ z) (hu : z ≤ 33) (h10 : z ≠ 10)
        (h11 : z ≠ 11) (h12 : z ≠ 12) (h22 : z ≠ 22) (h29 : z ≠ 29) (h32 : z ≠ 32) :
        written z = m z :=
      hframe z (Or.inr hz) h10 h11 h12 h22 h29 h32 (Or.inl (by omega)) (Or.inl (by omega))
    have keep (z : ℤ) (hz : z ∈ ([8,14,15,24,30,31,33] : List ℤ)) : written z = m z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply preserve <;> decide
    let next : ℤ → BitVec w := fun z => if z = 33 then written 33 + written 4 else written z
    have hback : EndStatement.exec P (fuel+2) mid.length written = EndStatement.exec P fuel e next := by
      have hneg : (written 8).toInt < 0 := by rw [keep 8 (by decide)]; exact hjump
      simp only [EndStatement.exec, h₄₄, h₄₅, Int.reduceEq, ite_false, ite_true, hneg, next]
    have hnextCount : next 33 = BitVec.ofInt w (-(rest.length : ℤ)) := by
      have h33 := keep 33 (by decide)
      simp only [next, if_pos rfl, h33, h4, mfcount, hone, ← BitVec.ofInt_add]
      congr 1
      simp
    have hnextArray (j : ℕ) (hj : j < intermediate.length) :
        next (base+j) = BitVec.ofInt w intermediate[j] := by
      simpa [next, show base+(j : ℤ) ≠ 33 by omega] using hvals j hj
    have hnextFactors (j : ℕ) (hj : j < rest.length) :
        next (pointer+1+j) = BitVec.ofInt w rest[j] := by
      have ht : pointer+1+(j : ℤ) < table ∨ table+n ≤ pointer+1+j := by
        rcases hptrTable with h | h
        · left; simp at h; omega
        · right; omega
      have hca : pointer+1+(j : ℤ) < base ∨ base+digits.length ≤ pointer+1+j := by
        rcases hptrCache with h | h
        · left; simp at h; omega
        · right; omega
      simp only [next, show pointer+1+(j : ℤ) ≠ 33 by omega, ite_false]
      rw [hframe _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht hca]
      convert hfactors (j+1) (by simpa using hj) using 2 <;> simp <;> omega
    have hnextTable : pointer+1+(rest.length : ℤ) ≤ table ∨ table+n ≤ pointer+1 := by
      rcases hptrTable with h | h
      · left; simp at h; omega
      · right; omega
    have hnextCache : pointer+1+(rest.length : ℤ) ≤ base ∨ base+intermediate.length ≤ pointer+1 := by
      rcases hptrCache with h | h
      · left; simp at h; omega
      · right; rw [hlen]; omega
    have h8 := keep 8 (by decide)
    have h14 := keep 14 (by decide)
    have h15 := keep 15 (by decide)
    have h24 := keep 24 (by decide)
    have h30 := keep 30 (by decide)
    have h31 := keep 31 (by decide)
    obtain ⟨result, output, hrun, houtLen, houtDigits, houtValue, houtPtr, houtCount, hout, hkeep⟩ :=
      ih next (pointer+1) intermediate (fun f hf => hwidth f (List.mem_cons_of_mem _ hf))
        (by simpa [hlen] using hend) (by simpa [hlen] using hsep)
        (by omega) (by simp at hptrEnd; omega) hnextTable hnextCache
        (by simpa [next, h4] using hone) (by simpa [next, h5] using hzero)
        (by simpa [next, h8] using hjump) (by simpa [next, h14] using hdepth)
        (by simpa [next, h15] using htable) (by simpa [next, h24] using hradix)
        (by simpa [next, h30] using mbase) (by simpa [next, h31, hlen] using mcount)
        (by simpa [next] using hptr') hnextCount hvalid
        (by rw [hvalue, hlen]; exact hfull) hnextArray hnextFactors
    refine ⟨result, output, ?_, houtLen.trans hlen, houtDigits, ?_, ?_, houtCount, hout, ?_⟩
    · rw [hprog] at hrun ⊢
      have htime : t+(((16*n+20)*digits.length+10)*(factor :: rest).length+2) =
          ((fuel+2)+((16*n+20)*digits.length+7))+1 := by
        simp only [fuel, tick, List.length_cons, Nat.mul_succ]; omega
      have hbranch (remaining : ℕ) :
          EndStatement.exec P (remaining+1) e m = EndStatement.exec P remaining (e+2) m := by
        simp only [EndStatement.exec, h₀, hcnt, ite_true]
      have he : EndStatement.exec P ((fuel+2)+((16*n+20)*digits.length+7)) (e+2) m =
          EndStatement.exec P (fuel+2) mid.length written := by
        rw [hmid]
        simpa only [P, mid, hpre, Nat.add_assoc] using hbody
      exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans
        ((hbranch _).trans (he.trans (hback.trans (by simpa [fuel, tick, hlen] using hrun))))
    · simpa [hvalue, Nat.mul_assoc] using houtValue
    · convert houtPtr using 2 <;> simp <;> omega
    · intro z hz h10 h11 h12 h22 h29 h32 h33 houtside hslot
      exact (hkeep z hz h10 h11 h12 h22 h29 h32 h33 houtside (by simpa [hlen] using hslot)).trans
        (by simpa [next, h33] using hframe z hz h10 h11 h12 h22 h29 h32 houtside hslot)

end APSPResearch

end

/-! ### merged from `SamplerCommit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Multiply a digit by the runtime take multiplicity and add the carry.
The result is below twice the radix, so reduction uses one comparison and
at most one subtraction. -/
def samplerCommitDigit (entry : ℕ) : List EndStatement.Instr :=
  [.mul 0 2 26, .add 0 0 1, .sub 6 0 4, .sub 1 5 5,
    .bltz 6 (entry+7), .one 1, .add 0 6 5]

theorem samplerCommitDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (radix digit factor carry : ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ)*radix ≤ (2 : ℤ)^(w-1))
    (_hr : 0 < radix) (hd : digit < radix) (hf : factor ≤ 2) (hc : carry ≤ 1)
    (ma : m 2 = BitVec.ofInt w digit) (mf : m 26 = BitVec.ofInt w factor)
    (mc : m 1 = BitVec.ofInt w carry) (mr : m 4 = BitVec.ofInt w radix) (mz : m 5 = 0) :
    let P := before ++ samplerCommitDigit before.length ++ after
    let current := digit*factor+carry
    let steps := if current < radix then 5 else 7
    ∃ result, (∀ t, EndStatement.exec P (t+steps) before.length m =
      EndStatement.exec P t (before.length+7) result) ∧
      result 0 = BitVec.ofInt w (current % radix : ℕ) ∧
      result 1 = BitVec.ofInt w (current / radix : ℕ) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 6 → result z = m z) := by
  let e := before.length
  let P := before ++ samplerCommitDigit e ++ after
  have lookup (i : ℕ) (hi : i < 7) :
      P.getD (e+i) .reject = (samplerCommitDigit e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length+i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [samplerCommitDigit] using hi)]
  have h₀ : P.getD e .reject = .mul 0 2 26 := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .add 0 0 1 := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .sub 6 0 4 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .sub 1 5 5 := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .bltz 6 (e+7) := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .one 1 := lookup 5 (by decide)
  have h₆ : P.getD (e+6) .reject = .add 0 6 5 := lookup 6 (by decide)
  let current := digit*factor+carry
  let raw : ℤ → BitVec w := fun z =>
    if z = 0 then BitVec.ofInt w current
    else if z = 1 then 0
    else if z = 6 then BitVec.ofInt w ((current : ℤ)-radix) else m z
  have hprod : digit*factor ≤ 2*digit := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left digit hf
  have hcur : current < 2*radix := by dsimp [current]; omega
  have hprefix (fuel : ℕ) : EndStatement.exec P (fuel+4) e m =
      EndStatement.exec P fuel (e+4) raw := by
    simp only [EndStatement.exec, h₀, h₁, h₂, h₃, Int.reduceEq, ite_false, ite_true, BitVec.sub_self,
      ma, mf, mc, mr, raw, current, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      ← BitVec.ofInt_mul, Nat.cast_add, Nat.cast_mul, sub_eq_add_neg]
    congr 1
    funext z
    by_cases hz0 : z = 0 <;> by_cases hz1 : z = 1 <;> by_cases hz6 : z = 6 <;>
      simp_all
  have hsign : (raw 6).toInt = (current : ℤ)-radix := by
    simp only [raw, Int.reduceEq, ite_false, ite_true]
    apply BitVec.toInt_ofInt_eq_self hw <;> omega
  change ∃ result, (∀ t, EndStatement.exec P (t+(if current < radix then 5 else 7)) e m =
    EndStatement.exec P t (e+7) result) ∧
    result 0 = BitVec.ofInt w (current % radix : ℕ) ∧
    result 1 = BitVec.ofInt w (current / radix : ℕ) ∧ _
  by_cases hl : current < radix
  · rw [if_pos hl]
    refine ⟨raw, ?_, ?_, ?_, fun z hz0 hz1 hz6 => by simp [raw, hz0, hz1, hz6]⟩
    · intro t
      have hneg : (raw 6).toInt < 0 := by rw [hsign]; omega
      exact (hprefix (t+1)).trans (by simp only [EndStatement.exec, h₄, hneg, ite_true])
    · simp [raw, Nat.mod_eq_of_lt hl]
    · simp [raw, Nat.div_eq_of_lt hl]
  · rw [if_neg hl]
    have hdiv : current / radix = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : current % radix = current-radix := by
      have hm := Nat.mod_add_div current radix
      rw [hdiv, Nat.mul_one] at hm
      omega
    let result : ℤ → BitVec w := fun z => if z = 0 then raw 6 else if z = 1 then 1 else raw z
    refine ⟨result, ?_, ?_, ?_, fun z hz0 hz1 hz6 => by simp [result, raw, hz0, hz1, hz6]⟩
    · intro t
      have hneg : ¬ (raw 6).toInt < 0 := by rw [hsign]; omega
      have hzero : raw 5 = 0 := by simp [raw, mz]
      have hadd (x : BitVec w) : x + 0 = x := by simp
      refine (hprefix (t+3)).trans ?_
      simp only [EndStatement.exec, h₄, h₅, h₆, Int.reduceEq, ite_false, hneg, hzero, hadd]
      rfl
    · have hle : radix ≤ current := by omega
      simp [result, raw, hmod, Nat.cast_sub hle]
    · simp [result, hdiv]

/-- A fixed in-place cache update. Unlike a general multiplication
routine this loop uses no division table, including for factors 0 and 2. -/
def samplerCommitCache (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 (entry+14), .load 2 18] ++
    samplerCommitDigit (entry+3) ++
    [.store 18 0, .add 18 18 7, .add 20 20 7, .bltz 8 entry]

set_option maxHeartbeats 800000 in
theorem samplerCommitCache_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (base : ℤ) (radix factor carry : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ)*radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hf : factor ≤ 2) (hc : carry ≤ 1)
    (hl : 29 ≤ base) (he : base+digits.length < (2 : ℤ)^(w-1))
    (hd : ∀ d ∈ digits, d < radix)
    (ma : m 18 = BitVec.ofInt w base) (mn : m 20 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mf : m 26 = BitVec.ofInt w factor) (mc : m 1 = BitVec.ofInt w carry)
    (mr : m 4 = BitVec.ofInt w radix) (mz : m 5 = 0)
    (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0)
    (hread : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerCommitCache before.length ++ after
    let spec := samplerRadixMultiply radix factor digits carry
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 14*digits.length+2 ∧
      (∀ t, EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+14) result) ∧
      spec.1.length = digits.length ∧ result 1 = BitVec.ofInt w spec.2 ∧
      (∀ j (hj : j < spec.1.length), result (base+j) = BitVec.ofInt w spec.1[j]) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 6 → z ≠ 18 → z ≠ 20 →
        (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ [.bltz 20 (e+2), .bltz 8 (e+14), .load 2 18]
  let mid := pre ++ samplerCommitDigit (e+3)
  let tail := [.store 18 0, .add 18 18 7, .add 20 20 7, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+3 := by simp [pre, e]
  have hmid : mid.length = e+10 := by simp [mid, hpre, samplerCommitDigit]
  have hP : before ++ samplerCommitCache before.length ++ after = P := by
    simp [P, mid, pre, tail, samplerCommitCache, List.append_assoc, e]
  have h₀ : P.getD e .reject = .bltz 20 (e+2) := by
    rw [← hP]; simp [e, samplerCommitCache, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+14) := by
    rw [← hP]; simp [e, samplerCommitCache, List.append_assoc]
  have h₂ : P.getD (e+2) .reject = .load 2 18 := by
    rw [← hP]; simp [e, samplerCommitCache, List.append_assoc]
  have h₁₀ : P.getD (e+10) .reject = .store 18 0 := by rw [← hmid]; simp [P, tail]
  have h₁₁ : P.getD (e+11) .reject = .add 18 18 7 := by
    rw [show e+11 = mid.length+1 by omega]; simp [P, tail]
  have h₁₂ : P.getD (e+12) .reject = .add 20 20 7 := by
    rw [show e+12 = mid.length+2 by omega]; simp [P, tail]
  have h₁₃ : P.getD (e+13) .reject = .bltz 8 e := by
    rw [show e+13 = mid.length+3 by omega]; simp [P, tail]
  dsimp only
  rw [hP]
  induction digits generalizing m base carry with
  | nil =>
    have hz : m 20 = 0 := by simpa using mn
    have hn : ¬ (m 20).toInt < 0 := by simp [hz]
    refine ⟨m, 2, by simp, ?_, rfl, mc, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
    · intro t
      change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+14) m
      simp only [EndStatement.exec, h₀, h₁, hn, mj, ite_false, ite_true]
    · intro j hj
      simp [samplerRadixMultiply] at hj
  | cons digit digits ih =>
    let current := digit*factor+carry
    let ds := if current < radix then 5 else 7
    have hd0 : digit < radix := hd digit (by simp)
    have hcur : current < 2*radix := by
      have hh : digit*factor ≤ 2*digit := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left digit hf
      dsimp [current]
      omega
    have hcarry : current / radix ≤ 1 := by
      have h := (Nat.div_lt_iff_lt_mul hr).2 (by omega : current < 2*radix)
      omega
    have hcount : (m 20).toInt = -((digit :: digits).length : ℤ) := by
      rw [mn, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hneg : (m 20).toInt < 0 := by rw [hcount]; simp only [List.length_cons]; omega
    have haddr : (m 18).toInt = base := by
      rw [ma, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hcell : m base = BitVec.ofInt w digit := by
      have hh := hread 0 (by simp)
      change m (base+0) = BitVec.ofInt w digit at hh
      simpa only [add_zero] using hh
    let ready := fun z => if z = (2 : ℤ) then BitVec.ofInt w digit else m z
    obtain ⟨raw, hcalc, hout, hcout, hframe⟩ :=
      samplerCommitDigit_continue pre tail ready radix digit factor carry hw hwidth hr hd0 hf hc
        (by simp [ready]) (by simpa [ready] using mf) (by simpa [ready] using mc)
        (by simpa [ready] using mr) (by simpa [ready] using mz)
    have hcalc' (t : ℕ) : EndStatement.exec P (t+ds) (e+3) ready =
        EndStatement.exec P t (e+10) raw := by
      simpa only [P, mid, hpre, ds, current, Nat.add_assoc] using hcalc t
    have hraw (z : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) (hz6 : z ≠ 6) :
        raw z = m z := (hframe z hz0 hz1 hz6).trans (by simp [ready, hz2])
    let next := fun z => if z = (20 : ℤ) then BitVec.ofInt w (-(digits.length : ℤ))
      else if z = 18 then BitVec.ofInt w (base+1)
      else if z = base then BitVec.ofInt w (current%radix : ℕ) else raw z
    have hnKeep (z : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) (hz6 : z ≠ 6)
        (hz18 : z ≠ 18) (hz20 : z ≠ 20) (hzbase : z ≠ base) : next z = m z := by
      simp only [next, hz20, hz18, hzbase, ite_false]
      exact hraw z hz0 hz1 hz2 hz6
    have harr (j : ℕ) (hj : j < digits.length) : next (base+1+j) = BitVec.ofInt w digits[j] := by
      rw [hnKeep] <;> try omega
      have hh := hread (j+1) (by simp; omega)
      change m (base+(↑(j+1) : ℤ)) = BitVec.ofInt w digits[j] at hh
      rwa [show base+(↑(j+1) : ℤ) = base+1+j by omega] at hh
    obtain ⟨result, steps, hsteps, hrest, hlen, hcarryRead, hres, hkeep⟩ :=
      ih next (base+1) (current/radix) hcarry (by omega) (by simp at he; omega)
        (fun d hm => hd d (by simp [hm])) (by simp [next]) (by simp [next])
        (by rw [hnKeep] <;> first | exact mf | omega)
        (by simpa [next, show (1 : ℤ) ≠ base by omega, current] using hcout)
        (by rw [hnKeep] <;> first | exact mr | omega)
        (by rw [hnKeep] <;> first | exact mz | omega)
        (by rw [hnKeep] <;> first | exact mone | omega)
        (by rw [hnKeep] <;> first | exact mj | omega) harr
    have hload (t : ℕ) : EndStatement.exec P (t+2) e m =
        EndStatement.exec P t (e+3) ready := by
      simp only [EndStatement.exec, h₀, h₂, hneg, ite_true, haddr, hcell, ready]
    have h18 : raw 18 = BitVec.ofInt w base := (hraw _ (by decide) (by decide) (by decide) (by decide)).trans ma
    have h20 : raw 20 = BitVec.ofInt w (-(digits.length : ℤ)-1) := by
      rw [hraw _ (by decide) (by decide) (by decide) (by decide), mn]
      congr 1
      simp only [List.length_cons, Nat.cast_succ]
      omega
    have h7 : raw 7 = BitVec.ofInt w 1 := (hraw _ (by decide) (by decide) (by decide) (by decide)).trans mone
    have h8 : (raw 8).toInt < 0 := by
      rwa [hraw _ (by decide) (by decide) (by decide) (by decide)]
    have haddr' : (raw 18).toInt = base := by rw [h18, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hnAdd : raw 20 + raw 7 = BitVec.ofInt w (-(digits.length : ℤ)) := by
      rw [h20, h7, ← BitVec.ofInt_add]
      congr 1
      omega
    have hpAdd : raw 18 + raw 7 = BitVec.ofInt w (base+1) := by rw [h18, h7, ← BitVec.ofInt_add]
    have hfinish (t : ℕ) : EndStatement.exec P (t+4) (e+10) raw =
        EndStatement.exec P t e next := by
      simp only [EndStatement.exec, h₁₀, h₁₁, h₁₂, h₁₃, haddr',
        show (18 : ℤ) ≠ base by omega, show (7 : ℤ) ≠ base by omega,
        show (20 : ℤ) ≠ base by omega, show (8 : ℤ) ≠ base by omega,
        Int.reduceEq, ite_false, h8, ite_true, hout, hpAdd, hnAdd, next, current]
    refine ⟨result, steps+ds+6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hs : ds ≤ 7 := by dsimp [ds]; split <;> omega
      simp only [List.length_cons, Nat.mul_succ]
      omega
    · intro t
      have hrun := (hload (t+steps+4+ds)).trans
        ((hcalc' (t+steps+4)).trans ((hfinish (t+steps)).trans (hrest t)))
      rw [show t+steps+4+ds+2 = t+(steps+ds+6) by omega] at hrun
      exact hrun
    · simp [samplerRadixMultiply, current, hlen]
    · exact hcarryRead
    · intro j hj
      cases j with
      | zero =>
        have hnextBase : next base = BitVec.ofInt w (current%radix : ℕ) := by
          simp [next, show base ≠ 20 by omega, show base ≠ 18 by omega]
        have hz := hkeep base (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (Or.inl (by omega))
        simpa [samplerRadixMultiply, current] using hz.trans hnextBase
      | succ j =>
        have hj' : j < (samplerRadixMultiply radix factor digits (current/radix)).1.length := by
          simpa [samplerRadixMultiply, current] using hj
        simpa [samplerRadixMultiply, current, Nat.cast_add, add_assoc, add_comm, add_left_comm]
          using hres j hj'
    · intro z hz0 hz1 hz2 hz6 hz18 hz20 hz
      have hz' : z < base+1 ∨ base+1+digits.length ≤ z := by simp at hz; omega
      exact (hkeep z hz0 hz1 hz2 hz6 hz18 hz20 hz').trans
        (hnKeep z hz0 hz1 hz2 hz6 hz18 hz20 (by cases hz <;> simp at * <;> omega))

/-- Include the zero-factor case in the exact fixed-width product. -/
theorem samplerCommit_exact (radix factor : ℕ) (digits : List ℕ) (hr : 0 < radix)
    (hd : ∀ d ∈ digits, d < radix)
    (hfit : radixDigitsValue radix digits * factor < radix^digits.length) :
    let out := samplerRadixMultiply radix factor digits 0
    out.1.length = digits.length ∧ out.2 = 0 ∧ (∀ d ∈ out.1, d < radix) ∧
      radixDigitsValue radix out.1 = radixDigitsValue radix digits * factor := by
  by_cases h : factor = 0
  · subst factor
    induction digits with
    | nil => simp [samplerRadixMultiply, radixDigitsValue]
    | cons d digits ih =>
      have hh := ih (fun a ha => hd a (by simp [ha])) (by simpa using Nat.pow_pos hr (n := digits.length))
      simpa [samplerRadixMultiply, radixDigitsValue, hr, Nat.ne_of_gt hr] using hh
  · exact samplerRadixMultiply_exact radix factor hr (Nat.pos_of_ne_zero h) digits hd hfit

/-- Translate the event loader's homes to the linear commit loop. -/
def samplerCommitSetup : List EndStatement.Instr :=
  [.one 7, .add 4 24 5, .add 18 22 5, .add 20 23 5, .sub 1 5 5]

def samplerCommitReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 1 then 0 else if z = 20 then m 23 else if z = 18 then m 22 else
  if z = 4 then m 24 else if z = 7 then 1 else m z

theorem samplerCommitSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (mzero : m 5 = 0) :
    let P := before ++ samplerCommitSetup ++ after
    EndStatement.exec P (t+5) before.length m =
      EndStatement.exec P t (before.length+5) (samplerCommitReady m) := by
  dsimp only
  let P := before ++ samplerCommitSetup ++ after
  have h₀ : P.getD before.length .reject = .one 7 := by simp [P, samplerCommitSetup]
  have h₁ : P.getD (before.length+1) .reject = .add 4 24 5 := by simp [P, samplerCommitSetup]
  have h₂ : P.getD (before.length+2) .reject = .add 18 22 5 := by simp [P, samplerCommitSetup]
  have h₃ : P.getD (before.length+3) .reject = .add 20 23 5 := by simp [P, samplerCommitSetup]
  have h₄ : P.getD (before.length+4) .reject = .sub 1 5 5 := by simp [P, samplerCommitSetup]
  have hz (x : BitVec w) : x+0 = x := by simp
  change EndStatement.exec P (t+5) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, Int.reduceEq, ite_false,
    BitVec.sub_self, mzero, hz]
  rfl

/-- The commit step uses the same three-word event records as the
decision traversal. The divisor word is harmless in this pass. -/
def samplerCommitRecord (entry : ℕ) : List EndStatement.Instr :=
  samplerEventRecordLoad ++ samplerCommitSetup ++ samplerCommitCache (entry+13)

theorem samplerCommitRecord_length (entry : ℕ) : (samplerCommitRecord entry).length = 27 := by
  simp [samplerCommitRecord, samplerEventRecordLoad, samplerCommitSetup, samplerCommitCache,
    samplerCommitDigit]

set_option maxHeartbeats 800000 in
/-- One take-branch record update multiplies the stored quotient by its
runtime factor. Width, cursor and all disjoint cache cells are preserved
apart from advancing the event cursor to the next record. -/
theorem samplerCommitRecord_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (base record : ℤ) (radix factor : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ)*radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hf : factor ≤ 2)
    (hl : 29 ≤ base) (he : base+digits.length < (2 : ℤ)^(w-1))
    (hlr : 29 ≤ record) (her : record+3 < (2 : ℤ)^(w-1))
    (hd : ∀ d ∈ digits, d < radix)
    (hfit : radixDigitsValue radix digits * factor < radix^digits.length)
    (mcursor : m 27 = BitVec.ofInt w record) (mbase : m record = BitVec.ofInt w base)
    (mfactor : m (record+2) = BitVec.ofInt w factor)
    (mn : m 23 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mr : m 24 = BitVec.ofInt w radix) (mj : (m 8).toInt < 0)
    (hread : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerCommitRecord before.length ++ after
    ∃ (result : ℤ → BitVec w) (out : List ℕ) (steps : ℕ), steps ≤ 14*digits.length+15 ∧
      (∀ t, EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+27) result) ∧
      out.length = digits.length ∧ (∀ d ∈ out, d < radix) ∧ result 1 = 0 ∧
      radixDigitsValue radix out = radixDigitsValue radix digits * factor ∧
      (∀ j (hj : j < out.length), result (base+j) = BitVec.ofInt w out[j]) ∧
      result 27 = BitVec.ofInt w (record+3) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 28 ≤ z) →
        (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pre := before ++ samplerEventRecordLoad
  let mid := pre ++ samplerCommitSetup
  let P := mid ++ samplerCommitCache mid.length ++ after
  let loaded := samplerEventRecordReady m record
  let ready := samplerCommitReady loaded
  have hpre : pre.length = before.length+8 := by simp [pre, samplerEventRecordLoad]
  have hmid : mid.length = before.length+13 := by simp [mid, hpre, samplerCommitSetup]
  have hprogram : before ++ samplerCommitRecord before.length ++ after = P := by
    unfold P
    rw [hmid]
    simp only [mid, pre, samplerCommitRecord, List.append_assoc]
  have hreadyAll (z : ℤ) (hz : z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 28 ≤ z) :
      ready z = m z := by
    simp [ready, samplerCommitReady, loaded, samplerEventRecordReady, show z ≠ 1 by omega,
      show z ≠ 20 by omega, show z ≠ 18 by omega, show z ≠ 4 by omega, show z ≠ 7 by omega,
      show z ≠ 27 by omega, show z ≠ 26 by omega, show z ≠ 16 by omega, show z ≠ 22 by omega,
      show z ≠ 5 by omega]
  have hready (z : ℤ) (hz : 29 ≤ z) : ready z = m z := hreadyAll z (by omega)
  obtain ⟨result, steps, hsteps, hrun, _, hcarry, hout, hframe⟩ :=
    samplerCommitCache_continue mid after ready base radix factor 0 digits hw hwidth hr hf
      (by decide) hl he hd (by simpa [ready, loaded, samplerCommitReady, samplerEventRecordReady] using mbase)
      (by simpa [ready, loaded, samplerCommitReady, samplerEventRecordReady] using mn)
      (by simpa [ready, loaded, samplerCommitReady, samplerEventRecordReady] using mfactor)
      (by simp [ready, samplerCommitReady])
      (by simpa [ready, loaded, samplerCommitReady, samplerEventRecordReady] using mr)
      (by simp [ready, loaded, samplerCommitReady, samplerEventRecordReady])
      (by simp [ready, samplerCommitReady])
      (by simpa [ready, loaded, samplerCommitReady, samplerEventRecordReady] using mj)
      (fun j hj => (hready _ (by omega)).trans (hread j hj))
  obtain ⟨hLen, hZero, hNorm, hVal⟩ := samplerCommit_exact radix factor digits hr hd hfit
  dsimp only at hrun ⊢
  rw [hprogram]
  refine ⟨result, (samplerRadixMultiply radix factor digits 0).1, steps+13, by omega,
    ?_, hLen, hNorm, ?_, hVal, hout, ?_, ?_⟩
  · intro t
    have hload := samplerEventRecordLoad_continue before
      (samplerCommitSetup ++ samplerCommitCache mid.length ++ after) m record (t+steps+5)
      hw hlr her mcursor
    have hsetup := samplerCommitSetup_continue pre (samplerCommitCache mid.length ++ after)
      loaded (t+steps) (by simp [loaded, samplerEventRecordReady])
    dsimp only at hload hsetup
    have hload' : EndStatement.exec P (t+(steps+13)) before.length m =
        EndStatement.exec P (t+steps+5) pre.length loaded := by
      rw [show t+(steps+13) = t+steps+5+8 by omega, hpre]
      simpa only [P, pre, mid, loaded, List.append_assoc] using hload
    have hsetup' : EndStatement.exec P (t+steps+5) pre.length loaded =
        EndStatement.exec P (t+steps) mid.length ready := by
      simpa only [P, mid, ready, samplerCommitSetup, List.length_append, List.length_cons,
        List.length_nil, List.append_assoc, Nat.reduceAdd] using hsetup
    exact hload'.trans (hsetup'.trans (by simpa only [P, hmid, Nat.add_assoc] using hrun t))
  · simpa [hZero] using hcarry
  · exact (hframe _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by omega))).trans
      (by simp [ready, loaded, samplerCommitReady, samplerEventRecordReady])
  · intro z hz ho
    exact (hframe z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ho).trans
      (hreadyAll z hz)

/-- Commit every record in a fixed-size loop. An empty record array
exits before performing any load. -/
def samplerCommitTraversal (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 28 (entry+2), .bltz 8 (entry+32)] ++ samplerCommitRecord (entry+2) ++
    [.one 4, .add 28 28 4, .bltz 8 entry]

theorem samplerCommitTraversal_length (entry : ℕ) :
    (samplerCommitTraversal entry).length = 32 := by
  simp [samplerCommitTraversal, samplerCommitRecord_length]

set_option maxHeartbeats 800000 in
/-- The take continuation multiplies every cache quotient in place and
advances over the same initialized record table. -/
theorem samplerCommitTraversal_continue {w : ℕ} {C : Type*}
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (m : ℤ → BitVec w) (record : ℤ) (radix denominator rate : ℕ) (c : C)
    (events : List (SamplerCacheEvent C))
    (hw : 0 < w) (hwidth : (2 : ℤ)*radix ≤ (2 : ℤ)^(w-1)) (hr : 0 < radix)
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hRecord : 29 ≤ record) (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hAfter : ∀ e ∈ events, record+3*(events.length : ℤ) ≤ e.base)
    (hData : ∀ e ∈ events, e.digits.length = layout.width ∧
      (∀ d ∈ e.digits, d < radix) ∧ e.take c ≤ 2 ∧
      radixDigitsValue radix e.digits.reverse * e.take c < radix^layout.width)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mRadix : m 24 = BitVec.ofInt w radix)
    (mJump : (m 8).toInt < 0) :
    let P := before ++ samplerCommitTraversal before.length ++ after
    ∃ (result : ℤ → BitVec w) (outputs : List (List ℕ)) (steps : ℕ),
      steps ≤ (14*layout.width+19)*events.length+2 ∧
      (∀ t, EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+32) result) ∧
      List.Forall₂ (fun event digits =>
        event.read result digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
        radixDigitsValue radix digits.reverse = radixDigitsValue radix event.digits.reverse * event.take c)
        events outputs ∧
      result 27 = BitVec.ofInt w (record+3*(events.length : ℤ)) ∧ result 28 = 0 ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ [.bltz 28 (e+2), .bltz 8 (e+32)]
  let mid := pre ++ samplerCommitRecord pre.length
  let tail := [.one 4, .add 28 28 4, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, e]
  have hmid : mid.length = e+29 := by simp [mid, hpre, samplerCommitRecord_length]
  have hP : before ++ samplerCommitTraversal before.length ++ after = P := by
    unfold P mid
    rw [hpre]
    simp only [pre, e, tail, samplerCommitTraversal, List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 28 (e+2) := by
    rw [← hP]; simp [e, samplerCommitTraversal, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+32) := by
    rw [← hP]; simp [e, samplerCommitTraversal, List.append_assoc]
  dsimp only
  rw [hP]
  induction events generalizing m record with
  | nil =>
    have hz : m 28 = 0 := by simpa using mCount
    refine ⟨m, [], 2, by simp, ?_, .nil, ?_, hz, fun _ _ _ => rfl⟩
    · intro t
      change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+32) m
      have hn : ¬ (m 28).toInt < 0 := by simp [hz]
      simp only [EndStatement.exec, h₀, h₁, hn, mJump, ite_true, ite_false]
    · simpa using mCursor
  | cons event events ih =>
    obtain ⟨_, hEnd, hSep, hTailGeom⟩ := hGeom
    obtain ⟨⟨hBaseRead, _, hFactorRead, hInputRead⟩, hTailRecords⟩ := hRecords
    obtain ⟨hLen, hDigits, hFactor, hFit⟩ := hData event (by simp)
    have hRecordEnd' : record+3*((events.length : ℤ)+1) < (2 : ℤ)^(w-1) := by simpa using hRecordEnd
    have hBase : record+3*((events.length : ℤ)+1) ≤ event.base := by simpa using hAfter event (by simp)
    have hneg : (m 28).toInt < 0 := by
      rw [mCount, BitVec.toInt_ofInt_eq_self hw (by omega) (by
        have hp : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
        omega)]
      simp only [List.length_cons]
      omega
    obtain ⟨done, digits, steps, hSteps, hRun, hDigitsLen, hNorm, _, hProduct, hOut,
      hCursor, hFrame⟩ :=
      samplerCommitRecord_continue pre tail m event.base record radix (event.take c)
        event.digits.reverse hw hwidth hr hFactor (by omega) (by simpa [hLen] using hEnd)
        hRecord (by omega) (by simpa using hDigits) (by simpa [hLen] using hFit)
        mCursor hBaseRead hFactorRead (by simpa [hLen] using mWidth) mRadix mJump
        (samplerReverseRead m event.base event.digits hInputRead)
    have hKeep (z : ℤ) (hz : z = 8 ∨ z = 23 ∨ z = 24 ∨ z = 28) : done z = m z :=
      hFrame z (by omega) (by omega)
    let next := fun z => if z = (28 : ℤ) then BitVec.ofInt w (-(events.length : ℤ))
      else if z = 4 then (1 : BitVec w) else done z
    have hNext (z : ℤ) (h28 : z ≠ 28) (h4 : z ≠ 4) : next z = done z := by
      simp [next, h28, h4]
    have hKeepNext (z : ℤ) (hz : z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z)
        (ho : z < event.base ∨ event.base+layout.width ≤ z) : next z = m z :=
      (hNext z (by omega) (by omega)).trans (hFrame z (by omega) (by simpa [hLen] using ho))
    have ht₀ : P.getD (e+29) .reject = .one 4 := by rw [← hmid]; simp [P, tail]
    have ht₁ : P.getD (e+30) .reject = .add 28 28 4 := by
      rw [show e+30 = mid.length+1 by omega]; simp [P, tail]
    have ht₂ : P.getD (e+31) .reject = .bltz 8 e := by
      rw [show e+31 = mid.length+2 by omega]; simp [P, tail]
    have hTailRun (t : ℕ) : EndStatement.exec P (t+3) (e+29) done =
        EndStatement.exec P t e next := by
      have h₈ : (done 8).toInt < 0 := by rwa [hKeep 8 (by decide)]
      have hc := (hKeep 28 (by decide)).trans mCount
      have hinc : done 28 + (1 : BitVec w) = BitVec.ofInt w (-(events.length : ℤ)) := by
        rw [hc]
        change BitVec.ofInt w (-((event :: events).length : ℤ)) + BitVec.ofInt w 1 = _
        rw [← BitVec.ofInt_add]
        congr 1
        simp only [List.length_cons, Nat.cast_succ]
        omega
      simp only [EndStatement.exec, ht₀, ht₁, ht₂, Int.reduceEq, ite_false, ite_true, h₈, hinc, next]
    have hNewAfter (event' : SamplerCacheEvent C) (he : event' ∈ events) :
        record+3+3*(events.length : ℤ) ≤ event'.base := by
      have hh := hAfter event' (List.mem_cons_of_mem _ he)
      simp only [List.length_cons, Nat.cast_succ] at hh
      omega
    have hNewRecords : samplerCacheRecords denominator rate c next (record+3) events := by
      apply samplerCacheRecords_mono denominator rate c m next (record+3) events hTailRecords
      · intro z hz hz'
        exact hKeepNext z (by omega) (Or.inl (by omega))
      · intro other he z hz _
        have hsep := hSep other he
        have hafter := hNewAfter other he
        exact hKeepNext z (by omega) (Or.inr (by omega))
    obtain ⟨final, outputs, rem, hRem, hRest, hAll, hFinalCursor, hFinalCount, hFinalFrame⟩ :=
      ih next (record+3) (by simp at hNum; omega) (by omega) (by omega) hTailGeom
        hNewAfter (fun event' he => hData event' (List.mem_cons_of_mem _ he)) hNewRecords
        ((hNext 27 (by decide) (by decide)).trans hCursor) (by simp [next])
        ((hKeepNext 23 (by decide) (Or.inl (by omega))).trans mWidth)
        ((hKeepNext 24 (by decide) (Or.inl (by omega))).trans mRadix)
        (by rwa [hKeepNext 8 (by decide) (Or.inl (by omega))])
    let used := steps+4+rem
    refine ⟨final, digits.reverse :: outputs, used, ?_, ?_, .cons ?_ hAll, ?_, hFinalCount, ?_⟩
    · dsimp [used]
      have hs : steps ≤ 14*layout.width+15 := by simpa [hLen] using hSteps
      simp only [Nat.mul_succ]
      omega
    · intro t
      have hStep (fuel : ℕ) : EndStatement.exec P (fuel+(steps+4)) e m =
          EndStatement.exec P fuel e next := by
        have hMid : EndStatement.exec P (fuel+3+steps) (e+2) m =
            EndStatement.exec P (fuel+3) (e+29) done := by
          simpa only [P, mid, hpre, Nat.add_assoc] using hRun (fuel+3)
        have hhead : EndStatement.exec P ((fuel+3+steps)+1) e m =
            EndStatement.exec P (fuel+3+steps) (e+2) m := by
          simp only [EndStatement.exec, h₀, hneg, ite_true]
        rw [show fuel+(steps+4) = (fuel+3+steps)+1 by omega]
        exact hhead.trans (hMid.trans (hTailRun fuel))
      have hh := hStep (t+rem)
      rw [show (t+rem)+(steps+4) = t+used by dsimp [used]; omega] at hh
      exact hh.trans (hRest t)
    · refine ⟨?_, by simpa [hLen] using hDigitsLen, by simpa using hNorm, by simpa using hProduct⟩
      have hRead : ∀ j (hj : j < digits.length), final (event.base+j) = BitVec.ofInt w digits[j] := by
        intro j hj
        have hh := hFinalFrame (event.base+j) (by omega)
          (fun event' he => Or.inl (by have := hSep event' he; rw [List.length_reverse, hLen] at hDigitsLen; omega))
        exact hh.trans ((hNext _ (by omega) (by omega)).trans (hOut j hj))
      intro j hj
      have hj' : j < digits.length := by simpa using hj
      have hi : digits.length - 1 - j < digits.length := by omega
      rw [List.getElem_reverse, List.length_reverse]
      simpa only [show event.base + (↑(digits.length-1-j) : ℤ) =
        event.base+digits.length-1-j by omega] using hRead (digits.length-1-j) hi
    · rw [hFinalCursor]
      congr 1
      simp only [List.length_cons, Nat.cast_succ]
      omega
    · intro z hz ho
      exact (hFinalFrame z hz (fun event' he => ho event' (by simp [he]))).trans
        (hKeepNext z hz (ho event (by simp)))

end APSPResearch

end

/-! ### merged from `SamplerCheckCommit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The take branch returns to the first event and restores its event count. -/
def samplerCommitRewind : List EndStatement.Instr :=
  [.sub 5 5 5, .add 27 29 5, .add 28 30 5]

def samplerCommitRewound {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 28 then m 30 else if z = 27 then m 29 else if z = 5 then 0 else m z

theorem samplerCommitRewind_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) :
    let P := before ++ samplerCommitRewind ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+3) (samplerCommitRewound m) := by
  dsimp only
  let P := before ++ samplerCommitRewind ++ after
  have h₀ : P.getD before.length .reject = .sub 5 5 5 := by simp [P, samplerCommitRewind]
  have h₁ : P.getD (before.length+1) .reject = .add 27 29 5 := by simp [P, samplerCommitRewind]
  have h₂ : P.getD (before.length+2) .reject = .add 28 30 5 := by simp [P, samplerCommitRewind]
  have hz (u : BitVec w) : u + BitVec.ofNat w 0 = u := by change u+0 = u; simp
  change EndStatement.exec P (t+3) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, BitVec.sub_self, Int.reduceEq, ite_false, ite_true, hz]
  rfl

theorem samplerDecisionBlock_length (entry skipTarget takeTarget : ℕ) :
    (samplerDecisionBlock entry skipTarget takeTarget).length = 170 := by
  simp [samplerDecisionBlock, samplerResetBlock, samplerResetLoop, samplerResetSetup,
    samplerEventTraversal_length, samplerDecisionCompare, samplerCompareBlock, samplerCompareSetup,
    radixWordCompareLoop, radixWordCompareDigit]

/-- Replace a cache's digits after exact division while retaining its
event metadata. -/
private def samplerCommitInput {C : Type*} (event : SamplerCacheEvent C) (digits : List ℕ) :
    SamplerCacheEvent C := { event with digits := digits }

private theorem samplerCommitInput_prepare {w : ℕ} {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (denominator rate cap bound : ℕ)
    (remaining : Finset C) (c : C) (old next : ℤ → BitVec w) (record : ℤ)
    (events : List (SamplerCacheEvent C)) (qs : List (List ℕ))
    (hOld : samplerCacheRecords denominator rate c old record events)
    (hHeaders : ∀ z, record ≤ z → z < record+3*(events.length : ℤ) → next z = old z)
    (hQuot : List.Forall₂ (fun event digits =>
      event.read next digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits.reverse =
        samplerErasedMass remaining c denominator rate cap bound event) events qs) :
    let prepared := List.zipWith samplerCommitInput events qs
    samplerCacheRecords denominator rate c next record prepared ∧
    List.Forall₂ (fun event updated => updated.base = event.base ∧ updated.take = event.take ∧
      updated.digits.length = layout.width ∧ (∀ d ∈ updated.digits, d < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) updated.digits.reverse =
        samplerErasedMass remaining c denominator rate cap bound event) events prepared := by
  induction hQuot generalizing record with
  | nil => exact ⟨trivial, .nil⟩
  | @cons event digits tail rest hHead _ ih =>
    obtain ⟨⟨hBase, hDiv, hTake, _⟩, hTail⟩ := hOld
    obtain ⟨hRead, hLen, hNorm, hVal⟩ := hHead
    obtain ⟨hRecords, hPrepared⟩ := ih (record+3) hTail (by
      intro z hz he
      apply hHeaders z
      · omega
      · simp only [List.length_cons, Nat.cast_succ]; omega)
    refine ⟨⟨⟨(hHeaders _ (by omega) (by simp)).trans hBase,
      (hHeaders _ (by omega) (by simp; omega)).trans hDiv,
      (hHeaders _ (by omega) (by simp; omega)).trans hTake, hRead⟩, hRecords⟩,
      .cons ⟨rfl, rfl, hLen, hNorm, hVal⟩ hPrepared⟩

private theorem samplerGeometry_fromBases {C : Type*} (layout : SamplerTraversalLayout)
    (limit : ℤ) (events updated : List (SamplerCacheEvent C))
    (hMap : updated.map SamplerCacheEvent.base = events.map SamplerCacheEvent.base)
    (hGeo : samplerCacheGeometry layout limit events) :
    samplerCacheGeometry layout limit updated := by
  induction events generalizing updated with
  | nil => cases updated <;> simp_all [samplerCacheGeometry]
  | cons event tail ih =>
    cases updated with
    | nil => simp at hMap
    | cons new rest =>
      simp only [List.map_cons, List.cons.injEq] at hMap
      obtain ⟨ha, hb, hs, ht⟩ := hGeo
      refine ⟨by rwa [hMap.1], by rwa [hMap.1], ?_, ih rest hMap.2 ht⟩
      intro later he
      have hm : later.base ∈ tail.map SamplerCacheEvent.base := hMap.2 ▸ List.mem_map_of_mem he
      obtain ⟨old, ho, hh⟩ := List.mem_map.mp hm
      rw [hMap.1, ← hh]
      exact hs old ho

private theorem samplerDecision_factor_le_sum {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (denominator rate cap bound : ℕ)
    (remaining : Finset C) (c : C) (events : List (SamplerCacheEvent C))
    (event : SamplerCacheEvent C) (he : event ∈ events) :
    samplerErasedMass remaining c denominator rate cap bound event * event.take c ≤
      (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum := by
  have hm := List.mem_map_of_mem
    (f := fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take) he
  simpa only [samplerEventCharge, Nat.mul_comm] using List.le_sum_of_mem hm

/-- Compare the branch sums, then commit updated take weights only on
the take route. The skip route retains the already exact cache quotient. -/
def samplerCheckCommit (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerDecisionBlock entry skipTarget (entry+170) ++ samplerCommitRewind ++
    samplerCommitTraversal (entry+173) ++ [.bltz 8 takeTarget]

private theorem samplerForall₂_right {A B : Type*} {rel : A → B → Prop}
    {as : List A} {bs : List B} (h : List.Forall₂ rel as bs) (b : B) (hb : b ∈ bs) :
    ∃ a ∈ as, rel a b := by
  induction h with
  | nil => simp at hb
  | @cons a b' as bs hrel _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨a, by simp, hrel⟩
    · obtain ⟨a', ha', hr⟩ := ih hb'
      exact ⟨a', by simp [ha'], hr⟩

set_option maxHeartbeats 1000000 in
/-- The complete candidate transition computes the exact comparison
and retains, for each event, the cache for the selected prior weight. -/
theorem samplerCheckCommit_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t skipTarget takeTarget : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (m : ℤ → BitVec w) (record : ℤ)
    (events : List (SamplerCacheEvent C))
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hReserved : 31 ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ) ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧ event.take c ≤ 2 ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1)
    (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ)))
    (hFitX : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).skip).sum
        < (2^layout.depth)^layout.width)
    (hFitY : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum
        < (2^layout.depth)^layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let P := before ++ samplerCheckCommit before.length skipTarget takeTarget ++ after
    let checkCost := (7*layout.width+5) +
      (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)
    let commitCost := (14*layout.width+19)*events.length+6
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let skip := skipSum ≤ takeSum
    let target := if skip then skipTarget else takeTarget
    ∃ (result : ℤ → BitVec w),
      (∀ output, EndStatement.exec P t target result = some output →
        EndStatement.exec P (t+checkCost+commitCost) before.length m = some output) ∧
      (∃ updated : List (List ℕ), List.Forall₂ (fun event digits =>
        event.read result digits ∧ digits.length = layout.width ∧
        (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
          alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
            (if skip then event.weight else event.weight*event.take c) event.take)
        events updated) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 29 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → result z = m z) := by
  let e := before.length
  let check := samplerDecisionBlock e skipTarget (e+170)
  let pre := before ++ check
  let cpre := pre ++ samplerCommitRewind
  let cblock := samplerCommitTraversal cpre.length
  let endpre := cpre ++ cblock
  let tail := [.bltz 8 takeTarget] ++ after
  let P := endpre ++ tail
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let radix := (2 : ℕ)^layout.depth
  let commitCost := (14*layout.width+19)*events.length+6
  let skipSum := (events.map fun event => (charge event).skip).sum
  let takeSum := (events.map fun event => (charge event).take).sum
  have hpre : pre.length = e+170 := by simp [pre, e, check, samplerDecisionBlock_length]
  have hcpre : cpre.length = e+173 := by simp [cpre, hpre, samplerCommitRewind]
  have hendpre : endpre.length = e+205 := by simp [endpre,cblock,hcpre,samplerCommitTraversal_length]
  have hProgram : before ++ samplerCheckCommit e skipTarget takeTarget ++ after = P := by
    unfold P endpre cblock
    rw [hcpre]
    simp only [cpre, pre, check, tail, samplerCheckCommit, List.append_assoc]
  let checkTail := samplerCommitRewind ++ cblock ++ tail
  obtain ⟨checked, _, _, hChecked, _, _, _, _, _, _, ⟨quotients,hQuot⟩, hFrame⟩ :=
    samplerDecisionBlock_continue before checkTail layout denominator rate cap bound bits
      (t+commitCost) skipTarget (e+170) remaining c hc m record events hRate hDen hw hWidth
      hDepth hNum hRecord hRecordEnd hGeom hCacheAfter hData hRecords hZero hOne hJump
      mDepth mTable mRadix mLeft mRight mWidth mCursor mCount hFitX hFitY
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  have hPcheck : before ++ samplerDecisionBlock before.length skipTarget (e+170) ++ checkTail = P := by
    simp only [P, endpre, cpre, pre, check, e, checkTail, List.append_assoc]
  dsimp only at hChecked ⊢
  rw [hProgram]
  rw [hPcheck] at hChecked
  by_cases hs : skipSum ≤ takeSum
  · refine ⟨checked, ?_, ⟨quotients, hQuot.imp ?_⟩, hFrame⟩
    · intro output hout
      have hdone := samplerExec_mono P (extra := commitCost) (by
        simpa only [skipSum, takeSum, charge, hs, ite_true] using hout)
      have hdone' := hChecked output (by simpa only [skipSum, takeSum, charge, hs, ite_true] using hdone)
      simpa only [commitCost, charge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdone'
    · intro event digits h
      simpa only [skipSum, takeSum, charge, hs, ite_true, samplerErasedMass] using h
  · let rewound := samplerCommitRewound checked
    have hKeepReg (z : ℤ) (hz : z = 8 ∨ z = 23 ∨ z = 24 ∨ z = 29 ∨ z = 30) :
        checked z = m z := by
      apply hFrame <;> try omega
      intro event he
      have := hCacheAfter event he
      omega
    have hRewoundMem (z : ℤ) (hz : 29 ≤ z) : rewound z = checked z := by
      simp [rewound, samplerCommitRewound, show z ≠ 28 by omega,
        show z ≠ 27 by omega, show z ≠ 5 by omega]
    have hHeaders (z : ℤ) (hz : record ≤ z) (he : z < record+3*(events.length : ℤ)) :
        rewound z = m z := by
      refine (hRewoundMem z (by omega)).trans (hFrame z (by omega) (by omega)
        (by omega) (by omega) ?_)
      intro event hmem
      have := hCacheAfter event hmem
      omega
    have hQuot' : List.Forall₂ (fun event digits =>
        event.read rewound digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
        radixDigitsValue radix digits.reverse =
          samplerErasedMass remaining c denominator rate cap bound event) events quotients := by
      have lift : ∀ es qs, (∀ event ∈ es, 29 ≤ event.base) →
          List.Forall₂ (fun event digits =>
            event.read checked digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
            radixDigitsValue radix digits.reverse =
              samplerErasedMass remaining c denominator rate cap bound event) es qs →
          List.Forall₂ (fun event digits =>
            event.read rewound digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
            radixDigitsValue radix digits.reverse =
              samplerErasedMass remaining c denominator rate cap bound event) es qs := by
        intro es qs hBases hall
        induction hall with
        | nil => exact .nil
        | @cons event digits es qs hh _ ih =>
          obtain ⟨hRead,hLen,hNorm,hVal⟩ := hh
          refine .cons ⟨?_,hLen,hNorm,hVal⟩ (ih (fun a ha => hBases a (by simp [ha])))
          intro j hj
          have hb := hBases event (by simp)
          exact (hRewoundMem _ (by omega)).trans (hRead j hj)
      exact lift events quotients (fun a ha => by have := hCacheAfter a ha; omega) hQuot
    let prepared := List.zipWith samplerCommitInput events quotients
    obtain ⟨hPreparedRecords, hPrepared⟩ :=
      samplerCommitInput_prepare layout denominator rate cap bound remaining c m rewound record
        events quotients hRecords hHeaders hQuot'
    have hMap : prepared.map SamplerCacheEvent.base = events.map SamplerCacheEvent.base := by
      have hProjection : ∀ es ps : List (SamplerCacheEvent C),
          List.Forall₂ (fun event updated => updated.base = event.base ∧ updated.take = event.take ∧
            updated.digits.length = layout.width ∧ (∀ d ∈ updated.digits, d < radix) ∧
            radixDigitsValue radix updated.digits.reverse =
              samplerErasedMass remaining c denominator rate cap bound event) es ps →
          ps.map SamplerCacheEvent.base = es.map SamplerCacheEvent.base := by
        intro es ps hh
        induction hh with
        | nil => rfl
        | cons h _ ih => simp only [List.map_cons, h.1, ih]
      exact hProjection events prepared hPrepared
    have hPreparedLen : prepared.length = events.length := by
      simpa using congrArg List.length hMap
    have hPreparedAfter (a : SamplerCacheEvent C) (ha : a ∈ prepared) :
        record+3*(prepared.length : ℤ) ≤ a.base := by
      obtain ⟨old, ho, hh⟩ := samplerForall₂_right hPrepared a ha
      rw [hh.1,hPreparedLen]
      exact hCacheAfter old ho
    have hPreparedData (a : SamplerCacheEvent C) (ha : a ∈ prepared) :
        a.digits.length = layout.width ∧ (∀ d ∈ a.digits, d < radix) ∧ a.take c ≤ 2 ∧
        radixDigitsValue radix a.digits.reverse * a.take c < radix^layout.width := by
      obtain ⟨old, ho, _, hTake, hLen, hNorm, hVal⟩ := samplerForall₂_right hPrepared a ha
      refine ⟨hLen,hNorm,by rw [hTake]; exact (hData old ho).2.2.1, ?_⟩
      rw [hTake,hVal]
      exact lt_of_le_of_lt (samplerDecision_factor_le_sum layout denominator rate cap bound
        remaining c events old ho) hFitY
    obtain ⟨result, outputs, steps, hSteps, hCommit, hOutputs, _, _, hCommitFrame⟩ :=
      samplerCommitTraversal_continue cpre tail layout rewound record radix denominator rate c
        prepared (by omega) hWidth (by positivity) (by rwa [hPreparedLen]) (by omega)
        (by rwa [hPreparedLen]) (samplerGeometry_fromBases _ _ _ _ hMap hGeom)
        hPreparedAfter hPreparedData hPreparedRecords
        (by simpa [rewound,samplerCommitRewound] using (hKeepReg 29 (by decide)).trans mRecordHome)
        (by simpa [rewound,samplerCommitRewound,hPreparedLen] using (hKeepReg 30 (by decide)).trans mCountHome)
        (by simpa [rewound,samplerCommitRewound] using (hKeepReg 23 (by decide)).trans mWidth)
        (by
          change rewound 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ)
          change checked 24 = _
          exact (hKeepReg 24 (by decide)).trans mRadix)
        (by simpa [rewound,samplerCommitRewound,hKeepReg 8 (by decide)] using hJump)
    refine ⟨result, ?_, ⟨outputs, ?_⟩, ?_⟩
    · intro output hout
      have h₈ : (result 8).toInt < 0 := by
        rw [hCommitFrame 8 (by decide) (fun a ha => by have := hPreparedAfter a ha; omega)]
        simpa [rewound,samplerCommitRewound,hKeepReg 8 (by decide)] using hJump
      have hLast : P.getD (e+205) .reject = .bltz 8 takeTarget := by
        rw [← hendpre]
        simp [P,tail]
      have hjump : EndStatement.exec P (t+1) (e+205) result = some output := by
        simp only [EndStatement.exec, hLast, h₈, ite_true]
        simpa only [skipSum,takeSum,charge,hs,ite_false] using hout
      have hRunCommit : EndStatement.exec P (t+1+steps) cpre.length rewound = some output := by
        have hrun := hCommit (t+1)
        change EndStatement.exec P _ _ _ = EndStatement.exec P _ _ _ at hrun
        rw [hcpre,show e+173+32 = e+205 by omega] at hrun
        rw [hcpre]
        exact hrun.trans hjump
      have hrewind := samplerCommitRewind_continue pre (cblock ++ tail) checked (t+1+steps)
      dsimp only at hrewind
      have hrewind' : EndStatement.exec P (t+1+steps+3) pre.length checked =
          EndStatement.exec P (t+1+steps) cpre.length rewound := by
        simpa only [P,endpre,cpre,rewound,List.append_assoc,samplerCommitRewind,
          List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hrewind
      have hRun := hrewind'.trans hRunCommit
      have hPad := samplerExec_mono P (extra := commitCost-(steps+4)) hRun
      have hStepBound : steps+4 ≤ commitCost := by
        rw [hPreparedLen] at hSteps
        dsimp [commitCost]
        omega
      have hBudget : t+1+steps+3+(commitCost-(steps+4)) = t+commitCost := by omega
      rw [hBudget,hpre] at hPad
      have hdone := hChecked output (by simpa only [skipSum,takeSum,charge,hs,ite_false] using hPad)
      simpa only [commitCost,charge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hdone
    · have lift : ∀ es ps outs,
          List.Forall₂ (fun event updated : SamplerCacheEvent C =>
            updated.base = event.base ∧ updated.take = event.take ∧
            updated.digits.length = layout.width ∧ (∀ d ∈ updated.digits, d < radix) ∧
            radixDigitsValue radix updated.digits.reverse =
              samplerErasedMass remaining c denominator rate cap bound event) es ps →
          List.Forall₂ (fun event digits =>
            event.read result digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
            radixDigitsValue radix digits.reverse =
              radixDigitsValue radix event.digits.reverse * event.take c) ps outs →
          List.Forall₂ (fun event digits =>
            event.read result digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < radix) ∧
            radixDigitsValue radix digits.reverse =
              alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
                (event.weight*event.take c) event.take) es outs := by
        intro es ps outs h₁ h₂
        induction h₁ generalizing outs with
        | nil => cases h₂; exact .nil
        | @cons old new es ps h₁head _ ih =>
          cases h₂ with
          | cons h₂head h₂tail =>
            obtain ⟨hBase,hTake,_,_,hVal⟩ := h₁head
            obtain ⟨hRead,hLen,hNorm,hMul⟩ := h₂head
            refine .cons ⟨?_, hLen, hNorm, ?_⟩ (ih _ h₂tail)
            · simpa only [SamplerCacheEvent.read,hBase] using hRead
            · rw [hMul,hTake,hVal]
              simp only [samplerErasedMass,alignedSamplingIntegerTerm]
              ring
      simpa only [skipSum,takeSum,charge,hs,ite_false] using lift events prepared outputs hPrepared hOutputs

    · intro z hz hl hr ht hcs
      have hskip : ∀ a ∈ prepared, z < a.base ∨ a.base+layout.width ≤ z := by
        intro a ha
        obtain ⟨e', he', hb, _⟩ := samplerForall₂_right hPrepared a ha
        rw [hb]
        exact hcs e' he'
      have hpreFrame : rewound z = checked z := by
        simp [rewound, samplerCommitRewound, show z ≠ 28 by omega,
          show z ≠ 27 by omega, show z ≠ 5 by omega]
      exact (hCommitFrame z hz hskip).trans (hpreFrame.trans (hFrame z hz hl hr ht hcs))

end APSPResearch

end

/-! ### merged from `SamplerCandidateAdvance` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The next candidate's record table follows the current table. The
negative event count in register 30 supplies the three-word stride per
event. Restore the traversal cursor/count and the reset constants. -/
def samplerCandidateAdvance : List EndStatement.Instr :=
  [.sub 29 29 30, .sub 29 29 30, .sub 29 29 30, .sub 5 5 5,
    .one 7, .add 27 29 5, .add 28 30 5]

def samplerCandidateReady {w : ℕ} (m : ℤ → BitVec w) (record : ℤ) (n : ℕ)
    (z : ℤ) : BitVec w :=
  if z = 28 then m 30 else if z = 27 then BitVec.ofInt w (record+3*n)
  else if z = 7 then 1 else if z = 5 then 0
  else if z = 29 then BitVec.ofInt w (record+3*n) else m z

theorem samplerCandidateAdvance_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (record : ℤ) (n t : ℕ)
    (hhome : m 29 = BitVec.ofInt w record)
    (hcount : m 30 = BitVec.ofInt w (-(n : ℤ))) :
    let P := before ++ samplerCandidateAdvance ++ after
    EndStatement.exec P (t+7) before.length m =
      EndStatement.exec P t (before.length+7) (samplerCandidateReady m record n) := by
  dsimp only
  let P := before ++ samplerCandidateAdvance ++ after
  have h₀ : P.getD before.length .reject = .sub 29 29 30 := by simp [P, samplerCandidateAdvance]
  have h₁ : P.getD (before.length+1) .reject = .sub 29 29 30 := by simp [P, samplerCandidateAdvance]
  have h₂ : P.getD (before.length+2) .reject = .sub 29 29 30 := by simp [P, samplerCandidateAdvance]
  have h₃ : P.getD (before.length+3) .reject = .sub 5 5 5 := by simp [P, samplerCandidateAdvance]
  have h₄ : P.getD (before.length+4) .reject = .one 7 := by simp [P, samplerCandidateAdvance]
  have h₅ : P.getD (before.length+5) .reject = .add 27 29 5 := by simp [P, samplerCandidateAdvance]
  have h₆ : P.getD (before.length+6) .reject = .add 28 30 5 := by simp [P, samplerCandidateAdvance]
  have hz (u : BitVec w) : u + BitVec.ofNat w 0 = u := by change u+0 = u; simp
  have hsub (d : ℤ) : BitVec.ofInt w d - BitVec.ofInt w (-(n : ℤ)) =
      BitVec.ofInt w (d+n) := by
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, Int.neg_neg, ← BitVec.ofInt_add]
  have hsum : record+(n : ℤ)+n+n = record+3*n := by omega
  change EndStatement.exec P (t+7) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, h₆, Int.reduceEq,
    ite_false, ite_true, hhome, hcount, hsub, hsum, BitVec.sub_self, hz]
  congr 1
  funext z
  by_cases h29 : z = 29 <;> by_cases h28 : z = 28 <;> by_cases h27 : z = 27 <;>
    by_cases h7 : z = 7 <;> by_cases h5 : z = 5 <;>
    simp_all [samplerCandidateReady]

/-- Both branches use the same advance code, then continue along their
own entry, so a caller may record the chosen candidate on the take route. -/
def samplerCandidateAdvanceTo (target : ℕ) : List EndStatement.Instr :=
  samplerCandidateAdvance ++ [.bltz 8 target]

theorem samplerCandidateAdvanceTo_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (record : ℤ) (n t target : ℕ)
    (hhome : m 29 = BitVec.ofInt w record) (hcount : m 30 = BitVec.ofInt w (-(n : ℤ)))
    (hjump : (m 8).toInt < 0) :
    let P := before ++ samplerCandidateAdvanceTo target ++ after
    EndStatement.exec P (t+8) before.length m =
      EndStatement.exec P t target (samplerCandidateReady m record n) := by
  dsimp only
  let pre := before ++ samplerCandidateAdvance
  let P := pre ++ [.bltz 8 target] ++ after
  have hp : pre.length = before.length+7 := by simp [pre, samplerCandidateAdvance]
  have hi : P.getD (before.length+7) .reject = .bltz 8 target := by rw [← hp]; simp [P]
  have hStart := samplerCandidateAdvance_continue before ([.bltz 8 target] ++ after)
    m record n (t+1) hhome hcount
  dsimp only at hStart
  have hJump : EndStatement.exec P (t+1) (before.length+7) (samplerCandidateReady m record n) =
      EndStatement.exec P t target (samplerCandidateReady m record n) := by
    have hn : ((samplerCandidateReady m record n) 8).toInt < 0 := by
      simpa [samplerCandidateReady] using hjump
    simp only [EndStatement.exec, hi, hn, ite_true]
  simpa only [P, pre, samplerCandidateAdvanceTo, List.append_assoc, Nat.add_assoc] using
    (show EndStatement.exec P (t+1+7) before.length m = _ from
      (by simpa only [P, pre, List.append_assoc] using hStart :
        EndStatement.exec P (t+1+7) before.length m = _)).trans hJump

theorem samplerCheckCommit_length (entry skipTarget takeTarget : ℕ) :
    (samplerCheckCommit entry skipTarget takeTarget).length = 206 := by
  simp [samplerCheckCommit, samplerDecisionBlock_length, samplerCommitRewind,
    samplerCommitTraversal_length]

/-- A greedy sampler round finishes with the next candidate table ready
on both routes. Each route provides its own continuation target. -/
def samplerGreedyRound (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerCheckCommit entry (entry+206) (entry+214) ++
    samplerCandidateAdvanceTo skipTarget ++ samplerCandidateAdvanceTo takeTarget

theorem samplerGreedyRound_length (entry skipTarget takeTarget : ℕ) :
    (samplerGreedyRound entry skipTarget takeTarget).length = 222 := by
  simp [samplerGreedyRound, samplerCheckCommit_length, samplerCandidateAdvanceTo,
    samplerCandidateAdvance]

/-- One concrete runtime round supplies the invariant for the next
candidate: exact committed caches, next-table cursor and event count,
and the reset constants. -/
theorem samplerGreedyRound_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t skipTarget takeTarget : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (m : ℤ → BitVec w) (record : ℤ)
    (events : List (SamplerCacheEvent C))
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hReserved : 31 ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ) ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧ event.take c ≤ 2 ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1)
    (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ)))
    (hFitX : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).skip).sum
        < (2^layout.depth)^layout.width)
    (hFitY : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum
        < (2^layout.depth)^layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let P := before ++ samplerGreedyRound before.length skipTarget takeTarget ++ after
    let checkCost := (7*layout.width+5) +
      (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)
    let commitCost := (14*layout.width+19)*events.length+6
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let skip := skipSum ≤ takeSum
    let target := if skip then skipTarget else takeTarget
    ∃ (result : ℤ → BitVec w),
      (∀ output, EndStatement.exec P t target result = some output →
        EndStatement.exec P (t+checkCost+commitCost+8) before.length m = some output) ∧
      (∃ updated : List (List ℕ), List.Forall₂ (fun event digits =>
        event.read result digits ∧ digits.length = layout.width ∧
        (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
          alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
            (if skip then event.weight else event.weight*event.take c) event.take)
        events updated) ∧
      result 29 = BitVec.ofInt w (record+3*(events.length : ℤ)) ∧
      result 27 = result 29 ∧ result 30 = m 30 ∧ result 28 = m 30 ∧
      result 5 = 0 ∧ result 7 = BitVec.ofInt w 1 ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 31 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → result z = m z) := by
  let pc := before.length
  let first := before ++ samplerCheckCommit pc (pc+206) (pc+214)
  let second := first ++ samplerCandidateAdvanceTo skipTarget
  let tail := samplerCandidateAdvanceTo skipTarget ++ samplerCandidateAdvanceTo takeTarget ++ after
  let P := before ++ samplerGreedyRound pc skipTarget takeTarget ++ after
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let skip := (events.map fun e => (charge e).skip).sum ≤ (events.map fun e => (charge e).take).sum
  have hfirst : first.length = pc+206 := by simp [first, pc, samplerCheckCommit_length]
  have hsecond : second.length = pc+214 := by
    simp [second, hfirst, samplerCandidateAdvanceTo, samplerCandidateAdvance]
  obtain ⟨checked, hRun, ⟨quotients,hQuot⟩, hFrame⟩ :=
    samplerCheckCommit_continue before tail layout denominator rate cap bound bits (t+8)
      (pc+206) (pc+214) remaining c hc m record events hRate hDen hw hWidth hDepth hNum hReserved
      hRecord hRecordEnd hGeom hCacheAfter hData hRecords hZero hOne hJump
      mDepth mTable mRadix mLeft mRight mWidth mCursor mCount mRecordHome mCountHome hFitX hFitY
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  have hKeep (z : ℤ) (hz : z = 8 ∨ z = 29 ∨ z = 30) : checked z = m z := by
    apply hFrame <;> try omega
    intro event he
    have := hCacheAfter event he
    omega
  let result := samplerCandidateReady checked record events.length
  have hready (z : ℤ) (hz : z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 31 ≤ z) :
      result z = checked z := by
    simp [result,samplerCandidateReady,show z ≠ 28 by omega,show z ≠ 27 by omega,
      show z ≠ 7 by omega,show z ≠ 5 by omega,show z ≠ 29 by omega]
  have hprogram : before ++ samplerCheckCommit before.length (pc+206) (pc+214) ++ tail = P := by
    simp only [P, pc, samplerGreedyRound, tail, List.append_assoc]
  dsimp only at hRun ⊢
  rw [hprogram] at hRun
  refine ⟨result, ?_, ⟨quotients, ?_⟩, by simp [result,samplerCandidateReady], rfl, ?_, ?_,
    by simp [result,samplerCandidateReady], by simp [result,samplerCandidateReady], ?_⟩
  · intro output hout
    have hhome := (hKeep 29 (by decide)).trans mRecordHome
    have hcount := (hKeep 30 (by decide)).trans mCountHome
    have hjump : (checked 8).toInt < 0 := by rwa [hKeep 8 (by decide)]
    have hAdvance : EndStatement.exec P (t+8)
        (if skip then pc+206 else pc+214) checked =
        EndStatement.exec P t (if skip then skipTarget else takeTarget) result := by
      by_cases hs : skip
      · have hh := samplerCandidateAdvanceTo_continue first
          (samplerCandidateAdvanceTo takeTarget ++ after) checked record events.length
          t skipTarget hhome hcount hjump
        simpa only [if_pos hs,P,first,pc,samplerGreedyRound,List.append_assoc,hfirst,result] using hh
      · have hh := samplerCandidateAdvanceTo_continue second after checked record events.length
          t takeTarget hhome hcount hjump
        dsimp only at hh
        rw [hsecond] at hh
        simpa only [if_neg hs,P,second,first,pc,samplerGreedyRound,List.append_assoc,result] using hh
    have hdone := hRun output (hAdvance.trans hout)
    simpa only [P,pc,charge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hdone
  · have lift : ∀ (es : List (SamplerCacheEvent C)) (qs : List (List ℕ)), (∀ event ∈ es, 31 ≤ event.base) →
        List.Forall₂ (fun event digits =>
          event.read checked digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < 2^layout.depth) ∧
          radixDigitsValue (2^layout.depth) digits.reverse =
            alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
              (if skip then event.weight else event.weight*event.take c) event.take) es qs →
        List.Forall₂ (fun event digits =>
          event.read result digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < 2^layout.depth) ∧
          radixDigitsValue (2^layout.depth) digits.reverse =
            alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
              (if skip then event.weight else event.weight*event.take c) event.take) es qs := by
      intro es qs hBases hq
      induction hq with
      | nil => exact .nil
      | @cons event digits es qs h _ ih =>
        obtain ⟨hRead,hLen,hNorm,hVal⟩ := h
        refine .cons ⟨?_,hLen,hNorm,hVal⟩ (ih (fun event he => hBases event (by simp [he])))
        intro j hj
        have := hBases event (by simp)
        exact (hready _ (by omega)).trans (hRead j hj)
    exact lift events quotients (fun event he => by have := hCacheAfter event he; omega) hQuot
  · exact hKeep 30 (by decide)
  · exact hKeep 30 (by decide)
  · intro z hz hl hr ht hc
    exact (hready z hz).trans (hFrame z (by omega) hl hr ht hc)

end APSPResearch

end

/-! ### merged from `SamplerDecisionSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private theorem samplerEventList_sum_indexed {E : Type*} (events : List E) (f : E → ℕ) :
    (events.map f).sum = ∑ i : Fin events.length, f events[i] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  simp only [Fin.getElem_fin]

/-- Compare the two machine-event totals against the conditional
potentials at the same sampler decision. Indexing by record position
counts each record exactly once. -/
theorem samplerDecision_sums_le_iff_potential {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (events : List (SamplerCacheEvent C))
    (remaining : Finset C) (c : C) (denominator rate cap bound : ℕ)
    (hRate : rate < denominator) (hbound : bound ≤ cap) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let branch := remaining.erase c
    let take (i : Fin events.length) (x : C) := (events[i].take x : ℚ)
    let weight (i : Fin events.length) := (events[i].weight : ℚ) / 2^bound
    (events.map fun e => (charge e).skip).sum ≤ (events.map fun e => (charge e).take).sum ↔
      alignedSamplingPotential branch Finset.univ ((rate : ℚ) / denominator)
        (fun _ _ => 1) take weight ≤
      alignedSamplingPotential branch Finset.univ ((rate : ℚ) / denominator)
        (fun _ _ => 1) take (fun i => weight i * take i c) := by
  let event (i : Fin events.length) := events[i]
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let branch := remaining.erase c
  have hleft : (events.map fun e => (charge e).skip).sum =
      ∑ i : Fin events.length, alignedSamplingIntegerTerm branch denominator rate cap bound
        (event i).weight (event i).take := samplerEventList_sum_indexed events _
  have hright : (events.map fun e => (charge e).take).sum =
      ∑ i : Fin events.length, alignedSamplingIntegerTerm branch denominator rate cap bound
        ((event i).weight * (event i).take c) (event i).take := by
    rw [samplerEventList_sum_indexed]
    apply Finset.sum_congr rfl
    intro i _
    simp only [charge, event, samplerEventCharge, samplerErasedMass, branch, alignedSamplingIntegerTerm]
    ac_rfl
  change (events.map fun e => (charge e).skip).sum ≤ (events.map fun e => (charge e).take).sum ↔ _
  rw [hleft, hright]
  have hmain := alignedSamplingPotential_le_iff_integer branch (Finset.univ : Finset (Fin events.length))
    denominator rate cap (fun _ => bound) (fun i => (event i).weight)
    (fun i => (event i).weight * (event i).take c) (fun i => (event i).take)
    (by omega) hRate.le (fun _ _ => hbound)
  simpa only [Nat.cast_mul, mul_div_right_comm, event, branch] using hmain.symm

/-- The branch target returned by the raw decision block is the one
prescribed by the conditional potential, with equality routed to skip. -/
theorem samplerDecision_target_eq_potential {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (events : List (SamplerCacheEvent C))
    (remaining : Finset C) (c : C) (denominator rate cap bound skipTarget takeTarget : ℕ)
    (hRate : rate < denominator) (hbound : bound ≤ cap) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let branch := remaining.erase c
    let take (i : Fin events.length) (x : C) := (events[i].take x : ℚ)
    let weight (i : Fin events.length) := (events[i].weight : ℚ) / 2^bound
    (if (events.map fun e => (charge e).skip).sum ≤ (events.map fun e => (charge e).take).sum
      then skipTarget else takeTarget) =
    (if alignedSamplingPotential branch Finset.univ ((rate : ℚ) / denominator)
        (fun _ _ => 1) take weight ≤
      alignedSamplingPotential branch Finset.univ ((rate : ℚ) / denominator)
        (fun _ _ => 1) take (fun i => weight i * take i c)
      then skipTarget else takeTarget) := by
  exact if_congr (samplerDecision_sums_le_iff_potential layout events remaining c
    denominator rate cap bound hRate hbound) rfl rfl

end APSPResearch

end

/-! ### merged from `SamplerGreedyInvariant` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private theorem samplerVectorSum_eq {A : Type*} (events : List A) (f : A → ℕ) :
    (Vector.ofFn (fun i : Fin events.length => f events[i])).toList.sum = (events.map f).sum := by
  rw [Vector.toList_ofFn]
  change (List.ofFn fun i : Fin events.length => f events[i.val]).sum = _
  rw [List.ofFn_getElem_eq_map]

private theorem samplerVector_getOfFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

/-- The two arrays computed by a greedy RAM round are the skip and take
arrays in the indexed integer selector. This identifies the comparison
and the committed cache used at the next candidate. -/
theorem samplerGreedyRound_integerStep {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (events : List (SamplerCacheEvent C))
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (denominator rate cap bound : ℕ) (hRate : rate < denominator)
    (current : Vector ℕ events.length)
    (stored : ∀ i : Fin events.length, current.get i =
      alignedSamplingIntegerTerm remaining denominator rate cap bound events[i].weight events[i].take) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let take (i : Fin events.length) := events[i].take
    let skip := Vector.ofFn fun i =>
      current.get i / (denominator-rate+rate*take i c)
    let chosen := Vector.ofFn fun i => skip.get i * take i c
    let doSkip := (events.map fun e => (charge e).skip).sum ≤ (events.map fun e => (charge e).take).sum
    (doSkip ↔ skip.toList.sum ≤ chosen.toList.sum) ∧
    ∀ i : Fin events.length,
      (if doSkip then skip.get i else chosen.get i) =
        alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
          (if doSkip then events[i].weight else events[i].weight*take i c) (take i) := by
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let take (i : Fin events.length) := events[i].take
  let skip := Vector.ofFn fun i => current.get i / (denominator-rate+rate*take i c)
  let chosen := Vector.ofFn fun i => skip.get i * take i c
  have hs (i : Fin events.length) : skip.get i = (charge events[i]).skip := by
    simp only [skip, samplerVector_getOfFn, stored, charge, samplerEventCharge, samplerErasedMass,
      alignedSamplingIntegerTerm, take]
    let d := denominator-rate+rate*events[i].take c
    let initial := 2^(cap-bound)*events[i].weight
    let numerator := ∏ x ∈ remaining.erase c, (denominator-rate+rate*events[i].take x)
    rw [← Finset.mul_prod_erase remaining (fun x => denominator-rate+rate*events[i].take x) hc]
    have hd : 0 < d := Nat.add_pos_left (Nat.sub_pos_of_lt hRate) _
    change initial*(d*numerator)/d = initial*numerator
    rw [← mul_assoc, mul_comm initial d, mul_assoc, Nat.mul_div_cancel_left _ hd]
  have ht (i : Fin events.length) : chosen.get i = (charge events[i]).take := by
    simp only [chosen, samplerVector_getOfFn, hs, charge, samplerEventCharge, take]
    exact Nat.mul_comm _ _
  have hsum (a : Vector ℕ events.length) (f : SamplerCacheEvent C → ℕ)
      (h : ∀ i : Fin events.length, a.get i = f events[i]) :
      a.toList.sum = (events.map f).sum := by
    have ha : a = Vector.ofFn (fun i : Fin events.length => f events[i]) := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn]
      exact h ⟨i,hi⟩
    rw [ha, samplerVectorSum_eq]
  dsimp only
  change ((events.map (fun e => (charge e).skip)).sum ≤
      (events.map (fun e => (charge e).take)).sum ↔ skip.toList.sum ≤ chosen.toList.sum) ∧ _
  refine ⟨?_, ?_⟩
  · rw [hsum skip (fun e => (charge e).skip) hs, hsum chosen (fun e => (charge e).take) ht]
  · intro i
    change (if _ then skip.get i else chosen.get i) = _
    split
    · exact hs i
    · rw [ht]
      simp only [charge, samplerEventCharge, samplerErasedMass, alignedSamplingIntegerTerm]
      ac_rfl

/-- Execution certificates for a sequence of greedy rounds. Each branch
uses the RAM address of its own continuation, and the operation budget
is charged once for each scheduled candidate. -/
inductive SamplerGreedyRAMTrace {C : Type*} [DecidableEq C] {w n : ℕ}
    (P : List EndStatement.Instr) (denominator rate : ℕ) (take : Fin n → C → ℕ)
    (exit t : ℕ) : List C → Vector ℕ n → ℕ → (ℤ → BitVec w) →
      List C → (ℤ → BitVec w) → ℕ → Prop
  | done (current : Vector ℕ n) (m : ℤ → BitVec w) :
      SamplerGreedyRAMTrace P denominator rate take exit t [] current exit m [] m 0
  | step (c : C) (tail : List C) (current : Vector ℕ n) (entry nextEntry : ℕ)
      (m next final : ℤ → BitVec w) (selected : List C) (steps restSteps : ℕ)
      (run : ∀ output, EndStatement.exec P (t+restSteps) nextEntry next = some output →
        EndStatement.exec P (t+restSteps+steps) entry m = some output)
      (rest :
        let skip := Vector.ofFn fun e => current.get e / (denominator-rate+rate*take e c)
        let chosen := Vector.ofFn fun e => skip.get e * take e c
        SamplerGreedyRAMTrace P denominator rate take exit t tail
          (if skip.toList.sum ≤ chosen.toList.sum then skip else chosen)
          nextEntry next selected final restSteps) :
      SamplerGreedyRAMTrace P denominator rate take exit t (c :: tail) current entry m
        (let skip := Vector.ofFn fun e => current.get e / (denominator-rate+rate*take e c)
         let chosen := Vector.ofFn fun e => skip.get e * take e c
         if skip.toList.sum ≤ chosen.toList.sum then selected else c :: selected)
        final (restSteps+steps)

/-- A sequence of verified round transitions returns exactly the greedy
integer selector's list and composes their actual RAM continuations. -/
theorem SamplerGreedyRAMTrace.correct {C : Type*} [DecidableEq C] {w n : ℕ}
    {P : List EndStatement.Instr} {denominator rate : ℕ} {take : Fin n → C → ℕ}
    {exit t : ℕ} {schedule : List C} {current : Vector ℕ n} {entry : ℕ}
    {m : ℤ → BitVec w} {selected : List C} {final : ℤ → BitVec w} {steps : ℕ}
    (trace : SamplerGreedyRAMTrace P denominator rate take exit t schedule current entry m selected final steps) :
    selected = (alignedSampleChoicesIntegerWork denominator rate take schedule current).1 ∧
    (∀ output, EndStatement.exec P t exit final = some output →
      EndStatement.exec P (t+steps) entry m = some output) := by
  induction trace with
  | done current m => simp [alignedSampleChoicesIntegerWork]
  | step c tail current entry nextEntry m next final selected steps restSteps run rest ih =>
    refine ⟨?_, fun output hout => ?_⟩
    · simp only [alignedSampleChoicesIntegerWork]
      split
      · rename_i h
        simpa only [h, ite_true] using ih.1
      · rename_i h
        simp only [h, ite_false] at ih ⊢
        exact congrArg (List.cons c) ih.1
    · simpa only [Nat.add_assoc] using run output (ih.2 output hout)

/-- The previously formalized exact-integer refinement transfers a
certified runtime greedy trace to the conditional-potential selector. -/
theorem SamplerGreedyRAMTrace.selected_eq {C : Type*} [DecidableEq C] {w n : ℕ}
    {P : List EndStatement.Instr} {denominator rate cap : ℕ} {take : Fin n → C → ℕ}
    {exit t : ℕ} {schedule : List C} {current : Vector ℕ n} {entry : ℕ}
    {m : ℤ → BitVec w} {selected : List C} {final : ℤ → BitVec w} {steps : ℕ}
    (trace : SamplerGreedyRAMTrace P denominator rate take exit t schedule current entry m selected final steps)
    (hRate : rate < denominator) (bound : Fin n → ℕ) (hBound : ∀ e, bound e ≤ cap)
    (hUnique : schedule.Nodup) (weight : Fin n → ℕ)
    (hStored : ∀ e, current.get e = alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap (bound e) (weight e) (take e)) :
    selected.toFinset =
      alignedSampleChoices Finset.univ ((rate : ℚ) / denominator) (fun _ _ => 1)
        (fun e c => (take e c : ℚ)) schedule (fun e => (weight e : ℚ) / 2^bound e) := by
  rw [trace.correct.1]
  exact alignedSampleChoicesIntegerLoop_correct denominator rate cap take hRate bound hBound
    schedule hUnique weight current hStored

end APSPResearch

end

/-! ### merged from `SamplerSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The immutable metadata and changing prior weights of the pure
selector, independent of how the cache digits are stored. -/
structure SamplerScheduleWeight (C : Type*) where
  take : C → ℕ
  weight : ℕ

def SamplerCacheEvent.scheduleWeight {C : Type*} (event : SamplerCacheEvent C) :
    SamplerScheduleWeight C := ⟨event.take,event.weight⟩

def samplerScheduleBranches {C : Type*} [DecidableEq C] (denominator rate cap bound : ℕ)
    (remaining : Finset C) (c : C) (weights : List (SamplerScheduleWeight C)) : ℕ × ℕ :=
  let erased := fun w : SamplerScheduleWeight C =>
    alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound w.weight w.take
  ((weights.map erased).sum, (weights.map fun w => w.take c * erased w).sum)

def samplerScheduleUpdate {C : Type*} (c : C) (takeBranch : Bool)
    (weight : SamplerScheduleWeight C) : SamplerScheduleWeight C :=
  { weight with weight := if takeBranch then weight.weight * weight.take c else weight.weight }

def samplerScheduleChoices {C : Type*} [DecidableEq C] (denominator rate cap bound : ℕ) :
    List C → List (SamplerScheduleWeight C) → List Bool
  | [], _ => []
  | c :: rest, weights =>
    let sums := samplerScheduleBranches denominator rate cap bound (c :: rest).toFinset c weights
    let takeBranch := decide (sums.2 < sums.1)
    takeBranch :: samplerScheduleChoices denominator rate cap bound rest
      (weights.map (samplerScheduleUpdate c takeBranch))

/-- Candidate record headers, separately from mutable cache digits. -/
def samplerCandidateHeaders {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (c : C) (record : ℤ) : List (SamplerCacheEvent C) → Prop
  | [] => True
  | e :: es =>
    (m record = BitVec.ofInt w e.base ∧
     m (record+1) = BitVec.ofInt w ((denominator-rate+rate*e.take c : ℕ) : ℤ) ∧
     m (record+2) = BitVec.ofInt w (e.take c)) ∧
    samplerCandidateHeaders denominator rate m c (record+3) es

def samplerScheduleHeaders {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (record : ℤ) (events : List (SamplerCacheEvent C)) : List C → Prop
  | [] => True
  | c :: rest =>
    samplerCandidateHeaders denominator rate m c record events ∧
    samplerScheduleHeaders denominator rate m (record+3*(events.length : ℤ)) events rest

/-- One RAM bit per candidate. Both paths return to the same suffix. -/
def samplerScheduleCode (pc : ℕ) (out : ℤ) : ℕ → List EndStatement.Instr
  | 0 => []
  | n+1 =>
    samplerGreedyRound pc (pc+222) (pc+224) ++
      [.sub out out out, .bltz 8 (pc+225), .one out] ++
      samplerScheduleCode (pc+225) (out+1) n

theorem samplerScheduleCode_length (pc n : ℕ) (out : ℤ) :
    (samplerScheduleCode pc out n).length = 225*n := by
  induction n generalizing pc out with
  | zero => rfl
  | succ n ih => simp [samplerScheduleCode, samplerGreedyRound_length, ih, Nat.mul_succ]; omega

private theorem samplerScheduleFactor {C : Type*} [DecidableEq C]
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (denominator rate cap bound : ℕ) (event : SamplerCacheEvent C) :
    alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take =
      (denominator-rate+rate*event.take c) *
        samplerErasedMass remaining c denominator rate cap bound event := by
  unfold alignedSamplingIntegerTerm samplerErasedMass
  rw [← Finset.mul_prod_erase remaining (fun x => denominator-rate+rate*event.take x) hc]
  simp only [alignedSamplingIntegerTerm]
  ac_rfl

theorem samplerScheduleBranch_bounds {C : Type*} [DecidableEq C]
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (layout : SamplerTraversalLayout) (denominator rate cap bound : ℕ) (hRate : rate < denominator)
    (events : List (SamplerCacheEvent C)) (hTake : ∀ e ∈ events, e.take c ≤ 2) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let total := (events.map fun e =>
      alignedSamplingIntegerTerm remaining denominator rate cap bound e.weight e.take).sum
    (events.map fun e => (charge e).skip).sum ≤ total ∧
    (events.map fun e => (charge e).take).sum ≤ 2*total := by
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  have hSkip (e : SamplerCacheEvent C) :
      (charge e).skip ≤ alignedSamplingIntegerTerm remaining denominator rate cap bound e.weight e.take := by
    have hf : 0 < denominator-rate+rate*e.take c := by omega
    rw [samplerScheduleFactor remaining c hc denominator rate cap bound e]
    exact Nat.le_mul_of_pos_left _ hf
  induction events with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hs,ht⟩ := ih (fun a ha => hTake a (by simp [ha]))
    have h := hSkip e
    have hd := Nat.mul_le_mul (hTake e (by simp)) h
    change (charge e).take ≤ 2*alignedSamplingIntegerTerm remaining denominator rate cap bound e.weight e.take at hd
    simp only [List.map_cons,List.sum_cons] at *
    dsimp only [charge] at h hd
    exact ⟨by omega, by omega⟩

theorem samplerScheduleRecordJoin {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (c : C) (record : ℤ) (events : List (SamplerCacheEvent C))
    (headers : samplerCandidateHeaders denominator rate m c record events)
    (reads : ∀ e ∈ events, e.read m e.digits) :
    samplerCacheRecords denominator rate c m record events := by
  induction events generalizing record with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨⟨hb,hd,ht⟩,hh⟩ := headers
    exact ⟨⟨hb,hd,ht,reads e (by simp)⟩,ih (record+3) hh (fun e he => reads e (by simp [he]))⟩

private theorem samplerScheduleHeaderFrame {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m next : ℤ → BitVec w) (c : C) (record : ℤ) (events updates : List (SamplerCacheEvent C))
    (same : List.Forall₂ (fun e u => e.base = u.base ∧ e.take = u.take) events updates)
    (headers : samplerCandidateHeaders denominator rate m c record events)
    (frame : ∀ z, record ≤ z → z < record+3*(events.length : ℤ) → next z = m z) :
    samplerCandidateHeaders denominator rate next c record updates := by
  induction same generalizing record with
  | nil => trivial
  | @cons e u es us h _ ih =>
    obtain ⟨⟨hb,hd,ht⟩,hh⟩ := headers
    refine ⟨⟨?_,?_,?_⟩, ih (record+3) hh ?_⟩
    · rw [frame _ (by omega) (by simp), ← h.1]
      exact hb
    · rw [frame _ (by omega) (by simp; omega), ← h.2]
      exact hd
    · rw [frame _ (by omega) (by simp; omega), ← h.2]
      exact ht
    · intro z hz he
      apply frame z
      · omega
      · simp only [List.length_cons, Nat.cast_succ]; omega

theorem samplerScheduleHeadersFrame {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m next : ℤ → BitVec w) (record : ℤ) (events updates : List (SamplerCacheEvent C))
    (schedule : List C)
    (same : List.Forall₂ (fun e u => e.base = u.base ∧ e.take = u.take) events updates)
    (headers : samplerScheduleHeaders denominator rate m record events schedule)
    (frame : ∀ z, record ≤ z → z < record+3*(events.length : ℤ)*schedule.length → next z = m z) :
    samplerScheduleHeaders denominator rate next record updates schedule := by
  have hl : events.length = updates.length := same.length_eq
  induction schedule generalizing record with
  | nil => trivial
  | cons c rest ih =>
    obtain ⟨hh,hr⟩ := headers
    refine ⟨samplerScheduleHeaderFrame denominator rate m next c record events updates same hh ?_, ?_⟩
    · intro z hz he
      apply frame z hz
      simp only [List.length_cons, Nat.cast_succ, mul_add, mul_one]
      have hn := mul_nonneg (show (0 : ℤ) ≤ 3*(events.length : ℤ) by positivity)
        (Int.natCast_nonneg rest.length)
      omega
    · rw [← hl]
      refine ih (record+3*(events.length : ℤ)) hr ?_
      intro z hz he
      apply frame z (by omega)
      simp only [List.length_cons, Nat.cast_succ, mul_add, mul_one]
      omega

theorem samplerScheduleGeometry {C : Type*} (layout : SamplerTraversalLayout)
    (limit : ℤ) (events updates : List (SamplerCacheEvent C))
    (same : List.Forall₂ (fun e u => e.base = u.base ∧ e.take = u.take) events updates)
    (geo : samplerCacheGeometry layout limit events) :
    samplerCacheGeometry layout limit updates := by
  have hm : events.map SamplerCacheEvent.base = updates.map SamplerCacheEvent.base := by
    clear geo
    induction same with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h.1,ih]
  clear same
  induction events generalizing updates with
  | nil => cases updates <;> simp_all [samplerCacheGeometry]
  | cons e es ih =>
    cases updates with
    | nil => simp at hm
    | cons u us =>
      simp only [List.map_cons,List.cons.injEq] at hm
      obtain ⟨ha,hb,hs,ht⟩ := geo
      refine ⟨by rwa [← hm.1],by rwa [← hm.1],?_,?_,⟩
      · intro later he
        have mem : later.base ∈ es.map SamplerCacheEvent.base :=
          hm.2.symm ▸ List.mem_map_of_mem he
        obtain ⟨orig,ho,hEq⟩ := List.mem_map.mp mem
        rw [← hm.1,← hEq]
        exact hs orig ho
      · exact ih us ht hm.2

theorem samplerScheduleMapRight {A B : Type*} {rel : A → B → Prop}
    {as : List A} {bs : List B} (h : List.Forall₂ rel as bs) (b : B) (hb : b ∈ bs) :
    ∃ a ∈ as, rel a b := by
  induction h with
  | nil => simp at hb
  | @cons a b' as bs hrel _ ih =>
    rcases List.mem_cons.mp hb with rfl | hm
    · exact ⟨a,by simp,hrel⟩
    · obtain ⟨a',ha,hh⟩ := ih hm
      exact ⟨a',by simp [ha],hh⟩

private theorem samplerScheduleMapLeft {A B : Type*} {rel : A → B → Prop}
    {as : List A} {bs : List B} (h : List.Forall₂ rel as bs) (a : A) (ha : a ∈ as) :
    ∃ b ∈ bs, rel a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b as bs hrel _ ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨b,by simp,hrel⟩
    · obtain ⟨b',hb,hh⟩ := ih hm
      exact ⟨b',by simp [hb],hh⟩

/-- A uniform upper bound for one candidate, independent of its event
multiplicities and the selected branch. -/
def samplerScheduleRoundFuel (layout : SamplerTraversalLayout) (events : ℕ) : ℕ :=
  (7*layout.width+5) +
    (events * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
      ((15*layout.width+12)*2+6) + 11)+2) +
    (11*layout.width+9) + ((14*layout.width+19)*events+6)+10

set_option maxHeartbeats 2500000 in
/-- Run the whole candidate schedule from initialized cache digits and
contiguous candidate tables, saving each decision in its own RAM cell.
A single mass bound suffices for every later decision. -/
theorem samplerScheduleCode_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t mass : ℕ)
    (m : ℤ → BitVec w) (record out : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hOut : 31 ≤ out) (hOutEnd : out+schedule.length ≤ layout.left)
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
    (hHeaders : samplerScheduleHeaders denominator rate m record events schedule)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap bound event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1) (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ))) :
    let P := before ++ samplerScheduleCode before.length out schedule.length ++ after
    let choices := samplerScheduleChoices denominator rate cap bound schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+225*schedule.length) result = some output →
        EndStatement.exec P (t+samplerScheduleRoundFuel layout events.length*schedule.length)
          before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 31 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  let limit := (2 : ℤ)^(w-1)
  let radix := (2 : ℕ)^layout.depth
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  induction schedule generalizing before m record out events with
  | nil =>
    exact ⟨m, by simp, by simp [samplerScheduleChoices], fun _ _ _ _ _ _ _ => rfl⟩
  | cons c rest ih =>
    have hOutEnd' : out+(rest.length : ℤ)+1 ≤ layout.left := by simpa [add_assoc] using hOutEnd
    change 2*mass < radix^layout.width at hCap
    let pc := before.length
    let remaining := (c :: rest).toFinset
    have hc : c ∈ remaining := by simp [remaining]
    have hErase : remaining.erase c = rest.toFinset := by
      have hNot : c ∉ rest.toFinset := by simpa using (List.nodup_cons.mp hNodup).1
      rw [show remaining = insert c rest.toFinset by simp [remaining], Finset.erase_insert hNot]
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let doSkip := skipSum ≤ takeSum
    let bit := decide (takeSum < skipSum)
    have hbit : bit = false ↔ doSkip := by simp [bit,doSkip]
    have hSums : samplerScheduleBranches denominator rate cap bound remaining c
        (events.map SamplerCacheEvent.scheduleWeight) = (skipSum,takeSum) := by
      simp only [samplerScheduleBranches, List.map_map, Function.comp_def, SamplerCacheEvent.scheduleWeight,
        skipSum, takeSum, charge, samplerEventCharge, samplerErasedMass]
    have hCount : 0 ≤ (3 : ℤ)*events.length := by positivity
    have hNonneg : 0 ≤ (3 : ℤ)*events.length*rest.length := by positivity
    have hAllEnd : record+3*(events.length : ℤ)+3*(events.length : ℤ)*rest.length < limit := by
      simpa only [limit,List.length_cons,Nat.cast_succ,mul_add,mul_one,add_assoc,add_comm,add_left_comm]
        using hRecordEnd
    have hAfter (event : SamplerCacheEvent C) (he : event ∈ events) :
        record+3*(events.length : ℤ)+3*(events.length : ℤ)*rest.length ≤ event.base := by
      simpa only [List.length_cons,Nat.cast_succ,mul_add,mul_one,add_assoc,add_comm,add_left_comm]
        using hCacheAfter event he
    obtain ⟨hHeadHeader,hTailHeaders⟩ := hHeaders
    have hTake (event : SamplerCacheEvent C) (he : event ∈ events) : event.take c ≤ 2 :=
      (hData event he).2.2.1 c (by simp)
    obtain ⟨hbSkip,hbTake⟩ :=
      samplerScheduleBranch_bounds remaining c hc layout denominator rate cap bound hRate events hTake
    have hFitSkip : skipSum < radix^layout.width := calc
      _ ≤ _ := hbSkip.trans hTotal
      _ < _ := by omega
    have hFitTake : takeSum < radix^layout.width :=
      (hbTake.trans (Nat.mul_le_mul_left 2 hTotal)).trans_lt hCap
    let prefixCode := samplerGreedyRound pc (pc+222) (pc+224)
    let markers : List EndStatement.Instr := [.sub out out out,.bltz 8 (pc+225),.one out]
    let pre := before ++ prefixCode ++ markers
    let afterRound := markers ++ samplerScheduleCode (pc+225) (out+1) rest.length ++ after
    let P := before ++ samplerScheduleCode pc out (c :: rest).length ++ after
    let restFuel := samplerScheduleRoundFuel layout events.length*rest.length
    have hp : pre.length = pc+225 := by simp [pre,prefixCode,markers,pc,samplerGreedyRound_length]
    have hpProgram : pre ++ samplerScheduleCode pre.length (out+1) rest.length ++ after = P := by
      rw [hp]
      simp only [P,pre,prefixCode,markers,List.length_cons,samplerScheduleCode,List.append_assoc]
    have hpRound : before ++ samplerGreedyRound before.length (pc+222) (pc+224) ++ afterRound = P := by
      simp only [P,pc,afterRound,markers,List.length_cons,samplerScheduleCode,List.append_assoc]
    obtain ⟨checked,hRun,⟨quotients,hQuot⟩,hHome,hCursor,hCountHome,hCount,hZ,hO,hFrame⟩ :=
      samplerGreedyRound_continue before afterRound layout denominator rate cap bound bits
        (t+restFuel+2) (pc+222) (pc+224) remaining c hc m record events hRate hDen hw hWidth hDepth
        hNum (by omega) hRecord (by omega) hGeom (fun e he => by have := hAfter e he; omega)
        (fun e he => ⟨(hData e he).1,(hData e he).2.1,hTake e he,(hData e he).2.2.2⟩)
        (samplerScheduleRecordJoin denominator rate m c record events hHeadHeader hReads)
        hZero hOne hJump mDepth mTable mRadix mLeft mRight mWidth mCursor mCount
        mRecordHome mCountHome hFitSkip hFitTake
    let next := fun z => if z = out then BitVec.ofNat w bit.toNat else checked z
    have hNext (z : ℤ) (hz : z ≠ out) : next z = checked z := if_neg hz
    have hKeep (z : ℤ) (hz : z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25) :
        next z = m z := by
      rw [hNext z (by omega)]
      apply hFrame <;> try omega
      intro e he
      have := hAfter e he
      omega
    let update (e : SamplerCacheEvent C) (digits : List ℕ) : SamplerCacheEvent C :=
      ⟨e.base, digits, (if doSkip then e.weight else e.weight*e.take c), e.take⟩
    let updated := List.zipWith update events quotients
    have hUpdated : List.Forall₂ (fun e u =>
        e.base = u.base ∧ e.take = u.take ∧
        u.weight = (if doSkip then e.weight else e.weight*e.take c) ∧
        u.digits.length = layout.width ∧ (∀ d ∈ u.digits,d < radix) ∧ u.read next u.digits ∧
        radixDigitsValue radix u.digits.reverse =
          alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take)
        events updated := by
      have aux : ∀ es qs, (∀ e ∈ es, layout.left ≤ e.base) →
          List.Forall₂ (fun e ds =>
            e.read checked ds ∧ ds.length = layout.width ∧
            (∀ d ∈ ds, d < radix) ∧ radixDigitsValue radix ds.reverse =
              alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
                (if doSkip then e.weight else e.weight*e.take c) e.take) es qs →
          List.Forall₂ (fun e u =>
            e.base = u.base ∧ e.take = u.take ∧
            u.weight = (if doSkip then e.weight else e.weight*e.take c) ∧
            u.digits.length = layout.width ∧ (∀ d ∈ u.digits,d < radix) ∧ u.read next u.digits ∧
            radixDigitsValue radix u.digits.reverse =
              alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take)
            es (List.zipWith update es qs) := by
        intro es qs hBases hqs
        induction hqs with
        | nil => exact .nil
        | @cons e ds es qs hh _ ihq =>
          obtain ⟨hRead,hLen,hD,hValue⟩ := hh
          exact .cons ⟨rfl,rfl,rfl,hLen,hD,(fun j hj => by
            have := hBases e (by simp)
            change j < ds.length at hj
            exact (hNext (e.base+ds.length-1-j) (by omega)).trans (hRead j hj)), by simpa only [hErase,update] using hValue⟩
            (ihq (fun e he => hBases e (by simp [he])))
      exact aux events quotients (fun e he => by have := hAfter e he; omega) hQuot
    have hSame : List.Forall₂ (fun e u => e.base = u.base ∧ e.take = u.take) events updated :=
      hUpdated.imp (fun _ _ hh => ⟨hh.1,hh.2.1⟩)
    have hLen := hSame.length_eq
    have hNewAfter (u : SamplerCacheEvent C) (hu : u ∈ updated) :
        record+3*(events.length : ℤ)+3*(updated.length : ℤ)*rest.length ≤ u.base := by
      obtain ⟨e,he,hh⟩ := samplerScheduleMapRight hSame u hu
      rw [← hLen,← hh.1]
      exact hAfter e he
    have hNewHeaders : samplerScheduleHeaders denominator rate next
        (record+3*(events.length : ℤ)) updated rest := by
      apply samplerScheduleHeadersFrame denominator rate m next _ events updated rest hSame hTailHeaders
      intro z hz he
      rw [hNext z (by omega)]
      apply hFrame <;> try omega
      intro e he'
      have := hAfter e he'
      omega
    have hNewData (u : SamplerCacheEvent C) (hu : u ∈ updated) :
        u.digits.length = layout.width ∧ (∀ digit ∈ u.digits,digit < radix) ∧
        (∀ x ∈ rest,u.take x ≤ 2) ∧
        radixDigitsValue radix u.digits.reverse =
          alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take := by
      obtain ⟨e,he,_,ht,_,hl,hd,_,hv⟩ := samplerScheduleMapRight hUpdated u hu
      exact ⟨hl,hd,fun x hx => by rw [← ht]; exact (hData e he).2.2.1 x (by simp [hx]),hv⟩
    have hNewRead (u : SamplerCacheEvent C) (hu : u ∈ updated) : u.read next u.digits := by
      obtain ⟨_,_,_,_,_,_,_,hread,_⟩ := samplerScheduleMapRight hUpdated u hu
      exact hread
    have hNewTotal : (updated.map fun u => alignedSamplingIntegerTerm rest.toFinset
        denominator rate cap bound u.weight u.take).sum = if doSkip then skipSum else takeSum := by
      have aux : ∀ es us,
          List.Forall₂ (fun (e u : SamplerCacheEvent C) =>
            e.take = u.take ∧ u.weight = (if doSkip then e.weight else e.weight*e.take c)) es us →
          (us.map fun u => alignedSamplingIntegerTerm rest.toFinset
            denominator rate cap bound u.weight u.take).sum =
          (if doSkip then (es.map fun e => (charge e).skip).sum else (es.map fun e => (charge e).take).sum) := by
        intro es us hh
        induction hh with
        | nil => simp
        | cons h _ ih =>
          simp only [List.map_cons,List.sum_cons,← h.1,h.2,ih]
          split <;> simp_all only [ite_true,ite_false,charge,samplerEventCharge,samplerErasedMass,
            alignedSamplingIntegerTerm]
          ac_rfl
      exact aux events updated (hUpdated.imp fun _ _ hh => ⟨hh.2.1,hh.2.2.1⟩)
    have hNewMass : (updated.map fun u => alignedSamplingIntegerTerm rest.toFinset
        denominator rate cap bound u.weight u.take).sum ≤ mass := by
      rw [hNewTotal]
      by_cases h : doSkip
      · rw [if_pos h]
        exact hbSkip.trans hTotal
      · rw [if_neg h]
        exact (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (hbSkip.trans hTotal) 
    obtain ⟨result,hRest,hBits,hRestFrame⟩ :=
      ih pre next (record+3*(events.length : ℤ)) (out+1) updated (by rwa [← hLen])
        (by omega) (by simp at hOutEnd; omega) (by omega) (by rwa [← hLen])
        (samplerScheduleGeometry layout limit events updated hSame hGeom) hNewAfter hNewData
        hNewRead hNewHeaders (List.nodup_cons.mp hNodup).2 hNewMass
        ((hNext 5 (by omega)).trans hZ) ((hNext 7 (by omega)).trans hO)
        (by rwa [hKeep 8 (by decide)])
        ((hKeep 14 (by decide)).trans mDepth) ((hKeep 15 (by decide)).trans mTable)
        ((hKeep 24 (by decide)).trans mRadix) ((hKeep 21 (by decide)).trans mLeft)
        ((hKeep 25 (by decide)).trans mRight) ((hKeep 23 (by decide)).trans mWidth)
        (by rw [hNext _ (by omega),hCursor,hHome])
        (by rw [hNext _ (by omega),hCount,mCountHome,hLen])
        ((hNext 29 (by omega)).trans hHome)
        (by rw [hNext _ (by omega),hCountHome,mCountHome,hLen])
    have hWeights : updated.map SamplerCacheEvent.scheduleWeight =
        (events.map SamplerCacheEvent.scheduleWeight).map (samplerScheduleUpdate c bit) := by
      have aux : ∀ es us, List.Forall₂ (fun (e u : SamplerCacheEvent C) =>
          e.take = u.take ∧ u.weight = (if doSkip then e.weight else e.weight*e.take c)) es us →
          us.map SamplerCacheEvent.scheduleWeight =
            (es.map SamplerCacheEvent.scheduleWeight).map (samplerScheduleUpdate c bit) := by
        intro es us hh
        induction hh with
        | nil => rfl
        | cons h _ ih =>
          simp only [List.map_cons,List.cons.injEq,ih,and_true]
          unfold SamplerCacheEvent.scheduleWeight samplerScheduleUpdate
          rw [← h.1,h.2]
          by_cases hs : doSkip
          · simp [hs,hbit.mpr hs]
          · have ht : bit = true := by
              cases hb : bit
              · exact False.elim (hs (hbit.mp hb))
              · rfl
            simp [hs,ht]
      exact aux events updated (hUpdated.imp fun _ _ hh => ⟨hh.2.1,hh.2.2.1⟩)
    refine ⟨result, ?_, ?_, ?_⟩
    · intro output hout
      have hDone := hRest output (by
        rw [hpProgram,hp]
        simpa only [P,pc,List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using hout)
      rw [hpProgram,← hLen,hp] at hDone
      change EndStatement.exec P (t+restFuel) (pc+225) next = some output at hDone
      have hPrefix : (before ++ prefixCode).length = pc+222 := by
        simp [prefixCode,pc,samplerGreedyRound_length]
      have hSplit : P = (before ++ prefixCode) ++
          (markers ++ samplerScheduleCode (pc+225) (out+1) rest.length ++ after) := by
        simp only [P,prefixCode,markers,List.length_cons,samplerScheduleCode,List.append_assoc]
      have h₀ : P.getD (pc+222) .reject = .sub out out out := by
        rw [hSplit,← hPrefix]
        simp [markers,List.append_assoc]
      have h₁ : P.getD (pc+223) .reject = .bltz 8 (pc+225) := by
        rw [hSplit,show pc+223 = (before ++ prefixCode).length+1 by omega]
        simp only [List.getD, List.getElem?_append_right (by omega :
          (before ++ prefixCode).length ≤ (before ++ prefixCode).length+1),
          Nat.add_sub_cancel_left,markers,List.cons_append,List.nil_append,List.getElem?_cons_succ,
          List.getElem?_cons_zero,Option.getD_some]
      have h₂ : P.getD (pc+224) .reject = .one out := by
        rw [hSplit,show pc+224 = (before ++ prefixCode).length+2 by omega]
        simp only [List.getD, List.getElem?_append_right (by omega :
          (before ++ prefixCode).length ≤ (before ++ prefixCode).length+2),
          Nat.add_sub_cancel_left,markers,List.cons_append,List.nil_append,List.getElem?_cons_succ,
          List.getElem?_cons_zero,Option.getD_some]
      have hMark : EndStatement.exec P (t+restFuel+2)
          (if doSkip then pc+222 else pc+224) checked = some output := by
        by_cases hs : doSkip
        · rw [if_pos hs]
          have hj : (checked 8).toInt < 0 := by
            have hh := hKeep 8 (by decide)
            rw [hNext 8 (by omega)] at hh
            rwa [hh]
          simp only [EndStatement.exec,h₀,h₁,show (8 : ℤ) ≠ out by omega,ite_false,hj,
            ite_true,BitVec.sub_self]
          change EndStatement.exec P (t+restFuel) (pc+225) _ = some output
          simpa only [next,hbit.mpr hs,Bool.toNat_false] using hDone
        · rw [if_neg hs]
          have ht : bit = true := by
            cases hb : bit
            · exact False.elim (hs (hbit.mp hb))
            · rfl
          have hOneStep : EndStatement.exec P (t+restFuel+1) (pc+224) checked = some output := by
            simp only [EndStatement.exec,h₂]
            change EndStatement.exec P (t+restFuel) (pc+225) _ = some output
            have hstate : next = (fun x => if x = out then (1 : BitVec w) else checked x) := by
              funext z
              by_cases hz : z = out <;> simp [next,ht,hz]
            rwa [hstate] at hDone
          exact samplerExec_mono P (extra := 1) hOneStep
      rw [hpRound] at hRun
      have hFirst := hRun output hMark
      have hFuel (e : SamplerCacheEvent C) (he : e ∈ events) :
          (charge e).fuel ≤ (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
            ((15*layout.width+12)*2+6) + 11) := by
        have hh := Nat.mul_le_mul_left (15*layout.width+12) (hTake e he)
        simp only [charge,samplerEventCharge]
        omega
      have hFuelSum : ((events.map charge).map SamplerTraversalCharge.fuel).sum ≤
          events.length * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
            ((15*layout.width+12)*2+6) + 11) := by
        rw [List.map_map]
        have aux : ∀ (es : List (SamplerCacheEvent C)),
            (∀ e ∈ es, (charge e).fuel ≤ (((16*layout.depth+20)*layout.width+8) +
              (15*layout.width+12) + ((15*layout.width+12)*2+6) + 11)) →
            (es.map (fun e => (charge e).fuel)).sum ≤
              es.length * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
                ((15*layout.width+12)*2+6) + 11) := by
          intro es hh
          induction es with
          | nil => simp
          | cons e es ih =>
            let B := (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
              ((15*layout.width+12)*2+6) + 11)
            change (charge e).fuel + (es.map (fun e => (charge e).fuel)).sum ≤ (es.length+1)*B
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (es.length*B)]
            exact Nat.add_le_add (hh e (by simp)) (ih (fun e he => hh e (by simp [he])))
        exact aux events hFuel
      let firstFuel := t+restFuel+2+((7*layout.width+5) +
          (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)) +
          ((14*layout.width+19)*events.length+6)+8
      let totalFuel := t+samplerScheduleRoundFuel layout events.length*(c :: rest).length
      have hcost : firstFuel ≤ totalFuel := by
        dsimp only [firstFuel,totalFuel,restFuel]
        rw [List.length_cons,Nat.mul_succ]
        unfold samplerScheduleRoundFuel
        omega
      change EndStatement.exec P firstFuel pc m = some output at hFirst
      change EndStatement.exec P totalFuel pc m = some output
      have hh := samplerExec_mono P (extra := totalFuel-firstFuel) hFirst
      rwa [Nat.add_sub_of_le hcost] at hh
    · have hChoices : samplerScheduleChoices denominator rate cap bound (c :: rest)
          (events.map SamplerCacheEvent.scheduleWeight) =
          bit :: samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight) := by
        simp only [samplerScheduleChoices,remaining,hSums,bit,hWeights]
      have hWrite (bs : List Bool) (hbs : bs =
          bit :: samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight)) :
          ∀ j (hj : j < bs.length), result (out+j) = BitVec.ofNat w bs[j].toNat := by
        subst bs
        intro j hj
        cases j with
        | zero =>
          have h := hRestFrame out (by omega) (by omega) (by omega) (by omega)
            (fun u hu => by
              have := hNewAfter u hu
              have hn : 0 ≤ (3 : ℤ)*updated.length*rest.length := by positivity
              omega) (Or.inl (by omega))
          change result (out+0) = BitVec.ofNat w bit.toNat
          rw [add_zero]
          exact h.trans (by simp [next])
        | succ j =>
          have hj' : j < (samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight)).length := by simpa using hj
          have hh := hBits j hj'
          change result (out+(↑(j+1) : ℤ)) = _
          rw [show out+(↑(j+1) : ℤ) = out+1+j by omega]
          exact hh
      exact hWrite _ hChoices
    · intro z hz hl hr ht hc' ho
      have hdisjoint (u : SamplerCacheEvent C) (hu : u ∈ updated) :
          z < u.base ∨ u.base+layout.width ≤ z := by
        obtain ⟨e,he,hb,_⟩ := samplerScheduleMapRight hSame u hu
        rw [← hb]
        exact hc' e he
      exact (hRestFrame z hz hl hr ht hdisjoint (by simp at ho; omega)).trans
        ((hNext z (by simp at ho; omega)).trans (hFrame z (by omega) hl hr ht hc'))

/-- Interpret the RAM's output bits as the selected candidate list. -/
def samplerScheduleSelected {C : Type*} : List C → List Bool → List C
  | c :: cs, b :: bs => if b then c :: samplerScheduleSelected cs bs else samplerScheduleSelected cs bs
  | _, _ => []

/-- The branch bits written by the schedule select exactly the existing
conditional-potential greedy sample. -/
theorem samplerScheduleChoices_selected_eq {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator rate cap bound : ℕ) (hRate : rate < denominator) (hBound : bound ≤ cap)
    (schedule : List C) (unique : schedule.Nodup)
    (weight : Fin n → SamplerScheduleWeight C) :
    (samplerScheduleSelected schedule
      (samplerScheduleChoices denominator rate cap bound schedule (List.ofFn weight))).toFinset =
      alignedSampleChoices Finset.univ ((rate : ℚ) / denominator) (fun _ _ => 1)
        (fun e c => (weight e).take c) schedule (fun e => (weight e).weight / (2 : ℚ)^bound) := by
  induction schedule generalizing weight with
  | nil => simp [samplerScheduleSelected,alignedSampleChoices]
  | cons c rest ih =>
    have hFresh : c ∉ rest.toFinset := by simpa using (List.nodup_cons.mp unique).1
    have hErase : (c :: rest).toFinset.erase c = rest.toFinset := by
      rw [List.toFinset_cons,Finset.erase_insert hFresh]
    let sums := samplerScheduleBranches denominator rate cap bound (c :: rest).toFinset c (List.ofFn weight)
    have hLeft : sums.1 = ∑ e : Fin n, alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound
        (weight e).weight (weight e).take := by
      simp only [sums,samplerScheduleBranches,hErase,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    have hRight : sums.2 = ∑ e : Fin n, alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound
        ((weight e).weight * (weight e).take c) (weight e).take := by
      simp only [sums,samplerScheduleBranches,hErase,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      apply Finset.sum_congr rfl
      intro e _
      simp only [alignedSamplingIntegerTerm]
      ac_rfl
    have hCompare : sums.1 ≤ sums.2 ↔
        alignedSamplingPotential rest.toFinset Finset.univ ((rate : ℚ)/denominator)
          (fun _ _ => 1) (fun (e : Fin n) c => (weight e).take c)
          (fun e => (weight e).weight/(2 : ℚ)^bound) ≤
        alignedSamplingPotential rest.toFinset Finset.univ ((rate : ℚ)/denominator)
          (fun _ _ => 1) (fun (e : Fin n) c => (weight e).take c)
          (fun e => ((weight e).weight/(2 : ℚ)^bound) * (weight e).take c) := by
      rw [hLeft,hRight]
      simpa only [Nat.cast_mul,mul_div_right_comm] using
        (alignedSamplingPotential_le_iff_integer rest.toFinset (Finset.univ : Finset (Fin n))
          denominator rate cap (fun _ => bound) (fun e => (weight e).weight)
          (fun e => (weight e).weight*(weight e).take c) (fun e => (weight e).take)
          (by omega) hRate.le (fun _ _ => hBound)).symm
    have hChoices : samplerScheduleChoices denominator rate cap bound (c :: rest) (List.ofFn weight) =
        decide (sums.2 < sums.1) :: samplerScheduleChoices denominator rate cap bound rest
          ((List.ofFn weight).map (samplerScheduleUpdate c (decide (sums.2 < sums.1)))) := rfl
    rw [hChoices]
    by_cases hs : sums.1 ≤ sums.2
    · have hb : decide (sums.2 < sums.1) = false := by simp [Nat.not_lt_of_ge hs]
      simp only [hb, samplerScheduleSelected, Bool.false_eq_true, ite_false,
        alignedSampleChoices, mul_one,
        if_pos (hCompare.mp hs)]
      have hm : (List.ofFn weight).map (samplerScheduleUpdate c false) = List.ofFn weight := by
        simp [List.map_ofFn,Function.comp_def,samplerScheduleUpdate]
      rw [hm]
      exact ih (List.nodup_cons.mp unique).2 weight
    · have hb : decide (sums.2 < sums.1) = true := by simp [Nat.lt_of_not_ge hs]
      have hp := fun h => hs (hCompare.mpr h)
      let weight' : Fin n → SamplerScheduleWeight C := fun e => samplerScheduleUpdate c true (weight e)
      simp only [hb, samplerScheduleSelected, ite_true, alignedSampleChoices, mul_one, if_neg hp,
        List.toFinset_cons, List.map_ofFn]
      congr 1
      simpa only [Function.comp_def, weight', samplerScheduleUpdate, ite_true, Nat.cast_mul,
        mul_div_right_comm] using ih (List.nodup_cons.mp unique).2 weight'

/-- The schedule writes exactly one bit for every candidate. -/
theorem samplerScheduleChoices_length {C : Type*} [DecidableEq C]
    (denominator rate cap bound : ℕ) (schedule : List C) (weights : List (SamplerScheduleWeight C)) :
    (samplerScheduleChoices denominator rate cap bound schedule weights).length = schedule.length := by
  induction schedule generalizing weights with
  | nil => rfl
  | cons c tail ih => simp [samplerScheduleChoices, ih]

/-- Read back the exact greedy prime sample from the candidate-indexed
bit array, using the same initialized event order as the RAM theorem. -/
theorem samplerScheduleChoices_events_selected_eq {C : Type*} [DecidableEq C]
    (denominator rate cap bound : ℕ) (hRate : rate < denominator) (hBound : bound ≤ cap)
    (schedule : List C) (unique : schedule.Nodup) (events : List (SamplerCacheEvent C)) :
    (samplerScheduleSelected schedule
      (samplerScheduleChoices denominator rate cap bound schedule
        (events.map SamplerCacheEvent.scheduleWeight))).toFinset =
      alignedSampleChoices (Finset.univ : Finset (Fin events.length)) ((rate : ℚ) / denominator)
        (fun _ _ => 1) (fun e c => events[e].take c) schedule
        (fun e => events[e].weight / (2 : ℚ)^bound) := by
  let weight : Fin events.length → SamplerScheduleWeight C :=
    fun i => events[i.val].scheduleWeight
  have hWeights : List.ofFn weight = events.map SamplerCacheEvent.scheduleWeight := by
    unfold weight
    rw [List.ofFn_getElem_eq_map]
  rw [← hWeights]
  exact samplerScheduleChoices_selected_eq denominator rate cap bound hRate hBound schedule unique weight

end APSPResearch

end

/-! ### merged from `SamplerUniformSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The uniform selector uses register 31 for the negative candidate
count and register 32 for the next output bit. The candidate table
cursor and event count retain their existing homes. -/
def samplerUniformHead (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 31 (entry+2), .bltz 8 (entry+230)]

def samplerUniformReturn (entry : ℕ) : List EndStatement.Instr :=
  [.store 32 5, .bltz 8 (entry+227), .store 32 7,
    .add 32 32 7, .add 31 31 7, .bltz 8 entry]

/-- One instruction body is reused for every candidate. Each route
writes its bit through the output pointer and joins the same backedge. -/
def samplerUniformSchedule (entry : ℕ) : List EndStatement.Instr :=
  samplerUniformHead entry ++ samplerGreedyRound (entry+2) (entry+224) (entry+226) ++
    samplerUniformReturn entry

theorem samplerUniformSchedule_length (entry : ℕ) :
    (samplerUniformSchedule entry).length = 230 := by
  simp [samplerUniformSchedule, samplerUniformHead, samplerUniformReturn, samplerGreedyRound_length]

def samplerUniformNext {w : ℕ} (m : ℤ → BitVec w) (out : ℤ) (count : ℕ)
    (take : Bool) (z : ℤ) : BitVec w :=
  if z = 31 then BitVec.ofInt w (-(count : ℤ)+1)
  else if z = 32 then BitVec.ofInt w (out+1)
  else if z = out then BitVec.ofNat w take.toNat else m z

/-- The empty head exits and a nonempty head enters the shared decision
block, preserving all memory in either case. -/
theorem samplerUniformHead_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (count t : ℕ) (hw : 0 < w)
    (hCount : (count : ℤ) ≤ (2 : ℤ)^(w-1))
    (mc : m 31 = BitVec.ofInt w (-(count : ℤ))) (mj : (m 8).toInt < 0) :
    let P := before ++ samplerUniformHead before.length ++ after
    EndStatement.exec P (t+(if count = 0 then 2 else 1)) before.length m =
      EndStatement.exec P t (before.length+(if count = 0 then 230 else 2)) m := by
  dsimp only
  let P := before ++ samplerUniformHead before.length ++ after
  have h₀ : P.getD before.length .reject = .bltz 31 (before.length+2) := by
    simp [P,samplerUniformHead]
  have h₁ : P.getD (before.length+1) .reject = .bltz 8 (before.length+230) := by
    simp [P,samplerUniformHead]
  have hs : (m 31).toInt = -(count : ℤ) := by
    rw [mc, BitVec.toInt_ofInt_eq_self hw (by omega) (by
      have hp : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
      omega)]
  change EndStatement.exec P (t+(if count = 0 then 2 else 1)) before.length m = _
  by_cases h : count = 0
  · have hn : ¬ (m 31).toInt < 0 := by simp [hs,h]
    simp only [h,ite_true,EndStatement.exec,h₀,h₁,hn,ite_false,mj]
    rfl
  · have hn : (m 31).toInt < 0 := by rw [hs]; omega
    simp only [h,ite_false,EndStatement.exec,h₀,hn,ite_true]
    rfl

set_option maxHeartbeats 800000 in
/-- Execute the actual branch-specific store and common backedge. A skip
takes five instructions and a take takes four. -/
theorem samplerUniformReturn_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (entry : ℕ) (out : ℤ) (count t : ℕ) (take : Bool)
    (hBefore : before.length = entry+224)
    (hw : 0 < w) (ho : 33 ≤ out) (he : out+1 < (2 : ℤ)^(w-1))
    (mp : m 32 = BitVec.ofInt w out) (mc : m 31 = BitVec.ofInt w (-(count : ℤ)))
    (mz : m 5 = 0) (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0) :
    let P := before ++ samplerUniformReturn entry ++ after
    EndStatement.exec P (t+(if take then 4 else 5)) (before.length+(if take then 2 else 0)) m =
      EndStatement.exec P t entry (samplerUniformNext m out count take) := by
  dsimp only
  let P := before ++ samplerUniformReturn entry ++ after
  have h₀ : P.getD before.length .reject = .store 32 5 := by simp [P,samplerUniformReturn]
  have h₁ : P.getD (before.length+1) .reject = .bltz 8 (entry+227) := by
    simp [P,samplerUniformReturn]
  have h₂ : P.getD (before.length+2) .reject = .store 32 7 := by simp [P,samplerUniformReturn]
  have h₃ : P.getD (before.length+3) .reject = .add 32 32 7 := by simp [P,samplerUniformReturn]
  have h₄ : P.getD (before.length+4) .reject = .add 31 31 7 := by simp [P,samplerUniformReturn]
  have h₅ : P.getD (before.length+5) .reject = .bltz 8 entry := by simp [P,samplerUniformReturn]
  have hAddr : (m 32).toInt = out := by
    rw [mp,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hptr : m 32 + m 7 = BitVec.ofInt w (out+1) := by rw [mp,mone,← BitVec.ofInt_add]
  have hcnt : m 31 + m 7 = BitVec.ofInt w (-(count : ℤ)+1) := by
    rw [mc,mone,← BitVec.ofInt_add]
  have h₃' : P.getD (entry+227) .reject = .add 32 32 7 := by
    rw [show entry+227 = before.length+3 by omega]
    exact h₃
  have h₄' : P.getD (entry+227+1) .reject = .add 31 31 7 := by
    rw [show entry+227+1 = before.length+4 by omega]
    exact h₄
  have h₅' : P.getD (entry+227+1+1) .reject = .bltz 8 entry := by
    rw [show entry+227+1+1 = before.length+5 by omega]
    exact h₅
  change EndStatement.exec P (t+(if take then 4 else 5)) (before.length+(if take then 2 else 0)) m = _
  cases take
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,EndStatement.exec,h₀,h₁,h₃',h₄',h₅',
      hAddr,show (32 : ℤ) ≠ out by omega,show (31 : ℤ) ≠ out by omega,show (7 : ℤ) ≠ out by omega,
      show (8 : ℤ) ≠ out by omega,Int.reduceEq,ite_true,mj,mz,hptr,hcnt]
    rfl
  · have hp' : m 32 + BitVec.ofInt w 1 = BitVec.ofInt w (out+1) := by rwa [← mone]
    have hc' : m 31 + BitVec.ofInt w 1 = BitVec.ofInt w (-(count : ℤ)+1) := by rwa [← mone]
    simp only [ite_true,EndStatement.exec,h₂,h₃,h₄,h₅,hAddr,
      show (32 : ℤ) ≠ out by omega,show (31 : ℤ) ≠ out by omega,show (7 : ℤ) ≠ out by omega,
      show (8 : ℤ) ≠ out by omega,Int.reduceEq,ite_false,mj,hp',hc',mone]
    rfl

/-- Execute one verified greedy round and return to the fixed loop head
with the next table, next output slot, and decremented candidate count. -/
theorem samplerUniformCandidate_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t count : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining)
    (m : ℤ → BitVec w) (record out : ℤ)
    (events : List (SamplerCacheEvent C))
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hOut : 33 ≤ out) (hOutEnd : out+1 ≤ layout.left)
    (hPos : 0 < count) (hCount : (count : ℤ) ≤ (2 : ℤ)^(w-1))
    (mOutput : m 32 = BitVec.ofInt w out) (mCandCount : m 31 = BitVec.ofInt w (-(count : ℤ)))
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ) < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ) ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧ event.take c ≤ 2 ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm remaining denominator rate cap bound event.weight event.take)
    (hRecords : samplerCacheRecords denominator rate c m record events)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1)
    (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ)))
    (hFitX : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).skip).sum
        < (2^layout.depth)^layout.width)
    (hFitY : (events.map fun e => (samplerEventCharge layout remaining c denominator rate cap bound e).take).sum
        < (2^layout.depth)^layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let P := before ++ samplerUniformSchedule before.length ++ after
    let checkCost := (7*layout.width+5) +
      (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)
    let commitCost := (14*layout.width+19)*events.length+6
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let skip := skipSum ≤ takeSum
    let take := decide (takeSum < skipSum)
    ∃ (result : ℤ → BitVec w),
      (∀ output, EndStatement.exec P t before.length result = some output →
        EndStatement.exec P (t+checkCost+commitCost+14) before.length m = some output) ∧
      (∃ updated : List (List ℕ), List.Forall₂ (fun event digits =>
        event.read result digits ∧ digits.length = layout.width ∧
        (∀ d ∈ digits, d < 2^layout.depth) ∧ radixDigitsValue (2^layout.depth) digits.reverse =
          alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
            (if skip then event.weight else event.weight*event.take c) event.take)
        events updated) ∧
      result 29 = BitVec.ofInt w (record+3*(events.length : ℤ)) ∧
      result 27 = result 29 ∧ result 30 = m 30 ∧ result 28 = m 30 ∧
      result 5 = 0 ∧ result 7 = BitVec.ofInt w 1 ∧
      result 31 = BitVec.ofInt w (-(count : ℤ)+1) ∧ result 32 = BitVec.ofInt w (out+1) ∧
      result out = BitVec.ofNat w take.toNat ∧
      (∀ z, z ≠ out → (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 33 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ samplerUniformHead e
  let round := samplerGreedyRound pre.length (e+224) (e+226)
  let mid := pre ++ round
  let tail := samplerUniformReturn e ++ after
  let P := mid ++ tail
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let skipSum := (events.map fun e => (charge e).skip).sum
  let takeSum := (events.map fun e => (charge e).take).sum
  let skip := skipSum ≤ takeSum
  let bit := decide (takeSum < skipSum)
  have hpre : pre.length = e+2 := by simp [pre,e,samplerUniformHead]
  have hmid : mid.length = e+224 := by simp [mid,round,hpre,samplerGreedyRound_length]
  have hP : before ++ samplerUniformSchedule before.length ++ after = P := by
    simp only [P,mid,round,hpre,pre,tail,e,samplerUniformSchedule,List.append_assoc]
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  obtain ⟨checked,hRound,⟨quotients,hQuot⟩,hHome,hCursor,hCountHome,hCountReg,hZ,hO,hFrame⟩ :=
    samplerGreedyRound_continue pre tail layout denominator rate cap bound bits
      (t+5) (e+224) (e+226) remaining c hc m record events hRate hDen hw hWidth hDepth hNum
      (by omega) hRecord hRecordEnd hGeom hCacheAfter hData hRecords hZero hOne hJump
      mDepth mTable mRadix mLeft mRight mWidth mCursor mCount mRecordHome mCountHome hFitX hFitY
  have hKeep (z : ℤ) (hz : z = 8 ∨ z = 31 ∨ z = 32) : checked z = m z := by
    apply hFrame <;> try omega
    intro event he
    have := hCacheAfter event he
    omega
  let result := samplerUniformNext checked out count bit
  have hNext (z : ℤ) (ho' : z ≠ out) (h31 : z ≠ 31) (h32 : z ≠ 32) :
      result z = checked z := by simp [result,samplerUniformNext,ho',h31,h32]
  dsimp only at hRound ⊢
  rw [hP]
  refine ⟨result, ?_, ⟨quotients,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro output hout
    have hj : (checked 8).toInt < 0 := by rwa [hKeep 8 (by decide)]
    have hReturn := samplerUniformReturn_continue mid after checked e out count t bit hmid
      (by omega) hOut (by omega) ((hKeep 32 (by decide)).trans mOutput)
      ((hKeep 31 (by decide)).trans mCandCount) hZ hO hj
    dsimp only at hReturn
    rw [List.append_assoc] at hReturn
    change EndStatement.exec P _ _ _ = EndStatement.exec P _ _ _ at hReturn
    have hPort : mid.length + (if bit then 2 else 0) = if skip then e+224 else e+226 := by
      rw [hmid]
      by_cases hs : skip
      · have hb : bit = false := by simpa [bit,skip] using hs
        simp [hs,hb]
      · have hb : bit = true := by
          change ¬ skipSum ≤ takeSum at hs
          simp [bit,Nat.lt_of_not_ge hs]
        simp [hs,hb]
    rw [hPort] at hReturn
    have hReturnRun := samplerExec_mono P (extra := 5-(if bit then 4 else 5)) (hReturn.trans hout)
    have hTime : t+(if bit then 4 else 5)+(5-(if bit then 4 else 5)) = t+5 := by
      cases bit <;> simp
    rw [hTime] at hReturnRun
    have hBody := hRound output hReturnRun
    have hHead := samplerUniformHead_continue before (round ++ tail) m count
      (t+5+((7*layout.width+5)+(((events.map charge).map SamplerTraversalCharge.fuel).sum+2) +
      (11*layout.width+9))+((14*layout.width+19)*events.length+6)+8)
      (by omega) hCount mCandCount hJump
    dsimp only at hHead
    rw [if_neg (by omega : count ≠ 0),if_neg (by omega : count ≠ 0)] at hHead
    have hhead' : EndStatement.exec P
        (t+5+((7*layout.width+5)+(((events.map charge).map SamplerTraversalCharge.fuel).sum+2) +
          (11*layout.width+9))+((14*layout.width+19)*events.length+6)+8+1) e m =
      EndStatement.exec P
        (t+5+((7*layout.width+5)+(((events.map charge).map SamplerTraversalCharge.fuel).sum+2) +
          (11*layout.width+9))+((14*layout.width+19)*events.length+6)+8) pre.length m := by
      simpa only [P,mid,pre,e,hpre,List.append_assoc] using hHead
    have hRun := hhead'.trans hBody
    let checkCost := (7*layout.width+5)+(((events.map charge).map SamplerTraversalCharge.fuel).sum+2) +
      (11*layout.width+9)
    let commitCost := (14*layout.width+19)*events.length+6
    change EndStatement.exec P (t+5+checkCost+commitCost+8+1) e m = some output at hRun
    change EndStatement.exec P (t+checkCost+commitCost+14) e m = some output
    rwa [show t+5+checkCost+commitCost+8+1 = t+checkCost+commitCost+14 by omega] at hRun
  · have lift : ∀ (es : List (SamplerCacheEvent C)) (qs : List (List ℕ)), (∀ event ∈ es, layout.left ≤ event.base) →
        List.Forall₂ (fun event digits =>
          event.read checked digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < 2^layout.depth) ∧
          radixDigitsValue (2^layout.depth) digits.reverse =
            alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
              (if skip then event.weight else event.weight*event.take c) event.take) es qs →
        List.Forall₂ (fun event digits =>
          event.read result digits ∧ digits.length = layout.width ∧ (∀ d ∈ digits, d < 2^layout.depth) ∧
          radixDigitsValue (2^layout.depth) digits.reverse =
            alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
              (if skip then event.weight else event.weight*event.take c) event.take) es qs := by
      intro es qs hBases hqs
      induction hqs with
      | nil => exact .nil
      | @cons event digits es qs h _ ih =>
        obtain ⟨hr,hl,hd,hv⟩ := h
        refine .cons ⟨?_,hl,hd,hv⟩ (ih (fun event he => hBases event (by simp [he])))
        intro j hj
        have := hBases event (by simp)
        exact (hNext (event.base+digits.length-1-j) (by omega) (by omega) (by omega)).trans (hr j hj)
    exact lift events quotients (fun event he => by have := hCacheAfter event he; omega) hQuot
  · exact (hNext 29 (by omega) (by decide) (by decide)).trans hHome
  · rw [hNext 27 (by omega) (by decide) (by decide),hCursor,
      hNext 29 (by omega) (by decide) (by decide)]
  · exact (hNext 30 (by omega) (by decide) (by decide)).trans hCountHome
  · exact (hNext 28 (by omega) (by decide) (by decide)).trans hCountReg
  · exact (hNext 5 (by omega) (by decide) (by decide)).trans hZ
  · exact (hNext 7 (by omega) (by decide) (by decide)).trans hO
  · simp [result,samplerUniformNext]
  · simp [result,samplerUniformNext]
  · simp [result,samplerUniformNext,show out ≠ 31 by omega,show out ≠ 32 by omega,bit,takeSum,skipSum,charge]
  · intro z hOut' hz hleft hright htable hcache
    exact (hNext z hOut' (by omega) (by omega)).trans
      (hFrame z (by omega) hleft hright htable hcache)

set_option maxHeartbeats 2500000 in
/-- Execute the complete initialized schedule with one fixed instruction
body and a runtime candidate count. The result contains one exact greedy
decision bit per candidate. -/
theorem samplerUniformSchedule_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t mass : ℕ)
    (m : ℤ → BitVec w) (record out : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hOut : 33 ≤ out) (hOutEnd : out+schedule.length ≤ layout.left)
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
    (hHeaders : samplerScheduleHeaders denominator rate m record events schedule)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap bound event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1) (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ)))
    (mOutput : m 32 = BitVec.ofInt w out) (mCandidates : m 31 = BitVec.ofInt w (-(schedule.length : ℤ))) :
    let P := before ++ samplerUniformSchedule before.length ++ after
    let choices := samplerScheduleChoices denominator rate cap bound schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+230) result = some output →
        EndStatement.exec P (t+2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length)
          before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z, (z < 0 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ 33 ≤ z) →
        (z < layout.left ∨ layout.left+layout.width ≤ z) →
        (z < layout.right ∨ layout.right+layout.width ≤ z) →
        (z < layout.table ∨ layout.table+layout.depth ≤ z) →
        (∀ event ∈ events, z < event.base ∨ event.base+layout.width ≤ z) →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  let limit := (2 : ℤ)^(w-1)
  let radix := (2 : ℕ)^layout.depth
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  induction schedule generalizing m record out events with
  | nil =>
    refine ⟨m, ?_, by simp [samplerScheduleChoices], fun _ _ _ _ _ _ _ => rfl⟩
    intro output hout
    let pre := before ++ samplerUniformHead before.length
    let tail := samplerGreedyRound (before.length+2) (before.length+224) (before.length+226) ++
      samplerUniformReturn before.length ++ after
    have hh := samplerUniformHead_continue before tail m 0 t (by omega) (by positivity)
      (by simpa using mCandidates) hJump
    have hhead : EndStatement.exec (before ++ samplerUniformSchedule before.length ++ after)
        (t+2) before.length m =
        EndStatement.exec (before ++ samplerUniformSchedule before.length ++ after) t
          (before.length+230) m := by
      simpa only [tail,samplerUniformSchedule,List.append_assoc,ite_true] using hh
    simpa using hhead.trans hout
  | cons c rest ih =>
    have hOutEnd' : out+(rest.length : ℤ)+1 ≤ layout.left := by simpa [add_assoc] using hOutEnd
    change 2*mass < radix^layout.width at hCap
    let pc := before.length
    let remaining := (c :: rest).toFinset
    have hc : c ∈ remaining := by simp [remaining]
    have hErase : remaining.erase c = rest.toFinset := by
      have hNot : c ∉ rest.toFinset := by simpa using (List.nodup_cons.mp hNodup).1
      rw [show remaining = insert c rest.toFinset by simp [remaining], Finset.erase_insert hNot]
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let skipSum := (events.map fun e => (charge e).skip).sum
    let takeSum := (events.map fun e => (charge e).take).sum
    let doSkip := skipSum ≤ takeSum
    let bit := decide (takeSum < skipSum)
    have hbit : bit = false ↔ doSkip := by simp [bit,doSkip]
    have hSums : samplerScheduleBranches denominator rate cap bound remaining c
        (events.map SamplerCacheEvent.scheduleWeight) = (skipSum,takeSum) := by
      simp only [samplerScheduleBranches, List.map_map, Function.comp_def, SamplerCacheEvent.scheduleWeight,
        skipSum, takeSum, charge, samplerEventCharge, samplerErasedMass]
    have hCount : 0 ≤ (3 : ℤ)*events.length := by positivity
    have hNonneg : 0 ≤ (3 : ℤ)*events.length*rest.length := by positivity
    have hAllEnd : record+3*(events.length : ℤ)+3*(events.length : ℤ)*rest.length < limit := by
      simpa only [limit,List.length_cons,Nat.cast_succ,mul_add,mul_one,add_assoc,add_comm,add_left_comm]
        using hRecordEnd
    have hAfter (event : SamplerCacheEvent C) (he : event ∈ events) :
        record+3*(events.length : ℤ)+3*(events.length : ℤ)*rest.length ≤ event.base := by
      simpa only [List.length_cons,Nat.cast_succ,mul_add,mul_one,add_assoc,add_comm,add_left_comm]
        using hCacheAfter event he
    obtain ⟨hHeadHeader,hTailHeaders⟩ := hHeaders
    have hTake (event : SamplerCacheEvent C) (he : event ∈ events) : event.take c ≤ 2 :=
      (hData event he).2.2.1 c (by simp)
    obtain ⟨hbSkip,hbTake⟩ :=
      samplerScheduleBranch_bounds remaining c hc layout denominator rate cap bound hRate events hTake
    have hFitSkip : skipSum < radix^layout.width := calc
      _ ≤ _ := hbSkip.trans hTotal
      _ < _ := by omega
    have hFitTake : takeSum < radix^layout.width :=
      (hbTake.trans (Nat.mul_le_mul_left 2 hTotal)).trans_lt hCap
    let P := before ++ samplerUniformSchedule pc ++ after
    let restFuel := 2+(samplerScheduleRoundFuel layout events.length+4)*rest.length
    obtain ⟨next,hRun,⟨quotients,hQuot⟩,hHome,hCursor,hCountHome,hCount,hZ,hO,
      hCountNext,hOutputNext,hBit,hFrame⟩ :=
      samplerUniformCandidate_continue before after layout denominator rate cap bound bits
        (t+restFuel) (c :: rest).length remaining c hc m record out events hRate hDen hw hWidth hDepth
        hNum hOut (by omega) (by simp) hCandCount mOutput mCandidates hRecord (by omega)
        hGeom (fun e he => by have := hAfter e he; omega)
        (fun e he => ⟨(hData e he).1,(hData e he).2.1,hTake e he,(hData e he).2.2.2⟩)
        (samplerScheduleRecordJoin denominator rate m c record events hHeadHeader hReads)
        hZero hOne hJump mDepth mTable mRadix mLeft mRight mWidth mCursor mCount
        mRecordHome mCountHome hFitSkip hFitTake
    have hKeep (z : ℤ) (hz : z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨ z = 25) :
        next z = m z := by
      apply hFrame <;> try omega
      intro e he
      have := hAfter e he
      omega
    let update (e : SamplerCacheEvent C) (digits : List ℕ) : SamplerCacheEvent C :=
      ⟨e.base, digits, (if doSkip then e.weight else e.weight*e.take c), e.take⟩
    let updated := List.zipWith update events quotients
    have hUpdated : List.Forall₂ (fun e u =>
        e.base = u.base ∧ e.take = u.take ∧
        u.weight = (if doSkip then e.weight else e.weight*e.take c) ∧
        u.digits.length = layout.width ∧ (∀ d ∈ u.digits,d < radix) ∧ u.read next u.digits ∧
        radixDigitsValue radix u.digits.reverse =
          alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take)
        events updated := by
      have aux : ∀ es qs, (∀ e ∈ es, layout.left ≤ e.base) →
          List.Forall₂ (fun e ds =>
            e.read next ds ∧ ds.length = layout.width ∧
            (∀ d ∈ ds, d < radix) ∧ radixDigitsValue radix ds.reverse =
              alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound
                (if doSkip then e.weight else e.weight*e.take c) e.take) es qs →
          List.Forall₂ (fun e u =>
            e.base = u.base ∧ e.take = u.take ∧
            u.weight = (if doSkip then e.weight else e.weight*e.take c) ∧
            u.digits.length = layout.width ∧ (∀ d ∈ u.digits,d < radix) ∧ u.read next u.digits ∧
            radixDigitsValue radix u.digits.reverse =
              alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take)
            es (List.zipWith update es qs) := by
        intro es qs hBases hqs
        induction hqs with
        | nil => exact .nil
        | @cons e ds es qs hh _ ihq =>
          obtain ⟨hRead,hLen,hD,hValue⟩ := hh
          exact .cons ⟨rfl,rfl,rfl,hLen,hD,hRead,by simpa only [hErase,update] using hValue⟩
            (ihq (fun e he => hBases e (by simp [he])))
      exact aux events quotients (fun e he => by have := hAfter e he; omega) hQuot
    have hSame : List.Forall₂ (fun e u => e.base = u.base ∧ e.take = u.take) events updated :=
      hUpdated.imp (fun _ _ hh => ⟨hh.1,hh.2.1⟩)
    have hLen := hSame.length_eq
    have hNewAfter (u : SamplerCacheEvent C) (hu : u ∈ updated) :
        record+3*(events.length : ℤ)+3*(updated.length : ℤ)*rest.length ≤ u.base := by
      obtain ⟨e,he,hh⟩ := samplerScheduleMapRight hSame u hu
      rw [← hLen,← hh.1]
      exact hAfter e he
    have hNewHeaders : samplerScheduleHeaders denominator rate next
        (record+3*(events.length : ℤ)) updated rest := by
      apply samplerScheduleHeadersFrame denominator rate m next _ events updated rest hSame hTailHeaders
      intro z hz he
      apply hFrame <;> try omega
      intro e he'
      have := hAfter e he'
      omega
    have hNewData (u : SamplerCacheEvent C) (hu : u ∈ updated) :
        u.digits.length = layout.width ∧ (∀ digit ∈ u.digits,digit < radix) ∧
        (∀ x ∈ rest,u.take x ≤ 2) ∧
        radixDigitsValue radix u.digits.reverse =
          alignedSamplingIntegerTerm rest.toFinset denominator rate cap bound u.weight u.take := by
      obtain ⟨e,he,_,ht,_,hl,hd,_,hv⟩ := samplerScheduleMapRight hUpdated u hu
      exact ⟨hl,hd,fun x hx => by rw [← ht]; exact (hData e he).2.2.1 x (by simp [hx]),hv⟩
    have hNewRead (u : SamplerCacheEvent C) (hu : u ∈ updated) : u.read next u.digits := by
      obtain ⟨_,_,_,_,_,_,_,hread,_⟩ := samplerScheduleMapRight hUpdated u hu
      exact hread
    have hNewTotal : (updated.map fun u => alignedSamplingIntegerTerm rest.toFinset
        denominator rate cap bound u.weight u.take).sum = if doSkip then skipSum else takeSum := by
      have aux : ∀ es us,
          List.Forall₂ (fun (e u : SamplerCacheEvent C) =>
            e.take = u.take ∧ u.weight = (if doSkip then e.weight else e.weight*e.take c)) es us →
          (us.map fun u => alignedSamplingIntegerTerm rest.toFinset
            denominator rate cap bound u.weight u.take).sum =
          (if doSkip then (es.map fun e => (charge e).skip).sum else (es.map fun e => (charge e).take).sum) := by
        intro es us hh
        induction hh with
        | nil => simp
        | cons h _ ih =>
          simp only [List.map_cons,List.sum_cons,← h.1,h.2,ih]
          split <;> simp_all only [ite_true,ite_false,charge,samplerEventCharge,samplerErasedMass,
            alignedSamplingIntegerTerm]
          ac_rfl
      exact aux events updated (hUpdated.imp fun _ _ hh => ⟨hh.2.1,hh.2.2.1⟩)
    have hNewMass : (updated.map fun u => alignedSamplingIntegerTerm rest.toFinset
        denominator rate cap bound u.weight u.take).sum ≤ mass := by
      rw [hNewTotal]
      by_cases h : doSkip
      · rw [if_pos h]
        exact hbSkip.trans hTotal
      · rw [if_neg h]
        exact (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (hbSkip.trans hTotal) 
    obtain ⟨result,hRest,hBits,hRestFrame⟩ :=
      ih next (record+3*(events.length : ℤ)) (out+1) updated (by rwa [← hLen])
        (by simp at hCandCount; omega) (by omega) (by simp at hOutEnd; omega) (by omega) (by rwa [← hLen])
        (samplerScheduleGeometry layout limit events updated hSame hGeom) hNewAfter hNewData
        hNewRead hNewHeaders (List.nodup_cons.mp hNodup).2 hNewMass hZ hO
        (by rwa [hKeep 8 (by decide)])
        ((hKeep 14 (by decide)).trans mDepth) ((hKeep 15 (by decide)).trans mTable)
        ((hKeep 24 (by decide)).trans mRadix) ((hKeep 21 (by decide)).trans mLeft)
        ((hKeep 25 (by decide)).trans mRight) ((hKeep 23 (by decide)).trans mWidth)
        (hCursor.trans hHome) (by rw [hCount,mCountHome,hLen])
        hHome (by rw [hCountHome,mCountHome,hLen]) hOutputNext (by
          rw [hCountNext]
          congr 1
          simp only [List.length_cons,Nat.cast_succ]
          omega)
    have hWeights : updated.map SamplerCacheEvent.scheduleWeight =
        (events.map SamplerCacheEvent.scheduleWeight).map (samplerScheduleUpdate c bit) := by
      have aux : ∀ es us, List.Forall₂ (fun (e u : SamplerCacheEvent C) =>
          e.take = u.take ∧ u.weight = (if doSkip then e.weight else e.weight*e.take c)) es us →
          us.map SamplerCacheEvent.scheduleWeight =
            (es.map SamplerCacheEvent.scheduleWeight).map (samplerScheduleUpdate c bit) := by
        intro es us hh
        induction hh with
        | nil => rfl
        | cons h _ ih =>
          simp only [List.map_cons,List.cons.injEq,ih,and_true]
          unfold SamplerCacheEvent.scheduleWeight samplerScheduleUpdate
          rw [← h.1,h.2]
          by_cases hs : doSkip
          · simp [hs,hbit.mpr hs]
          · have ht : bit = true := by
              cases hb : bit
              · exact False.elim (hs (hbit.mp hb))
              · rfl
            simp [hs,ht]
      exact aux events updated (hUpdated.imp fun _ _ hh => ⟨hh.2.1,hh.2.2.1⟩)
    refine ⟨result, ?_, ?_, ?_⟩
    · intro output hout
      have hDone := hRest output hout
      rw [← hLen] at hDone
      have hFirst := hRun output (by simpa only [restFuel,Nat.add_assoc] using hDone)
      have hFuel (e : SamplerCacheEvent C) (he : e ∈ events) :
          (charge e).fuel ≤ (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
            ((15*layout.width+12)*2+6) + 11) := by
        have hh := Nat.mul_le_mul_left (15*layout.width+12) (hTake e he)
        simp only [charge,samplerEventCharge]
        omega
      have hFuelSum : ((events.map charge).map SamplerTraversalCharge.fuel).sum ≤
          events.length * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
            ((15*layout.width+12)*2+6) + 11) := by
        rw [List.map_map]
        have aux : ∀ (es : List (SamplerCacheEvent C)),
            (∀ e ∈ es, (charge e).fuel ≤ (((16*layout.depth+20)*layout.width+8) +
              (15*layout.width+12) + ((15*layout.width+12)*2+6) + 11)) →
            (es.map (fun e => (charge e).fuel)).sum ≤
              es.length * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
                ((15*layout.width+12)*2+6) + 11) := by
          intro es hh
          induction es with
          | nil => simp
          | cons e es ih =>
            let B := (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
              ((15*layout.width+12)*2+6) + 11)
            change (charge e).fuel + (es.map (fun e => (charge e).fuel)).sum ≤ (es.length+1)*B
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (es.length*B)]
            exact Nat.add_le_add (hh e (by simp)) (ih (fun e he => hh e (by simp [he])))
        exact aux events hFuel
      let firstFuel := t+restFuel+((7*layout.width+5) +
          (((events.map charge).map SamplerTraversalCharge.fuel).sum+2) + (11*layout.width+9)) +
          ((14*layout.width+19)*events.length+6)+14
      let totalFuel := t+2+(samplerScheduleRoundFuel layout events.length+4)*(c :: rest).length
      have hcost : firstFuel ≤ totalFuel := by
        dsimp only [firstFuel,totalFuel,restFuel]
        rw [List.length_cons,Nat.mul_succ]
        unfold samplerScheduleRoundFuel
        omega
      change EndStatement.exec P firstFuel pc m = some output at hFirst
      change EndStatement.exec P totalFuel pc m = some output
      have hh := samplerExec_mono P (extra := totalFuel-firstFuel) hFirst
      rwa [Nat.add_sub_of_le hcost] at hh
    · have hChoices : samplerScheduleChoices denominator rate cap bound (c :: rest)
          (events.map SamplerCacheEvent.scheduleWeight) =
          bit :: samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight) := by
        simp only [samplerScheduleChoices,remaining,hSums,bit,hWeights]
      have hWrite (bs : List Bool) (hbs : bs =
          bit :: samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight)) :
          ∀ j (hj : j < bs.length), result (out+j) = BitVec.ofNat w bs[j].toNat := by
        subst bs
        intro j hj
        cases j with
        | zero =>
          have h := hRestFrame out (by omega) (by omega) (by omega) (by omega)
            (fun u hu => by
              have := hNewAfter u hu
              have hn : 0 ≤ (3 : ℤ)*updated.length*rest.length := by positivity
              omega) (Or.inl (by omega))
          change result (out+0) = BitVec.ofNat w bit.toNat
          rw [add_zero]
          exact h.trans hBit
        | succ j =>
          have hj' : j < (samplerScheduleChoices denominator rate cap bound rest
            (updated.map SamplerCacheEvent.scheduleWeight)).length := by simpa using hj
          have hh := hBits j hj'
          change result (out+(↑(j+1) : ℤ)) = _
          rw [show out+(↑(j+1) : ℤ) = out+1+j by omega]
          exact hh
      exact hWrite _ hChoices
    · intro z hz hl hr ht hc' ho
      have hdisjoint (u : SamplerCacheEvent C) (hu : u ∈ updated) :
          z < u.base ∨ u.base+layout.width ≤ z := by
        obtain ⟨e,he,hb,_⟩ := samplerScheduleMapRight hSame u hu
        rw [← hb]
        exact hc' e he
      exact (hRestFrame z hz hl hr ht hdisjoint (by simp at ho; omega)).trans
        (hFrame z (by simp at ho; omega) hz hl hr ht hc')

end APSPResearch

end

/-! ### merged from `SamplerRecordEmit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Expand one candidate-major input pair (cache base, take count) to
the three-word candidate record used by the uniform selector. -/
def samplerEmitTriplet : List EndStatement.Instr :=
  [.load 3 32, .add 32 32 4, .load 2 32, .add 32 32 4,
    .mul 0 36 2, .add 0 37 0,
    .store 34 3, .add 34 34 4, .store 34 0, .add 34 34 4,
    .store 34 2, .add 34 34 4]

def samplerEmitTripletNext {w : ℕ} (m : ℤ → BitVec w) (source dest base : ℤ)
    (denominator rate take : ℕ) (z : ℤ) : BitVec w :=
  if z = 34 then BitVec.ofInt w (dest+3)
  else if z = dest+2 then BitVec.ofInt w take
  else if z = dest+1 then BitVec.ofInt w (denominator-rate+rate*take : ℕ)
  else if z = dest then BitVec.ofInt w base
  else if z = 0 then BitVec.ofInt w (denominator-rate+rate*take : ℕ)
  else if z = 32 then BitVec.ofInt w (source+2)
  else if z = 2 then BitVec.ofInt w take
  else if z = 3 then BitVec.ofInt w base else m z

set_option maxHeartbeats 1200000 in
/-- Load both input words before writing the three output words, and
advance the source and destination pointers by their respective strides. -/
theorem samplerEmitTriplet_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (source dest base : ℤ) (denominator rate take t : ℕ)
    (hw : 0 < w) (hs : 38 ≤ source) (hd : 38 ≤ dest)
    (hse : source+2 < (2 : ℤ)^(w-1)) (hde : dest+3 < (2 : ℤ)^(w-1))
    (hone : m 4 = BitVec.ofInt w 1)
    (mread : m 32 = BitVec.ofInt w source) (mwrite : m 34 = BitVec.ofInt w dest)
    (mrate : m 36 = BitVec.ofInt w rate) (mbias : m 37 = BitVec.ofInt w (denominator-rate : ℕ))
    (hbase : m source = BitVec.ofInt w base)
    (htake : m (source+1) = BitVec.ofInt w take) :
    let P := before ++ samplerEmitTriplet ++ after
    EndStatement.exec P (t+12) before.length m =
      EndStatement.exec P t (before.length+12)
        (samplerEmitTripletNext m source dest base denominator rate take) := by
  dsimp only
  let e := before.length
  let P := before ++ samplerEmitTriplet ++ after
  have lookup (i : ℕ) (hi : i < 12) :
      P.getD (e+i) .reject = samplerEmitTriplet.getD i .reject := by
    unfold P e
    simp only [List.getD,List.append_assoc,List.getElem?_append_right
      (by omega : before.length ≤ before.length+i),Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [samplerEmitTriplet] using hi)]
  have h₀ : P.getD e .reject = .load 3 32 := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .add 32 32 4 := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .load 2 32 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .add 32 32 4 := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .mul 0 36 2 := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .add 0 37 0 := lookup 5 (by decide)
  have h₆ : P.getD (e+6) .reject = .store 34 3 := lookup 6 (by decide)
  have h₇ : P.getD (e+7) .reject = .add 34 34 4 := lookup 7 (by decide)
  have h₈ : P.getD (e+8) .reject = .store 34 0 := lookup 8 (by decide)
  have h₉ : P.getD (e+9) .reject = .add 34 34 4 := lookup 9 (by decide)
  have h₁₀ : P.getD (e+10) .reject = .store 34 2 := lookup 10 (by decide)
  have h₁₁ : P.getD (e+11) .reject = .add 34 34 4 := lookup 11 (by decide)
  have hsrc0 : (BitVec.ofInt w source).toInt = source :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hsrc1 : (BitVec.ofInt w (source+1)).toInt = source+1 :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hdst0 : (BitVec.ofInt w dest).toInt = dest :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hdst1 : (BitVec.ofInt w (dest+1)).toInt = dest+1 :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hdst2 : (BitVec.ofInt w (dest+2)).toInt = dest+2 :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hs2 : source+1+1 = source+2 := by omega
  have hd2 : dest+1+1 = dest+2 := by omega
  have hd3 : dest+2+1 = dest+3 := by omega
  change EndStatement.exec P (t+12) e m = _
  simp only [EndStatement.exec,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,
    mread,mwrite,hone,mrate,mbias,hsrc0,hsrc1,hdst0,hdst1,hdst2,hbase,htake,
    Int.reduceEq,ite_false,ite_true,← BitVec.ofInt_add,← BitVec.ofInt_mul,
    hs2,hd2,hd3,
    show source+1 ≠ 32 by omega,show source+1 ≠ 3 by omega,
    show (34 : ℤ) ≠ dest by omega,show (4 : ℤ) ≠ dest by omega,show (0 : ℤ) ≠ dest by omega,
    show (34 : ℤ) ≠ dest+1 by omega,show (4 : ℤ) ≠ dest+1 by omega,show (2 : ℤ) ≠ dest+1 by omega,
    show (34 : ℤ) ≠ dest+2 by omega,show (4 : ℤ) ≠ dest+2 by omega,show (2 : ℤ) ≠ dest by omega]
  change EndStatement.exec P t (e+12) _ = EndStatement.exec P t (e+12) _
  congr 1
  funext z
  unfold samplerEmitTripletNext
  by_cases hz : z = 34
  · simp only [hz,ite_true]
  · simp only [hz,ite_false]
    by_cases h2 : z = dest+2
    · simp only [h2,ite_true]
    · simp only [h2,ite_false]
      by_cases h1 : z = dest+1
      · simp only [h1,ite_true,Nat.cast_add,Nat.cast_mul]
      · simp only [h1,ite_false]
        by_cases h0 : z = dest
        · simp only [h0,ite_true]
        · simp only [h0,ite_false]
          by_cases hr0 : z = 0
          · simp only [hr0,ite_true,Nat.cast_add,Nat.cast_mul]
          · simp only [hr0,ite_false]
            by_cases hr32 : z = 32
            · simp only [hr32,ite_true]
            · simp only [hr32,ite_false]

/-- Candidate-major input order for the fixed record emitter. -/
def samplerScheduleInputRows {C : Type*} (events : List (SamplerCacheEvent C))
    (schedule : List C) : List (ℤ × ℕ) :=
  schedule.flatMap fun c => events.map fun e => (e.base,e.take c)

def samplerEmittedRows {w : ℕ} (denominator rate : ℕ) (m : ℤ → BitVec w)
    (dest : ℤ) : List (ℤ × ℕ) → Prop
  | [] => True
  | row :: rest =>
    (m dest = BitVec.ofInt w row.1 ∧
      m (dest+1) = BitVec.ofInt w (denominator-rate+rate*row.2 : ℕ) ∧
      m (dest+2) = BitVec.ofInt w row.2) ∧
    samplerEmittedRows denominator rate m (dest+3) rest

def samplerEmitRows (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2),.bltz 8 (entry+16)] ++ samplerEmitTriplet ++
    [.add 33 33 4,.bltz 8 entry]

private theorem samplerEmitRowKeep {w : ℕ} (m : ℤ → BitVec w)
    (source dest base : ℤ) (denominator rate take : ℕ) (z : ℤ)
    (h34 : z ≠ 34) (h32 : z ≠ 32) (h0 : z ≠ 0) (h2 : z ≠ 2) (h3 : z ≠ 3)
    (hOut : z < dest ∨ dest+3 ≤ z) :
    samplerEmitTripletNext m source dest base denominator rate take z = m z := by
  simp [samplerEmitTripletNext,h34,h32,h0,h2,h3,show z ≠ dest by omega,
    show z ≠ dest+1 by omega,show z ≠ dest+2 by omega]

set_option maxHeartbeats 1800000 in
/-- Expand every input pair in a single fixed loop. The data outside the
written record table remains available to cache construction. -/
theorem samplerEmitRows_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (source dest : ℤ) (denominator rate : ℕ)
    (rows : List (ℤ × ℕ)) (hw : 0 < w) (hs : 38 ≤ source) (hd : 38 ≤ dest)
    (hse : source+2*(rows.length : ℤ) < (2 : ℤ)^(w-1))
    (hde : dest+3*(rows.length : ℤ) < (2 : ℤ)^(w-1))
    (hSep : source+2*(rows.length : ℤ) ≤ dest ∨ dest+3*(rows.length : ℤ) ≤ source)
    (hone : m 4 = BitVec.ofInt w 1) (hjump : (m 8).toInt < 0)
    (mread : m 32 = BitVec.ofInt w source) (mwrite : m 34 = BitVec.ofInt w dest)
    (mcount : m 33 = BitVec.ofInt w (-(rows.length : ℤ)))
    (mrate : m 36 = BitVec.ofInt w rate) (mbias : m 37 = BitVec.ofInt w (denominator-rate : ℕ))
    (hInput : ∀ i (hi : i < rows.length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w rows[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w rows[i].2) :
    let P := before ++ samplerEmitRows before.length ++ after
    ∃ result : ℤ → BitVec w,
      (∀ t, EndStatement.exec P (t+(15*rows.length+2)) before.length m =
        EndStatement.exec P t (before.length+16) result) ∧
      samplerEmittedRows denominator rate result dest rows ∧
      result 32 = BitVec.ofInt w (source+2*(rows.length : ℤ)) ∧
      result 34 = BitVec.ofInt w (dest+3*(rows.length : ℤ)) ∧ result 33 = 0 ∧
      (∀ z, z ≠ 0 → z ≠ 2 → z ≠ 3 → z ≠ 32 → z ≠ 33 → z ≠ 34 →
        (z < dest ∨ dest+3*(rows.length : ℤ) ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ [.bltz 33 (e+2),.bltz 8 (e+16)]
  let mid := pre ++ samplerEmitTriplet
  let tail := [.add 33 33 4,.bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre,e]
  have hmid : mid.length = e+14 := by simp [mid,hpre,samplerEmitTriplet]
  have hP : before ++ samplerEmitRows before.length ++ after = P := by
    simp only [P,mid,pre,tail,e,samplerEmitRows,List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 33 (e+2) := by
    rw [← hP]; simp [e,samplerEmitRows,List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+16) := by
    rw [← hP]; simp [e,samplerEmitRows,List.append_assoc]
  have h₂ : P.getD (e+14) .reject = .add 33 33 4 := by rw [← hmid]; simp [P,tail]
  have h₃ : P.getD (e+15) .reject = .bltz 8 e := by
    rw [show e+15 = mid.length+1 by omega]; simp [P,tail]
  dsimp only
  rw [hP]
  induction rows generalizing m source dest with
  | nil =>
    have hz : m 33 = 0 := by simpa using mcount
    refine ⟨m,?_,trivial,by simpa using mread,by simpa using mwrite,hz,fun _ _ _ _ _ _ _ _ => rfl⟩
    intro t
    change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+16) m
    have hn : ¬ (m 33).toInt < 0 := by simp [hz]
    simp only [EndStatement.exec,h₀,h₁,hn,hjump,ite_false,ite_true]
  | cons row rows ih =>
    have hLen : ((row :: rows).length : ℤ) = (rows.length : ℤ)+1 := by simp
    have hs' : source+2 < (2 : ℤ)^(w-1) := by rw [hLen] at hse; omega
    have hd' : dest+3 < (2 : ℤ)^(w-1) := by rw [hLen] at hde; omega
    have hh := hInput 0 (by simp)
    have hb : m source = BitVec.ofInt w row.1 := by
      have h := hh.1
      change m (source+2*0) = BitVec.ofInt w row.1 at h
      simpa only [mul_zero,add_zero] using h
    have ht : m (source+1) = BitVec.ofInt w row.2 := by
      have h := hh.2
      change m (source+2*0+1) = BitVec.ofInt w row.2 at h
      simpa only [mul_zero,add_zero] using h
    let written := samplerEmitTripletNext m source dest row.1 denominator rate row.2
    let next := fun z => if z = (33 : ℤ) then BitVec.ofInt w (-(rows.length : ℤ)) else written z
    have hKeep (z : ℤ) (h0 : z ≠ 0) (h2 : z ≠ 2) (h3 : z ≠ 3)
        (h32 : z ≠ 32) (h33 : z ≠ 33) (h34 : z ≠ 34)
        (ho : z < dest ∨ dest+3 ≤ z) : next z = m z := by
      exact (show next z = written z from if_neg h33).trans
        (samplerEmitRowKeep m source dest row.1 denominator rate row.2 z h34 h32 h0 h2 h3 ho)
    have hFrameReg (z : ℤ) (hz : z = 4 ∨ z = 8 ∨ z = 36 ∨ z = 37) : next z = m z :=
      hKeep z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hNextRead : next 32 = BitVec.ofInt w (source+2) := by
      simp [next,written,samplerEmitTripletNext,show (32 : ℤ) ≠ dest by omega,
        show (32 : ℤ) ≠ dest+1 by omega,show (32 : ℤ) ≠ dest+2 by omega]
    have hNextWrite : next 34 = BitVec.ofInt w (dest+3) := by
      simp [next,written,samplerEmitTripletNext]
    have hNextInput (i : ℕ) (hi : i < rows.length) :
        next (source+2+2*(i : ℤ)) = BitVec.ofInt w rows[i].1 ∧
        next (source+2+2*(i : ℤ)+1) = BitVec.ofInt w rows[i].2 := by
      have hOld := hInput (i+1) (by simp; omega)
      have hAddr : source+2*(↑(i+1) : ℤ) = source+2+2*(i : ℤ) := by omega
      rw [hAddr] at hOld
      change m (source+2+2*(i : ℤ)) = BitVec.ofInt w rows[i].1 ∧
        m (source+2+2*(i : ℤ)+1) = BitVec.ofInt w rows[i].2 at hOld
      have hOutside (z : ℤ) (hlo : source ≤ z) (hhi : z < source+2*((row :: rows).length : ℤ)) :
          next z = m z := by
        apply hKeep <;> omega
      exact ⟨(hOutside _ (by omega) (by rw [hLen]; omega)).trans hOld.1,
        (hOutside _ (by omega) (by rw [hLen]; omega)).trans hOld.2⟩
    obtain ⟨result,hRest,hRows,hSrc,hDst,hCount,hFrame⟩ :=
      ih next (source+2) (dest+3) (by omega) (by omega)
        (by rw [hLen] at hse; omega) (by rw [hLen] at hde; omega)
        (by rw [hLen] at hSep; omega)
        ((hFrameReg 4 (by decide)).trans hone) (by rwa [hFrameReg 8 (by decide)])
        hNextRead hNextWrite (by simp [next])
        ((hFrameReg 36 (by decide)).trans mrate) ((hFrameReg 37 (by decide)).trans mbias) hNextInput
    refine ⟨result,?_,?_,?_,?_,hCount,?_⟩
    · intro t
      let fuel := t+(15*rows.length+2)
      have hBody := samplerEmitTriplet_continue pre tail m source dest row.1 denominator rate row.2
        (fuel+2) hw hs hd hs' hd' hone mread mwrite mrate mbias hb ht
      dsimp only at hBody
      have hBody' : EndStatement.exec P (fuel+2+12) (e+2) m =
          EndStatement.exec P (fuel+2) (e+14) written := by
        simpa only [P,mid,hpre,written,Nat.add_assoc] using hBody
      have hCountEnc : (m 33).toInt = -((rows.length : ℤ)+1) := by
        rw [mcount,hLen,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      have hneg : (m 33).toInt < 0 := by rw [hCountEnc]; omega
      have hStart (budget : ℕ) : EndStatement.exec P (budget+1) e m =
          EndStatement.exec P budget (e+2) m := by
        simp only [EndStatement.exec,h₀,hneg,ite_true]
      have hf (z : ℤ) (hz : z = 33 ∨ z = 4 ∨ z = 8) : written z = m z :=
        samplerEmitRowKeep m source dest row.1 denominator rate row.2 z
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hInc : written 33 + written 4 = BitVec.ofInt w (-(rows.length : ℤ)) := by
        rw [hf 33 (by decide),hf 4 (by decide),mcount,hone,← BitVec.ofInt_add,hLen]
        congr 1
        omega
      have hBack (budget : ℕ) : EndStatement.exec P (budget+2) (e+14) written =
          EndStatement.exec P budget e next := by
        simp only [EndStatement.exec,h₂,h₃,Int.reduceEq,ite_false,hInc,hf 8 (by decide),hjump,
          ite_true,next]
      have hRun := (hStart _).trans (hBody'.trans ((hBack _).trans (hRest t)))
      rw [show fuel+2+12+1 = t+(15*(row :: rows).length+2) by
        dsimp [fuel]; simp only [Nat.mul_succ]; omega] at hRun
      exact hRun
    · have hMem (z : ℤ) (hz : dest ≤ z) (he : z < dest+3) : result z = next z :=
        hFrame z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl he)
      refine ⟨⟨?_,?_,?_⟩,hRows⟩
      · rw [hMem _ (by omega) (by omega)]
        simp [next,written,samplerEmitTripletNext,show dest ≠ 33 by omega,show dest ≠ 34 by omega,
          show dest ≠ dest+1 by omega,show dest ≠ dest+2 by omega]
      · rw [hMem _ (by omega) (by omega)]
        simp [next,written,samplerEmitTripletNext,show dest+1 ≠ 33 by omega,
          show dest+1 ≠ 34 by omega,show dest+1 ≠ dest+2 by omega]
      · rw [hMem _ (by omega) (by omega)]
        simp [next,written,samplerEmitTripletNext,show dest+2 ≠ 33 by omega,show dest+2 ≠ 34 by omega]
    · rw [hSrc,hLen]; congr 1; omega
    · rw [hDst,hLen]; congr 1; omega
    · intro z h0 h2 h3 h32 h33 h34 ho
      rw [hLen] at ho
      exact (hFrame z h0 h2 h3 h32 h33 h34 (by omega)).trans
        (hKeep z h0 h2 h3 h32 h33 h34 (by omega))

private theorem samplerEmittedRows_append {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (dest : ℤ) (first second : List (ℤ × ℕ)) :
    samplerEmittedRows denominator rate m dest (first ++ second) ↔
      samplerEmittedRows denominator rate m dest first ∧
      samplerEmittedRows denominator rate m (dest+3*(first.length : ℤ)) second := by
  induction first generalizing dest with
  | nil => simp [samplerEmittedRows]
  | cons row first ih =>
    simp only [List.cons_append,samplerEmittedRows,ih,List.length_cons,Nat.cast_succ]
    rw [show dest+3+3*(first.length : ℤ) = dest+3*((first.length : ℤ)+1) by omega]
    tauto

private theorem samplerEmittedRows_candidate {C : Type*} {w : ℕ}
    (denominator rate : ℕ) (m : ℤ → BitVec w) (dest : ℤ)
    (events : List (SamplerCacheEvent C)) (c : C)
    (h : samplerEmittedRows denominator rate m dest (events.map fun e => (e.base,e.take c))) :
    samplerCandidateHeaders denominator rate m c dest events := by
  induction events generalizing dest with
  | nil => trivial
  | cons event events ih =>
    exact ⟨h.1,ih (dest+3) h.2⟩

/-- Candidate-major emitted triples match exactly the header invariant
used by the uniform sampler, including the common stride. -/
theorem samplerEmittedRows_headers {C : Type*} {w : ℕ}
    (denominator rate : ℕ) (m : ℤ → BitVec w) (dest : ℤ)
    (events : List (SamplerCacheEvent C)) (schedule : List C)
    (h : samplerEmittedRows denominator rate m dest (samplerScheduleInputRows events schedule)) :
    samplerScheduleHeaders denominator rate m dest events schedule := by
  induction schedule generalizing dest with
  | nil => trivial
  | cons c rest ih =>
    change samplerEmittedRows denominator rate m dest
      ((events.map fun e => (e.base,e.take c)) ++ samplerScheduleInputRows events rest) at h
    rw [samplerEmittedRows_append,List.length_map] at h
    exact ⟨samplerEmittedRows_candidate denominator rate m dest events c h.1,
      ih (dest+3*(events.length : ℤ)) h.2⟩

/-- Compute the base Bernoulli factor once, then stream all candidate
headers in the same fixed 17-instruction block, irrespective of counts. -/
def samplerPrepareScheduleHeaders (entry : ℕ) : List EndStatement.Instr :=
  .sub 37 35 36 :: samplerEmitRows (entry+1)

theorem samplerPrepareScheduleHeaders_length (entry : ℕ) :
    (samplerPrepareScheduleHeaders entry).length = 17 := by
  simp [samplerPrepareScheduleHeaders,samplerEmitRows,samplerEmitTriplet]

theorem samplerScheduleInputRows_length {C : Type*} (events : List (SamplerCacheEvent C))
    (schedule : List C) : (samplerScheduleInputRows events schedule).length = events.length*schedule.length := by
  induction schedule with
  | nil => rfl
  | cons c rest ih =>
    change ((events.map fun e => (e.base,e.take c)) ++ samplerScheduleInputRows events rest).length =
      events.length*(c :: rest).length
    simp only [List.length_append,List.length_map,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- Produce the actual uniform sampler table from raw per-candidate
cache addresses and multiplicities. Existing cache words are framed. -/
theorem samplerPrepareScheduleHeaders_continue {w : ℕ} {C : Type*}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (source dest : ℤ) (denominator rate : ℕ) (events : List (SamplerCacheEvent C)) (schedule : List C)
    (hw : 0 < w) (hRate : rate ≤ denominator) (hs : 38 ≤ source) (hd : 38 ≤ dest)
    (hse : source+2*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hde : dest+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hSep : source+2*(events.length : ℤ)*schedule.length ≤ dest ∨
      dest+3*(events.length : ℤ)*schedule.length ≤ source)
    (hone : m 4 = BitVec.ofInt w 1) (hjump : (m 8).toInt < 0)
    (mread : m 32 = BitVec.ofInt w source) (mwrite : m 34 = BitVec.ofInt w dest)
    (mcount : m 33 = BitVec.ofInt w (-(events.length : ℤ)*schedule.length))
    (mden : m 35 = BitVec.ofInt w denominator) (mrate : m 36 = BitVec.ofInt w rate)
    (hInput : ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2) :
    let P := before ++ samplerPrepareScheduleHeaders before.length ++ after
    ∃ result : ℤ → BitVec w,
      (∀ t, EndStatement.exec P (t+(15*(events.length*schedule.length)+3)) before.length m =
        EndStatement.exec P t (before.length+17) result) ∧
      samplerScheduleHeaders denominator rate result dest events schedule ∧
      result 32 = BitVec.ofInt w (source+2*(events.length : ℤ)*schedule.length) ∧
      (∀ z, z ≠ 0 → z ≠ 2 → z ≠ 3 → z ≠ 32 → z ≠ 33 → z ≠ 34 → z ≠ 37 →
        (z < dest ∨ dest+3*(events.length : ℤ)*schedule.length ≤ z) → result z = m z) := by
  let rows := samplerScheduleInputRows events schedule
  let pre := before ++ [.sub 37 35 36]
  let P := pre ++ samplerEmitRows pre.length ++ after
  let ready := fun z => if z = (37 : ℤ) then BitVec.ofInt w (denominator-rate : ℕ) else m z
  have hp : pre.length = before.length+1 := by simp [pre]
  have hP : before ++ samplerPrepareScheduleHeaders before.length ++ after = P := by
    simp only [P,hp,pre,samplerPrepareScheduleHeaders,List.append_assoc,List.nil_append,List.cons_append]
  have hInst : P.getD before.length .reject = .sub 37 35 36 := by simp [P,pre,List.append_assoc]
  have hLen : rows.length = events.length*schedule.length := samplerScheduleInputRows_length _ _
  have hLength (k : ℤ) : k*(rows.length : ℤ) = k*(events.length : ℤ)*schedule.length := by
    rw [hLen,Nat.cast_mul,mul_assoc]
  obtain ⟨result,hExec,hRows,hSrc,_,_,hFrame⟩ :=
    samplerEmitRows_continue pre after ready source dest denominator rate rows hw hs hd
      (by rwa [hLength]) (by rwa [hLength]) (by rwa [hLength,hLength])
      (by simpa [ready] using hone) (by simpa [ready] using hjump)
      (by simpa [ready] using mread) (by simpa [ready] using mwrite)
      (by simpa only [ready,Int.reduceEq,ite_false,hLen,Nat.cast_mul,neg_mul] using mcount)
      (by simpa [ready] using mrate) (by simp [ready])
      (fun i hi => by
        simpa only [ready,show source+2*(i : ℤ) ≠ 37 by omega,
          show source+2*(i : ℤ)+1 ≠ 37 by omega,ite_false] using hInput i hi)
  dsimp only
  rw [hP]
  refine ⟨result,?_,samplerEmittedRows_headers denominator rate result dest events schedule hRows,by simpa only [hLength] using hSrc,?_⟩
  · intro t
    let fuel := t+(15*rows.length+2)
    have hStart (budget : ℕ) : EndStatement.exec P (budget+1) before.length m =
        EndStatement.exec P budget pre.length ready := by
      simp only [EndStatement.exec,hInst,hp,ready,mden,mrate,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,
        ← BitVec.ofInt_add,Nat.cast_sub hRate,sub_eq_add_neg]
    have hRun := (hStart fuel).trans (hExec t)
    rw [show fuel+1 = t+(15*(events.length*schedule.length)+3) by dsimp [fuel]; rw [hLen]; omega] at hRun
    rw [show pre.length+16 = before.length+17 by omega] at hRun
    exact hRun
  · intro z h0 h2 h3 h32 h33 h34 h37 ho
    exact (hFrame z h0 h2 h3 h32 h33 h34 (by rwa [hLength])).trans (if_neg h37)

/-- The same source cursor that streams raw input pairs becomes the
selection output cursor at the end of the input array. -/
def samplerEmitAndSelect (entry : ℕ) : List EndStatement.Instr :=
  samplerPrepareScheduleHeaders entry ++ samplerUniformSchedule (entry+17)

theorem samplerEmitAndSelect_length (entry : ℕ) : (samplerEmitAndSelect entry).length = 247 := by
  simp [samplerEmitAndSelect,samplerPrepareScheduleHeaders_length,samplerUniformSchedule_length]

set_option maxHeartbeats 1000000 in
/-- Emit all candidate tables and execute the uniform greedy selector.
The caller supplies raw cache-base/multiplicity pairs and initial cache
digits. Divisor headers and selection bits are both written by the RAM. -/
theorem samplerEmitAndSelect_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t mass : ℕ)
    (m : ℤ → BitVec w) (source record : ℤ) (events : List (SamplerCacheEvent C))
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
    (hZero : m 5 = 0) (hOne : m 7 = BitVec.ofInt w 1) (hJump : (m 8).toInt < 0)
    (mDepth : m 14 = BitVec.ofInt w (-(layout.depth : ℤ)))
    (mTable : m 15 = BitVec.ofInt w (layout.table+layout.depth-1))
    (mRadix : m 24 = BitVec.ofInt w ((2:ℕ)^layout.depth : ℕ))
    (mLeft : m 21 = BitVec.ofInt w layout.left) (mRight : m 25 = BitVec.ofInt w layout.right)
    (mWidth : m 23 = BitVec.ofInt w (-(layout.width : ℤ)))
    (mCursor : m 27 = BitVec.ofInt w record)
    (mCount : m 28 = BitVec.ofInt w (-(events.length : ℤ)))
    (mRecordHome : m 29 = BitVec.ofInt w record)
    (mCountHome : m 30 = BitVec.ofInt w (-(events.length : ℤ)))
    (mSource : m 32 = BitVec.ofInt w source) (mDest : m 34 = BitVec.ofInt w record)
    (mRows : m 33 = BitVec.ofInt w (-(events.length : ℤ)*schedule.length))
    (mDen : m 35 = BitVec.ofInt w denominator) (mRate : m 36 = BitVec.ofInt w rate)
    (mOne4 : m 4 = BitVec.ofInt w 1)
    (mCandidates : m 31 = BitVec.ofInt w (-(schedule.length : ℤ))) :
    let P := before ++ samplerEmitAndSelect before.length ++ after
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap bound schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+247) result = some output →
        EndStatement.exec P (t+prep+select) before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z : ℤ, (z < 0 ∨ 38 ≤ z) → z < layout.left →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  let out := source+2*(events.length : ℤ)*schedule.length
  let pre := before ++ samplerPrepareScheduleHeaders before.length
  let P := pre ++ samplerUniformSchedule pre.length ++ after
  let prep := 15*(events.length*schedule.length)+3
  let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
  have hLeft := layout.leftStart
  have hRight := layout.leftEnd
  have hTable := layout.rightEnd
  have hCache := layout.tableEnd
  have hsize : 0 ≤ 2*(events.length : ℤ)*schedule.length := by positivity
  have hrecsize : 0 ≤ 3*(events.length : ℤ)*schedule.length := by positivity
  have hpre : pre.length = before.length+17 := by simp [pre,samplerPrepareScheduleHeaders_length]
  have hP : before ++ samplerEmitAndSelect before.length ++ after = P := by
    simp only [P,hpre,pre,samplerEmitAndSelect,List.append_assoc]
  obtain ⟨emitted,hEmit,hHeaders,hOut,hFrame⟩ :=
    samplerPrepareScheduleHeaders_continue before (samplerUniformSchedule pre.length ++ after)
      m source record denominator rate events schedule (by omega) hRate.le hSource (by omega)
      (by omega) hRecordEnd (Or.inl (by omega)) mOne4 hJump mSource mDest mRows mDen mRate hInput
  have hReg (z : ℤ) (hz : z = 5 ∨ z = 7 ∨ z = 8 ∨ z = 14 ∨ z = 15 ∨ z = 21 ∨ z = 23 ∨ z = 24 ∨
      z = 25 ∨ z = 27 ∨ z = 28 ∨ z = 29 ∨ z = 30 ∨ z = 31) : emitted z = m z :=
    hFrame z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  have hEmittedRead (event : SamplerCacheEvent C) (he : event ∈ events) : event.read emitted event.digits := by
    intro j hj
    have hb := hCacheAfter event he
    exact (hFrame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega))).trans (hReads event he j hj)
  obtain ⟨result,hExec,hBits,hSelectFrame⟩ :=
    samplerUniformSchedule_continue pre after layout denominator rate cap bound bits t mass
      emitted record out events schedule hRate hDen hw hWidth hDepth hNum hCandCount (by omega)
      hOutEnd hRecord hRecordEnd hGeom hCacheAfter hData hEmittedRead hHeaders hNodup hTotal hCap
      ((hReg 5 (by decide)).trans hZero) ((hReg 7 (by decide)).trans hOne)
      (by rwa [hReg 8 (by decide)]) ((hReg 14 (by decide)).trans mDepth)
      ((hReg 15 (by decide)).trans mTable) ((hReg 24 (by decide)).trans mRadix)
      ((hReg 21 (by decide)).trans mLeft) ((hReg 25 (by decide)).trans mRight)
      ((hReg 23 (by decide)).trans mWidth) ((hReg 27 (by decide)).trans mCursor)
      ((hReg 28 (by decide)).trans mCount) ((hReg 29 (by decide)).trans mRecordHome)
      ((hReg 30 (by decide)).trans mCountHome) hOut ((hReg 31 (by decide)).trans mCandidates)
  dsimp only
  rw [hP]
  refine ⟨result,?_,hBits,?_⟩
  swap
  · intro z hz hl hout
    have hr (event : SamplerCacheEvent C) (he : event ∈ events) :
        (z < event.base ∨ event.base+layout.width ≤ z) := by
      have := hCacheAfter event he
      left
      omega
    exact (hSelectFrame z (by omega) (Or.inl hl) (Or.inl (by omega))
      (Or.inl (by omega)) hr hout).trans (hFrame z (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
  intro output hout
  have hExec' := hExec output (by
    rw [show pre.length+230 = before.length+247 by omega]
    exact hout)
  have hh := hEmit (t+select)
  have hEmit' : EndStatement.exec P ((t+select)+prep) before.length m =
      EndStatement.exec P (t+select) pre.length emitted := by
    simpa only [P,pre,prep,← hpre,List.append_assoc] using hh
  have hRun := hEmit'.trans (by simpa only [P,select,Nat.add_assoc] using hExec')
  rw [show t+select+prep = t+prep+select by omega] at hRun
  exact hRun

end APSPResearch

end

/-! ### merged from `SamplerFactorTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Build a contiguous Bernoulli-factor table from the take multipliers.
Registers 32 and 34 are the input and output cursors and 33 is the
negative remaining count. Registers 36 and 37 hold the rate numerator
and its complement in the denominator. -/
def samplerFactorTable (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2), .bltz 8 (entry+10), .load 2 32, .mul 2 2 36,
    .add 2 2 37, .store 34 2, .add 32 32 4, .add 34 34 4, .add 33 33 4, .bltz 8 entry]

theorem samplerFactorTable_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (source dest : ℤ) (denominator takeRate t : ℕ)
    (takes : List ℕ) (hw : 0 < w)
    (hs : 38 ≤ source) (hd : 38 ≤ dest)
    (hse : source+takes.length < (2 : ℤ)^(w-1))
    (hde : dest+takes.length < (2 : ℤ)^(w-1))
    (hsep : source+takes.length ≤ dest ∨ dest+takes.length ≤ source)
    (hone : m 4 = BitVec.ofInt w 1) (hj : (m 8).toInt < 0)
    (mread : m 32 = BitVec.ofInt w source)
    (mwrite : m 34 = BitVec.ofInt w dest)
    (mcount : m 33 = BitVec.ofInt w (-(takes.length : ℤ)))
    (mrate : m 36 = BitVec.ofInt w takeRate)
    (mskip : m 37 = BitVec.ofInt w (denominator-takeRate : ℕ))
    (hinput : ∀ j (hj : j < takes.length), m (source+j) = BitVec.ofInt w takes[j]) :
    let P := before ++ samplerFactorTable before.length ++ after
    ∃ result, EndStatement.exec P (t+(9*takes.length+2)) before.length m =
      EndStatement.exec P t (before.length+10) result ∧
      result 32 = BitVec.ofInt w (source+takes.length) ∧
      result 34 = BitVec.ofInt w (dest+takes.length) ∧ result 33 = 0 ∧
      (∀ j (hj : j < takes.length),
        result (dest+j) = BitVec.ofInt w (denominator-takeRate+takeRate*takes[j] : ℕ)) ∧
      (∀ z, z ≠ 2 → z ≠ 32 → z ≠ 33 → z ≠ 34 →
        (z < dest ∨ dest+takes.length ≤ z) → result z = m z) := by
  let e := before.length
  let P := before ++ samplerFactorTable e ++ after
  have lookup (i : ℕ) (hi : i < 10) :
      P.getD (e+i) .reject = (samplerFactorTable e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length+i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [samplerFactorTable] using hi)]
  have h₀ : P.getD e .reject = .bltz 33 (e+2) := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+10) := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .load 2 32 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .mul 2 2 36 := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .add 2 2 37 := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .store 34 2 := lookup 5 (by decide)
  have h₆ : P.getD (e+6) .reject = .add 32 32 4 := lookup 6 (by decide)
  have h₇ : P.getD (e+7) .reject = .add 34 34 4 := lookup 7 (by decide)
  have h₈ : P.getD (e+8) .reject = .add 33 33 4 := lookup 8 (by decide)
  have h₉ : P.getD (e+9) .reject = .bltz 8 e := lookup 9 (by decide)
  change ∃ result, EndStatement.exec P _ e m = EndStatement.exec P t (e+10) result ∧ _
  clear_value P
  induction takes generalizing m source dest with
  | nil =>
    have hzero : m 33 = 0 := by simpa using mcount
    have hnot : ¬ (m 33).toInt < 0 := by rw [hzero]; simp
    refine ⟨m, ?_, by simpa using mread, by simpa using mwrite, hzero, by simp,
      fun _ _ _ _ _ _ => rfl⟩
    change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+10) m
    simp only [EndStatement.exec, h₀, h₁, hnot, hj, ite_false, ite_true]
  | cons take rest ih =>
    let factor := denominator-takeRate+takeRate*take
    have hsrc : (BitVec.ofInt w source).toInt = source :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hdst : (BitVec.ofInt w dest).toInt = dest :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hcnt : (BitVec.ofInt w (-(↑(rest.length+1) : ℤ))).toInt < 0 := by
      have hlen : (↑(rest.length+1) : ℤ) ≤ (2 : ℤ)^(w-1) := by
        simp only [List.length_cons, Nat.cast_succ] at hse
        push_cast
        omega
      rw [BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    have hm : m source = BitVec.ofInt w take := by
      have h := hinput 0 (by simp)
      rw [Nat.cast_zero, add_zero] at h
      exact h
    let next : ℤ → BitVec w := fun z =>
      if z = 33 then BitVec.ofInt w (-(rest.length : ℤ))
      else if z = 34 then BitVec.ofInt w (dest+1)
      else if z = 32 then BitVec.ofInt w (source+1)
      else if z = dest ∨ z = 2 then BitVec.ofInt w factor else m z
    have step (fuel : ℕ) : EndStatement.exec P (fuel+9) e m =
        EndStatement.exec P fuel e next := by
      have hround : -(↑(rest.length+1) : ℤ)+1 = -(rest.length : ℤ) := by simp <;> omega
      have hval : BitVec.ofInt w take * BitVec.ofInt w takeRate +
          BitVec.ofInt w (denominator-takeRate : ℕ) = BitVec.ofInt w factor := by
        simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, factor, Nat.cast_add, Nat.cast_mul]
        ac_rfl
      have mn' : m 33 = BitVec.ofInt w (-(↑(rest.length+1) : ℤ)) := mcount
      simp only [EndStatement.exec, h₀, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, mn', hcnt,
        mread, mwrite, hsrc, hdst, hm, Int.reduceEq, mrate, mskip, hval, hone, hj, ite_true, ite_false,
        show (4 : ℤ) ≠ dest by omega, show (8 : ℤ) ≠ dest by omega,
        show (32 : ℤ) ≠ dest by omega, show (33 : ℤ) ≠ dest by omega, show (34 : ℤ) ≠ dest by omega,
        ← BitVec.ofInt_add, hround, next]
      congr 1
      funext z
      by_cases h33 : z = 33 <;> by_cases h34 : z = 34 <;> by_cases h32 : z = 32 <;>
        by_cases hz : z = dest <;> by_cases h2 : z = 2 <;> simp [h33, h34, h32, hz, h2]
    have keep (z : ℤ) (h2 : z ≠ 2) (h32 : z ≠ 32) (h33 : z ≠ 33) (h34 : z ≠ 34)
        (hz : z ≠ dest) : next z = m z := by simp [next, h2, h32, h33, h34, hz]
    have hreadNext (j : ℕ) (hj : j < rest.length) :
        next (source+1+j) = BitVec.ofInt w rest[j] := by
      have hne : source+1+(j : ℤ) ≠ dest := by
        rcases hsep with h | h
        · simp at h; omega
        · simp at h; omega
      rw [keep _ (by omega) (by omega) (by omega) (by omega) hne]
      convert hinput (j+1) (by simpa using hj) using 2 <;> simp <;> omega
    have hsep' : source+1+(rest.length : ℤ) ≤ dest+1 ∨ dest+1+rest.length ≤ source+1 := by
      rcases hsep with h | h
      · left; simp at h; omega
      · right; simp at h; omega
    have h4 := keep 4 (by decide) (by decide) (by decide) (by decide) (by omega)
    have h8 := keep 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    have h36 := keep 36 (by decide) (by decide) (by decide) (by decide) (by omega)
    have h37 := keep 37 (by decide) (by decide) (by decide) (by decide) (by omega)
    obtain ⟨result, hrun, hsrc', hdst', hcnt', hvals, hframe⟩ :=
      ih next (source+1) (dest+1) (by omega) (by omega)
        (by simp at hse; omega) (by simp at hde; omega) hsep'
        (h4.trans hone) (by rw [h8]; exact hj) (by simp [next]) (by simp [next])
        (by simp [next]) (h36.trans mrate) (h37.trans mskip) hreadNext
    refine ⟨result, ?_, ?_, ?_, hcnt', ?_, ?_⟩
    · have htime : t+(9*(take :: rest).length+2) = (t+(9*rest.length+2))+9 := by simp; omega
      exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans
        ((step _).trans hrun)
    · convert hsrc' using 2 <;> simp <;> omega
    · convert hdst' using 2 <;> simp <;> omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [hframe dest (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
        change next dest = BitVec.ofInt w factor
        simp [next, show dest ≠ 33 by omega, show dest ≠ 34 by omega, show dest ≠ 32 by omega]
      | succ j =>
        have h := hvals j (by simpa using hj)
        convert h using 2 <;> simp <;> omega
    · intro z h2 h32 h33 h34 hz
      have hout : z < dest+1 ∨ dest+1+rest.length ≤ z := by
        rcases hz with h | h
        · exact Or.inl (by omega)
        · right; simp at h; omega
      have hne : z ≠ dest := by
        rcases hz with h | h
        · omega
        · simp at h; omega
      exact (hframe z h2 h32 h33 h34 hout).trans (keep z h2 h32 h33 h34 hne)

/-- The table entries are positive and fit both the multiplication
carry bound and the signed word used by the digit divider. -/
theorem samplerBernoulliFactor_fits (denominator takeRate take depth scan w : ℕ)
    (hrate : takeRate < denominator) (htake : take ≤ 2)
    (hden : 2*denominator ≤ 2^scan) (hw : depth+scan+1 ≤ w) :
    let factor := denominator-takeRate+takeRate*take
    0 < factor ∧ factor ≤ 2^scan ∧ 2^depth*factor ≤ 2^(w-1) := by
  let factor := denominator-takeRate+takeRate*take
  have hfactor : factor ≤ 2*denominator := by
    have h := Nat.mul_le_mul_left takeRate htake
    dsimp [factor]
    omega
  refine ⟨Nat.add_pos_left (Nat.sub_pos_of_lt hrate) _, hfactor.trans hden, ?_⟩
  calc
    _ ≤ 2^depth * 2^scan := Nat.mul_le_mul_left _ (hfactor.trans hden)
    _ = 2^(depth+scan) := (pow_add ..).symm
    _ ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Compute the complement from the runtime denominator and rate
numerator, then build the factor table. -/
def samplerPrepareFactorTable (entry : ℕ) : List EndStatement.Instr :=
  .sub 37 35 36 :: samplerFactorTable (entry+1)

theorem samplerPrepareFactorTable_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (source dest : ℤ) (denominator takeRate t : ℕ)
    (takes : List ℕ) (hw : 0 < w) (hrate : takeRate ≤ denominator)
    (hs : 38 ≤ source) (hd : 38 ≤ dest)
    (hse : source+takes.length < (2 : ℤ)^(w-1))
    (hde : dest+takes.length < (2 : ℤ)^(w-1))
    (hsep : source+takes.length ≤ dest ∨ dest+takes.length ≤ source)
    (hone : m 4 = BitVec.ofInt w 1) (hj : (m 8).toInt < 0)
    (mread : m 32 = BitVec.ofInt w source)
    (mwrite : m 34 = BitVec.ofInt w dest)
    (mcount : m 33 = BitVec.ofInt w (-(takes.length : ℤ)))
    (mden : m 35 = BitVec.ofInt w denominator) (mrate : m 36 = BitVec.ofInt w takeRate)
    (hinput : ∀ j (hj : j < takes.length), m (source+j) = BitVec.ofInt w takes[j]) :
    let P := before ++ samplerPrepareFactorTable before.length ++ after
    ∃ result, EndStatement.exec P (t+(9*takes.length+3)) before.length m =
      EndStatement.exec P t (before.length+11) result ∧
      result 32 = BitVec.ofInt w (source+takes.length) ∧
      result 34 = BitVec.ofInt w (dest+takes.length) ∧ result 33 = 0 ∧
      (∀ j (hj : j < takes.length),
        result (dest+j) = BitVec.ofInt w (denominator-takeRate+takeRate*takes[j] : ℕ)) ∧
      (∀ z, z ≠ 2 → z ≠ 32 → z ≠ 33 → z ≠ 34 → z ≠ 37 →
        (z < dest ∨ dest+takes.length ≤ z) → result z = m z) := by
  let pre := before ++ [.sub 37 35 36]
  let P := pre ++ samplerFactorTable pre.length ++ after
  have hpre : pre.length = before.length+1 := by simp [pre]
  have hprogram : before ++ samplerPrepareFactorTable before.length ++ after = P := by
    simp [P, pre, samplerPrepareFactorTable, List.append_assoc]
  have hinst : P.getD before.length .reject = .sub 37 35 36 := by
    simp [P, pre, List.append_assoc]
  let ready : ℤ → BitVec w := fun z =>
    if z = 37 then BitVec.ofInt w (denominator-takeRate : ℕ) else m z
  obtain ⟨result, hrun, hread, hwrite, hcount, hvals, hframe⟩ :=
    samplerFactorTable_continue pre after ready source dest denominator takeRate t takes hw hs hd hse hde
      hsep (by simpa [ready] using hone) (by simpa [ready] using hj)
      (by simpa [ready] using mread) (by simpa [ready] using mwrite)
      (by simpa [ready] using mcount) (by simpa [ready] using mrate) (by simp [ready])
      (fun j hj => by simpa [ready, show source+(j : ℤ) ≠ 37 by omega] using hinput j hj)
  have hsetup (fuel : ℕ) : EndStatement.exec P (fuel+1) before.length m =
      EndStatement.exec P fuel pre.length ready := by
    simp only [EndStatement.exec, hinst, hpre, ready, mden, mrate, BitVec.sub_eq_add_neg,
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Nat.cast_sub hrate, sub_eq_add_neg]
  dsimp only
  rw [hprogram]
  refine ⟨result, ?_, hread, hwrite, hcount, hvals, ?_⟩
  · rw [show t+(9*takes.length+3) = (t+(9*takes.length+2))+1 by omega]
    exact (hsetup _).trans (by simpa only [P, hpre, Nat.add_assoc] using hrun)
  · intro z h2 h32 h33 h34 h37 hdest
    simpa [ready, h37] using hframe z h2 h32 h33 h34 hdest

private theorem samplerSumMap_le {E : Type*} (events : List E) (f : E → ℕ) (bound : ℕ)
    (h : ∀ e ∈ events, f e ≤ bound) : (events.map f).sum ≤ events.length * bound := by
  induction events with
  | nil => simp
  | cons e rest ih =>
    have head := h e List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Discharge the two capacity premises of the RAM decision theorem
from the sampler's weight, factor, and event-count bounds. This also
charges all runtime-routed events independently of their take class. -/
theorem samplerDecision_capacity_and_fuel {C : Type*} [DecidableEq C]
    (layout : SamplerTraversalLayout) (events : List (SamplerCacheEvent C))
    (remaining : Finset C) (c : C) (denominator rate cap bound bits prior eventBits : ℕ)
    (hrate : rate ≤ denominator) (hden : denominator ≤ 2^bits)
    (hweight : ∀ e ∈ events, e.weight ≤ 2^prior)
    (htake : ∀ e ∈ events, ∀ x ∈ remaining, e.take x ≤ 2) (hc : c ∈ remaining)
    (hevents : events.length ≤ 2^eventBits)
    (hcapacity : eventBits+(cap+prior+(bits+1)*(remaining.erase c).card)+2 ≤
      layout.depth*layout.width) :
    let charge := samplerEventCharge layout remaining c denominator rate cap bound
    let capacity := (2^layout.depth)^layout.width
    (events.map fun e => (charge e).skip).sum < capacity ∧
      (events.map fun e => (charge e).take).sum < capacity ∧
      ((events.map charge).map SamplerTraversalCharge.fuel).sum ≤ events.length *
        (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
          ((15*layout.width+12)*2+6) + 11) := by
  let charge := samplerEventCharge layout remaining c denominator rate cap bound
  let termBits := cap+prior+(bits+1)*(remaining.erase c).card
  have hskip (e : SamplerCacheEvent C) (he : e ∈ events) : (charge e).skip ≤ 2^termBits := by
    exact alignedSamplingIntegerTerm_le_pow (remaining.erase c) denominator rate cap bound e.weight
      prior bits e.take hrate hden (hweight e he) (fun x hx => htake e he x (Finset.mem_of_mem_erase hx))
  have htake' (e : SamplerCacheEvent C) (he : e ∈ events) : (charge e).take ≤ 2*2^termBits := by
    exact Nat.mul_le_mul (htake e he c hc) (hskip e he)
  have hs := samplerSumMap_le events (fun e => (charge e).skip) (2^termBits) hskip
  have ht := samplerSumMap_le events (fun e => (charge e).take) (2*2^termBits) htake'
  refine ⟨?_, ?_, ?_⟩
  · apply radixSamplingBranchSum_fits events.length eventBits termBits layout.depth layout.width
      _ hevents _ hcapacity
    exact hs.trans (Nat.le_mul_of_pos_left _ (by decide))
  · apply radixSamplingBranchSum_fits events.length eventBits termBits layout.depth layout.width
      _ hevents _ hcapacity
    simpa [Nat.mul_left_comm] using ht
  · rw [List.map_map]
    apply samplerSumMap_le
    intro e he
    have hm := Nat.mul_le_mul_left (15*layout.width+12) (htake e he c hc)
    simp only [Function.comp_apply, charge, samplerEventCharge]
    omega

end APSPResearch

end

/-! ### merged from `SamplerCacheBuild` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Restore the factor-table start and negative factor count after
writing the factors. Registers 38 and 39 hold these home values. -/
def samplerFactorRewind : List EndStatement.Instr :=
  [.add 32 38 5, .add 33 39 5]

def samplerFactorRewound {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 33 then m 39 else if z = 32 then m 38 else m z

theorem samplerFactorRewind_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hzero : m 5 = 0) (t : ℕ) :
    let P := before ++ samplerFactorRewind ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) (samplerFactorRewound m) := by
  let P := before ++ samplerFactorRewind ++ after
  have h₀ : P.getD before.length .reject = .add 32 38 5 := by simp [P, samplerFactorRewind]
  have h₁ : P.getD (before.length+1) .reject = .add 33 39 5 := by simp [P, samplerFactorRewind]
  change EndStatement.exec P (t+2) before.length m = _
  have hz (u : BitVec w) : u + 0 = u := by simp
  simp only [EndStatement.exec, h₀, h₁, Int.reduceEq, ite_false, hzero, hz]
  rfl

/-- Build the factors and multiply the initialized slot in one fixed
program. The take values and the initial radix digits are its inputs. -/
def samplerCacheBuild (entry : ℕ) : List EndStatement.Instr :=
  samplerPrepareFactorTable entry ++ samplerFactorRewind ++ samplerApplyFactors (entry+13)

theorem samplerCacheBuild_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (source factors table base : ℤ)
    (denominator takeRate depth scan t : ℕ) (takes digits : List ℕ)
    (hrate : takeRate < denominator) (hden : 2*denominator ≤ 2^scan)
    (hw : depth+scan+1 ≤ w) (htake : ∀ x ∈ takes, x ≤ 2)
    (hs : 40 ≤ source) (hf : 40 ≤ factors) (hb : 40 ≤ base)
    (hse : source+takes.length < (2 : ℤ)^(w-1))
    (hfe : factors+takes.length < (2 : ℤ)^(w-1))
    (hbe : base+digits.length < (2 : ℤ)^(w-1))
    (hsf : source+takes.length ≤ factors ∨ factors+takes.length ≤ source)
    (hbf : factors+takes.length ≤ base ∨ base+digits.length ≤ factors)
    (hft : factors+takes.length ≤ table ∨ table+scan ≤ factors)
    (hbt : base+digits.length ≤ table ∨ table+scan ≤ base)
    (hta : 39 < table) (hte : table+scan < (2 : ℤ)^(w-1))
    (hn : (scan : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable (2^depth) scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hone : m 4 = BitVec.ofInt w 1) (hzero : m 5 = 0) (hjump : (m 8).toInt < 0)
    (mscan : m 14 = BitVec.ofInt w (-(scan : ℤ)))
    (mtable : m 15 = BitVec.ofInt w (table+scan-1))
    (mradix : m 24 = BitVec.ofInt w ((2 : ℕ)^depth : ℕ))
    (mbase : m 30 = BitVec.ofInt w base)
    (mlimbs : m 31 = BitVec.ofInt w (-(digits.length : ℤ)))
    (mread : m 32 = BitVec.ofInt w source)
    (mcount : m 33 = BitVec.ofInt w (-(takes.length : ℤ)))
    (mwrite : m 34 = BitVec.ofInt w factors)
    (mden : m 35 = BitVec.ofInt w denominator) (mrate : m 36 = BitVec.ofInt w takeRate)
    (mhome : m 38 = BitVec.ofInt w factors)
    (mhomeCount : m 39 = BitVec.ofInt w (-(takes.length : ℤ)))
    (hdigits : ∀ x ∈ digits, x < 2^depth)
    (hproduct : radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod < (2^depth)^digits.length)
    (htakes : ∀ j (hj : j < takes.length), m (source+j) = BitVec.ofInt w takes[j])
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ samplerCacheBuild before.length ++ after
    let work := ((16*scan+20)*digits.length+10)*takes.length
    ∃ (result : ℤ → BitVec w) (output : List ℕ),
      EndStatement.exec P (t+(work+9*takes.length+7)) before.length m =
      EndStatement.exec P t (before.length+59) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result (base+j) = BitVec.ofInt w output[j]) ∧
      (∀ z, (z < 0 ∨ 40 ≤ z) → (z < factors ∨ factors+takes.length ≤ z) →
        (z < table ∨ table+scan ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ samplerPrepareFactorTable e
  let mid := pre ++ samplerFactorRewind
  let P := mid ++ samplerApplyFactors mid.length ++ after
  let factorList := takes.map (fun x => denominator-takeRate+takeRate*x)
  let work := ((16*scan+20)*digits.length+10)*takes.length
  have hp : pre.length = e+11 := by simp [pre, e, samplerPrepareFactorTable, samplerFactorTable]
  have hm : mid.length = e+13 := by simp [mid, hp, samplerFactorRewind, Nat.add_assoc]
  have hprogram : before ++ samplerCacheBuild before.length ++ after = P := by
    simp [P, mid, pre, e, samplerCacheBuild, List.append_assoc, samplerPrepareFactorTable,
      samplerFactorTable, samplerFactorRewind]
  obtain ⟨built, hbuild, _, _, _, hvalues, hframe⟩ :=
    samplerPrepareFactorTable_continue before (samplerFactorRewind ++
      samplerApplyFactors mid.length ++ after) m source factors denominator takeRate (t+(work+4)) takes
      (by omega) hrate.le (by omega) (by omega) hse hfe hsf hone hjump mread mwrite mcount
      mden mrate htakes
  let ready := samplerFactorRewound built
  have keep (z : ℤ) (hz : z ∈ ([4,5,8,14,15,24,30,31,38,39] : List ℤ)) :
      ready z = m z := by
    have hb (z : ℤ) (hlo : z ≤ 39) (h2 : z ≠ 2) (h32 : z ≠ 32) (h33 : z ≠ 33)
        (h34 : z ≠ 34) (h37 : z ≠ 37) : ready z = m z := by
      simpa [ready, samplerFactorRewound, h32, h33] using
        hframe z h2 h32 h33 h34 h37 (Or.inl (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply hb <;> decide
  have hptr : ready 32 = BitVec.ofInt w factors := by
    have h38 := keep 38 (by decide)
    change built 38 = _
    simpa [ready, samplerFactorRewound, mhome] using h38
  have hcnt : ready 33 = BitVec.ofInt w (-(factorList.length : ℤ)) := by
    have h39 := keep 39 (by decide)
    change built 39 = _
    simpa [ready, samplerFactorRewound, mhomeCount, factorList] using h39
  have hwidth : ∀ f ∈ factorList, 0 < f ∧ f ≤ 2^scan ∧ 2^depth*f ≤ 2^(w-1) := by
    intro f hf'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf'
    exact samplerBernoulliFactor_fits denominator takeRate x depth scan w hrate (htake x hx) hden hw
  have hnewFactors (j : ℕ) (hj : j < factorList.length) :
      ready (factors+j) = BitVec.ofInt w factorList[j] := by
    have hx : j < takes.length := by simpa [factorList] using hj
    simpa [ready, samplerFactorRewound, factorList, show factors+(j : ℤ) ≠ 33 by omega,
      show factors+(j : ℤ) ≠ 32 by omega] using hvalues j hx
  have hnewArray (j : ℕ) (hj : j < digits.length) :
      ready (base+j) = BitVec.ofInt w digits[j] := by
    have hz : factors > base+(j : ℤ) ∨ factors+takes.length ≤ base+j := by
      rcases hbf with h | h
      · right; omega
      · left; omega
    have hv := hframe (base+j) (by omega) (by omega) (by omega) (by omega) (by omega) hz
    simpa [ready, samplerFactorRewound, show base+(j : ℤ) ≠ 33 by omega,
      show base+(j : ℤ) ≠ 32 by omega] using hv.trans (harray j hj)
  obtain ⟨result, output, hrun, hlen, hdigits', hterm, _, _, hout, hApplyFrame⟩ :=
    samplerApplyFactors_continue mid after ready table base factors (2^depth) scan t digits factorList
      (by omega) (by positivity) hwidth (by omega) hte hn hfit (by omega) hbe hbt (by omega)
      (by simpa [factorList] using hfe) (by simpa [factorList] using hft)
      (by simpa [factorList] using hbf)
      ((keep 4 (by decide)).trans hone) ((keep 5 (by decide)).trans hzero)
      (by rw [keep 8 (by decide)]; exact hjump) ((keep 14 (by decide)).trans mscan)
      ((keep 15 (by decide)).trans mtable) ((keep 24 (by decide)).trans mradix)
      ((keep 30 (by decide)).trans mbase) ((keep 31 (by decide)).trans mlimbs)
      hptr hcnt hdigits hproduct hnewArray hnewFactors
  have h5 : built 5 = 0 := by
    have hv := keep 5 (by decide)
    simpa [ready, samplerFactorRewound, hzero] using hv
  have hrewind := samplerFactorRewind_continue pre (samplerApplyFactors mid.length ++ after)
    built h5 (t+(work+2))
  have hphase1 : EndStatement.exec P ((t+(work+4))+(9*takes.length+3)) before.length m =
      EndStatement.exec P (t+(work+4)) pre.length built := by
    simpa only [P, mid, pre, List.append_assoc, hp] using hbuild
  have hphase2 : EndStatement.exec P (t+(work+4)) pre.length built =
      EndStatement.exec P (t+(work+2)) mid.length ready := by
    have ht : t+(work+4) = (t+(work+2))+2 := by omega
    rw [ht]
    simpa [P, mid, ready, List.append_assoc, samplerFactorRewind] using hrewind
  dsimp only
  rw [hprogram]
  refine ⟨result, output, ?_, hlen, hdigits', hterm, hout, ?_⟩
  · have ht : t+(work+9*takes.length+7) = (t+(work+4))+(9*takes.length+3) := by omega
    change EndStatement.exec P (t+(work+9*takes.length+7)) before.length m = _
    rw [ht]
    exact hphase1.trans (hphase2.trans (by
      simpa [P, work, factorList, hm, e, Nat.add_assoc] using hrun))
  · intro z hz hF hT hB
    have hUnchanged := hApplyFrame z (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hT hB
    have hBuilt := hframe z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ready,samplerFactorRewound,show z ≠ 33 by omega,show z ≠ 32 by omega] using
      hUnchanged.trans (show ready z = m z from by
        simpa [ready,samplerFactorRewound,show z ≠ 33 by omega,show z ≠ 32 by omega] using hBuilt)

/-- Connect the runtime table product to the value used by the sampler
cache invariant and derive its fit from the term's bit bound. -/
theorem samplerCacheBuild_value_and_capacity {C : Type*} [DecidableEq C]
    (denominator rate cap bound weight bits prior depth : ℕ)
    (take : C → ℕ) (schedule : List C) (digits : List ℕ) (unique : schedule.Nodup)
    (hrate : rate ≤ denominator) (hden : denominator ≤ 2^bits) (hweight : weight ≤ 2^prior)
    (htake : ∀ c ∈ schedule, take c ≤ 2)
    (hstart : radixDigitsValue (2^depth) digits = 2^(cap-bound)*weight)
    (hcapacity : cap+prior+(bits+1)*schedule.length < depth*digits.length) :
    let product := radixDigitsValue (2^depth) digits *
      ((schedule.map take).map (fun x => denominator-rate+rate*x)).prod
    product = alignedSamplingIntegerTerm schedule.toFinset denominator rate cap bound weight take ∧
      product < (2^depth)^digits.length := by
  let product := radixDigitsValue (2^depth) digits *
    ((schedule.map take).map (fun x => denominator-rate+rate*x)).prod
  change product = _ ∧ product < _
  have hvalue : product =
      alignedSamplingIntegerTerm schedule.toFinset denominator rate cap bound weight take := by
    simp only [product, hstart, List.map_map, alignedSamplingIntegerTerm,
      List.prod_toFinset _ unique]
    rfl
  refine ⟨hvalue, ?_⟩
  rw [hvalue, ← pow_mul]
  have hterm := alignedSamplingIntegerTerm_le_pow schedule.toFinset denominator rate cap bound
    weight prior bits take hrate hden hweight (fun c hc => htake c (List.mem_toFinset.mp hc))
  rw [List.toFinset_card_of_nodup unique] at hterm
  exact hterm.trans_lt (Nat.pow_lt_pow_right (by decide) hcapacity)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheInvoke` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler

def selectorHighOwnerCacheMailboxRegisters : List ℤ :=
  [4,5,8,14,15,24,30,31,32,33,34,35,36,38,39]

def selectorHighOwnerCacheMailboxWords (source factors table base : ℤ)
    (denominator rate depth scan width count : ℕ) : List ℤ :=
  [1,0,-1,-(scan : ℤ),table+scan-1,((2 : ℕ)^depth : ℕ),base,-(width : ℤ),
    source,-(count : ℤ),factors,denominator,rate,factors,-(count : ℤ)]

def selectorHighOwnerCacheInvoke (entry : ℕ) : List EndStatement.Instr :=
  oracleRestoreHeapCells selectorHighOwnerCacheMailboxRegisters ++ samplerCacheBuild (entry+30)

set_option maxHeartbeats 900000 in
/-- Initialize the raw factor product from one fixed mailbox and the two
event slices already prepared by the compiled Light prefix. -/
theorem selectorHighOwnerCacheInvoke_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (mailbox source factors table base : ℤ)
    (denominator takeRate depth scan t : ℕ) (takes digits : List ℕ)
    (hrate : takeRate < denominator) (hden : 2*denominator ≤ 2^scan)
    (hw : depth+scan+1 ≤ w) (htake : ∀ x ∈ takes, x ≤ 2)
    (hs : 40 ≤ source) (hf : 40 ≤ factors) (hb : 40 ≤ base)
    (hse : source+takes.length < (2 : ℤ)^(w-1))
    (hfe : factors+takes.length < (2 : ℤ)^(w-1))
    (hbe : base+digits.length < (2 : ℤ)^(w-1))
    (hsf : source+takes.length ≤ factors ∨ factors+takes.length ≤ source)
    (hbf : factors+takes.length ≤ base ∨ base+digits.length ≤ factors)
    (hft : factors+takes.length ≤ table ∨ table+scan ≤ factors)
    (hbt : base+digits.length ≤ table ∨ table+scan ≤ base)
    (hta : 39 < table) (hte : table+scan < (2 : ℤ)^(w-1))
    (hn : (scan : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable (2^depth) scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hMailbox : 40 ≤ mailbox) (hMailboxEnd : mailbox+15 < (2 : ℤ)^(w-1))
    (hCursor : m cADDR = BitVec.ofInt w mailbox) (hOne : m cONE = 1)
    (hWords : ∀ i : Fin 15, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
        digits.length takes.length)[i.val]'(by exact i.isLt)))
    (hdigits : ∀ x ∈ digits, x < 2^depth)
    (hproduct : radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod < (2^depth)^digits.length)
    (htakes : ∀ j (hj : j < takes.length), m (source+j) = BitVec.ofInt w takes[j])
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ selectorHighOwnerCacheInvoke before.length ++ after
    let work := ((16*scan+20)*digits.length+10)*takes.length
    ∃ (result : ℤ → BitVec w) (output : List ℕ),
      EndStatement.exec P (t+(work+9*takes.length+37)) before.length m =
      EndStatement.exec P t (before.length+89) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result (base+j) = BitVec.ofInt w output[j]) ∧
      (∀ z, (z < 0 ∨ 40 ≤ z) → z ≠ cADDR → (z < factors ∨ factors+takes.length ≤ z) →
        (z < table ∨ table+scan ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let pre := before ++ oracleRestoreHeapCells selectorHighOwnerCacheMailboxRegisters
  have hPre : pre.length = before.length+30 := by simp [pre,selectorHighOwnerCacheMailboxRegisters,oracleRestoreHeapCells]
  let ready := oracleRestoreHeapState m mailbox selectorHighOwnerCacheMailboxRegisters
  have hRegs (z : ℤ) (hz : z ∈ selectorHighOwnerCacheMailboxRegisters) : 0 ≤ z ∧ z < mailbox := by
    simp only [selectorHighOwnerCacheMailboxRegisters,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hWord (i : Fin 15) :
      ready (selectorHighOwnerCacheMailboxRegisters.get ⟨i.val,i.isLt⟩) =
        BitVec.ofInt w ((selectorHighOwnerCacheMailboxWords source factors table base
          denominator takeRate depth scan digits.length takes.length)[i.val]'(by exact i.isLt)) := by
    exact (oracleRestoreHeapState_data m mailbox selectorHighOwnerCacheMailboxRegisters
      ⟨i.val,i.isLt⟩ (by omega) (by decide) hRegs).trans (hWords i)
  have hUnchanged (z : ℤ) (hz : z < 0 ∨ 40 ≤ z) (ha : z ≠ cADDR) : ready z = m z := by
    apply oracleRestoreHeapState_frame
    · exact ha
    · intro h
      simp only [selectorHighOwnerCacheMailboxRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
  have hR4 : ready 4 = BitVec.ofInt w (1) :=
    hWord ⟨0,by decide⟩
  have hR5 : ready 5 = BitVec.ofInt w (0) :=
    hWord ⟨1,by decide⟩
  have hR8 : ready 8 = BitVec.ofInt w (-1) :=
    hWord ⟨2,by decide⟩
  have hR14 : ready 14 = BitVec.ofInt w (-(scan : ℤ)) :=
    hWord ⟨3,by decide⟩
  have hR15 : ready 15 = BitVec.ofInt w (table+scan-1) :=
    hWord ⟨4,by decide⟩
  have hR24 : ready 24 = BitVec.ofInt w (((2 : ℕ)^depth : ℕ)) :=
    hWord ⟨5,by decide⟩
  have hR30 : ready 30 = BitVec.ofInt w (base) :=
    hWord ⟨6,by decide⟩
  have hR31 : ready 31 = BitVec.ofInt w (-(digits.length : ℤ)) :=
    hWord ⟨7,by decide⟩
  have hR32 : ready 32 = BitVec.ofInt w (source) :=
    hWord ⟨8,by decide⟩
  have hR33 : ready 33 = BitVec.ofInt w (-(takes.length : ℤ)) :=
    hWord ⟨9,by decide⟩
  have hR34 : ready 34 = BitVec.ofInt w (factors) :=
    hWord ⟨10,by decide⟩
  have hR35 : ready 35 = BitVec.ofInt w (denominator) :=
    hWord ⟨11,by decide⟩
  have hR36 : ready 36 = BitVec.ofInt w (takeRate) :=
    hWord ⟨12,by decide⟩
  have hR38 : ready 38 = BitVec.ofInt w (factors) :=
    hWord ⟨13,by decide⟩
  have hR39 : ready 39 = BitVec.ofInt w (-(takes.length : ℤ)) :=
    hWord ⟨14,by decide⟩
  have hJump : (ready 8).toInt < 0 := by
    rw [hR8,BitVec.toInt_ofInt_eq_self (by omega : 0 < w)]
    · omega
    · have : 0 < (2 : ℤ)^(w-1) := by positivity
      omega
    · have : 0 < (2 : ℤ)^(w-1) := by positivity
      omega
  have hTakeRead (j : ℕ) (hj : j < takes.length) : ready (source+j) = BitVec.ofInt w takes[j] :=
    (hUnchanged _ (Or.inr (by omega)) (by unfold cADDR; omega)).trans (htakes j hj)
  have hDigitRead (j : ℕ) (hj : j < digits.length) : ready (base+j) = BitVec.ofInt w digits[j] :=
    (hUnchanged _ (Or.inr (by omega)) (by unfold cADDR; omega)).trans (harray j hj)
  obtain ⟨out,output,hRun,hLen,hDigits,hValue,hRead,hFrame⟩ :=
    samplerCacheBuild_continue pre after ready source factors table base denominator takeRate depth scan t
      takes digits hrate hden hw htake hs hf hb hse hfe hbe hsf hbf hft hbt hta hte hn hfit
      hR4 (by simpa using hR5) hJump hR14 hR15 hR24 hR30 hR31 hR32 hR33 hR34 hR35 hR36 hR38 hR39
      hdigits hproduct hTakeRead hDigitRead
  let work := ((16*scan+20)*digits.length+10)*takes.length
  have hLoad := oracleRestoreHeapCells_continue before (samplerCacheBuild pre.length ++ after)
    m selectorHighOwnerCacheMailboxRegisters mailbox (t+(work+9*takes.length+7))
    (by omega) (by omega) (by simpa [selectorHighOwnerCacheMailboxRegisters] using hMailboxEnd)
    hCursor hOne (fun z hz => (hRegs z hz).1)
  let P := before ++ selectorHighOwnerCacheInvoke before.length ++ after
  have hP : pre ++ samplerCacheBuild pre.length ++ after = P := by
    simp [P,pre,hPre,selectorHighOwnerCacheInvoke,List.append_assoc]
  refine ⟨out,output,?_,hLen,hDigits,hValue,hRead,?_⟩
  · have hSteps : t+(work+9*takes.length+37) =
        t+(work+9*takes.length+7)+2*selectorHighOwnerCacheMailboxRegisters.length := by
      simp [selectorHighOwnerCacheMailboxRegisters]
      omega
    change EndStatement.exec P (t+(work+9*takes.length+37)) before.length m =
      EndStatement.exec P t (before.length+89) out
    rw [hSteps]
    have hLoad' : EndStatement.exec P
        (t+(work+9*takes.length+7)+2*selectorHighOwnerCacheMailboxRegisters.length) before.length m =
        EndStatement.exec P (t+(work+9*takes.length+7)) pre.length ready := by
      simpa [P,ready,selectorHighOwnerCacheInvoke,hPre,List.append_assoc,selectorHighOwnerCacheMailboxRegisters,oracleRestoreHeapCells,pre] using hLoad
    rw [hLoad']
    rw [hP,hPre] at hRun
    simpa [Nat.add_assoc,work,hPre] using hRun
  · intro z hz ha hFactors hTable hCache
    exact (hFrame z hz hFactors hTable hCache).trans (hUnchanged z hz ha)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheCursor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Fetch the mailbox pointer from a genuine compiled Light local. -/
def selectorHighOwnerCacheCursor (localIdx : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load cADDR cADDR]

theorem selectorHighOwnerCacheCursor_continue {w : ℕ} {Z : Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (before after : List EndStatement.Instr) (localIdx t : ℕ)
    (hFrame : Framed Z state q m) (hLocal : localIdx < Z.F) :
    let P := before ++ selectorHighOwnerCacheCursor localIdx ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2)
        (Function.update m cADDR (BitVec.ofInt w (state.loc localIdx))) := by
  let P := before ++ selectorHighOwnerCacheCursor localIdx ++ after
  have h₀ : P.getD before.length .reject = .sub cADDR cFP (cPool (2*localIdx)) := by
    simp [P,selectorHighOwnerCacheCursor,List.getD,List.append_assoc]
  have h₁ : P.getD (before.length+1) .reject = .load cADDR cADDR := by
    simp [P,selectorHighOwnerCacheCursor,List.getD,List.append_assoc]
  have hP : 2*localIdx ≤ Z.disp := (Nat.mul_le_mul_left 2 (show localIdx ≤ Z.F+1 by omega)).trans Z.offsets_le
  have hFP := hFrame.rel.fp
  have hPool := hFrame.rel.pool _ hP
  have hStack := hFrame.rel.loc _ hLocal
  have hStackFit : InRange w (cStack (q+localIdx)) := Z.inRange_stack (by have := hFrame.high; omega)
  have hStackRead : (BitVec.ofInt w (cStack (q+localIdx))).toInt = cStack (q+localIdx) :=
    toInt_wd hStackFit
  have hStackAddr : cStack (q+localIdx) ≠ cADDR := by unfold cStack cADDR; omega
  have hSub : m cFP - m (cPool (2*localIdx)) = BitVec.ofInt w (cStack (q+localIdx)) := by
    rw [hFP,hPool]
    change BitVec.ofInt w (cStack q) - BitVec.ofInt w ((2*localIdx : ℕ) : ℤ) = _
    rw [← cStack_sub q localIdx]
    rw [sub_eq_add_neg (cStack q),BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
  change EndStatement.exec P (t+2) before.length m = _
  rw [show t+2=(t+1)+1 by omega,EndStatement.exec,h₀]
  simp only [EndStatement.exec,h₁,hSub]
  congr 1
  funext z
  by_cases hz : z = cADDR
  · subst z
    simp only [BitVec.toInt_ofInt] at hStackRead
    simpa [Function.update_apply,hStackRead,hStackAddr] using hStack
  · simp [hz]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheCompiled` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 650000 in
/-- One execution crosses from the compiled Light seed/take writer into the
raw multiplication. Mailbox, take factors and seed digits are transported
through the compiler's exact positive heap relation. -/
theorem selectorHighOwnerCacheCompiled_continue {w : ℕ} (S : Setting w)
    {stmt : Stmt} {st : State} {initial : ℤ → BitVec w}
    {d pos q fuel t localIdx mailbox source factors table base denominator takeRate depth scan : ℕ}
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
    (hLocal : localIdx < S.F)
    (hMailboxFit : mailbox+15 ≤ S.lim.space)
    (hTakesFit : source+takes.length ≤ S.lim.space)
    (hDigitsFit : base+digits.length ≤ S.lim.space)
    (hDigits : ∀ x ∈ digits, x < 2^depth)
    (hProduct : radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod < (2^depth)^digits.length)
    (hLen : before.length = pos+stmt.size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheCursor localIdx ++
      selectorHighOwnerCacheInvoke (before.length+2) ++ after)
    (hStart : Start S d stmt st pos q initial)
    (hLight : Ends S.lim S.P d stmt st fuel (fun out =>
      out.loc localIdx = (mailbox : ℤ) ∧
      (∀ i : Fin 15, out.mem (mailbox+i.val) =
        (selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
          digits.length takes.length)[i.val]'(by exact i.isLt)) ∧
      (∀ j (hj : j < takes.length), out.mem (source+j) = (takes[j] : ℤ)) ∧
      ∀ j (hj : j < digits.length), out.mem (base+j) = (digits[j] : ℤ))) :
    let work := ((16*scan+20)*digits.length+10)*takes.length+9*takes.length+39
    ∃ (result mid : ℤ → BitVec w) (out : State) (output : List ℕ) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*fuel ∧ Framed S.toSizes out q mid ∧
      EndStatement.exec S.code (t+work+stepsPerStep S.disp*fuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+91) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result ((base : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ z : ℤ, (z < 0 ∨ 40 ≤ z) → z ≠ cADDR → (z < factors ∨ (factors : ℤ)+takes.length ≤ z) →
        (z < table ∨ (table : ℤ)+scan ≤ z) → (z < base ∨ (base : ℤ)+digits.length ≤ z) →
        result z = mid z) := by
  intro work
  obtain ⟨mid,out,slack,hSlack,⟨hLoc,hMail,hTake,hCache⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := t+work) S hStart hLight
  let ready := Function.update mid cADDR (BitVec.ofInt w mailbox)
  have hKeep (z : ℤ) (hz : z ≠ cADDR) : ready z = mid z := Function.update_of_ne hz ..
  have hCursor := selectorHighOwnerCacheCursor_continue before
    (selectorHighOwnerCacheInvoke (before.length+2) ++ after) localIdx (t+slack+(work-2))
    hFrame hLocal
  have hBefore : (before ++ selectorHighOwnerCacheCursor localIdx).length = before.length+2 := by
    simp [selectorHighOwnerCacheCursor]
  have hC : ready cADDR = BitVec.ofInt w mailbox := Function.update_self ..
  have hOne : ready cONE = 1 := by
    rw [show ready cONE = mid cONE from Function.update_of_ne (by decide) _ _]
    exact hFrame.rel.one
  have hM (i : Fin 15) : ready ((mailbox : ℤ)+i.val) = BitVec.ofInt w
      ((selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
        digits.length takes.length)[i.val]'(by exact i.isLt)) := by
    rw [hKeep _ (by unfold cADDR; omega),← Nat.cast_add]
    exact (hFrame.rel.mem _ (by have := i.isLt; omega)).trans (congrArg (BitVec.ofInt w) (hMail i))
  have hT (j : ℕ) (hj : j < takes.length) : ready ((source : ℤ)+j) = BitVec.ofInt w takes[j] := by
    rw [hKeep _ (by unfold cADDR; omega),← Nat.cast_add]
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (BitVec.ofInt w) (hTake j hj))
  have hB (j : ℕ) (hj : j < digits.length) : ready ((base : ℤ)+j) = BitVec.ofInt w digits[j] := by
    rw [hKeep _ (by unfold cADDR; omega),← Nat.cast_add]
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (BitVec.ofInt w) (hCache j hj))
  obtain ⟨last,output,hRaw,hOutputLen,hOutputDigits,hValue,hRead,hRawFrame⟩ :=
    selectorHighOwnerCacheInvoke_continue (before ++ selectorHighOwnerCacheCursor localIdx)
      after ready mailbox source factors table base denominator takeRate depth scan (t+slack)
      takes digits hrate hden hw htake (by omega) (by omega) (by omega) hse hfe hbe
      (by exact_mod_cast hsf) (by exact_mod_cast hbf) (by exact_mod_cast hft)
      (by exact_mod_cast hbt) (by omega) hte hn hfit (by omega) hMailboxEnd hC hOne hM
      hDigits hProduct hT hB
  have hCode' : before ++ selectorHighOwnerCacheCursor localIdx ++
      (selectorHighOwnerCacheInvoke (before.length+2) ++ after) = S.code := by
    simp only [hCode,List.append_assoc]
  have hCodeRaw : before ++ selectorHighOwnerCacheCursor localIdx ++
      selectorHighOwnerCacheInvoke (before ++ selectorHighOwnerCacheCursor localIdx).length ++ after = S.code := by
    rw [hBefore,← hCode]
  refine ⟨last,mid,out,output,slack,hSlack,hFrame,?_,hOutputLen,hOutputDigits,hValue,hRead,?_⟩
  · rw [← hLen] at hExec
    dsimp only at hCursor hRaw
    rw [hCode',hLoc] at hCursor
    rw [hCodeRaw,hBefore] at hRaw
    have hCost : 2 ≤ work := by dsimp [work]; omega
    have hWorkSub : work-2 = ((16*scan+20)*digits.length+10)*takes.length+9*takes.length+37 := by
      dsimp [work]
      omega
    rw [show t+slack+(work-2)+2 = t+work+slack by omega] at hCursor
    rw [hWorkSub] at hCursor
    exact hExec.trans (hCursor.trans (by simpa [Nat.add_assoc,ready] using hRaw))
  · intro z hz ha hf' ht' hb'
    exact (hRawFrame z hz ha hf' ht' hb').trans (hKeep z ha)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatCounter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Advance a signed compiler-local countdown and revisit the same event
initializer while another event remains. -/
def selectorHighOwnerCacheRepeatAdvance (localIdx loopEntry : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load (cT 0) cADDR, .add (cT 0) (cT 0) cONE,
    .store cADDR (cT 0), .bltz (cT 0) loopEntry]

theorem selectorHighOwnerCacheRepeatAdvance_continue {w : ℕ}
    (before after : List EndStatement.Instr) (localIdx loopEntry q t : ℕ)
    (m : ℤ → BitVec w) (remaining : ℤ)
    (hPos : 1 ≤ q) (hStack : InRange w (cStack (q+localIdx)))
    (hRemaining : InRange w (remaining+1))
    (hFP : m cFP = wd w (cStack q)) (hPool : m (cPool (2*localIdx)) = wd w (2*localIdx : ℕ))
    (hOne : m cONE = wd w 1) (hLocal : m (cStack (q+localIdx)) = wd w remaining) :
    let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
    let next := Function.update (Function.update (Function.update m cADDR (wd w (cStack (q+localIdx))))
      (cT 0) (wd w (remaining+1))) (cStack (q+localIdx)) (wd w (remaining+1))
    EndStatement.exec P (t+5) before.length m =
      EndStatement.exec P t (if remaining+1 < 0 then loopEntry else before.length+5) next := by
  let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
  let addr := cStack (q+localIdx)
  have h₀ : P.getD before.length .reject = .sub cADDR cFP (cPool (2*localIdx)) := by
    simp [P,selectorHighOwnerCacheRepeatAdvance,List.getD,List.append_assoc]
  have h₁ : P.getD (before.length+1) .reject = .load (cT 0) cADDR := by
    simp [P,selectorHighOwnerCacheRepeatAdvance,List.getD,List.append_assoc]
  have h₂ : P.getD (before.length+2) .reject = .add (cT 0) (cT 0) cONE := by
    simp [P,selectorHighOwnerCacheRepeatAdvance,List.getD,List.append_assoc]
  have h₃ : P.getD (before.length+3) .reject = .store cADDR (cT 0) := by
    simp [P,selectorHighOwnerCacheRepeatAdvance,List.getD,List.append_assoc]
  have h₄ : P.getD (before.length+4) .reject = .bltz (cT 0) loopEntry := by
    simp [P,selectorHighOwnerCacheRepeatAdvance,List.getD,List.append_assoc]
  have hSub : m cFP - m (cPool (2*localIdx)) = wd w addr := by
    rw [hFP,hPool]
    change BitVec.ofInt w (cStack q) - BitVec.ofInt w ((2*localIdx : ℕ) : ℤ) = _
    change _ = BitVec.ofInt w (cStack (q+localIdx))
    rw [← cStack_sub q localIdx,sub_eq_add_neg (cStack q),BitVec.ofInt_add,BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]
  have hAddrRead : (wd w addr).toInt = addr := toInt_wd hStack
  have hAdvanceRead : (wd w (remaining+1)).toInt = remaining+1 := toInt_wd hRemaining
  have ha : addr ≠ cADDR := by unfold addr cStack cADDR; omega
  have ht : addr ≠ cT 0 := by unfold addr cStack cT; omega
  have hAt : m addr = wd w remaining := hLocal
  have hPlus : wd w remaining + wd w 1 = wd w (remaining+1) := (BitVec.ofInt_add _ _).symm
  change EndStatement.exec P (t+5) before.length m = _
  simp only [show t+5=((((t+1)+1)+1)+1)+1 by omega,EndStatement.exec,h₀,h₁,h₂,h₃,h₄,
    Nat.add_assoc,hSub,show cT 0 ≠ cADDR by decide,show cADDR ≠ cT 0 by decide,show cONE ≠ cADDR by decide,
    show cONE ≠ cT 0 by decide,ite_false,if_neg,if_pos,hAddrRead,ha,ht,Ne.symm ht,hOne,hAt,hPlus,hAdvanceRead]
  congr 1
  funext z
  by_cases hz : z = addr <;> by_cases hreg : z = cT 0 <;> by_cases hcursor : z = cADDR <;>
    simp_all [Function.update_apply,addr]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

def selectorHighOwnerCacheRepeatFuel (tick : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | left+1 => tick start+5+selectorHighOwnerCacheRepeatFuel tick (start+1) left

def selectorHighOwnerCacheRepeatState {w : ℕ} (q localIdx : ℕ) (remaining : ℤ)
    (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update
    (Function.update (Function.update m cADDR (wd w (cStack (q+localIdx)))) (cT 0) (wd w (remaining+1)))
    (cStack (q+localIdx)) (wd w (remaining+1))

/-- Repeat the fixed cache initialization prefix without unrolling the
program. A round may leave unused compiled fuel; the driver carries that
reserve forward and charges one five-step countdown suffix per event. -/
theorem selectorHighOwnerCacheRepeat_continue {w : ℕ}
    (before after : List EndStatement.Instr) (localIdx loopEntry q count : ℕ)
    (tick : ℕ → ℕ) (I : ℕ → (ℤ → BitVec w) → Prop)
    (hStack : InRange w (cStack (q+localIdx)))
    (hRange : ∀ left < count, InRange w (-(left : ℤ)))
    (hPos : 1 ≤ q)
    (hRound :
      let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
      ∀ i < count, ∀ m t, I i m →
        ∃ (mid : ℤ → BitVec w) (slack : ℕ), slack ≤ tick i ∧
          EndStatement.exec P (t+tick i) loopEntry m =
            EndStatement.exec P (t+slack) before.length mid ∧
          mid cFP = wd w (cStack q) ∧ mid (cPool (2*localIdx)) = wd w (2*localIdx : ℕ) ∧
          mid cONE = wd w 1 ∧ mid (cStack (q+localIdx)) = wd w (-(count-i : ℕ) : ℤ) ∧
          I (i+1) (selectorHighOwnerCacheRepeatState q localIdx (-(count-i : ℕ) : ℤ) mid)) :
    let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
    ∀ start left m t, start+left+1 = count → I start m →
      ∃ (out : ℤ → BitVec w) (slack : ℕ),
        slack ≤ selectorHighOwnerCacheRepeatFuel tick start (left+1) ∧ I count out ∧
        EndStatement.exec P (t+selectorHighOwnerCacheRepeatFuel tick start (left+1)) loopEntry m =
          EndStatement.exec P (t+slack) (before.length+5) out := by
  intro P start left
  induction left generalizing start with
  | zero =>
    intro m t hCount hI
    have hStart : start < count := by omega
    obtain ⟨mid,slack,hSlack,hRun,hFP,hPool,hOne,hLoc,hInv⟩ :=
      hRound start hStart m (t+5) hI
    have hRem : count-start = 1 := by omega
    rw [hRem] at hLoc hInv
    have hFit : InRange w (-(1 : ℤ)+1) := by simpa using hRange 0 (by omega)
    have hEnd := selectorHighOwnerCacheRepeatAdvance_continue before after localIdx loopEntry q
      (t+slack) mid (-1) hPos hStack hFit hFP hPool hOne hLoc
    refine ⟨selectorHighOwnerCacheRepeatState q localIdx (-1) mid,slack,?_,?_,?_⟩
    · simp [selectorHighOwnerCacheRepeatFuel]
      omega
    · rwa [show count = start+1 by omega]
    · have hR : t+selectorHighOwnerCacheRepeatFuel tick start (0+1) = t+5+tick start := by
        simp [selectorHighOwnerCacheRepeatFuel]
        omega
      rw [hR,hRun,show t+5+slack = t+slack+5 by omega]
      simpa [P,selectorHighOwnerCacheRepeatState] using hEnd
  | succ left ih =>
    intro m t hCount hI
    have hStart : start < count := by omega
    let rest := selectorHighOwnerCacheRepeatFuel tick (start+1) (left+1)
    obtain ⟨mid,slack,hSlack,hRun,hFP,hPool,hOne,hLoc,hInv⟩ :=
      hRound start hStart m (t+rest+5) hI
    have hRem : count-start = left+2 := by omega
    rw [hRem] at hLoc hInv
    have hNeg : -(left+2 : ℕ) + 1 < (0 : ℤ) := by omega
    have hRemEq : -(left+2 : ℕ) + 1 = (-(left+1 : ℕ) : ℤ) := by omega
    have hFit : InRange w (-(left+2 : ℕ)+1) := by rw [hRemEq]; exact hRange (left+1) (by omega)
    let next := selectorHighOwnerCacheRepeatState q localIdx (-(left+2 : ℕ)) mid
    have hAdvance := selectorHighOwnerCacheRepeatAdvance_continue before after localIdx loopEntry q
      (t+slack+rest) mid (-(left+2 : ℕ)) hPos hStack hFit hFP hPool hOne hLoc
    obtain ⟨last,tailSlack,hTailSlack,hLast,hLastRun⟩ :=
      ih (start+1) next (t+slack) (by omega) hInv
    refine ⟨last,slack+tailSlack,?_,hLast,?_⟩
    · rw [selectorHighOwnerCacheRepeatFuel]
      omega
    · have hR : t+selectorHighOwnerCacheRepeatFuel tick start (left+1+1) =
          t+rest+5+tick start := by simp only [selectorHighOwnerCacheRepeatFuel,rest]; omega
      rw [hR,hRun,show t+rest+5+slack = t+slack+rest+5 by omega]
      have hAdvance' : EndStatement.exec P (t+slack+rest+5) before.length mid =
          EndStatement.exec P (t+slack+rest) loopEntry next := by
        dsimp only at hAdvance
        rw [if_pos hNeg] at hAdvance
        exact hAdvance
      rw [hAdvance']
      simpa [Nat.add_assoc,rest] using hLastRun

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheBackupLoad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Load the backup cursor into the compiler temporary reserved by the
heap protection wrapper. -/
def selectorHighOwnerCacheBackupLoad (localIdx : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load (cT 0) cADDR]

theorem selectorHighOwnerCacheBackupLoad_continue {w : ℕ} {Z : Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (before after : List EndStatement.Instr) (localIdx t : ℕ)
    (hFrame : Framed Z state q m) (hLocal : localIdx < Z.F) :
    let P := before ++ selectorHighOwnerCacheBackupLoad localIdx ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2)
        (Function.update (Function.update m cADDR (BitVec.ofInt w (cStack (q+localIdx))))
          (cT 0) (BitVec.ofInt w (state.loc localIdx))) := by
  let P := before ++ selectorHighOwnerCacheBackupLoad localIdx ++ after
  have h₀ : P.getD before.length .reject = .sub cADDR cFP (cPool (2*localIdx)) := by
    simp [P,selectorHighOwnerCacheBackupLoad,List.getD,List.append_assoc]
  have h₁ : P.getD (before.length+1) .reject = .load (cT 0) cADDR := by
    simp [P,selectorHighOwnerCacheBackupLoad,List.getD,List.append_assoc]
  have hP : 2*localIdx ≤ Z.disp := (Nat.mul_le_mul_left 2 (show localIdx ≤ Z.F+1 by omega)).trans Z.offsets_le
  have hFP := hFrame.rel.fp
  have hPool := hFrame.rel.pool _ hP
  have hStack := hFrame.rel.loc _ hLocal
  have hStackFit : InRange w (cStack (q+localIdx)) := Z.inRange_stack (by have := hFrame.high; omega)
  have hStackRead : (BitVec.ofInt w (cStack (q+localIdx))).toInt = cStack (q+localIdx) :=
    toInt_wd hStackFit
  have hStackAddr : cStack (q+localIdx) ≠ cADDR := by unfold cStack cADDR; omega
  have hSub : m cFP - m (cPool (2*localIdx)) = BitVec.ofInt w (cStack (q+localIdx)) := by
    rw [hFP,hPool]
    change BitVec.ofInt w (cStack q) - BitVec.ofInt w ((2*localIdx : ℕ) : ℤ) = _
    rw [← cStack_sub q localIdx]
    rw [sub_eq_add_neg (cStack q),BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
  change EndStatement.exec P (t+2) before.length m = _
  rw [show t+2=(t+1)+1 by omega,EndStatement.exec,h₀]
  simp only [EndStatement.exec,h₁,hSub]
  simp only [BitVec.toInt_ofInt] at hStackRead
  congr 1
  funext z
  by_cases hz : z = cT 0 <;> by_cases ha : z = cADDR <;>
    simp_all [Function.update_apply,hStackRead,hStackAddr]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheProtected` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- The raw cache multiplier reached through the live compiler heap. -/
def selectorHighOwnerCacheRawCore (mailboxIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheCursor mailboxIdx ++ selectorHighOwnerCacheInvoke (entry+2)

def selectorHighOwnerCacheProtected (backupIdx mailboxIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheBackupLoad backupIdx ++
    oracleProtectHeap oracleBorrowedCells (selectorHighOwnerCacheRawCore mailboxIdx) (entry+2)

@[simp] theorem selectorHighOwnerCacheRawCore_length (mailboxIdx entry : ℕ) :
    (selectorHighOwnerCacheRawCore mailboxIdx entry).length = 91 := by
  simp [selectorHighOwnerCacheRawCore,selectorHighOwnerCacheCursor,selectorHighOwnerCacheInvoke,
    selectorHighOwnerCacheMailboxRegisters,oracleRestoreHeapCells,samplerCacheBuild,samplerPrepareFactorTable,
    samplerFactorTable,samplerFactorRewind,samplerApplyFactors,samplerApplyFactor_length]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem selectorHighOwnerCacheProtected_continue {w : ℕ} {Z : Sizes w} {state : State} {q : ℕ}
    (before after : List EndStatement.Instr) (backupIdx mailboxIdx : ℕ)
    (m : ℤ → BitVec w) (backup mailbox source factors table base : ℤ)
    (denominator takeRate depth scan t : ℕ) (takes digits : List ℕ)
    (hrate : takeRate < denominator) (hden : 2*denominator ≤ 2^scan)
    (hw : depth+scan+1 ≤ w) (htake : ∀ x ∈ takes, x ≤ 2)
    (hs : 40 ≤ source) (hf : 40 ≤ factors) (hb : 40 ≤ base)
    (hse : source+takes.length < (2 : ℤ)^(w-1))
    (hfe : factors+takes.length < (2 : ℤ)^(w-1))
    (hbe : base+digits.length < (2 : ℤ)^(w-1))
    (hsf : source+takes.length ≤ factors ∨ factors+takes.length ≤ source)
    (hbf : factors+takes.length ≤ base ∨ base+digits.length ≤ factors)
    (hft : factors+takes.length ≤ table ∨ table+scan ≤ factors)
    (hbt : base+digits.length ≤ table ∨ table+scan ≤ base)
    (hta : 39 < table) (hte : table+scan < (2 : ℤ)^(w-1))
    (hn : (scan : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable (2^depth) scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hMailbox : 40 ≤ mailbox) (hMailboxEnd : mailbox+15 < (2 : ℤ)^(w-1))
    (hFrame : Framed Z state q m)
    (hBL : backupIdx < Z.F) (hML : mailboxIdx < Z.F)
    (hBackupLoc : state.loc backupIdx = backup) (hMailboxLoc : state.loc mailboxIdx = mailbox)
    (hBackup : 81 ≤ backup) (hBackupEnd : backup+81 < (2 : ℤ)^(w-1))
    (hMailBefore : mailbox+15 ≤ backup) (hSourceBefore : source+takes.length ≤ backup)
    (hFactorsBefore : factors+takes.length ≤ backup) (hTableBefore : table+scan ≤ backup)
    (hBaseBefore : base+digits.length ≤ backup) (hArena : 81 ≤ base)
    (hWords : ∀ i : Fin 15, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
        digits.length takes.length)[i.val]'(by exact i.isLt)))
    (hdigits : ∀ x ∈ digits, x < 2^depth)
    (hproduct : radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod < (2^depth)^digits.length)
    (htakes : ∀ j (hj : j < takes.length), m (source+j) = BitVec.ofInt w takes[j])
    (harray : ∀ j (hj : j < digits.length), m (base+j) = BitVec.ofInt w digits[j]) :
    let P := before ++ selectorHighOwnerCacheProtected backupIdx mailboxIdx before.length ++ after
    let work := ((16*scan+20)*digits.length+10)*takes.length
    ∃ (result : ℤ → BitVec w) (output : List ℕ),
      EndStatement.exec P (t+(work+9*takes.length+367)) before.length m =
      EndStatement.exec P t (before.length+419) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result (base+j) = BitVec.ofInt w output[j]) ∧
      Framed Z {state with mem := fun i => (result i).toInt} q result ∧
      (∀ i : ℕ, i < 81 → result i = m i) ∧
      (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = m z) ∧
      (∀ z : ℤ, 81 ≤ z → z < backup → (z < factors ∨ factors+takes.length ≤ z) →
        (z < table ∨ table+scan ≤ z) → (z < base ∨ base+digits.length ≤ z) → result z = m z) := by
  let loaded := Function.update (Function.update m cADDR (BitVec.ofInt w (cStack (q+backupIdx))))
    (cT 0) (BitVec.ofInt w backup)
  have hLoadedNeg (z : ℤ) (ha : z ≠ cADDR) (ht : z ≠ cT 0) : loaded z = m z := by
    simp [loaded,Function.update_of_ne ha,Function.update_of_ne ht]
  have hAgree : AgreeOutside (Scratch Z.F) m loaded := by
    intro z hz
    have ha : z ≠ cADDR := by
      intro hh
      subst z
      exact hz (by cells)
    have ht : z ≠ cT 0 := by
      intro hh
      subst z
      exact hz (by cells)
    exact hLoadedNeg z ha ht
  have hLF : Framed Z state q loaded := ⟨hFrame.rel.same hAgree,hFrame.low,hFrame.high⟩
  let pre := before ++ selectorHighOwnerCacheBackupLoad backupIdx
  have hPre : pre.length = before.length+2 := by simp [pre,selectorHighOwnerCacheBackupLoad]
  let P := before ++ selectorHighOwnerCacheProtected backupIdx mailboxIdx before.length ++ after
  have hCode : pre ++ oracleProtectHeap oracleBorrowedCells
      (selectorHighOwnerCacheRawCore mailboxIdx) pre.length ++ after = P := by
    simp [P,pre,hPre,selectorHighOwnerCacheProtected,List.append_assoc]
  let work := ((16*scan+20)*digits.length+10)*takes.length
  let rawFuel := work+9*takes.length+39
  let Q : (ℤ → BitVec w) → Prop := fun mid => ∃ output : List ℕ,
    output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
    radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
    (∀ j (hj : j < output.length), mid (base+j) = BitVec.ofInt w output[j]) ∧
    ∀ z : ℤ, 81 ≤ z → z < backup → (z < factors ∨ factors+takes.length ≤ z) →
      (z < table ∨ table+scan ≤ z) → (z < base ∨ base+digits.length ≤ z) → mid z = m z
  have hProtect := oracleProtectHeap_continue oracleBorrowedCells (selectorHighOwnerCacheRawCore mailboxIdx)
    pre after loaded backup rawFuel t (by omega) (by omega)
    (by simpa using hBackupEnd)
    (fun r hr => by have := (oracleBorrowedCells_mem r).mp hr; omega) oracleBorrowedCells_nodup
    (Function.update_self ..) hLF.rel.zero hLF.rel.one Q
  obtain ⟨next,mid,hProtectRun,hQ,hLo,hNeg,hHi⟩ := hProtect (by
    simp only [oracleBorrowedCells_length, Nat.reduceMul, Nat.reduceAdd]
    let saved := oracleSaveHeapState (Function.update loaded cADDR (BitVec.ofInt w backup)) backup oracleBorrowedCells
    let guardPre := pre ++ [oracleBackupCursor] ++ oracleSaveHeapCells oracleBorrowedCells
    let guardAfter := [oracleBackupCursor] ++ oracleRestoreHeapCells oracleBorrowedCells ++ after
    have hSaveLen : (oracleSaveHeapCells oracleBorrowedCells).length = 162 := by decide
    have hGuard : guardPre.length = pre.length+163 := by simp [guardPre,hSaveLen]
    have hGuardCode : guardPre ++ selectorHighOwnerCacheRawCore mailboxIdx guardPre.length ++ guardAfter = P := by
      rw [← hCode]
      simp [guardPre,guardAfter,hSaveLen,oracleProtectHeap,List.append_assoc,oracleBorrowedCells_length,Nat.add_assoc]
    have hSaved (z : ℤ) (ha : z ≠ cADDR) (hz : z < backup) : saved z = loaded z :=
      (oracleSaveHeapState_frame _ _ _ _ ha (Or.inl hz)).trans (Function.update_of_ne ha ..)
    have hSavedNeg (z : ℤ) (hz : z < 0) (ha : z ≠ cADDR) : saved z = loaded z :=
      hSaved z ha (by omega)
    have hSF := oracleRawFrame_reenter hLF (fun i => (saved i).toInt) hSavedNeg
      (fun _ _ => BitVec.ofInt_toInt.symm)
    have hCursorStep := selectorHighOwnerCacheCursor_continue guardPre
      (selectorHighOwnerCacheInvoke (guardPre.length+2) ++ guardAfter) mailboxIdx
      (t+163+(rawFuel-2)) hSF hML
    have hCursorProg : guardPre ++ selectorHighOwnerCacheCursor mailboxIdx ++
        (selectorHighOwnerCacheInvoke (guardPre.length+2) ++ guardAfter) = P := by
      simpa [selectorHighOwnerCacheRawCore,List.append_assoc] using hGuardCode
    dsimp only at hCursorStep
    rw [hCursorProg,hMailboxLoc] at hCursorStep
    let ready := Function.update saved cADDR (BitVec.ofInt w mailbox)
    have hReady (z : ℤ) (ha : z ≠ cADDR) (hZ : z < backup) : ready z = loaded z :=
      (Function.update_of_ne ha ..).trans (hSaved z ha hZ)
    have hRead (z : ℤ) (hlo : 0 ≤ z) (hhi : z < backup) : ready z = m z := by
      exact (hReady z (by unfold cADDR; omega) hhi).trans
        (hLoadedNeg z (by unfold cADDR; omega) (by unfold cT; omega))
    let readyPre := guardPre ++ selectorHighOwnerCacheCursor mailboxIdx
    have hReadyPre : readyPre.length = guardPre.length+2 := by
      simp [readyPre,selectorHighOwnerCacheCursor]
    obtain ⟨out,output,hRun,hLen,hValid,hValue,hOut,hKeep⟩ :=
      selectorHighOwnerCacheInvoke_continue readyPre guardAfter ready mailbox source factors table base
        denominator takeRate depth scan (t+163) takes digits hrate hden hw htake hs hf hb hse hfe hbe
        hsf hbf hft hbt hta hte hn hfit hMailbox hMailboxEnd (Function.update_self ..)
        (by rw [hReady _ (by decide) (by unfold cONE; omega)]; exact hLF.rel.one)
        (fun i => (hRead _ (by omega) (by have := i.isLt; omega)).trans (hWords i))
        hdigits hproduct
        (fun j hj => (hRead _ (by omega) (by omega)).trans (htakes j hj))
        (fun j hj => (hRead _ (by omega) (by omega)).trans (harray j hj))
    have hRunCode : readyPre ++ selectorHighOwnerCacheInvoke readyPre.length ++ guardAfter = P := by
      rw [hReadyPre]
      simpa [readyPre,List.append_assoc] using hCursorProg
    have hLarge (z : ℤ) (hz : 81 ≤ z) (hZ : z < backup)
        (hf' : z < factors ∨ factors+takes.length ≤ z) (ht' : z < table ∨ table+scan ≤ z)
        (hb' : z < base ∨ base+digits.length ≤ z) : out z = m z :=
      (hKeep z (Or.inr (by omega)) (by unfold cADDR; omega) hf' ht' hb').trans
        (hRead z (by omega) hZ)
    refine ⟨out,?_,⟨output,hLen,hValid,hValue,hOut,hLarge⟩,?_,?_⟩
    · rw [hRunCode,hReadyPre,hGuard] at hRun
      rw [hGuard] at hCursorStep
      have hBudget : rawFuel-2 = work+9*takes.length+37 := by dsimp [rawFuel]; omega
      rw [hBudget,show t+163+(work+9*takes.length+37)+2 = t+163+rawFuel by dsimp [rawFuel]; omega]
        at hCursorStep
      rw [hCode]
      exact hCursorStep.trans (by simpa [ready,Nat.add_assoc,selectorHighOwnerCacheRawCore_length,work] using hRun)
    · intro z hz he
      exact (hKeep z (Or.inr (by omega)) (by unfold cADDR; omega) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega))).trans (Function.update_of_ne (by unfold cADDR; omega) ..)
    · intro z hz ha
      exact (hKeep z (Or.inl hz) ha (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))).trans (hReady z ha (by omega)))
  obtain ⟨output,hLen,hValid,hValue,hOut,hLarge⟩ := hQ
  have hNext := oracleRawFrame_reenter hLF (fun i => (next i).toInt) hNeg (fun _ _ => BitVec.ofInt_toInt.symm)
  have hStart := selectorHighOwnerCacheBackupLoad_continue before
    (oracleProtectHeap oracleBorrowedCells (selectorHighOwnerCacheRawCore mailboxIdx) (before.length+2) ++ after)
    backupIdx (t+rawFuel+326) hFrame hBL
  dsimp only at hStart hProtectRun
  rw [hBackupLoc] at hStart
  refine ⟨next,output,?_,hLen,hValid,hValue,?_,hNext,?_,?_,?_⟩
  · rw [hCode, hPre] at hProtectRun
    simp only [oracleBorrowedCells_length,selectorHighOwnerCacheRawCore_length,Nat.reduceAdd,Nat.reduceMul] at hProtectRun
    have hCost : t+(work+9*takes.length+367) = t+rawFuel+326+2 := by dsimp [rawFuel]; omega
    rw [hCost]
    have hStart' : EndStatement.exec P (t+rawFuel+326+2) before.length m =
        EndStatement.exec P (t+rawFuel+326) (before.length+2) loaded := by
      simpa [P,selectorHighOwnerCacheProtected,List.append_assoc,loaded] using hStart
    refine hStart'.trans ?_
    rw [show t+rawFuel+326 = t+163+rawFuel+163 by omega]
    simpa only [Nat.add_assoc,Nat.reduceAdd] using hProtectRun
  · intro j hj
    exact (hHi _ (by unfold cADDR; omega) (fun h => by have := (oracleBorrowedCells_mem _).mp h; omega)).trans
      (hOut j hj)
  · intro i hi
    exact (hLo _ ((oracleBorrowedCells_mem _).mpr (by omega))).trans
      (hLoadedNeg _ (by unfold cADDR; omega) (by unfold cT; omega))
  · intro z hz ha ht
    exact (hNeg z hz ha).trans (hLoadedNeg z ha ht)
  · intro z hz hZ hf' ht' hb'
    exact (hHi z (by unfold cADDR; omega) (fun h => by have := (oracleBorrowedCells_mem _).mp h; omega)).trans
      (hLarge z hz hZ hf' ht' hb')

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatArgs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The fixed event-loop prefix recovers current event, cache slot, and
cover flag from the countdown and shared arrays. The candidate count lives
in slot 29 because the cache prefix returns its mailbox in slot 0. -/
def selectorHighOwnerCacheRepeatArgsBody : Stmt :=
  .set 0 (v 29) ;;
  .set 3 (v 26 +' v 25) ;;
  .set 15 (v 27 +' v 3 *' v 14) ;;
  .set 5 (M (v 28 +' v 3))

def selectorHighOwnerCacheRepeatArgs
    (v0 : ℤ) (count input events event takesAddr : ℕ) (cover : Bool)
    (cap margin eligible fr powDiv bits tmp depth width base powers mailbox factors scan table
      radix backup cacheOrigin coverBase : ℕ) (scratch22 scratch23 scratch24 remaining : ℤ) : List ℤ :=
  [v0,input,events,event,takesAddr,(if cover then 1 else 0),cap,margin,eligible,
    fr,powDiv,bits,tmp,depth,width,base,powers,mailbox,factors,scan,table,radix,
    scratch22,scratch23,scratch24,remaining,events,cacheOrigin,coverBase,count,backup]

/-- Exact local projection for one event. The caller's other arguments
remain in the same frame for future iterations. -/
theorem selectorHighOwnerCacheRepeatArgs_ends {lim : Limits} {P : Program} {d : ℕ}
    {count input events oldEvent takesAddr cap margin eligible fr powDiv bits tmp depth width
      oldBase powers mailbox factors scan table radix backup cacheOrigin coverBase : ℕ}
    {μ : ℕ → ℤ} (oldValue scratch22 scratch23 scratch24 : ℤ) (event : ℕ) (oldCover cover : Bool)
    (hEvent : event < events) (hC : (count : ℤ) ≤ lim.word)
    (hCacheFit : cacheOrigin+events*width ≤ lim.space)
    (hCoverFit : coverBase+events ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hCover : μ (coverBase+event) = if cover then 1 else 0)
    (extraLocals : List ℤ := []) :
    let remaining := (event : ℤ)-(events : ℤ)
    let args := (selectorHighOwnerCacheRepeatArgs oldValue count input events oldEvent takesAddr oldCover
      cap margin eligible fr powDiv bits tmp depth width oldBase powers mailbox factors scan table
      radix backup cacheOrigin coverBase scratch22 scratch23 scratch24 remaining) ++ extraLocals
    let next := (selectorHighOwnerCacheRepeatArgs count count input events event takesAddr cover
      cap margin eligible fr powDiv bits tmp depth width (cacheOrigin+event*width) powers mailbox
      factors scan table radix backup cacheOrigin coverBase scratch22 scratch23 scratch24 remaining) ++ extraLocals
    Ends lim P d selectorHighOwnerCacheRepeatArgsBody ⟨frame args,μ⟩ 35
      (fun out => out = ⟨frame next,μ⟩) := by
  intro remaining args next
  have hRemaining : (events : ℤ)+remaining = event := by dsimp [remaining]; omega
  have hMul := Nat.mul_le_mul_right width hEvent.le
  have hProd : (event : ℤ)*width ≤ lim.word := by
    exact_mod_cast (show ((event*width : ℕ) : ℤ) ≤ lim.word by omega)
  have hProdPos : 0 ≤ (event : ℤ)*width := by positivity
  have hAddr : (cacheOrigin : ℤ)+(event : ℤ)*width ≤ lim.word := by
    exact_mod_cast (show ((cacheOrigin+event*width : ℕ) : ℤ) ≤ lim.word by omega)
  have hCAddr : ((coverBase : ℤ)+event).toNat = coverBase+event := by omega
  have hReadBound : |(if cover then (1 : ℤ) else 0)| ≤ lim.word :=
    by cases cover <;> simp_all <;> omega
  unfold selectorHighOwnerCacheRepeatArgsBody
  light_set (count : ℤ) using args,selectorHighOwnerCacheRepeatArgs
  light_set (event : ℤ) using args,selectorHighOwnerCacheRepeatArgs,hRemaining
  light_set ((cacheOrigin+event*width : ℕ) : ℤ) using args,selectorHighOwnerCacheRepeatArgs,Nat.cast_add,Nat.cast_mul
  refine Ends.setTo (if cover then 1 else 0) ?_
    (by light_side [args,selectorHighOwnerCacheRepeatArgs,hCAddr,hCover]) (by light_time)
  rfl

end APSPResearch

end

-- ported by pkg/scripts/port.py

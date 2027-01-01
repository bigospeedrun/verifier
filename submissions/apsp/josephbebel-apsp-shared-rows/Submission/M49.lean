module

public import Submission.M11
public import Submission.M25
public import Submission.M32
public import Submission.M39
public meta import Submission.M4
public import Submission.M48
public import Submission.M8
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: omega.gen + omegadecide + ringshrink)
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp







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










def SelectorTileArena.shapeWords (p : SelectorTileArena) : List ℤ :=
  [p.rank^p.depth,p.leftWidth^p.depth,selectorTraceSpace p.rank p.leftWidth p.depth,
    p.rank^p.depth,p.rightWidth^p.depth,selectorTraceSpace p.rank p.rightWidth p.depth,
    p.outWidth^p.depth,p.rank^p.depth,selectorTraceSpace p.outWidth p.rank p.depth]

@[simp] theorem SelectorTileArena.shapeWords_length (p : SelectorTileArena) : p.shapeWords.length = 9 := rfl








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
end

section

-- proof-shrink (ShrinkTac: omega.gen + omegadecide + ringshrink)
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


-- proof-shrink (lincert + CSE)

@[expose] public section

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

theorem selectorArenaCoeffIndex_lt {a b : ℕ} (i : Fin a) (j : Fin b) :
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





/-- The independent scatter descriptor loaded by the raw scatter loop. -/
def SelectorTileScheduledJob.scatterWords {w : ℕ} (J : SelectorTileScheduledJob w) : List ℤ :=
  [J.ids,J.b.results,J.scatter.base,-(J.b.count : ℤ),-1,1]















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


end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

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


/-- Each fixed-width action header contains a relative coefficient
offset. Coefficients follow the header table in the same action order. -/
def selectorArenaMenuHeaders : List SelectorArenaMenuAction → ℕ → List ℤ
  | [], _ => []
  | a::tail, off => a.header off ++ selectorArenaMenuHeaders tail (off+a.words.length)


@[simp] theorem selectorArenaMenuHeaders_length (menu : List SelectorArenaMenuAction) (off : ℕ) :
    (selectorArenaMenuHeaders menu off).length = 7*menu.length := by
  induction menu generalizing off with
  | nil => rfl
  | cons a tail ih =>
    simp [selectorArenaMenuHeaders,SelectorArenaMenuAction.header,ih,Nat.mul_succ]












end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: omega.gen + omegadecide + ringshrink + linreal)
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


-- proof-shrink (lincert + CSE)

@[expose] public section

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




end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Histogram tiles: the cube-tiling bound on the matrix curve (`ModSr2LayHistCurve`)

Prefix `sr2lhc`. `sr2lhc_matrixCurve_le`: for positive `a, b, c`,
`matrixCurve a b c ≤ a + b + c − (3/4)·min a (min b c)`. With the setup estimate
`Sr2StateInv.setup_costs` (`F − X − G − (3/4) min(R, A−X, B−G) + w < F − d`) this pays the
dense histogram tile `(R, A − X, B − G)`.

Proof: sorted `x ≥ y ≥ z > 0`, `rectangularCurve x y z = x + y + max(0, D)²/(4xyz)` with
`D = (x + y) z − x y = z² − (x − z)(y − z) ≤ z² ≤ x y`, so `max(0, D)² ≤ x y z²`.
-/

namespace APSPResearch

/-- The sorted form: `rectangularCurve x y z ≤ x + y + z/4` for `x, y ≥ z > 0`. -/
theorem sr2lhc_rect_le {x y z : ℝ} (hz : 0 < z) (hxz : z ≤ x) (hyz : z ≤ y) :
    rectangularCurve x y z ≤ x + y + z / 4 := by
  unfold rectangularCurve
  have hx : 0 < x := lt_of_lt_of_le hz hxz
  have hy : 0 < y := lt_of_lt_of_le hz hyz
  have hden : 0 < 4 * x * y * z := by positivity
  have hsq : (max 0 ((x + y) * z - x * y)) ^ 2 ≤ x * y * z ^ 2 := by
    rcases le_total ((x + y) * z - x * y) 0 with h | h
    · rw [max_eq_left h]; norm_num; positivity
    · rw [max_eq_right h]
      have h1 : (x + y) * z - x * y ≤ z ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hxz) (sub_nonneg.2 hyz)]
      have h2 : z ^ 2 ≤ x * y := by nlinarith
      have h3 : ((x + y) * z - x * y) ^ 2 ≤ (z ^ 2) ^ 2 := pow_le_pow_left₀ h h1 2
      have h4 : (z ^ 2) ^ 2 ≤ x * y * z ^ 2 := by
        have : (z ^ 2) ^ 2 = z ^ 2 * z ^ 2 := by ring
        rw [this, mul_comm (x * y)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
  have : (max 0 ((x + y) * z - x * y)) ^ 2 / (4 * x * y * z) ≤ z / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- **The cube-tiling bound**: `matrixCurve a b c ≤ a + b + c − (3/4) min a (min b c)`. -/
theorem sr2lhc_matrixCurve_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    matrixCurve a b c ≤ a + b + c - 3 / 4 * min a (min b c) := by
  rw [matrixCurve_eq_sorted]
  set M := max a (max b c)
  set m := min a (min b c)
  have hm : 0 < m := lt_min ha (lt_min hb hc)
  have hmM : m ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hmid : m ≤ a + b + c - M - m := by
    simp only [M, m]
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3] <;>
      linarith
  have := sr2lhc_rect_le hm hmM hmid
  linarith

end APSPResearch

end
end

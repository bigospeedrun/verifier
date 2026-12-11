import Submission.M36
import Submission.M39
import Submission.M4
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M6
import Submission.M63
import Submission.M66
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M81
import Submission.M82

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightPhysicalCollapsedEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- The immutable ABI between the physical producers and the count
loop, in the native order expected following the scratch pointer. -/
noncomputable def oracleLightPhysicalFinishFields (x : OracleInst) (hp : 0 < x.p) (lo hi powers : ℕ) : List ℤ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  let H := 2*M
  [x.len,lo,hi,2*dim+1,((Nat.lcmUpto H*(4 : ℕ)^dim : ℕ) : ℤ),powers,Nat.size x.s,Nat.lcmUpto H]

private def physicalFinishDescriptorRegisters : List ℕ := (List.range 8).map (·+1)

/-- Store the contiguous finalizer descriptor using the existing
register-list emitter. -/
def oracleLightPhysicalFinishDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 (physicalFinishDescriptorRegisters.map v)

theorem oracleLightPhysicalFinishDescriptor_meets
    {lim : Limits} {P : Program} {d entry desc : ℕ} {μ : ℕ → ℤ}
    (fields : List ℤ) (hLen : fields.length = 8)
    (he : P[entry]? = some oracleLightPhysicalFinishDescriptorBody)
    (hFit : desc+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word) :
    Meets lim P entry d ((desc : ℤ)::fields) μ 42 (fun _ out =>
      Seg out desc fields ∧ SameOutside μ out desc 8) := by
  have hLength : (physicalFinishDescriptorRegisters.map v).length = fields.length := by
    simp [physicalFinishDescriptorRegisters,hLen]
  apply Meets.of_body he
  unfold oracleLightPhysicalFinishDescriptorBody
  refine (selectorArenaEmit_ends ((desc : ℤ)::fields) (v 0) desc 0
    (physicalFinishDescriptorRegisters.map v) fields μ hLength
    (by simpa [physicalFinishDescriptorRegisters] using hFit) hSpace (by intro; light_side) ?_).mono
      (by decide +kernel) ?_
  · intro i hi mem
    have hi' : i < fields.length := hLength ▸ hi
    have hWord := hFields fields[i] (List.getElem_mem hi')
    simp [physicalFinishDescriptorRegisters,Expr.Gives,frame,List.getD_eq_getElem?_getD,hi',abs_le] at *
  · intro out ho
    simpa [physicalFinishDescriptorRegisters] using ho

theorem oracleLightPhysicalFinishDescriptor_initialized
    {lim : Limits} {P : Program} {d entry desc : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (fields : List ℤ) (hLen : fields.length = 8)
    (he : P[entry]? = some oracleLightPhysicalFinishDescriptorBody)
    (hFit : desc+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word) :
    ∃ out t final, t ≤ 42 ∧ OracleNativeInitializedExec lim P d oracleLightPhysicalFinishDescriptorBody
      ⟨frame ((desc : ℤ)::fields),μ⟩ out t ready final ∧
      oracleLightDenseSpan final desc 8 ∧ Seg out.mem desc fields ∧ SameOutside μ out.mem desc 8 := by
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ :=
    oracleLightPhysicalFinishDescriptor_meets (d := d) (μ := μ) fields hLen he hFit hSpace hFields
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hLive⟩ := oracleLightStoreRegisterList_initialized
    (r := ready) (offset := 0) physicalFinishDescriptorRegisters hExec
  exact ⟨out,t,final,hTime,hTrack,by
    simpa [oracleLightDenseSpan,OracleWalshInitializedRange,frame,physicalFinishDescriptorRegisters] using hLive,
    hPost⟩

/-- Build the scaled divisor from the common LCM and the packed
dimension, then publish the finalizer descriptor in its fixed ABI. -/
def oracleLightPhysicalDescriptorFromScaleBody (pPower pWrite : ℕ) : Stmt :=
  .call pPower [k 4,v 4] 8 ;;
  .call pWrite [v 0,v 1,v 2,v 3,k 2 *' v 4 +' k 1,v 8 *' v 7,v 5,v 6,v 7] 9

theorem oracleLightPhysicalDescriptorFromScale_initialized
    {lim : Limits} {P : Program} {d desc len lo hi dim powers bits lcm pPower pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hPowerCode : P[pPower]? = some selectorPositivePowerBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : desc+8 ≤ lim.space) (hFour : (4 : ℤ) ≤ lim.word)
    (hLcm : 0 < lcm) (hDivisor : ((4^dim*lcm : ℕ) : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ ([len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm] : List ℤ),
      |w| ≤ lim.word) :
    ∃ out t final, t ≤ selectorPositivePowerTime dim+64 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalDescriptorFromScaleBody pPower pWrite)
        ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm],mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧
      Seg out.mem desc [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm] ∧
      SameOutside mem out.mem desc 8 ∧ oracleLightDenseSpan final desc 8 := by
  let fields : List ℤ := [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm]
  have hRunWord : (2 : ℤ)*dim+1 ≤ lim.word := by
    have h := hFields ((2 : ℤ)*dim+1) (by simp)
    simpa [abs_of_nonneg (show 0 ≤ (2 : ℤ)*dim+1 by positivity)] using h
  have hScale : ((4^dim : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hLcm)).trans hDivisor
  obtain ⟨body,hCode,powered,t,hExec,ht,hRet,hMem⟩ :=
    selectorPositivePower_meets (d := d+1) (μ := mem) hPowerCode (by decide : 0 < (4 : ℕ))
      hFour (by omega : (dim : ℤ) ≤ lim.word) hScale
  rw [hPowerCode,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  let a : State := ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm],mem⟩
  let b : State := ⟨Function.update a.loc 8 (powered.loc 0),powered.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [k 4,v 4]) (x := 8) (by simp [Expr.Safe,hFour]) (by simp [OracleNativeExpressionReads])
    hPowerCode hDepth (by simpa [a,Expr.val,frame] using hTrack)
  let args : List Expr := [v 0,v 1,v 2,v 3,k 2 *' v 4 +' k 1,v 8 *' v 7,v 5,v 6,v 7]
  have hArgs : args.map (·.val b) = (desc : ℤ)::fields := by
    simp [args,fields,b,a,Expr.val,Op.eval,frame,hRet,Nat.cast_mul]
  have hSafe : ∀ e ∈ args, e.Safe lim b := by
    have hDiv : (4 : ℤ)^dim*lcm ≤ lim.word := by exact_mod_cast hDivisor
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [b,a,Expr.Safe,Expr.val,Op.eval,frame,hRet,abs_le] <;> omega
  obtain ⟨written,u,final,hu,hTrackWrite,hReady,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := powered.mem) (ready := live)
      fields rfl hWrite hFit hSpace hFields
  have hPublish := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := b)
    (args := args) (x := 9) (r := live) hSafe (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hWrite hDepth
    (by rw [hArgs]; exact hTrackWrite)
  have hCost : (args.map Expr.cost).sum = 15 := by decide +kernel
  let out : State := ⟨Function.update b.loc 9 (written.loc 0),written.mem⟩
  refine ⟨out,_,final,?_,.seq hCall hPublish,?_,hSeg,?_,hReady⟩
  · change 4+t+((args.map Expr.cost).sum+2+u) ≤ _
    omega
  · simp [out,a,b,frame]
  · simpa only [hMem] using hOutside

/-- The producer returns a pointer to the eight finalizer arguments
following the scratch result address already held by the caller. -/
def oracleLightPhysicalFinishDescriptorArgs : List Expr :=
  v 7 :: (List.range 8).map (fun i => M (v 8 +' k i))

def oracleLightPhysicalCollapsedEntryBody (pBuild pFinish : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 8 ;;
  .call pFinish oracleLightPhysicalFinishDescriptorArgs 0

def oracleLightPhysicalCollapsedEntryTime (build finish : ℕ) : ℕ :=
  build+finish+80

private theorem oracleLightPhysicalFinishDescriptorArgs_val
    {fr desc : ℕ} {args fields : List ℤ} {mem : ℕ → ℤ}
    (hArgs : args[7]? = some (fr : ℤ)) (hLen : fields.length = 8)
    (hDesc : Seg mem desc fields) :
    oracleLightPhysicalFinishDescriptorArgs.map
      (·.val ⟨Function.update (frame args) 8 desc,mem⟩) = (fr : ℤ) :: fields := by
  rw [oracleLightPhysicalFinishDescriptorArgs,List.map_cons]
  congr 1
  · simp only [Expr.val,Function.update_of_ne (by decide : (7 : ℕ) ≠ 8)]
    simp [frame,List.getD_eq_getElem?_getD,hArgs]
  · apply List.ext_getElem
    · simp [hLen]
    intro j hj hField
    simp only [List.getElem_map,List.getElem_range,Expr.val,Op.eval,Function.update_self]
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hDesc j hField

/-- Link the actual scratch ABI to the published native finalizer
descriptor. The memory loads are checked against its initialized span. -/
theorem oracleLightPhysicalCollapsedEntry_initialized
    {lim : Limits} {P : Program} {d pBuild pFinish pRunFinish : ℕ}
    {fr buildFuel finishFuel : ℕ} {x : OracleInst} {source : ℕ → ℤ} {ready : Set ℤ} {buildBody : Stmt}
    (hb : P[pBuild]? = some buildBody)
    (hf : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBuild :
      let args := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
      ∃ (afterBuild : State) (t desc : ℕ) (live : Set ℤ) (fields : List ℤ),
        t ≤ buildFuel ∧
        OracleNativeInitializedExec lim P (d+1) buildBody ⟨frame args,source⟩ afterBuild t ready live ∧
        afterBuild.loc 0 = (desc : ℤ) ∧ fields.length = 8 ∧ desc+8 ≤ lim.space ∧
        Seg afterBuild.mem desc fields ∧ oracleLightDenseSpan live desc 8 ∧
        ∃ out u final, u ≤ finishFuel ∧
          OracleNativeInitializedExec lim P (d+1) (oracleLightTranslatedCountFinishBody pRunFinish)
            ⟨frame ((fr : ℤ)::fields),afterBuild.mem⟩ out u live final ∧
          oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem) :
    let args := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
    ∃ out fuel final, fuel ≤ oracleLightPhysicalCollapsedEntryTime buildFuel finishFuel ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalCollapsedEntryBody pBuild pFinish)
        ⟨frame args,source⟩ out fuel ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  intro args
  obtain ⟨afterBuild,t,desc,live,fields,hTime,hRun,hPtr,hLen,hFit,hDesc,hLive,hFinish⟩ := hBuild
  obtain ⟨out,u,final,hU,hFinal,hResult,hPost⟩ := hFinish
  let initial : State := ⟨frame args,source⟩
  let middle : State := ⟨Function.update initial.loc 8 (afterBuild.loc 0),afterBuild.mem⟩
  have hFirst := OracleNativeInitializedExec.call (x := 8) (σ := initial)
    (args := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7])
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hb hDepth (by exact hRun)
  have hArgs : oracleLightPhysicalFinishDescriptorArgs.map (·.val middle) = (fr : ℤ)::fields := by
    simp only [middle,initial,hPtr]
    exact oracleLightPhysicalFinishDescriptorArgs_val (by rfl) hLen hDesc
  have hSafe : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, e.Safe lim middle := by
    intro e he
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he
    rcases he with rfl | he
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he
      have hj := List.mem_range.mp hJ
      simp [middle,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hPtr,abs_le]
      omega
  have hReads : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, OracleNativeExpressionReads middle live e := by
    intro e he
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he
    rcases he with rfl | he
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he
      have hj := List.mem_range.mp hJ
      simpa [OracleNativeExpressionReads,middle,Expr.val,Op.eval,hPtr] using
        hLive j (by positivity) (by exact_mod_cast hj)
  have hLast := OracleNativeInitializedExec.call (x := 0) (σ := middle)
    hSafe hReads hf hDepth (by rwa [hArgs])
  refine ⟨_,_,final,?_,.seq hFirst hLast,hResult,?_⟩
  · have hCost : (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum+12 ≤ 80 := by decide +kernel
    unfold oracleLightPhysicalCollapsedEntryTime
    change 8+2+t+((oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum+2+u) ≤ _
    omega
  · simpa only [Function.update_self] using hPost

/-- The low and high slabs, power table, and descriptor are allocated
after the input and output prefixes. Intermediate work starts after this block. -/
def oracleLightPhysicalResultLayout (base requests runs bits : ℕ) : List ℕ :=
  let width := requests*runs
  [base,base+width,base+2*width,base+2*width+bits,base+2*width+bits+8]

def oracleLightPhysicalResultLayoutBody : Stmt :=
  .set 4 (v 1 *' v 2) ;;
  .set 5 (v 0 +' v 4) ;;
  .set 6 (v 5 +' v 4) ;;
  .set 7 (v 6 +' v 3) ;;
  .set 8 (v 7 +' k 8)

/-- The five register results are the two slab bases, power table,
descriptor, and first address available for subsequent scratch work. -/
theorem oracleLightPhysicalResultLayout_initialized
    {lim : Limits} {P : Program} {d base requests runs bits : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+bits+8 ≤ lim.space) :
    ∃ out t, t ≤ 20 ∧
      OracleNativeInitializedExec lim P d oracleLightPhysicalResultLayoutBody
        ⟨frame [base,requests,runs,bits],mem⟩ out t ready ready ∧
      out.mem = mem ∧ [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs bits).map (fun n => (n : ℤ)) := by
  let a : State := ⟨frame [base,requests,runs,bits],mem⟩
  let width : ℤ := (requests : ℤ)*runs
  let a₁ : State := ⟨Function.update a.loc 4 width,mem⟩
  let a₂ : State := ⟨Function.update a₁.loc 5 ((base : ℤ)+width),mem⟩
  let a₃ : State := ⟨Function.update a₂.loc 6 ((base : ℤ)+width+width),mem⟩
  let a₄ : State := ⟨Function.update a₃.loc 7 ((base : ℤ)+width+width+bits),mem⟩
  let a₅ : State := ⟨Function.update a₄.loc 8 ((base : ℤ)+width+width+bits+8),mem⟩
  have hBound : (base : ℤ)+width+width+bits+8 ≤ lim.word := by
    dsimp [width]
    have h := (Int.ofNat_le.mpr hFit).trans hSpace
    push_cast at h
    omega
  have hWidth : 0 ≤ width := by dsimp [width]; positivity
  have hSafe₁ : (v 1 *' v 2).Safe lim a := by
    simp [a,Expr.Safe,Expr.val,Op.eval,frame]
    change width ≤ lim.word
    omega
  have hSafe₂ : (v 0 +' v 4).Safe lim a₁ := by
    simp [a₁,a,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    omega
  have hSafe₃ : (v 5 +' v 4).Safe lim a₂ := by
    simp [a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,abs_le]
    omega
  have hSafe₄ : (v 6 +' v 3).Safe lim a₃ := by
    simp [a₃,a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    omega
  have hSafe₅ : (v 7 +' k 8).Safe lim a₄ := by
    simp [a₄,a₃,a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,abs_le]
    omega
  refine ⟨a₅,20,by decide,?_,rfl,?_⟩
  · exact .seq (.set hSafe₁ (by simp [OracleNativeExpressionReads]))
      (.seq (.set hSafe₂ (by simp [OracleNativeExpressionReads]))
        (.seq (.set hSafe₃ (by simp [OracleNativeExpressionReads]))
          (.seq (.set hSafe₄ (by simp [OracleNativeExpressionReads]))
            (.set hSafe₅ (by simp [OracleNativeExpressionReads])))))
  · simp [a₅,a₄,a₃,a₂,a₁,a,width,frame,oracleLightPhysicalResultLayout,Nat.cast_add,Nat.cast_mul]
    ring

/-- Initialize the finalizer's binary powers directly in their
allocated interval. The result layout remains in the caller registers. -/
def oracleLightPhysicalResultSetupBody (pPowers : ℕ) : Stmt :=
  oracleLightPhysicalResultLayoutBody ;; .call pPowers [v 6,v 3,k 2] 9

theorem oracleLightPhysicalResultSetup_initialized
    {lim : Limits} {P : Program} {d base requests runs bits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[pPowers]? = some powTableBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+bits+8 ≤ lim.space)
    (hWord : (2 : ℤ)^bits ≤ lim.word) :
    let powers := base+2*(requests*runs)
    ∃ out t final, t ≤ powTableTime bits+26 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupBody pPowers)
        ⟨frame [base,requests,runs,bits],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs bits).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 bits) ∧ SameOutside mem out.mem powers bits ∧
      oracleLightDenseSpan final powers bits := by
  intro powers
  obtain ⟨mid,t,ht,hLayout,hMem,hRegs⟩ :=
    oracleLightPhysicalResultLayout_initialized (P := P) (d := d) (mem := mem) (ready := ready) hSpace hFit
  have hPowers : mid.loc 6 = (powers : ℤ) := by
    have h := congrArg (fun l : List ℤ => l[2]?.getD 0) hRegs
    simpa [powers,oracleLightPhysicalResultLayout] using h
  have hBits : mid.loc 3 = (bits : ℤ) := by
    unfold oracleLightPhysicalResultLayoutBody at hLayout
    cases hLayout with | seq h₁ hTail =>
    cases hTail with | seq h₂ hTail =>
    cases hTail with | seq h₃ hTail =>
    cases hTail with | seq h₄ h₅ =>
    cases h₁
    cases h₂
    cases h₃
    cases h₄
    cases h₅
    simp [frame]
  have hPowFit : powers+bits ≤ lim.space := by dsimp [powers]; omega
  obtain ⟨body,hBody,written,u,hExec,hu,hSeg,hFrame⟩ :=
    powTable_meets (d := d+1) (μ := mid.mem) (b := 2) hCode hSpace hPowFit
      (fun j hj => by push_cast; exact (pow_le_pow_right₀ (by decide) hj).trans hWord)
  rw [hCode,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hLive,_⟩ := oracleNativePowerTable_initialized (r := ready) hExec
    (by simp [Light.PowTable.Dest,frame]) (by simp [Light.PowTable.Len,frame])
  have hArgs : ([v 6,v 3,k 2] : List Expr).map (·.val mid) = [(powers : ℤ),bits,2] := by
    simp [Expr.val,hPowers,hBits]
  have hCall := OracleNativeInitializedExec.call
    (σ := mid) (x := 9) (args := [v 6,v 3,k 2])
    (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
    hCode hDepth (by rw [hArgs]; exact hTrack)
  refine ⟨_,_,final,?_,.seq hLayout hCall,?_,hSeg,?_,?_⟩
  · change t+(3+2+u) ≤ _
    omega
  · simpa [Function.update_of_ne] using hRegs
  · simpa only [hMem] using hFrame
  · intro j hj hj'
    have h := hLive j.toNat (by simpa [Light.PowTable.Len,frame,Int.toNat_of_nonneg hj] using hj')
    simpa [Light.PowTable.Dest,frame,Int.toNat_of_nonneg hj] using h.1

/-- Count binary digits from the block size on the native path, then
allocate the result ranges and generate the binary power table. -/
def oracleLightPhysicalResultSetupFromBlockBody (pBits pPowers : ℕ) : Stmt :=
  .call pBits [v 3] 3 ;; oracleLightPhysicalResultSetupBody pPowers

theorem oracleLightPhysicalResultSetupFromBlock_initialized
    {lim : Limits} {P : Program} {d base requests runs s pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hBitsCode : P[pBits]? = some blockBitsBody)
    (hPowerCode : P[pPowers]? = some powTableBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+Nat.size s+8 ≤ lim.space)
    (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let powers := base+2*(requests*runs)
    ∃ out t final, t ≤ blockBitsTime s+powTableTime (Nat.size s)+29 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromBlockBody pBits pPowers)
        ⟨frame [base,requests,runs,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ SameOutside mem out.mem powers (Nat.size s) ∧
      oracleLightDenseSpan final powers (Nat.size s) := by
  intro powers
  have hSize : (Nat.size s : ℤ) ≤ lim.word := by
    have h := (Int.ofNat_le.mpr (show Nat.size s ≤ lim.space by omega)).trans hSpace
    exact h
  obtain ⟨body,hBody,counted,t,hExec,ht,hCount,hMem⟩ :=
    blockBits_meets (d := d+1) (μ := mem) hBitsCode hWord hSize
  rw [hBitsCode,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hExec (by simp) (by decide) ready
  have hFirst := OracleNativeInitializedExec.call
    (σ := ⟨frame [base,requests,runs,s],mem⟩) (args := [v 3]) (x := 3)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBitsCode hDepth
    (by simpa [Expr.val,frame] using hTrack)
  have hMiddle : Function.update (frame [(base : ℤ),requests,runs,s]) 3 (counted.loc 0) =
      frame [base,requests,runs,Nat.size s] := by
    rw [hCount,update_frame_setLocal]
    rfl
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hFrame,hSpan⟩ :=
    oracleLightPhysicalResultSetup_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hPowerCode hDepth hSpace hFit hWord
  refine ⟨out,3+t+u,final,?_,.seq hFirst ?_,hRegs,hTable,hFrame,hSpan⟩
  · omega
  · simpa only [hMiddle,hMem] using hSetup

/-- Replace the packed middle dimension in register two with the
number of signed runs used by both result slabs. -/
def oracleLightPhysicalResultRunsBody (pDelta : ℕ) : Stmt :=
  .call pDelta [v 2] 4 ;;
  .set 2 (k 2 *' (v 2 +' v 4) +' k 1) ;;
  .set 4 (k 0)

def oracleLightPhysicalResultSetupFromMiddleBody (pDelta pBits pPowers : ℕ) : Stmt :=
  oracleLightPhysicalResultRunsBody pDelta ;; oracleLightPhysicalResultSetupFromBlockBody pBits pPowers

set_option maxHeartbeats 600000 in
theorem oracleLightPhysicalResultSetupFromMiddle_initialized
    {lim : Limits} {P : Program} {d base requests M s pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hM : ((10107*M : ℕ) : ℤ) ≤ lim.word) (hConstant : (10107 : ℤ) ≤ lim.word)
    (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let k₀ := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    let runs := 2*(M+k₀)+1
    let powers := base+2*(requests*runs)
    (0 < requests) → (base+2*(requests*runs)+Nat.size s+8 ≤ lim.space) →
    ∃ out t final, t ≤ oracleLightDenseSweepDeltaTime M+blockBitsTime s+powTableTime (Nat.size s)+42 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers)
        ⟨frame [base,requests,M,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ SameOutside mem out.mem powers (Nat.size s) ∧
      oracleLightDenseSpan final powers (Nat.size s) := by
  intro k₀ runs powers hRequests hFit
  obtain ⟨body,hBody,delta,t,hRun,ht,hDeltaRet,hMem⟩ :=
    oracleLightDenseSweepDelta_meets (d := d+1) (μ := mem) hDelta hCount hDepth hM hConstant
  rw [hDelta,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun p => decide (p = pCount)) hRun (by
      intro p body hAllowed hAt
      have hp : p = pCount := of_decide_eq_true hAllowed
      subst p
      rw [hCount,Option.some.injEq] at hAt
      subst body
      simp [walshRuntimeBlockCountBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr,
        oracleNativeRegisterCond]) (by simp [oracleLightDenseSweepDeltaBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr])
      ready
  let initial : State := ⟨frame [base,requests,M,s],mem⟩
  let middle : State := ⟨Function.update initial.loc 4 (delta.loc 0),delta.mem⟩
  have hFirst := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (args := [v 2]) (x := 4)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hDelta (by omega)
    (by simpa [initial,Expr.val,frame] using hTrack)
  have hRunsFit : (runs : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_left (m := runs) hRequests
    exact (Int.ofNat_le.mpr (show runs ≤ lim.space by omega)).trans hSpace
  have hDeltaWord : delta.loc 0 = (k₀ : ℤ) := hDeltaRet
  have hRunsEq : (2 : ℤ)*(M+k₀)+1 = (runs : ℤ) := by
    simp [runs,Nat.cast_add,Nat.cast_mul]
  have hMidNonneg : 0 ≤ (M : ℤ)+k₀ := by positivity
  have hExpBound : (2 : ℤ)*(M+k₀)+1 ≤ lim.word := hRunsEq ▸ hRunsFit
  have hSafe : (k 2 *' (v 2 +' v 4) +' k 1).Safe lim middle := by
    simp [middle,initial,Expr.Safe,Expr.val,Op.eval,frame,hDeltaWord,abs_le,abs_of_nonneg hMidNonneg]
    omega
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 2) (r := live)
    hSafe (by simp [OracleNativeExpressionReads])
  let next : State := ⟨Function.update middle.loc 2 ((k 2 *' (v 2 +' v 4) +' k 1).val middle),middle.mem⟩
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4) (r := live)
    (σ := next) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update next.loc 4 0 = frame [base,requests,runs,s] := by
    have hVal : ((k 2 *' (v 2 +' v 4) +' k 1) : Expr).val middle = (runs : ℤ) := by
      simpa [middle,initial,Expr.val,Op.eval,frame,hDeltaWord] using hRunsEq
    change Function.update (Function.update (Function.update _ 4 _) 2 _) 4 0 = _
    rw [hVal]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;>
      simp [initial,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hFrame,hSpan⟩ :=
    oracleLightPhysicalResultSetupFromBlock_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hBits hPowers (by omega) hSpace hFit hWord
  refine ⟨out,3+t+(8+2)+u,final,?_,.seq (.seq hFirst (.seq hSet hClear)) ?_,hRegs,hTable,hFrame,hSpan⟩
  · omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromBlockBody pBits pPowers)
      ⟨Function.update next.loc 4 0,next.mem⟩ out u live final
    rw [hLoc]
    simpa only [next,middle,hMem] using hSetup

/-- Compute the packed middle dimension in the first three words of
the future result area. The slab producers can reuse those words. -/
def oracleLightPhysicalResultSetupFromTrialBody (pLog pDelta pBits pPowers : ℕ) : Stmt :=
  .call pLog [v 3 *' v 2,k 4,k 1,v 0] 4 ;;
  .set 2 (M (v 0)) ;;
  .set 4 (k 0) ;;
  oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupFromTrial_initialized
    {lim : Limits} {P : Program} {d base requests s p pLog pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let powers := base+2*(requests*runs)
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    0 < requests → base+2*(requests*runs)+Nat.size s+8 ≤ lim.space →
    ∃ out t final, t ≤ walshPackingLogTime mid+oracleLightDenseSweepDeltaTime mid+
          blockBitsTime s+powTableTime (Nat.size s)+55 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers)
        ⟨frame [base,requests,p,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i, Outside base 3 i → Outside powers (Nat.size s) i → out.mem i = mem i := by
  intro mid runs powers hPow hMid hRequests hFit
  have hValue : (s : ℤ)*p ≤ lim.word := by
    exact (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (s*p) :
      (s : ℤ)*p ≤ ((4^mid : ℕ) : ℤ)).trans hPow
  have hDest : base+3 ≤ lim.space := by omega
  obtain ⟨body,hCode,logged,t,hExec,ht,_,hMem,_,_,hFrame⟩ :=
    walshPackingLog_meets (d := d+1) (μ := mem) (target := s*p) (radix := 4) (secondary := 1)
      hLog (by decide) le_rfl (by decide)
      (by exact_mod_cast hValue) (by omega) hPow hDest hSpace
  change t ≤ walshPackingLogTime mid at ht
  rw [hLog,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  have hLive : (base : ℤ) ∈ live := by
    simpa [frame] using oraclePackingLog_written hTrack 0 (by decide)
  let a : State := ⟨frame [base,requests,p,s],mem⟩
  let b : State := ⟨Function.update a.loc 4 (logged.loc 0),logged.mem⟩
  let c : State := ⟨Function.update b.loc 2 ((M (v 0)).val b),logged.mem⟩
  have hArgs : ([v 3 *' v 2,k 4,k 1,v 0] : List Expr).map (·.val a) =
      [((s*p : ℕ) : ℤ),4,1,base] := by simp [a,frame,Expr.val,Op.eval,Nat.cast_mul]
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 3 *' v 2,k 4,k 1,v 0]) (x := 4)
    (by simp [a,frame,Expr.Safe,Expr.val,Op.eval]; omega)
    (by simp [OracleNativeExpressionReads]) hLog (by omega) (by rw [hArgs]; exact hTrack)
  have hLoad : (M (v 0)).val b = (mid : ℤ) := by
    simpa [b,a,frame,Expr.val] using hMem
  have hLoadSafe : (M (v 0)).Safe lim b := by
    simp [b,a,frame,Expr.Safe,Expr.val,Limits.Addr]
    omega
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 2) (r := live)
    hLoadSafe (by simpa [b,a,frame,OracleNativeExpressionReads,Expr.val] using hLive)
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (r := live) (σ := c) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update c.loc 4 0 = frame [base,requests,mid,s] := by
    change Function.update (Function.update (Function.update a.loc 4 _) 2 _) 4 0 = _
    rw [hLoad]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;> simp [a,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hKeep,hSpan⟩ :=
    oracleLightPhysicalResultSetupFromMiddle_initialized (P := P) (d := d) (mem := logged.mem)
      (ready := live) hDelta hCount hBits hPowers hDepth hSpace hMid hConstant hWord
      hRequests hFit
  refine ⟨out,8+t+(3+(2+u)),final,?_,.seq hCall (.seq hSet (.seq hClear ?_)),
    hRegs,hTable,hSpan,?_⟩
  · omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers)
      ⟨Function.update c.loc 4 0,logged.mem⟩ out u live final
    rw [hLoc]
    exact hSetup
  · intro i hA hB
    exact (hKeep i hB).trans (hFrame i hA)

/-- Clock for sizing the two result slabs and preparing their power table. -/
def oracleLightPhysicalResultSetupTime (n s p : ℕ) : ℕ :=
  let mid := Nat.clog 4 (s*p)
  walshRuntimeBlockCountTime (walshNativeBlockCount n s)+walshPackingLogTime mid+
    oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67

/-- Derive the block-major request count from the native input
dimensions before laying out and initializing its result storage. -/
def oracleLightPhysicalResultSetupFromInputBody (pLog pDelta pCount pBits pPowers : ℕ) : Stmt :=
  .call pCount [v 1,v 3] 4 ;;
  .set 1 (v 4 *' (v 1 *' v 1)) ;;
  .set 4 (k 0) ;;
  oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupFromInput_initialized
    {lim : Limits} {P : Program} {d base n s p pLog pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let blocks := walshNativeBlockCount n s
    let requests := blocks*(n*n)
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let powers := base+2*(requests*runs)
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    base+2*(requests*runs)+Nat.size s+8 ≤ lim.space →
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime n s p ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromInputBody pLog pDelta pCount pBits pPowers)
        ⟨frame [base,n,p,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i, Outside base 3 i → Outside powers (Nat.size s) i → out.mem i = mem i := by
  intro blocks requests mid runs powers hPow hMid hFit
  have hBlocks : 0 < blocks := by
    change 0 < (n+s-1)/s
    exact Nat.div_pos (by omega) hs
  have hRequests : 0 < requests := by dsimp [requests]; positivity
  have hReqSpace : requests ≤ lim.space := by
    have hRuns : 1 ≤ runs := by dsimp [runs]; omega
    have h := Nat.le_mul_of_pos_right requests (by omega : 0 < runs)
    omega
  have hSquare : n*n ≤ requests := Nat.le_mul_of_pos_left (n*n) hBlocks
  have hnSq : n ≤ n*n := Nat.le_mul_of_pos_right n hn
  have hNWord := (Int.ofNat_le.mpr (hnSq.trans (hSquare.trans hReqSpace))).trans hSpace
  have hSWord := (Int.ofNat_le.mpr hsn).trans hNWord
  obtain ⟨body,hCode,counted,t,hExec,ht,hRet,hMem⟩ :=
    walshRuntimeBlockCount_meets (d := d+1) (μ := mem) hCount hs hNWord hSWord
  change t ≤ walshRuntimeBlockCountTime blocks at ht
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  let a : State := ⟨frame [base,n,p,s],mem⟩
  let b : State := ⟨Function.update a.loc 4 (counted.loc 0),counted.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 1,v 3]) (x := 4) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hCount (by omega) (by simpa [a,frame,Expr.val] using hTrack)
  have hRet' : counted.loc 0 = (blocks : ℤ) := hRet
  have hSqWord : (n : ℤ)*n ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr (hSquare.trans hReqSpace)).trans hSpace
  have hReqWord : (blocks : ℤ)*(n*n) ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hReqSpace).trans hSpace
  have hSafe : (v 4 *' (v 1 *' v 1)).Safe lim b := by
    simp [b,a,frame,Expr.Safe,Expr.val,Op.eval,hRet',abs_of_nonneg (show 0 ≤ (n : ℤ) by positivity)]
    exact ⟨hSqWord,hReqWord⟩
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 1) (r := live)
    hSafe (by simp [OracleNativeExpressionReads])
  let c : State := ⟨Function.update b.loc 1 ((v 4 *' (v 1 *' v 1)).val b),counted.mem⟩
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (r := live) (σ := c) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update c.loc 4 0 = frame [base,requests,p,s] := by
    have hVal : (v 4 *' (v 1 *' v 1)).val b = (requests : ℤ) := by
      simp [a,b,frame,Expr.val,Op.eval,hRet',requests,Nat.cast_mul]
    change Function.update (Function.update (Function.update a.loc 4 _) 1 _) 4 0 = _
    rw [hVal]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;> simp [a,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hSpan,hFrame⟩ :=
    oracleLightPhysicalResultSetupFromTrial_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hLog hDelta hCount hBits hPowers hDepth hSpace hConstant hWord
      hPow hMid hRequests hFit
  change u ≤ walshPackingLogTime mid+oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+55 at hu
  refine ⟨out,4+t+(6+(2+u)),final,?_,.seq hCall (.seq hSet (.seq hClear ?_)),
    hRegs,hTable,hSpan,hFrame⟩
  · change _ ≤ walshRuntimeBlockCountTime blocks+walshPackingLogTime mid+
        oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67
    omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers)
      ⟨Function.update c.loc 4 0,counted.mem⟩ out u live final
    rwa [hLoc,hMem]

/-- Publish the result workspace for the slab producers. The final
descriptor later replaces these eight words. -/
def oracleLightPhysicalResultSetupPublishBody (pLog pDelta pCount pBits pPowers pWrite : ℕ) : Stmt :=
  oracleLightPhysicalResultSetupFromInputBody pLog pDelta pCount pBits pPowers ;;
  .call pWrite [v 7,v 0,v 5,v 6,v 7,v 8,k 0,k 0,k 0] 9 ;;
  .set 0 (v 7)

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupPublish_initialized
    {lim : Limits} {P : Program} {d base n s p pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let requests := walshNativeBlockCount n s*(n*n)
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let width := requests*runs
    let powers := base+2*width
    let desc := powers+Nat.size s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    desc+8 ≤ lim.space →
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime n s p+55 ∧
      OracleNativeInitializedExec lim P d
        (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite)
        ⟨frame [base,n,p,s],mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i < base, out.mem i = mem i := by
  intro requests mid runs width powers desc fields hPow hMid hFit
  obtain ⟨setup,t,live,ht,hSetup,hRegs,hTable,hLive,hFrame⟩ :=
    oracleLightPhysicalResultSetupFromInput_initialized (P := P) (d := d) (ready := ready) (mem := mem)
      hLog hDelta hCount hBits hPowers hDepth hSpace hn hs hsn hConstant hWord hPow hMid hFit
  have hVals : [setup.loc 0,setup.loc 5,setup.loc 6,setup.loc 7,setup.loc 8] =
      [(base : ℤ),((base+width : ℕ) : ℤ),powers,desc,((desc+8 : ℕ) : ℤ)] := by
    exact hRegs
  have hDesc : setup.loc 7 = (desc : ℤ) := by
    have h := congrArg (fun l : List ℤ => l[3]?.getD 0) hVals
    simpa using h
  have hFields : ∀ v ∈ fields, |v| ≤ lim.word := by
    have hBound := (Int.ofNat_le.mpr hFit).trans hSpace
    have hb : base ≤ powers := by dsimp [powers]; omega
    have hw : base+width ≤ powers := by dsimp [powers]; omega
    have hp : powers ≤ desc := by dsimp [desc]; omega
    intro v hv
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [abs_of_nonneg (by positivity)] <;> omega
  obtain ⟨written,u,final,hu,hWriteTrack,hDescLive,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := setup.mem) (ready := live)
      fields rfl hWrite hFit hSpace hFields
  let args : List Expr := [v 7,v 0,v 5,v 6,v 7,v 8,k 0,k 0,k 0]
  have hArgs : args.map (·.val setup) = (desc : ℤ)::fields := by
    have h := congrArg (fun l : List ℤ => l++[0,0,0]) hVals
    simpa [args,fields,Expr.val,hDesc,Nat.cast_add] using congrArg (List.cons (desc : ℤ)) h
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := setup) (x := 9)
    (args := args) (r := live)
    (by
      have hZero : (0 : ℤ) ≤ lim.word := by omega
      simp [args,Expr.Safe,hZero])
    (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _)
    hWrite (by omega) (by rw [hArgs]; exact hWriteTrack)
  let published : State := ⟨Function.update setup.loc 9 (written.loc 0),written.mem⟩
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final) (x := 0)
    (σ := published) (e := v 7) (by trivial) (by trivial)
  let out : State := ⟨Function.update published.loc 0 ((v 7).val published),written.mem⟩
  have hCost : (args.map Expr.cost).sum = 9 := by decide +kernel
  refine ⟨out,t+((args.map Expr.cost).sum+2+u+2),final,?_,.seq hSetup (.seq hCall hSet),
    ?_,hSeg,hDescLive,?_,?_,?_⟩
  · omega
  · simpa [out,published,Expr.val] using hDesc
  · intro j hj
    have hj' : j < Nat.size s := by simpa using hj
    exact (hOutside (powers+j) (Or.inl (by dsimp [desc]; omega))).trans (hTable j hj)
  · intro j hj he
    exact hWriteTrack.keeps (hLive j hj he)
  · intro i hi
    have hb : base ≤ powers := by dsimp [powers]; omega
    have hd : powers ≤ desc := by dsimp [desc]; omega
    exact (hOutside i (Or.inl (by omega))).trans (hFrame i (Or.inl hi) (Or.inl (by omega)))

theorem oracleLightPhysicalResultSetupTime_le {n s p : ℕ}
    (_hn : 1 ≤ n) (hs : 0 < s) (hsn : s ≤ n)
    (hMiddle : 3*Nat.clog 4 (s*p) ≤ Nat.log 2 n+1) :
    oracleLightPhysicalResultSetupTime n s p ≤ 1000*n := by
  let mid := Nat.clog 4 (s*p)
  have hLog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hSize : Nat.size s ≤ Nat.log 2 n+1 :=
    (Nat.size_le_size hsn).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have hBlocks : walshNativeBlockCount n s ≤ n := by
    apply (ceilDiv_le_iff_le_mul hs).2
    exact Nat.le_mul_of_pos_left n hs
  have hOuter : walshNativeBlockCount (10107*mid) 1000 ≤ 11*mid+1 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < (1000 : ℕ))).2
    omega
  change 3*mid ≤ Nat.log 2 n+1 at hMiddle
  unfold oracleLightPhysicalResultSetupTime
  change walshRuntimeBlockCountTime (walshNativeBlockCount n s)+walshPackingLogTime mid+
    oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67 ≤ _
  unfold oracleLightDenseSweepDeltaTime walshRuntimeBlockCountTime walshPackingLogTime blockBitsTime powTableTime
  omega

open Filter in
/-- Add result-buffer setup to an independently priced slab evaluator. -/
theorem oracleLightPhysicalResultSetup_charge {slabTime : List ℕ → ℕ}
    (hSlabs : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (fun pars =>
      oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+slabTime pars)) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hSlabs⟩ := hSlabs threshold inflation degree hThreshold hInflation
  refine ⟨1000+C,by positivity,?_⟩
  filter_upwards [hSlabs,oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hSlabs hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  change ((if factors.prod = 1 then 0 else
    oracleLightPhysicalResultSetupTime n s factors.prod+slabTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _
  by_cases hUnit : factors.prod = 1
  · rw [if_pos hUnit,Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · rw [if_neg hUnit,Nat.cast_add]
    have hCost := hSlabs U hU hDegree factors hLen hPool
    change ((if factors.prod = 1 then 0 else slabTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hCost
    rw [if_neg hUnit] at hCost
    have hn₁ : 1 ≤ n := by omega
    have hS₁ : 1 ≤ s := (fullFoldWitnessBlock_bounds hn₁).2.2.1
    have hSN := (fullFoldWitnessBlock_bounds hn₁).2.2.2
    have hFit : oracleLightPhysicalTrialFits 4 n s factors.prod :=
      ⟨hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩
    have hFuel := oracleLightPhysicalResultSetupTime_le hn₁ (by omega : 0 < s) hSN
      (oracleLightPhysicalTrialFits_middle le_rfl hFit)
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hRate : 1 ≤ oraclePhaseRate phase slot-0 := by
      norm_num [oraclePhaseRate,slot,savedFullFoldPhaseSavings,
        fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hGrow : (n : ℝ) ≤ (n : ℝ)^(oraclePhaseRate phase slot-0) := calc
      _ = (n : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁) hRate
    have hPay : (oracleLightPhysicalResultSetupTime n s factors.prod : ℝ) ≤
        ∑ i, 1000*(n : ℝ)^(oraclePhaseRate phase i-0) := calc
      _ ≤ 1000*(n : ℝ) := by exact_mod_cast hFuel
      _ ≤ 1000*(n : ℝ)^(oraclePhaseRate phase slot-0) := by gcongr
      _ ≤ _ := Finset.single_le_sum (f := fun i => (1000 : ℝ)*(n : ℝ)^(oraclePhaseRate phase i-0))
        (fun _ _ => by positivity) (Finset.mem_univ slot)
    simpa only [add_mul,Finset.sum_add_distrib] using add_le_add hPay hCost

/-- All writes by the result stages are in disjoint ranges above the
prefix retained for the original input and final output. -/
theorem oracleLightPhysicalResultLayout_ranges
    {space fr base requests runs bits : ℕ}
    (hPrefix : fr+requests ≤ base) (hFit : base+2*(requests*runs)+bits+8 ≤ space) :
    let width := requests*runs
    let lo := base
    let hi := lo+width
    let powers := hi+width
    let desc := powers+bits
    lo+width ≤ space ∧ hi+width ≤ space ∧ powers+bits ≤ space ∧ desc+8 ≤ space ∧
    Apart fr requests lo width ∧ Apart fr requests hi width ∧ Apart fr requests powers bits ∧
    fr ≤ desc ∧ Apart desc 8 lo width ∧ Apart desc 8 hi width ∧ Apart desc 8 powers bits ∧
    Apart lo width hi width ∧ Apart lo width powers bits ∧ Apart hi width powers bits := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,
    Or.inl hPrefix,Or.inl (by omega),Or.inl (by omega),
    by omega,Or.inr (by omega),Or.inr (by omega),Or.inr le_rfl,
    Or.inl le_rfl,Or.inl (by omega),Or.inl le_rfl⟩

/-- Clear the high slab using the two published slab bases. Their
difference is the exact number of signed-run words in one slab. -/
def oracleLightPhysicalWorkspaceZeroHighBody (pFill : ℕ) : Stmt :=
  .call pFill [M (v 0 +' k 1),M (v 0 +' k 1) -' M (v 0),k 0] 0

theorem oracleLightPhysicalWorkspaceZeroHigh_initialized
    {lim : Limits} {P : Program} {d desc lo width pFill : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ} {rest : List ℤ}
    (hFill : P[pFill]? = some fillBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDesc : desc+2 ≤ lim.space) (hDst : lo+width+width ≤ lim.space)
    (hSeg : Seg mem desc ((lo : ℤ)::(↑(lo+width))::rest))
    (hReady : oracleLightDenseSpan ready desc 2) :
    ∃ out t final, t ≤ fillTime width+14 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalWorkspaceZeroHighBody pFill)
        ⟨frame [desc],mem⟩ out t ready final ∧
      Seg out.mem (lo+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (lo+width : ℕ) width ∧
      SameOutside mem out.mem (lo+width) width := by
  let a : State := ⟨frame [desc],mem⟩
  let args : List Expr := [M (v 0 +' k 1),M (v 0 +' k 1) -' M (v 0),k 0]
  have hZero : (0 : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hAddr₀ : Limits.Addr lim ((v 0).val a) := by
    simp [a,frame,Expr.val,Limits.Addr]
    omega
  have hAddr₁ : Limits.Addr lim ((v 0 +' k 1).val a) := by
    simp [a,frame,Expr.val,Op.eval,Limits.Addr]
    omega
  have hAddSafe : (v 0 +' k 1).Safe lim a := by
    simp [a,frame,Expr.Safe,Expr.val,Op.eval,abs_le,hOne]
    omega
  have hLo : (M (v 0)).val a = (lo : ℤ) := by
    simpa [a,frame,Expr.val] using hSeg 0 (by simp)
  have hHi : (M (v 0 +' k 1)).val a = ((lo+width : ℕ) : ℤ) := by
    simpa [a,frame,Expr.val,Op.eval] using hSeg 1 (by simp)
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  have hArgs : args.map (·.val a) = [((lo+width : ℕ) : ℤ),width,0] := by
    simp [args,Expr.val,Op.eval,a,frame]
    have h₁ : mem (desc+1) = ((lo+width : ℕ) : ℤ) := by simpa using hSeg 1 (by simp)
    have h₀ : mem desc = (lo : ℤ) := by simpa using hSeg 0 (by simp)
    rw [h₁,h₀]
    simp
  have hSafe : ∀ e ∈ args, e.Safe lim a := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨hAddSafe,hAddr₁⟩
    · refine ⟨⟨hAddSafe,hAddr₁⟩,⟨trivial,hAddr₀⟩,?_⟩
      rw [show (Op.sub.eval ((M (v 0 +' k 1)).val a) ((M (v 0)).val a)) = (width : ℤ) by
        rw [hHi,hLo]; simp [Op.eval]]
      simpa using hWidth
    · exact hZero
  have hRead₀ : OracleNativeExpressionReads a ready (M (v 0)) := by
    exact ⟨trivial,by simpa [a,frame,Expr.val] using hReady 0 (by decide) (by decide)⟩
  have hRead₁ : OracleNativeExpressionReads a ready (M (v 0 +' k 1)) := by
    exact ⟨⟨trivial,trivial⟩,by simpa [a,frame,Expr.val,Op.eval] using hReady 1 (by decide) (by decide)⟩
  have hReads : ∀ e ∈ args, OracleNativeExpressionReads a ready e := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact hRead₁
    · exact ⟨hRead₁,hRead₀⟩
    · trivial
  obtain ⟨body,hCode,written,t,hExec,ht,hValues,hFrame⟩ :=
    fill_meets (d := d+1) (μ := mem) (x := 0) hFill hSpace hDst
  rw [hFill,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack,hLive⟩ := oracleLightFill_initialized (r := ready) hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a) (x := 0)
    (args := args) hSafe hReads hFill hDepth (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update a.loc 0 (written.loc 0),written.mem⟩
  have hCost : (args.map Expr.cost).sum = 12 := by decide +kernel
  refine ⟨out,_,final,?_,hCall,hValues,?_,hFrame⟩
  · omega
  · simpa [oracleLightDenseSpan,frame,Nat.cast_add] using hLive

/-- Allocate the result workspace, then initialize the high slab before
any shift accumulates into it. The returned pointer stays live. -/
def oracleLightPhysicalScratchSetupZeroBody (pSetup pZero : ℕ) : Stmt :=
  .call pSetup ((List.range 8).map v) 8 ;;
  .call pZero [v 8] 9 ;;
  .set 0 (v 8)

theorem oracleLightPhysicalScratchSetupZero_initialized
    {lim : Limits} {P : Program} {d pSetup pZero pFill base width bits t desc : ℕ}
    {source : ℕ → ℤ} {ready live : Set ℤ} {original : List ℤ} {setupBody : Stmt} {setup : State}
    (hArity : original.length = 8)
    (hSetupCode : P[pSetup]? = some setupBody)
    (hZero : P[pZero]? = some (oracleLightPhysicalWorkspaceZeroHighBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : OracleNativeInitializedExec lim P (d+1) setupBody
      ⟨frame original,source⟩ setup t ready live)
    (hBase : setup.loc 0 = (desc : ℤ)) (hDescEq : desc = base+2*width+bits)
    (hFit : desc+8 ≤ lim.space)
    (hDesc : Seg setup.mem desc
      [base,((base+width : ℕ) : ℤ),((base+2*width : ℕ) : ℤ),desc,((desc+8 : ℕ) : ℤ),0,0,0])
    (hLive : oracleLightDenseSpan live desc 8)
    (hPow : Seg setup.mem (base+2*width) (powList 2 bits))
    (hPowLive : oracleLightDenseSpan live (base+2*width : ℕ) bits)
    (hKeep : Kept source setup.mem base) :
    ∃ out fuel final, fuel ≤ t+fillTime width+29 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalScratchSetupZeroBody pSetup pZero)
        ⟨frame original,source⟩ out fuel ready final ∧
      out.loc 0 = (desc : ℤ) ∧
      Seg out.mem desc
        [base,((base+width : ℕ) : ℤ),((base+2*width : ℕ) : ℤ),desc,((desc+8 : ℕ) : ℤ),0,0,0] ∧
      oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem (base+2*width) (powList 2 bits) ∧
      oracleLightDenseSpan final (base+2*width : ℕ) bits ∧ Kept source out.mem base := by
  let init : State := ⟨frame original,source⟩
  have hArgs : ((List.range 8).map v).map (·.val init) = original := by
    apply List.ext_getElem
    · simp [hArity]
    · intro i hi hj
      simp [init,frame,Expr.val,hj]
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := init) (x := 8)
    (args := (List.range 8).map v) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hSetupCode (by omega) (by rw [hArgs]; exact hRun)
  let middle : State := ⟨Function.update init.loc 8 (setup.loc 0),setup.mem⟩
  obtain ⟨cleared,u,final,hU,hTrack,hZeroSeg,hZeroLive,hFrame⟩ :=
    oracleLightPhysicalWorkspaceZeroHigh_initialized (d := d+1) hFill hDepth hSpace
      (by omega : desc+2 ≤ lim.space) (by omega : base+width+width ≤ lim.space) hDesc
      (fun j hj he => hLive j hj (by omega))
  have hSecond := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := middle) (x := 9)
    (args := [v 8]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hZero (by omega) (by simpa [middle,Expr.val,hBase] using hTrack)
  let stored : State := ⟨Function.update middle.loc 9 (cleared.loc 0),cleared.mem⟩
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final)
    (σ := stored) (x := 0) (e := v 8) (by trivial) (by trivial)
  let out : State := ⟨Function.update stored.loc 0 ((v 8).val stored),cleared.mem⟩
  have hCost : (((List.range 8).map v).map Expr.cost).sum = 8 := by decide +kernel
  refine ⟨out,_,final,?_,.seq hCall (.seq hSecond hSet),?_,?_,?_,hZeroSeg,hZeroLive,?_,?_,?_⟩
  · change (((List.range 8).map v).map Expr.cost).sum+2+t+(3+u+2) ≤ _
    omega
  · simpa [out,stored,middle,Expr.val] using hBase
  · intro j hj
    exact (hFrame (desc+j) (Or.inr (by omega))).trans (hDesc j hj)
  · intro j hj he
    exact hTrack.keeps (hLive j hj he)
  · intro j hj
    exact (hFrame (base+2*width+j) (Or.inr (by omega))).trans (hPow j hj)
  · intro j hj he
    exact hTrack.keeps (hPowLive j hj he)
  · intro i hi
    exact (hFrame i (Or.inl (by omega))).trans (hKeep i hi)

section
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
local notation "Mid" => OraclePackedLayout.middleBits (oracleUnitPackedLayout x 0 hp)
local notation "Outer" => (⌈(10107/1000 : ℝ)*(Mid : ℝ)⌉₊-Mid)
local notation "Runs" => (2*(Mid+Outer)+1)
local notation "Catalog" => selectorPhysicalGoodCatalog Mid Outer
local notation "InnerMap" => Prod.fst (deterministicBinaryLocatorMatrices Mid Outer Finset.univ)

omit [NeZero x.p] in
/-- The fixed output ranges use at most two request-by-run slabs and a
logarithmic power table. This bound excludes temporary producer work. -/
theorem oracleLightPhysicalResultLayout_words_le
    (hs : x.s ≤ x.n) (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1) :
    2*(x.len*Runs)+Nat.size x.s+8 ≤
      18*x.n^3*(Nat.log 2 x.n+1)+(Nat.log 2 x.n+1)+8 := by
  let L := Nat.log 2 x.n+1
  have hMR : 3*(Mid : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(Mid : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
  have hRuns : Runs ≤ 9*L := by unfold L at *; omega
  have hBits : Nat.size x.s ≤ L :=
    (Nat.size_le_size hs).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hLen : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  calc
    _ ≤ 2*(x.n^3*(9*L))+L+8 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hLen hRuns)) hBits) _
    _ = _ := by dsimp [L]; ring

/-- Concrete output contract for the physical low and high producers.
Their native memory writes agree on request order, signed-run ordinal,
cutoff, and the one common LCM. -/
structure OracleLightPhysicalCollapsedSlabs (lim : Limits) (source mem : ℕ → ℤ)
    (fr : ℕ) (ready : Set ℤ) (Region : Type*) where
  plan : PhysicalFullFoldRunPlan Mid Outer Region
  lo : ℕ
  hi : ℕ
  powers : ℕ
  middle_small : 3*Mid ≤ Nat.log 2 x.n+1
  left_length : plan.shiftsL.length ≤ 2^Mid
  right_length : plan.shiftsR.length ≤ 2^Mid
  left_cover : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
    walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true
  right_cover : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
    walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true
  power_words : Seg mem powers (powList 2 (Nat.size x.s))
  powers_fit : powers+Nat.size x.s ≤ lim.space
  space_word : (lim.space : ℤ) ≤ lim.word
  count_word : (2*x.n : ℤ)^132 ≤ lim.word
  count_fit : fr+x.len ≤ lim.space
  runs_fit : Runs ≤ lim.space
  lo_fit : lo+x.len*Runs ≤ lim.space
  hi_fit : hi+x.len*Runs ≤ lim.space
  lo_disjoint : Apart fr x.len lo (x.len*Runs)
  hi_disjoint : Apart fr x.len hi (x.len*Runs)
  powers_disjoint : Apart fr x.len powers (Nat.size x.s)
  lo_live : oracleLightDenseSpan ready lo (x.len*Runs : ℕ)
  hi_live : oracleLightDenseSpan ready hi (x.len*Runs : ℕ)
  powers_live : oracleLightDenseSpan ready powers (Nat.size x.s)
  phaseMasks : Bool := false
  sourceGates : Bool := false
  lo_values : ∀ (q : Fin x.len) (r : Fin Runs), mem (lo+q.val*Runs+r.val) =
    ∑ i, ∑ j, lowRunNumerator
      ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) phaseMasks sourceGates)
      (selectorLowFullFoldCutoff Mid)
  hi_values : ∀ (q : Fin x.len) (r : Fin Runs), mem (hi+q.val*Runs+r.val) =
    (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator
      ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) phaseMasks sourceGates)
      (selectorLowFullFoldCutoff Mid)
  kept : Kept source mem fr

omit [NeZero x.p] in
theorem oracleLightPhysicalScratchWorkspace_fits {lim : Limits} {fr : ℕ}
    (hsn : x.s ≤ x.n) (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    fr+x.n^3+2*(x.len*Runs)+Nat.size x.s+8 ≤ lim.space := by
  have hLogBound : Nat.log 2 x.n+1 ≤ x.n+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  have hQuartic : x.n^3 ≤ (x.n+1)^4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hSmall : x.n+1 ≤ (x.n+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < x.n+1 by omega) (by decide : 1 ≤ 4)
  have hBitsFit : Nat.size x.s ≤ x.n+1 :=
    ((Nat.size_le_size hsn).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))).trans hLogBound
  have hRange := oracleLightPhysicalResultLayout_words_le x hp hsn hMiddle
  rw [Nat.mul_assoc] at hRange
  have hBulk : x.n^3*(Nat.log 2 x.n+1) ≤ (x.n+1)^4 := calc
    _ ≤ (x.n+1)^3*(x.n+1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hLogBound
    _ = _ := (pow_succ _ _).symm
  omega

/-- Assemble the canonical slabs from a completed low pass and the
subsequent high pass. The high pass only needs to preserve the prefix
below its slab and retain the low pass's initialized cells. -/
theorem oracleLightPhysicalCollapsedSlabs_of_passes
    {lim : Limits} {source lowMem mem : ℕ → ℤ} {fr : ℕ}
    {lowReady ready : Set ℤ} {Region : Type*}
    (plan : PhysicalFullFoldRunPlan Mid Outer Region)
    (hSmall : 3*Mid ≤ Nat.log 2 x.n+1)
    (hLengths : plan.shiftsL.length ≤ 2^Mid ∧ plan.shiftsR.length ≤ 2^Mid)
    (hCoverL : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true)
    (hCoverR : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true)
    (hsn : x.s ≤ x.n) (hCells : fr+28*(x.n+1)^4 ≤ lim.space)
    (hs : 0 < x.s) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (sourceGates : Bool := false) :
    let lo := fr+x.n^3
    let width := x.len*Runs
    let hi := lo+width
    let powers := hi+width
    let factors (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin Runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true sourceGates
    Kept source lowMem fr → Kept lowMem mem hi → lowReady ⊆ ready →
    oracleLightDenseSpan lowReady lo width → oracleLightDenseSpan ready hi width →
    oracleLightDenseSpan ready powers (Nat.size x.s) → Seg mem powers (powList 2 (Nat.size x.s)) →
    (∀ q r, lowMem (lo+q.val*Runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    (∀ q r, mem (hi+q.val*Runs+r.val) =
      (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    ∃ slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mem fr ready Region,
      slabs.lo = lo ∧ slabs.hi = hi ∧ slabs.powers = powers := by
  intro lo width hi powers factors hLowKept hHighKept hLive hLoLive hHiLive hPowLive hPow hLow hHigh
  have hFit := oracleLightPhysicalScratchWorkspace_fits x hp hsn hSmall hCells
  have hPayload : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  have hLen : 0 < x.len := by
    change 0 < ((x.n+x.s-1)/x.s)*(x.n*x.n)
    exact Nat.mul_pos (Nat.div_pos (by omega) hs) (Nat.mul_pos hn hn)
  have hWidth (q : Fin x.len) (r : Fin Runs) : q.val*Runs+r.val < width := by
    calc
      _ < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
      _ ≤ width := Nat.mul_le_mul_right _ q.isLt
  have hRunFit : Runs ≤ width := by
    simpa [width] using Nat.mul_le_mul_right Runs (show 1 ≤ x.len by omega)
  refine ⟨{
    plan := plan, lo := lo, hi := hi, powers := powers
    middle_small := hSmall, left_length := hLengths.1, right_length := hLengths.2
    left_cover := hCoverL, right_cover := hCoverR
    power_words := hPow, space_word := hSpace, count_word := hWord
    powers_fit := by dsimp [powers,hi,lo,width]; omega
    count_fit := by dsimp [lo,width] at *; omega
    runs_fit := by dsimp [width] at *; omega
    lo_fit := by dsimp [lo,width]; omega
    hi_fit := by dsimp [hi,lo,width]; omega
    lo_disjoint := Or.inl (by dsimp [lo]; omega)
    hi_disjoint := Or.inl (by dsimp [hi,lo]; omega)
    powers_disjoint := Or.inl (by dsimp [powers,hi,lo]; omega)
    lo_live := fun j h₀ h₁ => hLive (hLoLive j h₀ h₁)
    hi_live := hHiLive, powers_live := hPowLive
    phaseMasks := true, sourceGates := sourceGates
    lo_values := fun q r => (hHighKept _ (by have := hWidth q r; dsimp [hi]; omega)).trans (hLow q r)
    hi_values := hHigh
    kept := fun z hz => (hHighKept z (by dsimp [hi,lo]; omega)).trans (hLowKept z hz)
  }, rfl, rfl, rfl⟩

/-- Transfer the compiled high slab and its preserved prefix back to
the native memory used by the modular count finalizer. -/
theorem oracleLightPhysicalCollapsedSlabs_of_packedHigh
    {w stack : ℕ} (S : Light.Compiler.Setting w)
    {source : ℕ → ℤ} {fr : ℕ} {lowReady ready : Set ℤ} {Region : Type*}
    (lowState finalState : State) (before after : ℤ → BitVec w)
    (hBefore : Light.Compiler.Framed S.toSizes lowState stack before)
    (hAfter : Light.Compiler.Framed S.toSizes finalState stack after)
    (hLowBound : lowState.Bounded S.lim) (hHighBound : finalState.Bounded S.lim)
    (plan : PhysicalFullFoldRunPlan Mid Outer Region)
    (hSmall : 3*Mid ≤ Nat.log 2 x.n+1)
    (hLengths : plan.shiftsL.length ≤ 2^Mid ∧ plan.shiftsR.length ≤ 2^Mid)
    (hCoverL : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true)
    (hCoverR : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true)
    (hsn : x.s ≤ x.n) (hCells : fr+28*(x.n+1)^4 ≤ S.lim.space)
    (hs : 0 < x.s) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word) (sourceGates : Bool := false) :
    let lo := fr+x.n^3
    let width := x.len*Runs
    let hi := lo+width
    let powers := hi+width
    let factors (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin Runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true sourceGates
    Kept source lowState.mem fr → (∀ z : ℕ, z < hi → after (z : ℤ) = before (z : ℤ)) →
    lowReady ⊆ ready →
    oracleLightDenseSpan lowReady lo width → oracleLightDenseSpan ready hi width →
    oracleLightDenseSpan ready powers (Nat.size x.s) → Seg finalState.mem powers (powList 2 (Nat.size x.s)) →
    (∀ q r, lowState.mem (lo+q.val*Runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    (∀ q r, (after ((hi+q.val*Runs+r.val : ℕ) : ℤ)).toInt =
      (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    ∃ slabs : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source finalState.mem fr ready Region,
      slabs.lo = lo ∧ slabs.hi = hi ∧ slabs.powers = powers := by
  intro lo width hi powers factors hLowKept hKeep hLive hLoLive hHiLive hPowLive hPow hLow hHigh
  have hFit := oracleLightPhysicalScratchWorkspace_fits x hp hsn hSmall hCells
  have hWordRead (z : ℕ) (hz : z < S.lim.space) :
      (after (z : ℤ)).toInt = finalState.mem z := by
    rw [hAfter.rel.mem z hz,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hHighBound.2 z))]
  have hPrefix : Kept lowState.mem finalState.mem hi := by
    intro z hz
    have hZ : z < S.lim.space := by dsimp [hi,lo,width] at *; omega
    rw [← hWordRead z hZ,hKeep z hz,hBefore.rel.mem z hZ,
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hLowBound.2 z))]
  refine oracleLightPhysicalCollapsedSlabs_of_passes x hp hn plan hSmall hLengths hCoverL hCoverR
    hsn hCells hs hSpace hWord sourceGates hLowKept hPrefix hLive hLoLive hHiLive hPowLive hPow hLow ?_
  intro q r
  have hOffset : q.val*Runs+r.val < width := calc
    _ < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
    _ ≤ width := Nat.mul_le_mul_right Runs q.isLt
  have hAddr : hi+q.val*Runs+r.val < S.lim.space := by
    dsimp [hi,lo,width] at *
    omega
  exact (hWordRead _ hAddr).symm.trans (hHigh q r)

/-- Reserve the block-major output immediately above the input prefix.
The published workspace starts beyond that reservation. -/
def oracleLightPhysicalResultScratchSetupBody (pSetup : ℕ) : Stmt :=
  .call pSetup [v 7 +' v 0 *' (v 0 *' v 0),v 0,v 6,v 5] 0

omit [NeZero x.p] in
set_option maxHeartbeats 700000 in
theorem oracleLightPhysicalResultScratchSetup_initialized
    {lim : Limits} {P : Program} {d fr pSetup pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[pSetup]? = some (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite))
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x mem fr) (hn₂ : 2 ≤ x.n) (hpN : x.p ≤ x.n^2)
    (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime x.n x.s x.p+67 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultScratchSetupBody pSetup)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      (∀ i < base, out.mem i = mem i) := by
  intro base width powers desc fields
  have hs := hPre.2.1
  have hsn := hPre.2.2.1
  have hNWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word := by
    have hN : (1 : ℤ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
    push_cast
    exact ((pow_le_pow_left₀ (by positivity) (show (x.n : ℤ) ≤ 2*x.n by omega) 28).trans
      (pow_le_pow_right₀ (by omega) (by decide : 28 ≤ 132))).trans hWord
  obtain ⟨hConstant,_,_,hBitsWord,hMWord,hPowWord⟩ :=
    oracleLightDenseSweepPlanner_wordBounds hp hn₂ hs hsn hpN hNWord
  have hSmallWord : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) (Nat.size_le_size hsn)).trans hBitsWord
  have hFit : desc+8 ≤ lim.space :=
    oracleLightPhysicalScratchWorkspace_fits x hp hsn hMiddle hCells
  obtain ⟨setup,t,final,ht,hSetup,hRet,hSeg,hLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalResultSetupPublish_initialized (d := d+1) (mem := mem) (ready := ready)
      hLog hDelta hCount hBits hPowers hWrite hDepth hSpace (by omega : 0 < x.n) hs hsn hConstant hSmallWord
      hPowWord hMWord hFit
  let initial : State := ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩
  let args : List Expr := [v 7 +' v 0 *' (v 0 *' v 0),v 0,v 6,v 5]
  have hArgs : args.map (·.val initial) = [(base : ℤ),x.n,x.p,x.s] := by
    simp [args,initial,foldedScratchOracleTask,Expr.val,Op.eval,frame,base,Nat.cast_add,pow_succ]
    ring
  have hBaseWord : (base : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show base ≤ lim.space by dsimp [base]; omega)).trans hSpace
  have hNcube : (x.n : ℤ)*(x.n*x.n) ≤ lim.word := by
    have h : ((x.n^3 : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show x.n^3 ≤ base by dsimp [base]; omega)).trans hBaseWord
    simpa [Nat.cast_pow,pow_succ,mul_comm,mul_assoc] using h
  have hNsquare : (x.n : ℤ)*x.n ≤ lim.word := by
    have hN : (1 : ℤ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
    exact (le_mul_of_one_le_left (by positivity) hN).trans hNcube
  have hSafe : ∀ e ∈ args, e.Safe lim initial := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [initial,foldedScratchOracleTask,Expr.Safe,Expr.val,Op.eval,frame]
    have hCast : (fr : ℤ)+x.n*(x.n*x.n) = (base : ℤ) := by
      simp [base,Nat.cast_add,pow_succ]
      ring
    rw [hCast]
    exact ⟨⟨hNsquare,hNcube⟩,by simpa using hBaseWord⟩
  have hRead : ∀ e ∈ args, OracleNativeExpressionReads initial ready e := by
    intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (x := 0)
    (args := args) hSafe hRead hCode (by omega) (by rw [hArgs]; exact hSetup)
  let out : State := ⟨Function.update initial.loc 0 (setup.loc 0),setup.mem⟩
  have hFuel : (args.map Expr.cost).sum = 10 := by decide +kernel
  refine ⟨out,_,final,?_,hCall,?_,hSeg,hLive,hPow,hPowLive,hKeep⟩
  · omega
  · change setup.loc 0 = (desc : ℤ) at hRet
    simpa only [out,Function.update_self] using hRet

omit [NeZero x.p] in
/-- The concrete scratch-ABI setup and high-slab initializer run as a
single producer prefix and return its live workspace descriptor. -/
theorem oracleLightPhysicalScratchSetupZero_fromInput
    {lim : Limits} {P : Program}
    {d fr pSetup pScratch pZero pFill pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hSetup : P[pSetup]? = some (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite))
    (hScratch : P[pScratch]? = some (oracleLightPhysicalResultScratchSetupBody pSetup))
    (hZero : P[pZero]? = some (oracleLightPhysicalWorkspaceZeroHighBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x mem fr) (hn₂ : 2 ≤ x.n) (hpN : x.p ≤ x.n^2)
    (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime x.n x.s x.p+fillTime width+96 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalScratchSetupZeroBody pScratch pZero)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      Kept mem out.mem base := by
  intro base width powers desc fields
  obtain ⟨setup,t,live,ht,hRun,hRet,hDesc,hLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalResultScratchSetup_initialized x hp (d := d+1) (ready := ready)
      hSetup hLog hDelta hCount hBits hPowers hWrite (by omega) hSpace hPre hn₂ hpN hMiddle hWord hCells
  have hFit : desc+8 ≤ lim.space :=
    oracleLightPhysicalScratchWorkspace_fits x hp hPre.2.2.1 hMiddle hCells
  obtain ⟨out,u,final,hu,hTrack,hPtr,hSeg,hReady,hHigh,hHighLive,hPower,hPowerReady,hFrame⟩ :=
    oracleLightPhysicalScratchSetupZero_initialized (base := base) (width := width) (bits := Nat.size x.s)
      (by rfl) hScratch hZero hFill (by omega) hSpace hRun hRet rfl hFit hDesc hLive hPow hPowLive hKeep
  refine ⟨out,u,final,?_,hTrack,hPtr,hSeg,hReady,hHigh,hHighLive,hPower,hPowerReady,hFrame⟩
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OracleLightPhysicalCollapsedSlabs.finish_ends
    {lim : Limits} {P : Program} {entry pRunFinish pSum pNormalize pQuot d fr : ℕ}
    {source mem : ℕ → ℤ} {ready : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mem fr ready Region)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) :
    ∃ out u final, u ≤ oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pRunFinish)
        ⟨frame ((fr : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers),mem⟩
        out u ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  refine oracleLightPhysicalCollapsedCountFinish_ends (x := x) (source := source) (mem := mem)
    (Region := Region) (lim := lim) (P := P) (d := d)
    (entry := entry) (pFinish := pRunFinish) (pSum := pSum) (pNormalize := pNormalize) (pQuot := pQuot)
    (fr := fr) (inputFr := fr) (lo := slabs.lo) (hi := slabs.hi) (powers := slabs.powers) (ready := ready)
    hp hn hPre.1 hPre.2.2.1 he hf hs hNormal hq hDepth
    slabs.power_words slabs.powers_fit slabs.space_word slabs.count_word slabs.count_fit slabs.kept slabs.phaseMasks slabs.sourceGates
    slabs.plan slabs.middle_small slabs.left_length slabs.right_length slabs.left_cover slabs.right_cover
    slabs.runs_fit slabs.lo_fit slabs.hi_fit slabs.lo_disjoint slabs.hi_disjoint slabs.powers_disjoint
    slabs.lo_live slabs.hi_live slabs.powers_live ?_ ?_
  · intro q r
    exact slabs.lo_values q r
  · intro q r
    exact slabs.hi_values q r

/-- Execute the verified physical finalizer directly in the compiled
frame that holds the completed slabs. -/
theorem OracleLightPhysicalCollapsedSlabs.finish_compiled
    {w : ℕ} (S : Light.Compiler.Setting w)
    {entry pRunFinish pSum pNormalize pQuot d fr pos stack tail : ℕ}
    {source mem : ℕ → ℤ} {ready : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source mem fr ready Region)
    (initial : ℤ → BitVec w)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : S.P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : S.P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : S.P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : S.P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : S.P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < S.lim.depth)
    (hStart : Light.Compiler.Start S d (oracleLightTranslatedCountFinishBody pRunFinish)
      ⟨frame ((fr : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers),mem⟩
      pos stack initial) :
    let fuel := oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s)
    let budget := Light.Compiler.stepsPerStep S.disp*fuel
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (final : Set ℤ),
      slack ≤ budget ∧ Light.Compiler.Framed S.toSizes out stack next ∧ out.Bounded S.lim ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem ∧
      (∀ i < x.len, (next ((fr+i : ℕ) : ℤ)).toInt = out.mem (fr+i)) ∧
      EndStatement.exec S.code (tail+budget) pos initial =
        EndStatement.exec S.code (tail+slack)
          (pos+(oracleLightTranslatedCountFinishBody pRunFinish).size S.F) next := by
  intro fuel budget
  obtain ⟨out,cost,final,hCost,hNative,hLive,hPost⟩ :=
    slabs.finish_ends x hp hn hPre he hf hs hNormal hq hDepth
  have hBound := hNative.exec.bounded hStart.bounded
  have hEnds : Ends S.lim S.P d (oracleLightTranslatedCountFinishBody pRunFinish)
      ⟨frame ((fr : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers),mem⟩ fuel
      (fun state => state = out) := ⟨out,cost,hNative.exec,hCost,rfl⟩
  obtain ⟨next,last,slack,hSlack,hLast,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail) S hStart hEnds
  subst last
  refine ⟨next,out,slack,final,hSlack,hFrame,hBound,hLive,hPost,?_,hExec⟩
  intro i hi
  rw [hFrame.rel.mem _ (show fr+i < S.lim.space by have := slabs.count_fit; omega),
    ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 _))]

/-- Enter the compiled finalizer using the published descriptor in the
sweep's caller frame. The call reads only its initialized descriptor words. -/
theorem OracleLightPhysicalCollapsedSlabs.finishFromDescriptor_compiled
    {w : ℕ} (S : Light.Compiler.Setting w)
    {entry pRunFinish pSum pNormalize pQuot d fr desc pos stack tail : ℕ}
    {source : ℕ → ℤ} {ready : Set ℤ} {Region : Type*} {state : State}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source state.mem fr ready Region)
    (initial : ℤ → BitVec w)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : S.P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : S.P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : S.P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : S.P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : S.P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < S.lim.depth)
    (hFr : state.loc 7 = (fr : ℤ)) (hDescPtr : state.loc 8 = (desc : ℤ))
    (hDescFit : desc+8 ≤ S.lim.space)
    (hDesc : Seg state.mem desc (oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers))
    (hDescLive : oracleLightDenseSpan ready desc 8)
    (hStart : Light.Compiler.Start S d (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
      state pos stack initial) :
    let body := Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0
    let fuel := oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) +
      (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum + 2
    let budget := Light.Compiler.stepsPerStep S.disp*fuel
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (final : Set ℤ),
      slack ≤ budget ∧ Light.Compiler.Framed S.toSizes out stack next ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem ∧
      (∀ i < x.len, (next ((fr+i : ℕ) : ℤ)).toInt = out.mem (fr+i)) ∧
      EndStatement.exec S.code (tail+budget) pos initial =
        EndStatement.exec S.code (tail+slack) (pos+body.size S.F) next := by
  intro body fuel budget
  let fields := oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers
  have hLen : fields.length = 8 := by simp [fields,oracleLightPhysicalFinishFields]
  have hArgs : oracleLightPhysicalFinishDescriptorArgs.map (·.val state) = (fr : ℤ)::fields := by
    rw [oracleLightPhysicalFinishDescriptorArgs,List.map_cons,show (v 7).val state = (fr : ℤ) from hFr]
    congr 1
    apply List.ext_getElem
    · simp [hLen]
    · intro j hj hField
      simp only [List.getElem_map,List.getElem_range,Expr.val,Op.eval,hDescPtr]
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hDesc j hField
  have hSafe : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, e.Safe S.lim state := by
    intro e he'
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he'
    rcases he' with rfl | he'
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he'
      have hj := List.mem_range.mp hJ
      have hSpace := slabs.space_word
      simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hDescPtr,abs_le]
      omega
  have hReads : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, OracleNativeExpressionReads state ready e := by
    intro e he'
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he'
    rcases he' with rfl | he'
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he'
      have hj := List.mem_range.mp hJ
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hDescPtr] using
        hDescLive j (by positivity) (by exact_mod_cast hj)
  obtain ⟨out,cost,final,hCost,hNative,hLive,hPost⟩ :=
    slabs.finish_ends x hp hn hPre he hf hs hNormal hq (d := d+1) (by omega)
  let returnState : State := ⟨Function.update state.loc 0 (out.loc 0),out.mem⟩
  have hCall := OracleNativeInitializedExec.call (d := d) (x := 0) (σ := state)
    hSafe hReads he (by omega) (by rwa [hArgs])
  have hBound := hCall.exec.bounded hStart.bounded
  have hEnds : Ends S.lim S.P d body state fuel (fun out' => out' = returnState) :=
    ⟨returnState,_,hCall.exec,(by dsimp [fuel]; omega),rfl⟩
  obtain ⟨next,last,slack,hSlack,hLast,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail) S hStart hEnds
  subst last
  refine ⟨next,returnState,slack,final,hSlack,hFrame,hLive,?_,?_,hExec⟩
  · simpa only [returnState,Function.update_self] using hPost
  · intro i hi
    rw [hFrame.rel.mem _ (show fr+i < S.lim.space by have := slabs.count_fit; omega),
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 _))]

/-- Publish the scratch result address and finalizer descriptor pointer. -/
def oracleLightPhysicalFinishContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2]

theorem oracleLightPhysicalFinishContext_initialized
    {lim : Limits} {P : Program} {d ctx fr desc : ℕ} {mem : ℕ → ℤ} {ready : Set ℤ}
    (hFit : ctx+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDesc : desc ≤ lim.space) :
    ∃ out cost final, cost ≤ 12 ∧
      OracleNativeInitializedExec lim P d oracleLightPhysicalFinishContextBody
        ⟨frame [ctx,fr,desc],mem⟩ out cost ready final ∧
      Seg out.mem ctx [fr,desc] ∧ oracleLightDenseSpan final ctx 2 ∧
      SameOutside mem out.mem ctx 2 := by
  have hEnds := selectorArenaEmit_ends (P := P) (d := d) [ctx,fr,desc] (v 0) ctx 0
    [v 1,v 2] [fr,desc] mem rfl (by simpa using hFit) hSpace (by intro; light_side)
    (by
      intro i hi μ
      have hi' : i < 2 := hi
      rcases i with _ | _ | i
      · light_side
      · light_side
      · omega)
  obtain ⟨out,cost,hExec,hCost,hSeg,hOutside⟩ := hEnds
  obtain ⟨final,hTrack,hLive⟩ := oracleLightStoreRegisterList_initialized
    (r := ready) (offset := 0) [1,2] hExec
  exact ⟨out,cost,final,by simpa [selectorArenaEmitTime,Expr.cost] using hCost,
    hTrack,hSeg,by simpa [oracleLightDenseSpan,OracleWalshInitializedRange,frame] using hLive,hOutside⟩

/-- Publish the scaled finalizer descriptor and its continuation
context before the high sweep. Slot 15 returns the first free word
after the tile table and its sentinel. -/
def oracleLightPhysicalFinishSetupBody (pScale pContext contextReg : ℕ) : Stmt :=
  .call pScale [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 12 ;;
  .call pContext [v 8,v 9,v 0] 13 ;;
  .store (v 10 +' k 11 *' v 11) (v 8) ;;
  .set 15 (v 10 +' k 11 *' v 11 +' k 1) ;;
  .set contextReg (v 8)

theorem oracleLightPhysicalFinishSetup_initialized
    {lim : Limits} {P : Program} {d pScale pPower pWrite pContext contextReg : ℕ}
    {desc len lo hi dim powers bits lcm ctx fr base total : ℕ} {mem : ℕ → ℤ} {ready : Set ℤ}
    (hScale : P[pScale]? = some (oracleLightPhysicalDescriptorFromScaleBody pPower pWrite))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hContext : P[pContext]? = some oracleLightPhysicalFinishContextBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescFit : desc+8 ≤ lim.space) (hCtxFit : ctx+2 ≤ lim.space)
    (hContextReg : contextReg ≠ 15) (hBase : 81 ≤ base) (hCursorFit : base+11*total < lim.space)
    (hDescCursor : Outside desc 8 (base+11*total))
    (hCtxCursor : Outside ctx 2 (base+11*total))
    (hApart : Apart desc 8 ctx 2) (hFr : fr ≤ lim.space)
    (hFour : (4 : ℤ) ≤ lim.word) (hLcm : 0 < lcm) (hDivisor : ((4^dim*lcm : ℕ) : ℤ) ≤ lim.word) :
    let fields : List ℤ := [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm]
    (∀ w ∈ fields, |w| ≤ lim.word) →
    ∃ out cost final, cost ≤ selectorPositivePowerTime dim+108 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalFinishSetupBody pScale pContext contextReg)
        ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm,ctx,fr,base,total],mem⟩ out cost ready final ∧
      out.loc contextReg = (ctx : ℤ) ∧ out.loc 15 = ((base+11*total+1 : ℕ) : ℤ) ∧
      Seg out.mem desc fields ∧ Seg out.mem ctx [fr,desc] ∧
      out.mem (base+11*total) = (ctx : ℤ) ∧ ((base+11*total : ℕ) : ℤ) ∈ final ∧
      oracleLightDenseSpan final desc 8 ∧ oracleLightDenseSpan final ctx 2 ∧
      ∀ z, Outside desc 8 z → Outside ctx 2 z → z ≠ base+11*total → out.mem z = mem z := by
  intro fields hFields
  obtain ⟨written,u,live,hU,hNative,_,hFieldsWritten,hOutside,hDescLive⟩ :=
    oracleLightPhysicalDescriptorFromScale_initialized (d := d+1) (mem := mem) (ready := ready)
      hPower hWrite (by omega) hSpace hDescFit hFour hLcm hDivisor hFields
  let start : State := ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm,ctx,fr,base,total],mem⟩
  have hFirst := OracleNativeInitializedExec.call (lim := lim) (d := d) (r := ready) (σ := start) (x := 12)
    (args := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7])
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hScale (by omega)
    (by simpa [start,Expr.val,frame] using hNative)
  let mid : State := ⟨Function.update start.loc 12 (written.loc 0),written.mem⟩
  obtain ⟨published,vCost,final,hV,hContextNative,hCtx,hCtxLive,hCtxOutside⟩ :=
    oracleLightPhysicalFinishContext_initialized (d := d+1) (mem := written.mem) (ready := live)
      (ctx := ctx) (fr := fr) (desc := desc)
      hCtxFit hSpace hFr (show desc ≤ lim.space by omega)
  have hSecond := OracleNativeInitializedExec.call (lim := lim) (d := d) (r := live) (σ := mid) (x := 13)
    (args := [v 8,v 9,v 0]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hContext (by omega) (by simpa [mid,start,Expr.val,frame] using hContextNative)
  let last : State := ⟨Function.update mid.loc 13 (published.loc 0),published.mem⟩
  let target : Expr := v 10 +' k 11 *' v 11
  let cursor := base+11*total
  have hAddr : target.val last = (cursor : ℤ) := by
    simp [target,last,mid,start,Expr.val,Op.eval,frame,cursor,Nat.cast_add,Nat.cast_mul]
  have hSafe : target.Safe lim last := by
    simp [target,last,mid,start,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    push_cast at hCursorFit
    omega
  have hPos : lim.Addr (target.val last) := by
    rw [hAddr]
    exact ⟨by positivity,by exact_mod_cast hCursorFit⟩
  have hTargetRead : OracleNativeExpressionReads last final target := by
    simp [target,OracleNativeExpressionReads]
  have hStore := OracleNativeInitializedExec.store (lim := lim) (P := P) (d := d)
    (σ := last) (a := target) (e := v 8) hSafe trivial hPos hTargetRead trivial
  have hContextVal : (v 8).val last = (ctx : ℤ) := by simp [last,mid,start,Expr.val,frame]
  let stored : State := ⟨last.loc,Function.update published.mem cursor ctx⟩
  let initialized := insert ((cursor : ℕ) : ℤ) final
  have hStore' : OracleNativeInitializedExec lim P d (.store target (v 8)) last stored
      (target.cost+(v 8).cost+1) final initialized := by
    simpa only [hAddr,hContextVal,last,stored,initialized,Int.toNat_natCast] using hStore
  let endExpr := v 10 +' k 11 *' v 11 +' k 1
  have hEndVal : endExpr.val stored = ((cursor+1 : ℕ) : ℤ) := by
    simp [endExpr,stored,last,mid,start,Expr.val,Op.eval,frame,cursor,Nat.cast_add,Nat.cast_mul]
  have hEndSafe : endExpr.Safe lim stored := by
    simp [endExpr,stored,last,mid,start,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    push_cast at hCursorFit
    omega
  have hEndReads : OracleNativeExpressionReads stored initialized endExpr := by
    simp [endExpr,OracleNativeExpressionReads]
  have hEnd := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d)
    (r := initialized) (x := 15) (σ := stored) (e := endExpr) hEndSafe hEndReads
  let reserved : State := ⟨Function.update stored.loc 15 (endExpr.val stored),stored.mem⟩
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := initialized)
    (x := contextReg) (σ := reserved) (e := v 8) trivial trivial
  let out : State := ⟨Function.update reserved.loc contextReg ((v 8).val reserved),reserved.mem⟩
  have hStoreCost : target.cost+(v 8).cost+1 = 7 := by decide
  have hEndCost : endExpr.cost+1 = 8 := by decide
  refine ⟨out,_,initialized,?_,.seq hFirst (.seq hSecond (.seq hStore' (.seq hEnd hSet))),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 8+2+u+(3+2+vCost+(target.cost+(v 8).cost+1+(endExpr.cost+1+2))) ≤ _
    omega
  · simpa [out,reserved,stored,Expr.val] using hContextVal
  · change Function.update reserved.loc contextReg ((v 8).val reserved) 15 = _
    rw [Function.update_of_ne hContextReg.symm]
    exact hEndVal
  · intro i hi
    have hi8 : i < 8 := by simpa [fields] using hi
    have hNe : desc+i ≠ cursor := by unfold Outside at hDescCursor; omega
    rw [show out.mem (desc+i) = Function.update published.mem cursor ctx (desc+i) from rfl,
      Function.update_of_ne hNe]
    exact (hCtxOutside _ (by rcases hApart with h | h <;> unfold Outside <;> omega)).trans
      (hFieldsWritten i hi)
  · intro i hi
    have hi2 : i < 2 := hi
    have hNe : ctx+i ≠ cursor := by unfold Outside at hCtxCursor; omega
    rw [show out.mem (ctx+i) = Function.update published.mem cursor ctx (ctx+i) from rfl,
      Function.update_of_ne hNe]
    exact hCtx i hi
  · simp [out,reserved,stored,cursor]
  · exact Set.mem_insert _ _
  · intro i h0 hi
    exact Set.mem_insert_of_mem _ (hContextNative.keeps (hDescLive i h0 hi))
  · intro i h0 hi
    exact Set.mem_insert_of_mem _ (hCtxLive i h0 hi)
  · intro z hd hc hz
    rw [show out.mem z = Function.update published.mem cursor ctx z from rfl,
      Function.update_of_ne hz]
    exact (hCtxOutside z hc).trans (hOutside z hd)

/-- Reload the output address and the published descriptor pointer
from the two-word continuation context. -/
def oracleLightPhysicalFinishFrameBody (contextReg : ℕ) : Stmt :=
  .set 7 (M (v contextReg)) ;; .set 8 (M (v contextReg +' k 1))

theorem oracleLightPhysicalFinishFrame_ends
    {lim : Limits} {P : Program} {d contextReg ctx fr desc : ℕ} {state : State}
    (hReg : contextReg ≠ 7) (hContext : state.loc contextReg = (ctx : ℤ))
    (hFit : ctx+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : state.mem ctx = (fr : ℤ)) (hDesc : state.mem (ctx+1) = (desc : ℤ)) :
    Ends lim P d (oracleLightPhysicalFinishFrameBody contextReg) state 10
      (fun out => out.mem = state.mem ∧ out.loc 7 = (fr : ℤ) ∧ out.loc 8 = (desc : ℤ)) := by
  unfold oracleLightPhysicalFinishFrameBody
  have hReadFr : (M (v contextReg)).val state = (fr : ℤ) := by simp [Expr.val,hContext,hFr]
  have hSafeFr : (M (v contextReg)).Safe lim state := by
    simp [Expr.Safe,Expr.val,hContext,Limits.Addr]
    omega
  let middle : State := ⟨Function.update state.loc 7 (fr : ℤ),state.mem⟩
  let out : State := ⟨Function.update middle.loc 8 (desc : ℤ),state.mem⟩
  have hContext' : middle.loc contextReg = (ctx : ℤ) := by
    simpa only [middle,Function.update_of_ne hReg] using hContext
  have hSafeDesc : (M (v contextReg +' k 1)).Safe lim middle := by
    simp [Expr.Safe,Expr.val,Op.eval,hContext',Limits.Addr,abs_le]
    omega
  have hReadDesc : (M (v contextReg +' k 1)).val middle = (desc : ℤ) := by
    simp only [Expr.val,Op.eval,hContext',← Nat.cast_add,Int.toNat_natCast]
    exact hDesc
  have hSetFr : Exec lim P d (.set 7 (M (v contextReg))) state middle 3 := by
    simpa only [middle,hReadFr,Expr.cost] using (Exec.set (P := P) (d := d) (x := 7) hSafeFr)
  have hSetDesc : Exec lim P d (.set 8 (M (v contextReg +' k 1))) middle out 5 := by
    simpa only [out,hReadDesc,middle,Expr.cost] using (Exec.set (P := P) (d := d) (x := 8) hSafeDesc)
  exact ⟨out,8,.seq hSetFr hSetDesc,by decide,by simp [out,middle]⟩

/-- The packed dispatcher ends with its cursor one descriptor past
the final tile. Read the continuation pointer stored at that address. -/
def oracleLightPhysicalFinishFrameFromCursorBody (contextReg : ℕ) : Stmt :=
  .set contextReg (M (M (k 77))) ;; oracleLightPhysicalFinishFrameBody contextReg

theorem oracleLightPhysicalFinishFrameFromCursor_ends
    {lim : Limits} {P : Program} {d contextReg cursor ctx fr desc : ℕ} {state : State}
    (hReg : contextReg ≠ 7) (hControlFit : 77 < lim.space) (hCursorFit : cursor < lim.space)
    (hCursor : state.mem 77 = (cursor : ℤ)) (hContext : state.mem cursor = (ctx : ℤ))
    (hFit : ctx+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : state.mem ctx = (fr : ℤ)) (hDesc : state.mem (ctx+1) = (desc : ℤ)) :
    Ends lim P d (oracleLightPhysicalFinishFrameFromCursorBody contextReg) state 14
      (fun out => out.mem = state.mem ∧ out.loc 7 = (fr : ℤ) ∧ out.loc 8 = (desc : ℤ)) := by
  let mid : State := ⟨Function.update state.loc contextReg ctx,state.mem⟩
  have hSafe : (M (M (k 77))).Safe lim state := by
    simp [Expr.Safe,Expr.val,Limits.Addr,hCursor,abs_le]
    omega
  have hValue : (M (M (k 77))).val state = (ctx : ℤ) := by
    simpa [Expr.val,hCursor] using hContext
  have hSet : Exec lim P d (.set contextReg (M (M (k 77)))) state mid 4 := by
    simpa only [mid,hValue,Expr.cost] using (Exec.set (P := P) (d := d) (x := contextReg) hSafe)
  obtain ⟨out,cost,hRun,hCost,hMemory,hLocFr,hLocDesc⟩ :=
    oracleLightPhysicalFinishFrame_ends (P := P) (d := d) (state := mid)
      hReg (by simp [mid]) hFit hSpace hFr hDesc
  exact ⟨out,4+cost,.seq hSet hRun,by omega,hMemory,hLocFr,hLocDesc⟩

/-- Finalize immediately after a compiled high sweep that preserves the
descriptor published by workspace setup. -/
theorem oracleLightPhysicalPackedHigh_finishCompiled
    {w stack d pos tail contextReg cursor ctx desc entry pRunFinish pSum pNormalize pQuot : ℕ} (S : Light.Compiler.Setting w)
    {source : ℕ → ℤ} {fr : ℕ} {lowReady ready : Set ℤ} {Region : Type*}
    (lowState finalState : State) (before after : ℤ → BitVec w)
    (hBefore : Light.Compiler.Framed S.toSizes lowState stack before)
    (hAfter : Light.Compiler.Framed S.toSizes finalState stack after)
    (hLowBound : lowState.Bounded S.lim) (hHighBound : finalState.Bounded S.lim)
    (plan : PhysicalFullFoldRunPlan Mid Outer Region)
    (hSmall : 3*Mid ≤ Nat.log 2 x.n+1)
    (hLengths : plan.shiftsL.length ≤ 2^Mid ∧ plan.shiftsR.length ≤ 2^Mid)
    (hCoverL : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true)
    (hCoverR : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true)
    (hsn : x.s ≤ x.n) (hCells : fr+28*(x.n+1)^4 ≤ S.lim.space)
    (hs : 0 < x.s) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word) (sourceGates : Bool := false)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : S.P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : S.P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hSum : S.P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : S.P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : S.P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < S.lim.depth)
    (hReg : contextReg ≠ 7) (hControlFit : 77 < S.lim.space) (hCursorFit : cursor < S.lim.space)
    (hCursor : finalState.mem 77 = (cursor : ℤ)) (hContextWord : lowState.mem cursor = (ctx : ℤ))
    (hContextFit : ctx+2 ≤ S.lim.space)
    (hFrWord : lowState.mem ctx = (fr : ℤ)) (hDescWord : lowState.mem (ctx+1) = (desc : ℤ))
    (hDescFit : desc+8 ≤ S.lim.space)
    (hStart : Light.Compiler.Start S d (oracleLightPhysicalFinishFrameFromCursorBody contextReg)
      finalState pos stack after)
    (hFinishCode : ThreeSumApsp.WordRam.CodeAt S.code (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F)
      (Light.Compiler.compileStmt S.toCodeLayout (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
        (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F)))
    (hFinishBelow : pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F+
      (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).size S.F ≤ S.disp)
    (hFinishWidth : (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).width ≤ S.F) :
    let lo := fr+x.n^3
    let width := x.len*Runs
    let hi := lo+width
    let powers := hi+width
    let factors (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin Runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true sourceGates
    Kept source lowState.mem fr → (∀ z : ℕ, z < hi → after (z : ℤ) = before (z : ℤ)) →
    (∀ i < 8, after ((desc+i : ℕ) : ℤ) = before ((desc+i : ℕ) : ℤ)) →
    after (cursor : ℤ) = before (cursor : ℤ) →
    (∀ i < 2, after ((ctx+i : ℕ) : ℤ) = before ((ctx+i : ℕ) : ℤ)) →
    (∀ i < Nat.size x.s, after ((powers+i : ℕ) : ℤ) = before ((powers+i : ℕ) : ℤ)) →
    Seg lowState.mem desc (oracleLightPhysicalFinishFields x hp lo hi powers) →
    oracleLightDenseSpan lowReady desc 8 →
    lowReady ⊆ ready →
    oracleLightDenseSpan lowReady lo width → oracleLightDenseSpan ready hi width →
    oracleLightDenseSpan lowReady powers (Nat.size x.s) → Seg lowState.mem powers (powList 2 (Nat.size x.s)) →
    (∀ q r, lowState.mem (lo+q.val*Runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    (∀ q r, (after ((hi+q.val*Runs+r.val : ℕ) : ℤ)).toInt =
      (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    let body := Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0
    let frameBudget := Light.Compiler.stepsPerStep S.disp*14
    let budget := Light.Compiler.stepsPerStep S.disp*
      (oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) +
        (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum + 2)
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (final : Set ℤ),
      slack ≤ frameBudget+budget ∧ Light.Compiler.Framed S.toSizes out stack next ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem ∧
      (∀ i < x.len, (next ((fr+i : ℕ) : ℤ)).toInt = out.mem (fr+i)) ∧
      EndStatement.exec S.code (tail+frameBudget+budget) pos after =
        EndStatement.exec S.code (tail+slack) (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F+body.size S.F) next := by
  intro lo width hi powers factors hLowKept hKeep hDescKeep hCursorKeep hContextKeep hPowersKeep hDesc hDescLive
    hLive hLoLive hHiLive hPowLive hPow hLow hHigh body frameBudget budget
  have hTransfer (z : ℕ) (hz : z < S.lim.space) (hKeepWord : after (z : ℤ) = before (z : ℤ)) :
      finalState.mem z = lowState.mem z := by
    have hMem := congrArg BitVec.toInt hKeepWord
    rw [hAfter.rel.mem _ hz,hBefore.rel.mem _ hz,
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hHighBound.2 _)),
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hLowBound.2 _))] at hMem
    exact hMem
  have hFit := oracleLightPhysicalScratchWorkspace_fits x hp hsn hSmall hCells
  have hPowersFinal : Seg finalState.mem powers (powList 2 (Nat.size x.s)) := by
    intro i hi'
    have hBits : i < Nat.size x.s := by simpa using hi'
    have hAddr : powers+i < S.lim.space := by dsimp [powers,hi,lo,width] at *; omega
    exact (hTransfer _ hAddr (hPowersKeep i hBits)).trans (hPow i hi')
  have hFrFinal : finalState.mem ctx = (fr : ℤ) :=
    (hTransfer _ (by omega) (by simpa using hContextKeep 0 (by decide))).trans hFrWord
  have hDescWordFinal : finalState.mem (ctx+1) = (desc : ℤ) :=
    (hTransfer _ (by omega) (hContextKeep 1 (by decide))).trans hDescWord
  obtain ⟨slabs,hLo,hHi,hPowers⟩ := oracleLightPhysicalCollapsedSlabs_of_packedHigh
    x hp hn S lowState finalState before after hBefore hAfter hLowBound hHighBound plan hSmall
    hLengths hCoverL hCoverR hsn hCells hs hSpace hWord sourceGates hLowKept hKeep hLive
    hLoLive hHiLive (fun i h0 hi' => hLive (hPowLive i h0 hi')) hPowersFinal hLow hHigh
  have hDescFinal : Seg finalState.mem desc
      (oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers) := by
    rw [hLo,hHi,hPowers]
    intro i hi'
    have hLen : (oracleLightPhysicalFinishFields x hp lo hi powers).length = 8 := rfl
    have hi8 : i < 8 := hLen ▸ hi'
    exact (hTransfer _ (by omega) (hDescKeep i hi8)).trans (hDesc i hi')
  have hContextFinal := (hTransfer cursor hCursorFit hCursorKeep).trans hContextWord
  obtain ⟨relay,cost,hRelay,hCost,hMemory,hFrSlot,hDescSlot⟩ :=
    oracleLightPhysicalFinishFrameFromCursor_ends (P := S.P) (d := d)
      hReg hControlFit hCursorFit hCursor hContextFinal hContextFit hSpace hFrFinal hDescWordFinal
  have hBound := hRelay.bounded hHighBound
  obtain ⟨entryMem,state,slack,hSlack,hState,hFrame,hRelayExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail+budget) S hStart
      (show Ends S.lim S.P d (oracleLightPhysicalFinishFrameFromCursorBody contextReg) finalState 14
        (fun s => s = relay) from ⟨relay,cost,hRelay,hCost,rfl⟩)
  subst state
  let entryState : State := ⟨relay.loc,finalState.mem⟩
  have hState : relay = entryState := by
    obtain ⟨loc,mem⟩ := relay
    simp only [entryState,State.mk.injEq,true_and]
    exact hMemory
  have hFinishStart : Light.Compiler.Start S d (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
      entryState (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F) stack entryMem :=
    ⟨hState ▸ hFrame,hFinishCode,hFinishBelow,hFinishWidth,hState ▸ hBound,hStart.room⟩
  obtain ⟨next,out,leftover,final,hLeftover,hFinalFrame,hResult,hPost,hWords,hExec⟩ :=
    slabs.finishFromDescriptor_compiled x hp hn S (tail := tail+slack) (state := entryState) entryMem
      hPre he hf hSum hNormal hq hDepth hFrSlot hDescSlot hDescFit hDescFinal
      (fun i h0 hi' => hLive (hDescLive i h0 hi')) hFinishStart
  refine ⟨next,out,slack+leftover,final,Nat.add_le_add hSlack hLeftover,
    hFinalFrame,hResult,hPost,hWords,?_⟩
  dsimp only [frameBudget,budget,body] at *
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRelayExec.trans (by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hExec)

/-- Run the packed high ordinals and the modular count finalizer under
one combined budget, preserving the workspace prepared before the sweep. -/
theorem oracleLightPhysicalOrdinalSweep_finishCompiled
    {w stack d pos tail contextReg base total ctx desc entry pRunFinish pSum pNormalize pQuot : ℕ} (S : Light.Compiler.Setting w)
    {source : ℕ → ℤ} {fr : ℕ} {lowReady ready : Set ℤ} {Region : Type*}
    (lowState : State) (before : ℤ → BitVec w)
    (sweepPos sweepBudget : ℕ → ℕ) (value : ℕ → ℤ → ℤ)
    (Ready : ℕ → (ℤ → BitVec w) → Prop) (hInitial : Ready 0 before)
    (hBefore : Light.Compiler.Framed S.toSizes lowState stack before)
    (hLowBound : lowState.Bounded S.lim) (hw : 0 < w)
    (hSigned : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (plan : PhysicalFullFoldRunPlan Mid Outer Region)
    {I : Type} [Fintype I] [DecidableEq I] (position : (Fin (Mid+Outer) ⊕ Fin (Mid+Outer)) ≃ I)
    (hSmall : 3*Mid ≤ Nat.log 2 x.n+1)
    (hLengths : plan.shiftsL.length ≤ 2^Mid ∧ plan.shiftsR.length ≤ 2^Mid)
    (hCoverL : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true)
    (hCoverR : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true)
    (hsn : x.s ≤ x.n) (hCells : fr+28*(x.n+1)^4 ≤ S.lim.space)
    (hs : 0 < x.s) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : S.P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : S.P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hSum : S.P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : S.P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : S.P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < S.lim.depth)
    (hReg : contextReg ≠ 7) (hControlFit : 77 < S.lim.space) (hCursorFit : base+11*total < S.lim.space)
    (hContextWord : lowState.mem (base+11*total) = (ctx : ℤ))
    (hContextFit : ctx+2 ≤ S.lim.space)
    (hFrWord : lowState.mem ctx = (fr : ℤ)) (hDescWord : lowState.mem (ctx+1) = (desc : ℤ))
    (hDescFit : desc+8 ≤ S.lim.space)
    (hRelayCode : ThreeSumApsp.WordRam.CodeAt S.code pos
      (Light.Compiler.compileStmt S.toCodeLayout (oracleLightPhysicalFinishFrameFromCursorBody contextReg) pos))
    (hRelayBelow : pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F ≤ S.disp)
    (hRelayWidth : (oracleLightPhysicalFinishFrameFromCursorBody contextReg).width ≤ S.F)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hFinishCode : ThreeSumApsp.WordRam.CodeAt S.code (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F)
      (Light.Compiler.compileStmt S.toCodeLayout (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
        (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F)))
    (hFinishBelow : pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F+
      (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).size S.F ≤ S.disp)
    (hFinishWidth : (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).width ≤ S.F) :
    let cursor := base+11*total
    let lo := fr+x.n^3
    let width := x.len*Runs
    let hi := lo+width
    let powers := hi+width
    let factors (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin Runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true true
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let addr (q : Fin x.len) (r : Fin Runs) : ℤ := (hi+q.val*Runs+r.val : ℕ)
    let observe (q : Fin x.len) (r : Fin Runs) (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true true
    let preserved : Set ℤ := {a | ∃ z : ℕ, a = (z : ℤ) ∧
      (z < hi ∨ (desc ≤ z ∧ z < desc+8) ∨ (ctx ≤ z ∧ z < ctx+2) ∨
        (powers ≤ z ∧ z < powers+Nat.size x.s) ∨ z = cursor)}
    sweepPos pairs = pos →
    (∀ after, Ready pairs after → ∃ finalState : State,
      Light.Compiler.Framed S.toSizes finalState stack after ∧ finalState.Bounded S.lim ∧
      SelectorTileBatchDispatchCursor after (base : ℤ) total total) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) q r,
      value (finProdFinEquiv p).val (addr q r) = observe q r p) →
    (∀ q r, before (addr q r) = 0) →
    (∀ (b : ℕ) (hb : b < pairs) (remain : ℕ) (mem : ℤ → BitVec w), Ready b mem →
      (∀ (q : Fin x.len) (r : Fin Runs), mem ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ selectorHighShiftPrefix
          (left := plan.shiftsL.length) (right := plan.shiftsR.length) (Nat.le_of_lt hb), observe q r p)) →
      ∃ (next : ℤ → BitVec w) (slack : ℕ), slack ≤ sweepBudget b ∧ Ready (b+1) next ∧
        (∀ z ∈ preserved, next z = mem z) ∧
        EndStatement.exec S.code (remain+sweepBudget b) (sweepPos b) mem =
          EndStatement.exec S.code (remain+slack) (sweepPos (b+1)) next ∧
        ∀ (q : Fin x.len) (r : Fin Runs), next (addr q r) =
          BitVec.ofInt w (∑ p ∈ insert (finProdFinEquiv.symm (⟨b,hb⟩ : Fin pairs))
            (selectorHighShiftPrefix (Nat.le_of_lt hb)), observe q r p)) →
    Kept source lowState.mem fr →
    Seg lowState.mem desc (oracleLightPhysicalFinishFields x hp lo hi powers) →
    oracleLightDenseSpan lowReady desc 8 →
    lowReady ⊆ ready →
    oracleLightDenseSpan lowReady lo width → oracleLightDenseSpan ready hi width →
    oracleLightDenseSpan lowReady powers (Nat.size x.s) → Seg lowState.mem powers (powList 2 (Nat.size x.s)) →
    (∀ q r, lowState.mem (lo+q.val*Runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    let body := Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0
    let frameBudget := Light.Compiler.stepsPerStep S.disp*14
    let budget := Light.Compiler.stepsPerStep S.disp*
      (oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) +
        (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum + 2)
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (final : Set ℤ),
      slack ≤ (∑ b ∈ Finset.range pairs, sweepBudget b)+frameBudget+budget ∧ Light.Compiler.Framed S.toSizes out stack next ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem ∧
      (∀ i < x.len, (next ((fr+i : ℕ) : ℤ)).toInt = out.mem (fr+i)) ∧
      EndStatement.exec S.code (tail+(∑ b ∈ Finset.range pairs, sweepBudget b)+frameBudget+budget) (sweepPos 0) before =
        EndStatement.exec S.code (tail+slack) (pos+(oracleLightPhysicalFinishFrameFromCursorBody contextReg).size S.F+body.size S.F) next := by
  intro cursor lo width hi powers factors pairs addr observe preserved hPos hFinal hValue hZero hPass
    hLowKept hDesc hDescLive hLive hLoLive hHiLive hPowLive hPow hLow body frameBudget budget
  obtain ⟨after,slack,hSlack,hReady,hKeep,hSweep,hHigh⟩ :=
    oracleLightPhysicalHighSlab_ordinalSweep hp hn hPre.1 hsn hw hSigned plan position hi
      (tail+frameBudget+budget) S.code sweepPos sweepBudget preserved value Ready before hInitial
      hSmall hLengths.1 hLengths.2 hCoverL hCoverR hValue hZero hPass
  obtain ⟨state,hFrame,hBound,hCursor⟩ := hFinal after hReady
  have hCursorWord : state.mem 77 = (cursor : ℤ) := by
    have hWordEq : after (77 : ℤ) = BitVec.ofInt w cursor := by
      simpa only [cursor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hCursor.cursor
    have hCursorBound : |(cursor : ℤ)| ≤ S.lim.word := by
      rw [abs_of_nonneg (by positivity)]
      dsimp only [cursor]
      omega
    have hEq := congrArg BitVec.toInt ((hFrame.rel.mem 77 hControlFit).symm.trans hWordEq)
    rw [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 77)),
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hCursorBound)] at hEq
    exact hEq
  have hStart : Light.Compiler.Start S d (oracleLightPhysicalFinishFrameFromCursorBody contextReg)
      state pos stack after :=
    ⟨hFrame,hRelayCode,hRelayBelow,hRelayWidth,hBound,hRoom⟩
  obtain ⟨next,out,leftover,final,hLeftover,hOutFrame,hResult,hPost,hWords,hExec⟩ :=
    oracleLightPhysicalPackedHigh_finishCompiled x hp hn S (tail := tail+slack)
      lowState state before after hBefore hFrame hLowBound hBound plan hSmall hLengths hCoverL hCoverR
      hsn hCells hs hSpace hWord true hPre he hf hSum hNormal hq hDepth
      hReg hControlFit hCursorFit hCursorWord hContextWord hContextFit hFrWord hDescWord hDescFit hStart hFinishCode hFinishBelow hFinishWidth
      hLowKept
      (fun z hz => hKeep _ ⟨z,rfl,Or.inl hz⟩)
      (fun i hi => hKeep _ ⟨desc+i,rfl,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩)
      (hKeep _ ⟨cursor,rfl,Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
      (fun i hi => hKeep _ ⟨ctx+i,rfl,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩)
      (fun i hi => hKeep _ ⟨powers+i,rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))⟩)
      hDesc hDescLive hLive hLoLive hHiLive hPowLive hPow hLow hHigh
  refine ⟨next,out,slack+leftover,final,?_,hOutFrame,hResult,hPost,hWords,?_⟩
  · have hFinishFuel : leftover ≤ frameBudget+budget := hLeftover
    simpa only [Nat.add_assoc] using Nat.add_le_add hSlack hFinishFuel
  · rw [hPos] at hSweep
    dsimp only [frameBudget,budget,body] at *
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hSweep.trans (by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hExec)

/-- The result of a linked native producer, including the descriptor
read by the entry and the proof data for its two output slabs. -/
def OracleLightPhysicalCollapsedProducesFrom (lim : Limits) (P : Program)
    (d fr buildFuel : ℕ) (buildBody : Stmt) (source : ℕ → ℤ)
    (ready : Set ℤ) (Region : Type*) (args : List ℤ) (input : ℕ → ℤ) : Prop :=
  ∃ (afterBuild : State) (t desc : ℕ) (live : Set ℤ)
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source afterBuild.mem fr live Region),
    t ≤ buildFuel ∧
    OracleNativeInitializedExec lim P d buildBody
      ⟨frame args,input⟩ afterBuild t ready live ∧
    afterBuild.loc 0 = (desc : ℤ) ∧ desc+8 ≤ lim.space ∧
    Seg afterBuild.mem desc (oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers) ∧
    oracleLightDenseSpan live desc 8

def OracleLightPhysicalCollapsedProduces (lim : Limits) (P : Program)
    (d fr buildFuel : ℕ) (buildBody : Stmt) (source : ℕ → ℤ)
    (ready : Set ℤ) (Region : Type*) : Prop :=
  OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr buildFuel buildBody source ready Region
    (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) source

def oracleLightPhysicalWorkspaceStageArgs : List Expr :=
  (List.range 9).map v ++ [M (v 8),M (v 8 +' k 1),M (v 8 +' k 2),M (v 8 +' k 4)]

/-- The slab producer receives the original oracle arguments followed
by the descriptor pointer, low and high bases, powers, and scratch cursor. -/
def oracleLightPhysicalWorkspaceProducerBody (pPrefix pSlabs : ℕ) : Stmt :=
  .call pPrefix ((List.range 8).map v) 8 ;;
  .call pSlabs oracleLightPhysicalWorkspaceStageArgs 0

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalWorkspaceProducer_fromPrefix
    {lim : Limits} {P : Program}
    {d fr pPrefix pSlabs pScratch pZero prefixFuel slabFuel : ℕ}
    {source : ℕ → ℤ} {ready : Set ℤ} {Region : Type*} {slabBody : Stmt}
    (hPrefixCode : P[pPrefix]? = some (oracleLightPhysicalScratchSetupZeroBody pScratch pZero))
    (hSlabCode : P[pSlabs]? = some slabBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let original := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    let args : List ℤ := original ++ [(desc : ℤ),base,base+width,powers,desc+8]
    desc+8 ≤ lim.space →
    (∃ out t final, t ≤ prefixFuel ∧
      OracleNativeInitializedExec lim P (d+1) (oracleLightPhysicalScratchSetupZeroBody pScratch pZero)
        ⟨frame original,source⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      Kept source out.mem base) →
    (∀ mem final, Seg mem desc fields → oracleLightDenseSpan final desc 8 →
      Seg mem (base+width) (List.replicate width 0) → oracleLightDenseSpan final (base+width : ℕ) width →
      Seg mem powers (powList 2 (Nat.size x.s)) → oracleLightDenseSpan final powers (Nat.size x.s) →
      Kept source mem base →
      OracleLightPhysicalCollapsedProducesFrom x hp hn lim P (d+1) fr slabFuel slabBody source final Region args mem) →
    OracleLightPhysicalCollapsedProduces x hp hn lim P d fr (prefixFuel+slabFuel+35)
      (oracleLightPhysicalWorkspaceProducerBody pPrefix pSlabs) source ready Region := by
  intro original base width powers desc fields args hFit hPrefix hSlabs
  obtain ⟨prepared,t,live,ht,hRun,hPtr,hSeg,hSpan,hHigh,hHighLive,hPower,hPowerLive,hKeep⟩ := hPrefix
  obtain ⟨written,u,finishDesc,final,slabs,hu,hBuild,hRet,hEnd,hFields,hLive⟩ :=
    hSlabs prepared.mem live hSeg hSpan hHigh hHighLive hPower hPowerLive hKeep
  have hArity : original.length = 8 := rfl
  let initial : State := ⟨frame original,source⟩
  let middle : State := ⟨Function.update initial.loc 8 (prepared.loc 0),prepared.mem⟩
  have hInput : ((List.range 8).map v).map (·.val initial) = original := by
    apply List.ext_getElem
    · simp [hArity]
    · intro i _ hj
      simp [initial,frame,Expr.val,hj]
  have hFirst := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (x := 8)
    (args := (List.range 8).map v) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hPrefixCode hDepth (by rw [hInput]; exact hRun)
  have hPrefixArgs : ((List.range 8).map v).map (·.val middle) = original := by
    rw [← hInput]
    apply List.map_congr_left
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i ≠ 8 := by have := List.mem_range.mp hi; omega
    simp [middle,Expr.val,Function.update_of_ne hi']
  have hAt (j : ℕ) (hj : j < 8) :
      (M (v 8 +' k j)).val middle = fields[j]'(by simpa [fields] using hj) := by
    have h := hSeg j (by simpa [fields] using hj)
    simpa [middle,Expr.val,Op.eval,hPtr,Nat.cast_add] using h
  have hStageArgs : oracleLightPhysicalWorkspaceStageArgs.map (·.val middle) = args := by
    have h₀ := hAt 0 (by decide)
    have h₁ := hAt 1 (by decide)
    have h₂ := hAt 2 (by decide)
    have h₄ := hAt 4 (by decide)
    have hz : (M (v 8)).val middle = (base : ℤ) := by
      simpa [fields,Expr.val,Op.eval] using h₀
    unfold oracleLightPhysicalWorkspaceStageArgs
    rw [show List.range 9 = List.range 8 ++ [8] by decide, List.map_append, List.map_append,
      List.map_append, hPrefixArgs]
    simp only [List.map_cons,List.map_nil,List.append_assoc, List.cons_append]
    rw [hz,h₁,h₂,h₄]
    simp [middle,Expr.val,hPtr,args,fields]
  have hAddr (j : ℕ) (hj : j < 8) : Limits.Addr lim ((v 8 +' k j).val middle) := by
    simp [middle,Expr.val,Op.eval,hPtr,Limits.Addr]
    omega
  have hSafeAt (j : ℕ) (hj : j < 8) : (M (v 8 +' k j)).Safe lim middle := by
    refine ⟨?_,hAddr j hj⟩
    simp [middle,Expr.val,Op.eval,Expr.Safe,hPtr,abs_le]
    omega
  have hLiveAt (j : ℕ) (hj : j < 8) : OracleNativeExpressionReads middle live (M (v 8 +' k j)) := by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [middle,Expr.val,Op.eval,hPtr] using hSpan j (by positivity) (by exact_mod_cast hj)
  have hSafe : ∀ e ∈ oracleLightPhysicalWorkspaceStageArgs, e.Safe lim middle := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact ⟨trivial,by simpa [Expr.val,Op.eval] using hAddr 0 (by decide)⟩
      · exact hSafeAt 1 (by decide)
      · exact hSafeAt 2 (by decide)
      · exact hSafeAt 4 (by decide)
  have hRead : ∀ e ∈ oracleLightPhysicalWorkspaceStageArgs, OracleNativeExpressionReads middle live e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact ⟨trivial,by simpa [middle,Expr.val,hPtr] using hSpan 0 (by decide) (by decide)⟩
      · exact hLiveAt 1 (by decide)
      · exact hLiveAt 2 (by decide)
      · exact hLiveAt 4 (by decide)
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := middle) (x := 0)
    (args := oracleLightPhysicalWorkspaceStageArgs) hSafe hRead hSlabCode hDepth
    (by rw [hStageArgs]; exact hBuild)
  let out : State := ⟨Function.update middle.loc 0 (written.loc 0),written.mem⟩
  have hCost₁ : (((List.range 8).map v).map Expr.cost).sum = 8 := by decide +kernel
  have hCost₂ : (oracleLightPhysicalWorkspaceStageArgs.map Expr.cost).sum = 23 := by decide +kernel
  refine ⟨out,_,finishDesc,final,slabs,?_,.seq hFirst hCall,?_,hEnd,hFields,hLive⟩
  · omega
  · simpa only [out,Function.update_self] using hRet

theorem OracleLightPhysicalCollapsedSlabs.descriptor_words
    {lim : Limits} {source mem : ℕ → ℤ} {fr : ℕ} {live : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mem fr live Region)
    (hs : x.s ≤ x.n) :
    ∀ w ∈ oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers, |w| ≤ lim.word := by
  obtain ⟨_,hQuot⟩ := oracleLightPhysicalRunSlab_witness_word (index := 0) (runs := 0)
    hp hn hs slabs.middle_small (Nat.zero_le _)
  let scale : ℤ := 4^(Mid+Outer)
  let lcm : ℤ := Nat.lcmUpto (2*Mid)
  have hOneS : 1 ≤ scale := by
    have h : 0 < scale := by dsimp [scale]; positivity
    omega
  have hOneP : (1 : ℤ) ≤ 2^Nat.size x.s := by
    have h : (0 : ℤ) < 2^Nat.size x.s := by positivity
    omega
  have hNonneg : 0 ≤ lcm := by dsimp [lcm]; positivity
  have hProduct : scale*lcm ≤ lim.word := calc
    _ ≤ scale*lcm*(2 : ℤ)^Nat.size x.s := le_mul_of_one_le_right (by dsimp [scale,lcm]; positivity) hOneP
    _ ≤ (2*x.n : ℤ)^132 := hQuot
    _ ≤ lim.word := slabs.count_word
  have hScale : lcm ≤ scale*lcm := le_mul_of_one_le_left hNonneg hOneS
  have within (a : ℕ) (h : a ≤ lim.space) : |(a : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    exact (Int.ofNat_le.mpr h).trans slabs.space_word
  intro w hw
  unfold oracleLightPhysicalFinishFields at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact within _ ((Nat.le_add_left ..).trans slabs.count_fit)
  · exact within _ ((Nat.le_add_right ..).trans slabs.lo_fit)
  · exact within _ ((Nat.le_add_right ..).trans slabs.hi_fit)
  · exact within _ slabs.runs_fit
  · push_cast
    rw [abs_of_nonneg (by positivity),mul_comm]
    exact hProduct
  · exact within _ ((Nat.le_add_right ..).trans slabs.powers_fit)
  · exact within _ ((Nat.le_add_left ..).trans slabs.powers_fit)
  · rw [abs_of_nonneg (by positivity)]
    exact hScale.trans hProduct

private def OracleLightPhysicalCollapsedSlabs.afterWrite
    {lim : Limits} {fr dst words : ℕ} {source before after : ℕ → ℤ}
    {live final : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source before fr live Region)
    (hOutside : SameOutside before after dst words) (hKeeps : live ⊆ final)
    (hFr : fr ≤ dst)
    (hLo : Apart dst words slabs.lo (x.len*Runs))
    (hHi : Apart dst words slabs.hi (x.len*Runs))
    (hPowers : Apart dst words slabs.powers (Nat.size x.s)) :
    OracleLightPhysicalCollapsedSlabs x hp hn lim source after fr final Region := by
  have hDiff {a n i : ℕ} (h : Apart dst words a n) (hi : i < n) :
      after (a+i) = before (a+i) := by
    apply hOutside
    change a+i < dst ∨ dst+words ≤ a+i
    rcases h with h | h <;> omega
  exact
    { slabs with
      power_words := fun i hi => (hDiff hPowers (by simpa using hi)).trans (slabs.power_words i hi)
      lo_live := fun j hj hj' => hKeeps (slabs.lo_live j hj hj')
      hi_live := fun j hj hj' => hKeeps (slabs.hi_live j hj hj')
      powers_live := fun j hj hj' => hKeeps (slabs.powers_live j hj hj')
      lo_values := fun q r => by
        rw [Nat.add_assoc, hDiff hLo (by
          calc
            q.val*Runs+r.val < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
            _ ≤ x.len*Runs := Nat.mul_le_mul_right _ (by omega))]
        simpa only [Nat.add_assoc] using slabs.lo_values q r
      hi_values := fun q r => by
        rw [Nat.add_assoc, hDiff hHi (by
          calc
            q.val*Runs+r.val < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
            _ ≤ x.len*Runs := Nat.mul_le_mul_right _ (by omega))]
        simpa only [Nat.add_assoc] using slabs.hi_values q r
      kept := fun i hi => (hOutside i (show i < dst ∨ dst+words ≤ i from Or.inl (hi.trans_le hFr))).trans
        (slabs.kept i hi) }

/-- The producer publishes the descriptor from registers zero through eight.
The call leaves its pointer in register zero. -/
def oracleLightPhysicalPublishDescriptorBody (pWrite : ℕ) : Stmt :=
  .call pWrite ((List.range 9).map v) 9

/-- Publish the descriptor, then install the two caller slots used by
the compiled finalizer call. -/
def oracleLightPhysicalPublishThenFrameBody (pWrite : ℕ) : Stmt :=
  oracleLightPhysicalPublishDescriptorBody pWrite ;;
  .set 7 (v 10) ;; .set 8 (v 0)

theorem OracleLightPhysicalCollapsedSlabs.publishThenFrame_compiled
    {w : ℕ} (S : Light.Compiler.Setting w)
    {d pWrite fr desc pos stack tail : ℕ} {source : ℕ → ℤ} {live : Set ℤ}
    {Region : Type*} {mid : State}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source mid.mem fr live Region)
    (initial : ℤ → BitVec w)
    (hStart : Light.Compiler.Start S d (oracleLightPhysicalPublishThenFrameBody pWrite)
      mid pos stack initial)
    (hWrite : S.P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d < S.lim.depth)
    (hArgs : ((List.range 9).map v).map (·.val mid) =
      (desc : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers)
    (hFrArg : mid.loc 10 = (fr : ℤ))
    (hFit : desc+8 ≤ S.lim.space) (hFr : fr ≤ desc)
    (hLo : Apart desc 8 slabs.lo (x.len*Runs))
    (hHi : Apart desc 8 slabs.hi (x.len*Runs))
    (hPowers : Apart desc 8 slabs.powers (Nat.size x.s))
    (hs : x.s ≤ x.n) :
    let budget := Light.Compiler.stepsPerStep S.disp*57
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (ready : Set ℤ)
      (slabs' : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source out.mem fr ready Region),
      slack ≤ budget ∧ Light.Compiler.Framed S.toSizes out stack next ∧ out.Bounded S.lim ∧
      out.loc 7 = (fr : ℤ) ∧ out.loc 8 = (desc : ℤ) ∧
      Seg out.mem desc (oracleLightPhysicalFinishFields x hp slabs'.lo slabs'.hi slabs'.powers) ∧
      oracleLightDenseSpan ready desc 8 ∧
      EndStatement.exec S.code (tail+budget) pos initial =
        EndStatement.exec S.code (tail+slack)
          (pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F) next := by
  intro budget
  let fields := oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers
  obtain ⟨written,u,final,hU,hTrack,hLive,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := mid.mem) (ready := live)
      fields rfl hWrite hFit slabs.space_word (slabs.descriptor_words x hp hn hs)
  have hCall := OracleNativeInitializedExec.call (d := d) (σ := mid) (x := 9)
    (args := (List.range 9).map v)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hWrite hDepth
    (by rw [hArgs]; exact hTrack)
  have hPtr : mid.loc 0 = (desc : ℤ) := by
    have h := congrArg (fun l : List ℤ => l.head?) hArgs
    simpa [Expr.val,List.range_succ] using h
  let middle : State := ⟨Function.update mid.loc 9 (written.loc 0),written.mem⟩
  let afterFr : State := ⟨Function.update middle.loc 7 fr,written.mem⟩
  let after : State := ⟨Function.update afterFr.loc 8 desc,written.mem⟩
  have hSetFr : Exec S.lim S.P d (.set 7 (v 10)) middle afterFr 2 := by
    have hVal : (v 10).val middle = (fr : ℤ) := by simp [Expr.val,middle,hFrArg]
    have hSafe : (v 10).Safe S.lim middle := trivial
    simpa only [afterFr,hVal,middle,Expr.cost] using (Exec.set (P := S.P) (d := d) (x := 7) hSafe)
  have hSetDesc : Exec S.lim S.P d (.set 8 (v 0)) afterFr after 2 := by
    have hVal : (v 0).val afterFr = (desc : ℤ) := by simp [Expr.val,afterFr,middle,hPtr]
    have hSafe : (v 0).Safe S.lim afterFr := trivial
    simpa only [after,hVal,afterFr,Expr.cost] using (Exec.set (P := S.P) (d := d) (x := 8) hSafe)
  have hRun : Exec S.lim S.P d (oracleLightPhysicalPublishThenFrameBody pWrite)
      mid after ((((List.range 9).map v).map Expr.cost).sum + 2 + u + (2+2)) := by
    exact .seq hCall.exec (.seq hSetFr hSetDesc)
  have hCost : (((List.range 9).map v).map Expr.cost).sum = 9 := by decide
  have hEnds : Ends S.lim S.P d (oracleLightPhysicalPublishThenFrameBody pWrite)
      mid 57 (fun out' => out' = after) := ⟨after,_,hRun,by omega,rfl⟩
  obtain ⟨next,out,slack,hSlack,hOut,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail) S hStart hEnds
  subst out
  let slabs' := slabs.afterWrite x hp hn hOutside hTrack.keeps hFr hLo hHi hPowers
  refine ⟨next,after,slack,final,slabs',hSlack,hFrame,hRun.bounded hStart.bounded,?_,?_,hSeg,hLive,hExec⟩
  · simp [after,afterFr]
  · simp [after]

/-- Publish and consume the finalizer descriptor in one compiled suffix. -/
theorem OracleLightPhysicalCollapsedSlabs.publishAndFinish_compiled
    {w : ℕ} (S : Light.Compiler.Setting w)
    {d pWrite entry pRunFinish pSum pNormalize pQuot fr desc pos stack tail : ℕ} {source : ℕ → ℤ} {live : Set ℤ}
    {Region : Type*} {mid : State}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn S.lim source mid.mem fr live Region)
    (initial : ℤ → BitVec w)
    (hStart : Light.Compiler.Start S d (oracleLightPhysicalPublishThenFrameBody pWrite)
      mid pos stack initial)
    (hWrite : S.P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+3 < S.lim.depth)
    (hArgs : ((List.range 9).map v).map (·.val mid) =
      (desc : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers)
    (hFrArg : mid.loc 10 = (fr : ℤ))
    (hFit : desc+8 ≤ S.lim.space) (hFr : fr ≤ desc)
    (hLo : Apart desc 8 slabs.lo (x.len*Runs))
    (hHi : Apart desc 8 slabs.hi (x.len*Runs))
    (hPowers : Apart desc 8 slabs.powers (Nat.size x.s))
    (hs : x.s ≤ x.n)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : S.P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : S.P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hSum : S.P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : S.P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : S.P[pQuot]? = some exactQuotientBody)
    (hFinishCode : ThreeSumApsp.WordRam.CodeAt S.code (pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F)
      (Light.Compiler.compileStmt S.toCodeLayout (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
        (pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F)))
    (hFinishBelow : pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F+
      (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).size S.F ≤ S.disp)
    (hFinishWidth : (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).width ≤ S.F) :
    let publishBudget := Light.Compiler.stepsPerStep S.disp*57
    let finishBudget := Light.Compiler.stepsPerStep S.disp*
      (oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) +
        (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum + 2)
    ∃ (next : ℤ → BitVec w) (out : State) (slack : ℕ) (final : Set ℤ),
      slack ≤ publishBudget+finishBudget ∧ Light.Compiler.Framed S.toSizes out stack next ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem ∧
      (∀ i < x.len, (next ((fr+i : ℕ) : ℤ)).toInt = out.mem (fr+i)) ∧
      EndStatement.exec S.code (tail+publishBudget+finishBudget) pos initial =
        EndStatement.exec S.code (tail+slack)
          (pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F+
            (Stmt.call entry oracleLightPhysicalFinishDescriptorArgs 0).size S.F) next := by
  intro publishBudget finishBudget
  obtain ⟨after,midFinish,slack,ready,slabs',hSlack,hFrame,hBound,hFrSlot,hDescSlot,hSeg,hLive,hPublish⟩ :=
    slabs.publishThenFrame_compiled x hp hn S (tail := tail+finishBudget)
      initial hStart hWrite (by omega) hArgs hFrArg hFit hFr hLo hHi hPowers hs
  have hStartFinish : Light.Compiler.Start S d (.call entry oracleLightPhysicalFinishDescriptorArgs 0)
      midFinish (pos+(oracleLightPhysicalPublishThenFrameBody pWrite).size S.F) stack after :=
    ⟨hFrame,hFinishCode,hFinishBelow,hFinishWidth,hBound,hStart.room⟩
  obtain ⟨next,out,leftover,final,hLeftover,hFinishFrame,hResult,hPost,hWords,hFinish⟩ :=
    slabs'.finishFromDescriptor_compiled x hp hn S (tail := tail+slack)
      after hPre he hf hSum hNormal hq hDepth hFrSlot hDescSlot hFit hSeg hLive hStartFinish
  refine ⟨next,out,slack+leftover,final,Nat.add_le_add hSlack hLeftover,
    hFinishFrame,hResult,hPost,hWords,?_⟩
  dsimp only [publishBudget,finishBudget] at *
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPublish.trans (by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hFinish)

theorem oracleLightPhysicalCollapsedProduces_publish
    {lim : Limits} {P : Program} {d fr buildFuel pWrite desc t : ℕ}
    {source : ℕ → ℤ} {ready live : Set ℤ} {Region : Type*} {buildBody : Stmt}
    {mid : State}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mid.mem fr live Region)
    (hBuild : OracleNativeInitializedExec lim P d buildBody
      ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),source⟩ mid t ready live)
    (hTime : t ≤ buildFuel)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d < lim.depth)
    (hArgs : ((List.range 9).map v).map (·.val mid) =
      (desc : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers)
    (hFit : desc+8 ≤ lim.space) (hFr : fr ≤ desc)
    (hLo : Apart desc 8 slabs.lo (x.len*Runs))
    (hHi : Apart desc 8 slabs.hi (x.len*Runs))
    (hPowers : Apart desc 8 slabs.powers (Nat.size x.s))
    (hs : x.s ≤ x.n) :
    OracleLightPhysicalCollapsedProduces x hp hn lim P d fr (buildFuel+53)
      (buildBody ;; oracleLightPhysicalPublishDescriptorBody pWrite) source ready Region := by
  let fields := oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers
  have hLen : fields.length = 8 := rfl
  obtain ⟨written,u,final,hU,hTrack,hLive,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := mid.mem) (ready := live)
      fields hLen hWrite hFit slabs.space_word (slabs.descriptor_words x hp hn hs)
  have hCall := OracleNativeInitializedExec.call
    (σ := mid) (x := 9) (args := (List.range 9).map v)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hWrite hDepth
    (by rw [hArgs]; exact hTrack)
  have hPtr : mid.loc 0 = (desc : ℤ) := by
    have h := congrArg (fun l : List ℤ => l.head?) hArgs
    simpa [Expr.val,List.range_succ] using h
  let next := slabs.afterWrite x hp hn hOutside hTrack.keeps hFr hLo hHi hPowers
  have hCost : (((List.range 9).map v).map Expr.cost).sum = 9 := by decide +kernel
  let after : State := ⟨Function.update mid.loc 9 (written.loc 0),written.mem⟩
  refine ⟨after,_,desc,final,next,?_,.seq hBuild hCall,?_,hFit,hSeg,hLive⟩
  · omega
  · simpa [after,Function.update_of_ne] using hPtr

/-- Load the shared LCM from its initialized workspace slot and publish
the descriptor from the native slab geometry. -/
theorem oracleLightPhysicalCollapsedProduces_publishScale
    {lim : Limits} {P : Program} {d fr buildFuel pDesc pPower pWrite desc slot t : ℕ}
    {entryArgs : List ℤ} {entryMem source : ℕ → ℤ} {ready live : Set ℤ} {Region : Type*} {buildBody : Stmt} {mid : State}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mid.mem fr live Region)
    (hBuild : OracleNativeInitializedExec lim P d buildBody
      ⟨frame entryArgs,entryMem⟩ mid t ready live)
    (hTime : t ≤ buildFuel)
    (hDesc : P[pDesc]? = some (oracleLightPhysicalDescriptorFromScaleBody pPower pWrite))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+1 < lim.depth)
    (hArgs : ((List.range 7).map v).map (·.val mid) =
      [(desc : ℤ),x.len,slabs.lo,slabs.hi,((Mid+Outer : ℕ) : ℤ),slabs.powers,Nat.size x.s])
    (hSlot : mid.loc 7 = (slot : ℤ)) (hSlotFit : slot < lim.space)
    (hReady : (slot : ℤ) ∈ live) (hValue : mid.mem slot = (Nat.lcmUpto (2*Mid) : ℤ))
    (hFit : desc+8 ≤ lim.space) (hFr : fr ≤ desc)
    (hLo : Apart desc 8 slabs.lo (x.len*Runs))
    (hHi : Apart desc 8 slabs.hi (x.len*Runs))
    (hPowers : Apart desc 8 slabs.powers (Nat.size x.s))
    (hs : x.s ≤ x.n) :
    OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr
      (buildFuel+selectorPositivePowerTime (Mid+Outer)+75)
      (buildBody ;; .call pDesc (((List.range 7).map v) ++ [M (v 7)]) 0) source ready Region entryArgs entryMem := by
  have hFields := slabs.descriptor_words x hp hn hs
  have hFour : (4 : ℤ) ≤ lim.word := by
    have hBound := (Int.ofNat_le.mpr hFit).trans slabs.space_word
    omega
  have hScale : ((4^(Mid+Outer)*Nat.lcmUpto (2*Mid) : ℕ) : ℤ) ≤ lim.word := by
    have h := hFields (((Nat.lcmUpto (2*Mid)*4^(Mid+Outer) : ℕ) : ℤ))
      (by simp [oracleLightPhysicalFinishFields])
    rw [abs_of_nonneg (by positivity),mul_comm] at h
    exact h
  obtain ⟨written,u,final,hU,hTrack,hPtr,hSeg,hOutside,hLive⟩ :=
    oracleLightPhysicalDescriptorFromScale_initialized (d := d+1) (mem := mid.mem) (ready := live)
      (dim := Mid+Outer) (lcm := Nat.lcmUpto (2*Mid))
      (len := x.len) (lo := slabs.lo) (hi := slabs.hi) (bits := Nat.size x.s) (powers := slabs.powers)
      hPower hWrite hDepth slabs.space_word hFit hFour (Nat.lcmUpto_pos _) hScale
      (by simpa [oracleLightPhysicalFinishFields,Nat.cast_add,Nat.cast_mul,mul_comm] using hFields)
  let args := (List.range 7).map v ++ [M (v 7)]
  have hArgs' : args.map (·.val mid) =
      [(desc : ℤ),x.len,slabs.lo,slabs.hi,((Mid+Outer : ℕ) : ℤ),slabs.powers,
        Nat.size x.s,Nat.lcmUpto (2*Mid)] := by
    simp [args,List.map_append,hArgs,Expr.val,hSlot,hValue]
  have hAccess : Limits.Addr lim ((v 7).val mid) := by
    rw [show (v 7).val mid = (slot : ℤ) from hSlot]
    exact ⟨by positivity,by exact_mod_cast hSlotFit⟩
  have hSafe : ∀ e ∈ args, e.Safe lim mid := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · have he' : e = M (v 7) := List.mem_singleton.mp he
      subst e
      exact ⟨trivial,hAccess⟩
  have hRead : ∀ e ∈ args, OracleNativeExpressionReads mid live e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · have he' : e = M (v 7) := List.mem_singleton.mp he
      subst e
      exact ⟨trivial,by simpa [Expr.val,hSlot] using hReady⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := mid) (x := 0)
    (args := args) hSafe hRead hDesc (by omega) (by rw [hArgs']; exact hTrack)
  let next := slabs.afterWrite x hp hn hOutside hTrack.keeps hFr hLo hHi hPowers
  let after : State := ⟨Function.update mid.loc 0 (written.loc 0),written.mem⟩
  have hCost : (args.map Expr.cost).sum = 9 := by decide +kernel
  refine ⟨after,_,desc,final,next,?_,.seq hBuild hCall,?_,hFit,?_,hLive⟩
  · omega
  · simpa [after] using hPtr
  · simpa [next,OracleLightPhysicalCollapsedSlabs.afterWrite,oracleLightPhysicalFinishFields,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.mul_comm] using hSeg

set_option maxHeartbeats 1000000 in
/-- Wire the physical producers to the native finalizer. The only
producer postcondition is the initialized descriptor and its two
authenticated slabs. -/
theorem oracleLightPhysicalCollapsedEntry_fromSlabs_initialized
    {lim : Limits} {P : Program} {d pBuild pFinish pRunFinish pSum pNormalize pQuot fr buildFuel : ℕ}
    {source : ℕ → ℤ} {ready : Set ℤ} {Region : Type*} {buildBody : Stmt}
    (hb : P[pBuild]? = some buildBody)
    (he : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (hBuild : OracleLightPhysicalCollapsedProduces x hp hn lim P (d+1) fr buildFuel buildBody
      source ready Region) :
    ∃ out fuel final,
      fuel ≤ oracleLightPhysicalCollapsedEntryTime buildFuel
        (oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s)) ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalCollapsedEntryBody pBuild pFinish)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),source⟩ out fuel ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  obtain ⟨afterBuild,t,desc,live,slabs,hTime,hRun,hRet,hFit,hDesc,hLive⟩ := hBuild
  have hFinish := OracleLightPhysicalCollapsedSlabs.finish_ends x hp hn slabs hPre he hf hs hNormal hq
    (d := d+1) (by omega)
  exact oracleLightPhysicalCollapsedEntry_initialized hb he (by omega) hSpace
    ⟨afterBuild,t,desc,live,_,hTime,hRun,hRet,rfl,hFit,hDesc,hLive,hFinish⟩

end

/-- The oracle clock is the producer clock, the signed-run scan, and
the two linked calls. It is read from the original task parameters. -/
noncomputable def oracleLightPhysicalCollapsedClock (buildTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  let n := pars[0]?.getD 0
  let s := pars[2]?.getD 1
  let p := pars[3]?.getD 0
  let M := Nat.clog 4 (s*p)
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  oracleLightPhysicalCollapsedEntryTime (buildTime pars)
    (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s))

set_option maxHeartbeats 1000000 in
/-- A producer establishing the concrete slab contract gives the
existing scratch-oracle interface. This linkage is uniform under any
program suffix appended by the upstream dispatcher. -/
theorem oracleLightPhysicalCollapsedEntry_solves_when
    {P : Program} {entry pBuild pFinish pRunFinish pSum pNormalize pQuot : ℕ} {buildBody : Stmt}
    {buildTime : List ℕ → ℕ} {need : List ℕ → Need} {guard : OracleInst → Prop} {Region : Type*}
    (he : P[entry]? = some (oracleLightPhysicalCollapsedEntryBody pBuild pFinish))
    (hb : P[pBuild]? = some buildBody)
    (hf : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hr : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hNeedDepth : ∀ pars, 4 ≤ (need pars).depth)
    (hProducer : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr → guard x →
      (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
      ∀ (hp : 0 < x.p) (hN : 0 < x.n) [NeZero x.p],
        OracleLightPhysicalCollapsedProduces x hp hN lim (P++R) (d+1) fr
          (buildTime (foldedScratchOracleTask.pars x)) buildBody source (Set.Ico 0 (fr : ℤ)) Region) :
    SolvesN (foldedScratchOracleTaskWhen guard) P entry
      (oracleLightPhysicalCollapsedClock buildTime) need := by
  refine ⟨_,he,?_⟩
  intro R lim d x source fr hPre hNeed
  have hSource : foldedScratchOracleTask.Pre x source fr := hPre.1
  have hGuard : guard x := hPre.2
  have hp : 0 < x.p := hSource.2.2.2
  have hN : 0 < x.n := hSource.1.n_pos
  let _ : NeZero x.p := ⟨by omega⟩
  have hDepth : d+3 < lim.depth := by
    have h := hNeed.depth
    have hFour := hNeedDepth (foldedScratchOracleTask.pars x)
    change d+(need (foldedScratchOracleTask.pars x)).depth ≤ lim.depth at h
    omega
  have hRun := hProducer R lim d x source fr hSource hGuard hNeed hp hN
  obtain ⟨out,t,_,hTime,hTrace,_,hPost⟩ := oracleLightPhysicalCollapsedEntry_fromSlabs_initialized x hp hN
    (getElem?_append_of_eq_some hb R) (getElem?_append_of_eq_some hf R)
    (getElem?_append_of_eq_some hr R) (getElem?_append_of_eq_some hs R)
    (getElem?_append_of_eq_some hn R) (getElem?_append_of_eq_some hq R)
    hDepth hNeed.space hSource hRun
  exact ⟨out,t,hTrace.exec,hTime,hPost⟩

/-- Append the concrete finalizer to the producer program, reusing the
producer's exact-quotient entry. The producer can publish its finalizer
descriptor with the first appended routine. -/
def oracleLightPhysicalCollapsedProgram (core : Program) (pBuild pQuot : ℕ) : Program :=
  let base := core.length
  core ++ [oracleLightPhysicalFinishDescriptorBody,
    selectorTranslatedRunSumBody,
    selectorTranslatedNormalizeBody pQuot,
    selectorTranslatedRunLCMFinishBody (base+1) (base+2),
    oracleLightTranslatedCountFinishBody (base+3),
    oracleLightPhysicalCollapsedEntryBody pBuild (base+4)]

/-- The fixed program accepts the producer’s guard and uses the concrete
paired-slab contract to prove the scratch evaluator. -/
theorem oracleLightPhysicalCollapsedProgram_solves
    {core : Program} {pBuild pQuot : ℕ} {buildBody : Stmt}
    {buildTime : List ℕ → ℕ} {need : List ℕ → Need} {Region : Type*}
    {guard : OracleInst → Prop}
    (hb : core[pBuild]? = some buildBody)
    (hq : core[pQuot]? = some exactQuotientBody)
    (hNeedDepth : ∀ pars, 4 ≤ (need pars).depth)
    (hProducer : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr → guard x →
      (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
      ∀ (hp : 0 < x.p) (hN : 0 < x.n) [NeZero x.p],
        OracleLightPhysicalCollapsedProduces x hp hN lim
          (oracleLightPhysicalCollapsedProgram core pBuild pQuot ++ R) (d+1) fr
          (buildTime (foldedScratchOracleTask.pars x)) buildBody source (Set.Ico 0 (fr : ℤ)) Region) :
    SolvesN (foldedScratchOracleTaskWhen guard)
      (oracleLightPhysicalCollapsedProgram core pBuild pQuot) (core.length+5)
      (oracleLightPhysicalCollapsedClock buildTime) need := by
  refine oracleLightPhysicalCollapsedEntry_solves_when
    (pBuild := pBuild) (pFinish := core.length+4) (pRunFinish := core.length+3)
    (pSum := core.length+1) (pNormalize := core.length+2) (pQuot := pQuot)
    ?_ (getElem?_append_of_eq_some hb _) ?_ ?_ ?_ ?_ (getElem?_append_of_eq_some hq _)
    hNeedDepth hProducer
  all_goals
    unfold oracleLightPhysicalCollapsedProgram
    rw [List.getElem?_append_right (by omega)]
    simp

open Filter in
set_option maxHeartbeats 1000000 in
/-- The concrete entry clock and its layout-dependent signed-run count
fit the host budget once the producer work is charged. -/
private theorem oracleLightPhysicalCollapsedClock_charge_withExtra
    {buildTime : List ℕ → ℕ} {extra : ℕ → ℕ → ℕ → ℕ}
    (hBase : OracleLightScheduledCharge (oracleLightNonunitFuel buildTime) 0)
    (hExtra : ∀ n s p, 0 < n → 0 < s →
      let M := Nat.clog 4 (s*p)
      let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
      extra n s p ≤ oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s)+80) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock (fun pars =>
      buildTime pars+extra (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)))) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hBase⟩ := hBase threshold inflation degree hThreshold hInflation
  obtain ⟨D,hD,hFinish⟩ := oracleLightTranslatedCountFinish_fuel_le 5 1
  refine ⟨C+2*(D+80),by positivity,?_⟩
  filter_upwards [hBase,hFinish,oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hBase hFinish hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  by_cases hp : factors.prod = 1
  · change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_pos hp, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have hM := oracleLightPhysicalTrialFits_middle (cutoff := 4) le_rfl
      (show oracleLightPhysicalTrialFits 4 n s factors.prod from
        ⟨hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩)
    let M := Nat.clog 4 (s*factors.prod)
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    let L := Nat.log 2 n+1
    change 3*M ≤ L at hM
    have hMR : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM
    have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
      apply Nat.ceil_le.mpr
      push_cast
      nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
    have hDim : dim ≤ 4*L := by dsimp [dim]; change 3*M ≤ L at hM; omega
    have hL : 2 ≤ L := by
      have h := Nat.log_mono_right (b := 2) hn
      norm_num at h
      unfold L
      omega
    have hRuns : 2*dim+1 ≤ L^5 := calc
      _ ≤ 9*L := by omega
      _ ≤ L^4*L := Nat.mul_le_mul_right L ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left hL _))
      _ = _ := (pow_succ _ _).symm
    have hs : s ≤ n := (fullFoldWitnessBlock_bounds (by omega)).2.2.2
    have hBits : Nat.size s ≤ 1*L := by
      rw [Nat.one_mul]
      exact (Nat.size_le_size hs).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hF := hFinish (walshNativeBlockCount n s*n*n) (2*dim+1) (Nat.size s) phase le_rfl hRuns hBits
    have hFin : (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s) : ℝ) ≤ D*(n : ℝ)^(oraclePhaseRate phase slot-0) := by
      simpa only [Nat.mul_assoc,oraclePhaseRate,sub_zero,slot] using hF
    have hSlot : 0 ≤ oraclePhaseRate phase slot-0 := by
      dsimp [oraclePhaseRate,slot,savedFullFoldPhaseSavings]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hOne := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n) hSlot
    have hExtra' := hExtra n s factors.prod (by omega)
      (show 0 < s from (fullFoldWitnessBlock_bounds (by omega)).2.2.1)
    change extra n s factors.prod ≤ oracleLightTranslatedCountFinishTime
      (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 at hExtra'
    have hExtraR : (extra n s factors.prod : ℝ) ≤
      oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 := by
      exact_mod_cast hExtra'
    have hFinish' : (extra n s factors.prod : ℝ) +
        (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s) : ℝ)+80 ≤
        ∑ i, 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase i-0) := by
      refine (show _ ≤ 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase slot-0) by
        linarith only [hFin,hOne,hExtraR]).trans ?_
      exact Finset.single_le_sum (f := fun i => 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase i-0))
        (fun _ _ => by positivity) (Finset.mem_univ slot)
    have hB := hBase U hU hDegree factors hLen hPool
    have hB' : (buildTime [n,U,s,factors.prod] : ℝ) ≤
        ∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-0) := by
      change ((if factors.prod = 1 then 0 else buildTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hB
      rwa [if_neg hp] at hB
    change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_neg hp]
    change ((buildTime [n,U,s,factors.prod]+extra n s factors.prod+oracleLightTranslatedCountFinishTime
      (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 : ℕ) : ℝ) ≤ _
    push_cast
    simpa only [add_mul,Finset.sum_add_distrib,add_assoc] using add_le_add hB' hFinish'

theorem oracleLightPhysicalCollapsedClock_charge_of_base {buildTime : List ℕ → ℕ}
    (hBase : OracleLightScheduledCharge (oracleLightNonunitFuel buildTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock buildTime)) 0 := by
  simpa only [Nat.add_zero] using oracleLightPhysicalCollapsedClock_charge_withExtra (extra := fun _ _ _ => 0) hBase
    (fun _ _ _ _ _ => Nat.zero_le _)

open Filter in
/-- Charge the final descriptor publication on top of an independently
priced slab program. The added native cost is constant for every trial. -/
theorem oracleLightPhysicalCollapsedPublishClock_charge {slabTime : List ℕ → ℕ}
    (hBase : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel
      (oracleLightPhysicalCollapsedClock fun pars => slabTime pars+53)) 0 := by
  apply oracleLightPhysicalCollapsedClock_charge_of_base
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hBase⟩ := hBase threshold inflation degree hThreshold hInflation
  refine ⟨C+53,by positivity,?_⟩
  filter_upwards [hBase,eventually_ge_atTop (1 : ℕ)] with n hBase hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  change ((if factors.prod = 1 then 0 else slabTime [n,U,s,factors.prod]+53 : ℕ) : ℝ) ≤ _
  by_cases hUnit : factors.prod = 1
  · rw [if_pos hUnit,Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · rw [if_neg hUnit,Nat.cast_add]
    have hCharged := hBase U hU hDegree factors hLen hPool
    change ((if factors.prod = 1 then 0 else slabTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hCharged
    rw [if_neg hUnit] at hCharged
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hRate : 0 ≤ oraclePhaseRate phase slot-0 := by
      norm_num [oraclePhaseRate,slot,savedFullFoldPhaseSavings,
        fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hOne := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hRate
    have hOver : (53 : ℝ) ≤ ∑ i, 53*(n : ℝ)^(oraclePhaseRate phase i-0) :=
      (by linarith only [hOne] : (53 : ℝ) ≤ 53*(n : ℝ)^(oraclePhaseRate phase slot-0)).trans
        (Finset.single_le_sum (f := fun i => (53 : ℝ)*(n : ℝ)^(oraclePhaseRate phase i-0))
          (fun _ _ => by positivity) (Finset.mem_univ slot))
    simpa only [Nat.cast_ofNat,add_mul,Finset.sum_add_distrib] using add_le_add hCharged hOver

/-- The paired slab builders can be charged separately from the native
setup, descriptor publication and count finish. -/
theorem oracleLightPhysicalResultPipeline_charge {slabTime : List ℕ → ℕ}
    (hSlabs : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock (fun pars =>
      oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+
        slabTime pars+53))) 0 :=
  oracleLightPhysicalCollapsedPublishClock_charge (oracleLightPhysicalResultSetup_charge hSlabs)

/-- The extra work for publishing the workspace, clearing the high
slab, forwarding the layout, and forming the scaled divisor. -/
noncomputable def oracleLightPhysicalWorkspaceOverheadTime (n s p : ℕ) : ℕ :=
  let M := Nat.clog 4 (s*p)
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  fillTime (walshNativeBlockCount n s*(n*n)*(2*dim+1))+selectorPositivePowerTime dim+206

theorem oracleLightPhysicalWorkspaceOverheadTime_le (n s p : ℕ) (hn : 0 < n) (hs : 0 < s) :
    let M := Nat.clog 4 (s*p)
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    oracleLightPhysicalWorkspaceOverheadTime n s p ≤
      oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s)+80 := by
  intro M dim
  let requests := walshNativeBlockCount n s*(n*n)
  have hBlocks : 0 < walshNativeBlockCount n s := by
    change 0 < (n+s-1)/s
    exact Nat.div_pos (by omega) hs
  have hReq : 0 < requests := by dsimp [requests]; positivity
  have hDim : 24*dim ≤ requests*(24*dim) := Nat.le_mul_of_pos_left _ hReq
  have hConst : 175 ≤ requests*175 := Nat.le_mul_of_pos_left _ hReq
  change fillTime (requests*(2*dim+1))+selectorPositivePowerTime dim+206 ≤
    oracleLightTranslatedCountFinishTime requests (2*dim+1) (Nat.size s)+80
  unfold oracleLightTranslatedCountFinishTime selectorTranslatedRunSumTime fillTime selectorPositivePowerTime
  nlinarith only [hDim,hConst,Nat.zero_le (requests*exactQuotientTime (Nat.size s)),
    Nat.zero_le (requests*dim),Nat.zero_le requests]

/-- Charge the actual zero-initializing scratch setup and scaled
descriptor publication before the signed count finish. -/
theorem oracleLightPhysicalScratchPipeline_charge {slabTime : List ℕ → ℕ}
    (hSlabs : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock (fun pars =>
      oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+
        slabTime pars+oracleLightPhysicalWorkspaceOverheadTime
          (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)))) 0 :=
  oracleLightPhysicalCollapsedClock_charge_withExtra (oracleLightPhysicalResultSetup_charge hSlabs)
    oracleLightPhysicalWorkspaceOverheadTime_le

theorem oracleLightPhysicalCollapsedClock_charge {Job : Type*} {buildTime : List ℕ → ℕ}
    (hWork : WalshHostWorkBound Job (oracleLightNonunitFuel buildTime) (fun p => p ≠ 1)) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock buildTime)) 0 :=
  oracleLightPhysicalCollapsedClock_charge_of_base
    (walshHostOracle_charge_of_work hWork (by
      intro n U p hp
      have hp' : p = 1 := by by_contra h; exact hp h
      subst p
      rfl))

open Light.Compiler in
/-- Price the cleaned tile dispatcher at the saved trial exponents. -/
theorem selectorHighCleanedGroupedFuel_of_modulusBound_le {w : ℕ} {G : Type} {T : Type*}
    (S : Setting w) (i k j rank bitSlope tick visitCoeff : ℕ)
    (hTick : stepsPerStep S.disp ≤ tick) (a b W Z δ ε Cs : ℝ)
    (hCs : 0 ≤ Cs)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hε : 0 ≤ ε) (hδcap : δ+ε ≤ 1/10^10)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ) (phase A : ℝ),
      1 ≤ x.n → 1 < x.p → x.s = fullFoldWitnessBlock x.n →
      0 ≤ phase → 1 ≤ A → (x.p : ℝ) ≤ A*(x.n : ℝ)^phase →
      let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
      ∀ (groups : Finset G) (tiles : G → Finset T) (rows inner : G → ℕ)
        (jobs maxInner : ℕ) (B R U Us Ur : ℝ),
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (∀ g ∈ groups, 0 < inner g ∧ inner g ≤ maxInner) →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^U →
      0 < Us → 0 < Ur →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ Us*D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ Ur*D^R →
      Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
        D^(ε-savedHighProductPrimeGain) →
      Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
      0 ≤ U+B+Z*(W-b-1)+δ → 0 ≤ U+R+Z*(W-b-a)+δ →
      U+B+Z*(W-b-1) ≤ savedHighProductStartupBudget →
      U+R+Z*(W-b-a) ≤ savedHighSparseReadBudget →
      (∀ g ∈ groups, (tiles g).card ≤
        (rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)) →
      ∀ (job : G → T → SelectorTileScheduledJob w) (work : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        J.d.bits ≤ bitSlope*(J.p.depth+1) ∧
        Function.Injective (fun a : Fin J.b.count => (J.rows a.val,J.cols a.val)) ∧
        work g t ≤ visitCoeff*(J.p.depth+1)*J.p.rank^J.p.depth) →
      (∑ g ∈ groups, ∑ t ∈ tiles g,
        ((job g t).cleanedShiftTileCharge S (work g t) : ℝ)) ≤
        C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
          2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  obtain ⟨C,hC,hGrouped⟩ := selectorHighCleanedGroupedFuel_le (G := G) (T := T)
    S i k j rank bitSlope tick visitCoeff hTick a b W Z δ hk hZ hδ ha hb hW hs hr hLeft hRight hOut hRank
  refine ⟨C,hC,?_⟩
  intro x hp index phase A hn hpGT hBlock hPhase hA hP D
    groups tiles rows inner jobs maxInner B R U Us Ur hmaxPos hmaxCap hInner hJobs hJobsUpper
    hUsPos hUrPos hBases hRequests hUs hUr hStartPos hReadPos hStart hRead hTiles job work hJob
  have hS : 0 < x.s := by rw [hBlock]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hDlo : (x.s : ℝ)*x.p ≤ D :=
    (selectorHighProductPackedScale_bounds (index := index) (by omega) hS hp).1
  have hDgt : 1 < D := by
    have hS' : (1 : ℝ) ≤ x.s := by exact_mod_cast hS
    have hP' : (1 : ℝ) < x.p := by exact_mod_cast hpGT
    exact lt_of_lt_of_le hP'
      ((by simpa using mul_le_mul_of_nonneg_right hS' (by positivity : (0 : ℝ) ≤ x.p) :
        (x.p : ℝ) ≤ (x.s : ℝ)*x.p).trans hDlo)
  have hDpos : 0 < D := zero_lt_one.trans hDgt
  let bs := Real.log Us/Real.log D
  let rs := Real.log Ur/Real.log D
  have hbs : D^bs = Us := selectorLocalInventoryPower hDgt hUsPos
  have hrs : D^rs = Ur := selectorLocalInventoryPower hDgt hUrPos
  have hB : (∑ g ∈ groups, (inner g : ℝ)) ≤ D^(bs+B) := by
    rw [Real.rpow_add hDpos, hbs]
    exact hBases
  have hR : (∑ g ∈ groups, (rows g : ℝ)) ≤ D^(rs+R) := by
    rw [Real.rpow_add hDpos, hrs]
    exact hRequests
  have hBound := hGrouped groups tiles rows inner jobs maxInner D (bs+B) (rs+R) U
    hDgt.le hmaxPos hmaxCap hInner hJobs hJobsUpper hB hR hTiles job work hJob
  have eS : U+(bs+B)+Z*(W-b-1)+δ = bs+(U+B+Z*(W-b-1)+δ) := by ring
  have eR : U+(rs+R)+Z*(W-b-a)+δ = rs+(U+R+Z*(W-b-a)+δ) := by ring
  rw [eS,eR,Real.rpow_add hDpos bs,Real.rpow_add hDpos rs,hbs,hrs] at hBound
  exact selectorHighProductGroupedCost_of_modulusBound_le hp index phase A
    (U+B+Z*(W-b-1)) (U+R+Z*(W-b-a)) δ ε Cs Us Ur C hn hBlock hPhase hA hP
    hCs hC hε hδcap hStartPos hReadPos hStart hRead hUs hUr hBound

open Light.Compiler in
/-- Charge the compiled physical high sweep to the host's two product
slots. All fixed shift entries are absorbed by the read coefficient. -/
theorem oracleLightPhysicalHighShiftClock_charge {w : ℕ} (S : Setting w) (cover : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Job : Type*} {degree slots n U passes : ℕ}
      {factors : List ℕ} {otherC routeC K : ℝ}
      (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
      (tileFuel : ℕ → ℕ), 1 ≤ n → 0 ≤ K →
      passes ≤ cover*(Nat.log 2 n+1)^2 →
      let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
      (∑ q ∈ Finset.range passes, (tileFuel q : ℝ)) ≤
        K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
        K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) →
      ∃ charged : WalshHostOracleWork Job degree slots n U factors (otherC+(K+A+1)) routeC,
        charged.fuel = work.fuel+
          ∑ q ∈ Finset.range passes, (7+stepsPerStep S.disp*81+tileFuel q) := by
  obtain ⟨A,hA,hSetup⟩ := selectorHighCleanedShiftTotal_le S cover 0 1 1 (by norm_num) (by norm_num)
  refine ⟨A,hA,?_⟩
  intro Job degree slots n U passes factors otherC routeC K work tileFuel hn hK hCount phase hTiles
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  let startup := (n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))
  let reads := (n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12))
  have hReadRate : 1 ≤ savedHighSparsePerTrialReadExponent phase+1/(2*10^12) := by
    have h := savedHighSparseRowsExponent_le_read phase hPhase
    norm_num [fullFoldWitnessBlockExponent] at h
    linarith
  have hFixed : (∑ q ∈ Finset.range passes, ((7+stepsPerStep S.disp*81 : ℕ) : ℝ)) ≤ A*reads := by
    simpa only [Nat.zero_add,Nat.add_zero,Nat.cast_zero,Finset.sum_const_zero,zero_mul,add_zero,reads] using
      hSetup n (savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) 0 n passes (fun _ => 0)
        hnR (by omega) (by rw [Real.rpow_one]) hReadRate hCount (by simp)
  let core := ∑ q ∈ Finset.range passes, (7+stepsPerStep S.disp*81+tileFuel q)
  have hCore : (core : ℝ) ≤ (K+A)*startup+(K+A)*reads := by
    have hCast : (core : ℝ) =
        (∑ q ∈ Finset.range passes, ((7+stepsPerStep S.disp*81 : ℕ) : ℝ))+
        ∑ q ∈ Finset.range passes, (tileFuel q : ℝ) := by
      dsimp only [core]
      simp only [Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
    rw [hCast]
    change (∑ q ∈ Finset.range passes, (tileFuel q : ℝ)) ≤ K*startup+K*reads at hTiles
    calc
      _ ≤ A*reads+(K*startup+K*reads) := add_le_add hFixed hTiles
      _ ≤ _ := by
        rw [add_mul,add_mul]
        linarith only [show 0 ≤ A*startup by positivity]
  exact work.addHighProductFuel hn (add_nonneg hK hA) hCore

/-- The fixed native program meets the APSP endpoint when its producer
is proved, its scratch need is polynomial, and its work is charged. -/
theorem fullFoldAPSP_of_physicalCollapsedProgram
    {Job : Type*} {core : Program} {pBuild pQuot : ℕ} {buildTime : List ℕ → ℕ} {need : List ℕ → Need}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      (oracleLightPhysicalCollapsedProgram core pBuild pQuot) (core.length+5)
      (oracleLightPhysicalCollapsedClock buildTime) need)
    (hNeed : PolyNeedN need)
    (hWork : WalshHostWorkBound Job (oracleLightNonunitFuel buildTime) (fun p => p ≠ 1)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_nativeOddScratch hSolve hNeed (oracleLightPhysicalCollapsedClock_charge hWork)

/-- A native paired-slab producer only needs to meet the fast contract
inside the physical geometry. The checked direct counter covers all other calls. -/
theorem fullFoldAPSP_of_guardedPhysicalCollapsedProgram
    {Job : Type*} {core : Program} {cutoff pBuild pQuot : ℕ}
    {buildTime : List ℕ → ℕ} {need : List ℕ → Need}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      (oracleLightPhysicalCollapsedProgram core pBuild pQuot) (core.length+5)
      (oracleLightPhysicalCollapsedClock buildTime) need)
    (hNeed : PolyNeedN need)
    (hWork : WalshHostWorkBound Job (oracleLightNonunitFuel buildTime) (fun p => p ≠ 1)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_physicalGuardProgram hSolve hNeed (oracleLightPhysicalCollapsedClock_charge hWork)

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalWorkspaceProgram` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Entries reused by the physical workspace and the final normalizer. -/
structure OracleLightPhysicalWorkspaceEntries where
  log : ℕ
  delta : ℕ
  blockCount : ℕ
  bits : ℕ
  powers : ℕ
  fill : ℕ
  quotient : ℕ
  slabs : ℕ

def oracleLightPhysicalWorkspaceProcedures (base : ℕ) (e : OracleLightPhysicalWorkspaceEntries) : Program :=
  [oracleLightPhysicalResultSetupPublishBody e.log e.delta e.blockCount e.bits e.powers (base+5),
    oracleLightPhysicalResultScratchSetupBody base,
    oracleLightPhysicalWorkspaceZeroHighBody e.fill,
    oracleLightPhysicalScratchSetupZeroBody (base+1) (base+2),
    oracleLightPhysicalWorkspaceProducerBody (base+3) e.slabs]

/-- Install the workspace producer before the existing collapse/finalizer
routines. The shared descriptor writer is the first finalizer entry. -/
def oracleLightPhysicalWorkspaceProgram (core : Program) (e : OracleLightPhysicalWorkspaceEntries) : Program :=
  oracleLightPhysicalCollapsedProgram (core ++ oracleLightPhysicalWorkspaceProcedures core.length e)
    (core.length+4) e.quotient

private theorem oracleLightPhysicalWorkspaceProcedures_get (core : Program)
    (e : OracleLightPhysicalWorkspaceEntries) (i : ℕ) (hi : i < 5) :
    (oracleLightPhysicalWorkspaceProgram core e)[core.length+i]? =
      (oracleLightPhysicalWorkspaceProcedures core.length e)[i]? := by
  unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
  have hLen : (oracleLightPhysicalWorkspaceProcedures core.length e).length = 5 := rfl
  rw [List.getElem?_append_left (by simp [hLen]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem oracleLightPhysicalWorkspaceWriter_get (core : Program)
    (e : OracleLightPhysicalWorkspaceEntries) :
    (oracleLightPhysicalWorkspaceProgram core e)[core.length+5]? =
      some oracleLightPhysicalFinishDescriptorBody := by
  unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
  have hLen : (core ++ oracleLightPhysicalWorkspaceProcedures core.length e).length = core.length+5 := by
    simp [oracleLightPhysicalWorkspaceProcedures]
  rw [List.getElem?_append_right (by rw [hLen]),hLen,Nat.sub_self]
  rfl

private theorem oracleLightPhysicalWorkspaceCore_get {core : Program}
    {e : OracleLightPhysicalWorkspaceEntries} {i : ℕ} {body : Stmt}
    (h : core[i]? = some body) :
    (oracleLightPhysicalWorkspaceProgram core e)[i]? = some body :=
  getElem?_append_of_eq_some (getElem?_append_of_eq_some h _) _

noncomputable def oracleLightPhysicalWorkspaceBuildTime (slabTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+
    slabTime pars+oracleLightPhysicalWorkspaceOverheadTime
      (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)

/-- The slab stage fills the prepared workspace and publishes its final
descriptor. Its clock may include the shared-LCM work, but the scaled
descriptor publication is reserved separately. -/
def OracleLightPhysicalWorkspaceStage
    (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p]
    (lim : Limits) (P : Program) (d fr fuel : ℕ) (slabBody : Stmt)
    (source : ℕ → ℤ) (Region : Type*) : Prop :=
  let original := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  let base := fr+x.n^3
  let width := x.len*(2*dim+1)
  let powers := base+2*width
  let desc := powers+Nat.size x.s
  let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
  let args : List ℤ := original ++ [(desc : ℤ),base,base+width,powers,desc+8]
  ∀ mem live, Seg mem desc fields → oracleLightDenseSpan live desc 8 →
    Seg mem (base+width) (List.replicate width 0) → oracleLightDenseSpan live (base+width : ℕ) width →
    Seg mem powers (powList 2 (Nat.size x.s)) → oracleLightDenseSpan live powers (Nat.size x.s) →
    Kept source mem base →
    OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr
      (fuel+selectorPositivePowerTime dim+75) slabBody source live Region args mem

/-- The supplied slab requirement is relative to the published free
cursor. Reserve the physical workspace before it and two call levels above it. -/
def oracleLightPhysicalWorkspaceNeed (slabNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let slab := slabNeed pars
  { word := max slab.word ((2*n)^132)
    cells := 28*(n+1)^4+slab.cells
    depth := max 6 (slab.depth+2) }

theorem oracleLightPhysicalWorkspaceNeed_poly {slabNeed : List ℕ → Need}
    (hSlab : PolyNeedN slabNeed) : PolyNeedN (oracleLightPhysicalWorkspaceNeed slabNeed) := by
  obtain ⟨c,k,hSlab⟩ := hSlab
  let C := max c 132
  let K := max k 132
  refine ⟨C+1,K,fun pars => ?_⟩
  let n := pars[0]?.getD 0
  let Q := (pars.map (·+1)).prod
  let B := polyBound C K pars
  have hN : n+1 ≤ Q := oracleParam_le_prod pars 0
  have hSlab' : polyBound c k pars ≤ B :=
    polyBound_mono (le_max_left c 132) (le_max_left k 132) pars
  have hWord : (2*n)^132 ≤ B := calc
    _ ≤ (2*Q)^132 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (by omega)) _
    _ = polyBound 132 132 pars := by rw [mul_pow]; rfl
    _ ≤ _ := polyBound_mono (le_max_right c 132) (le_max_right k 132) pars
  have hSpace : 28*(n+1)^4 ≤ B := calc
    _ ≤ 2^5*Q^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hN _)
    _ = polyBound 5 4 pars := rfl
    _ ≤ _ := polyBound_mono ((by decide : 5 ≤ 132).trans (le_max_right c 132))
      ((by decide : 4 ≤ 132).trans (le_max_right k 132)) pars
  have hB : 6 ≤ B := calc
    _ ≤ polyBound 3 0 pars := by simp [polyBound]
    _ ≤ _ := polyBound_mono ((by decide : 3 ≤ 132).trans (le_max_right c 132)) (Nat.zero_le _) pars
  have hDouble : polyBound (C+1) K pars = 2*B := by
    rw [Nat.add_comm C 1,← polyBound_mul]
    rfl
  obtain ⟨hW,hS,hD⟩ := hSlab pars
  change max (slabNeed pars).word ((2*n)^132) ≤ _ ∧
    28*(n+1)^4+(slabNeed pars).cells ≤ _ ∧ max 6 ((slabNeed pars).depth+2) ≤ _
  rw [hDouble]
  have hWD := hW.trans hSlab'
  have hSD := hS.trans hSlab'
  have hDD := hD.trans hSlab'
  exact ⟨max_le (by omega) (by omega),by omega,max_le (by omega) (by omega)⟩

theorem oracleLightPhysicalWorkspaceNeed_depth (slabNeed : List ℕ → Need) (pars : List ℕ) :
    6 ≤ (oracleLightPhysicalWorkspaceNeed slabNeed pars).depth := le_max_left _ _

theorem oracleLightPhysicalWorkspaceNeed_word {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst}
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    (2*x.n : ℤ)^132 ≤ lim.word := by
  have h : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hNeed.word
  exact_mod_cast h

theorem oracleLightPhysicalWorkspaceNeed_cells {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst}
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    fr+28*(x.n+1)^4 ≤ lim.space := by
  have h := hNeed.cells
  change fr+(28*(x.n+1)^4+(slabNeed (foldedScratchOracleTask.pars x)).cells) ≤ lim.space at h
  omega

/-- Transfer the slab's requirements to its actual free cursor and
callee depth. This accounts for the workspace exactly once. -/
theorem oracleLightPhysicalWorkspaceNeed_stage {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst} (hp : 0 < x.p)
    (hsn : x.s ≤ x.n)
    (hMiddle : 3*(oracleUnitPackedLayout x 0 hp).middleBits ≤ Nat.log 2 x.n+1)
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
    (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) := by
  intro M dim free
  let slab := slabNeed (foldedScratchOracleTask.pars x)
  have hFree : free ≤ fr+28*(x.n+1)^4 :=
    oracleLightPhysicalScratchWorkspace_fits x hp (lim := { lim with space := fr+28*(x.n+1)^4 })
      hsn hMiddle le_rfl
  have hCells := hNeed.cells
  change fr+(28*(x.n+1)^4+slab.cells) ≤ lim.space at hCells
  have hDepth := hNeed.depth
  change d+max 6 (slab.depth+2) ≤ lim.depth at hDepth
  change slab.Ok lim free (d+2)
  refine ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans hNeed.word,by omega,hNeed.space,?_⟩
  have h := le_max_right 6 (slab.depth+2)
  omega

/-- Package the total workspace reservation with the nested slab budget.
The word bound protects the shared workspace addresses, the cells bound
reserves the outer workspace and slab memory together, and the cursor fits
inside the outer reservation before the slab Need is passed on. -/
theorem oracleLightPhysicalWorkspaceNeed_totalBudget {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst} (hp : 0 < x.p)
    (hsn : x.s ≤ x.n)
    (hMiddle : 3*(oracleUnitPackedLayout x 0 hp).middleBits ≤ Nat.log 2 x.n+1)
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
    (2*x.n : ℤ)^132 ≤ lim.word ∧
      fr+(28*(x.n+1)^4+(slabNeed (foldedScratchOracleTask.pars x)).cells) ≤ lim.space ∧
      free ≤ fr+28*(x.n+1)^4 ∧
      (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) := by
  intro M dim free
  refine ⟨oracleLightPhysicalWorkspaceNeed_word hNeed, hNeed.cells, ?_,
    oracleLightPhysicalWorkspaceNeed_stage hp hsn hMiddle hNeed⟩
  have hCursor : free ≤ fr+28*(x.n+1)^4 := by
    have h := oracleLightPhysicalScratchWorkspace_fits x hp hsn hMiddle
      (lim := { lim with space := fr+28*(x.n+1)^4 }) (fr := fr) (by simp)
    simpa using h
  exact hCursor

set_option maxHeartbeats 1500000 in
theorem oracleLightPhysicalWorkspaceProgram_solves
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabBody : Stmt} {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need} {Region : Type*}
    (hCutoff : 4 ≤ cutoff)
    (hSlabCode : core[e.slabs]? = some slabBody)
    (hLog : core[e.log]? = some walshPackingLogBody)
    (hDelta : core[e.delta]? = some (oracleLightDenseSweepDeltaBody e.blockCount))
    (hCount : core[e.blockCount]? = some walshRuntimeBlockCountBody)
    (hBits : core[e.bits]? = some blockBitsBody) (hPowers : core[e.powers]? = some powTableBody)
    (hFill : core[e.fill]? = some fillBody) (hQuot : core[e.quotient]? = some exactQuotientBody)
    (hSlabs : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr →
      (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) →
      ∀ (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p],
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
        let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
        (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) →
        (2*x.n : ℤ)^132 ≤ lim.word →
        OracleLightPhysicalWorkspaceStage x hp hn lim (oracleLightPhysicalWorkspaceProgram core e ++ R)
          (d+2) fr (slabTime (foldedScratchOracleTask.pars x)) slabBody source Region) :
    SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      (oracleLightPhysicalWorkspaceProgram core e) (core.length+10)
      (oracleLightPhysicalCollapsedClock (oracleLightPhysicalWorkspaceBuildTime slabTime))
      (oracleLightPhysicalWorkspaceNeed slabNeed) := by
  let need := oracleLightPhysicalWorkspaceNeed slabNeed
  let linked := core ++ oracleLightPhysicalWorkspaceProcedures core.length e
  have hLen : linked.length = core.length+5 := by simp [linked,oracleLightPhysicalWorkspaceProcedures]
  have hb : linked[core.length+4]? = some (oracleLightPhysicalWorkspaceProducerBody (core.length+3) e.slabs) := by
    unfold linked
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  rw [show core.length+10 = linked.length+5 by omega]
  refine oracleLightPhysicalCollapsedProgram_solves (core := linked) (pBuild := core.length+4)
    (pQuot := e.quotient) (Region := Region) (need := need)
    (buildTime := oracleLightPhysicalWorkspaceBuildTime slabTime)
    hb (getElem?_append_of_eq_some hQuot _) (fun pars => (by decide : 4 ≤ 6).trans (oracleLightPhysicalWorkspaceNeed_depth slabNeed pars)) ?_
  intro R lim d x source fr hPre hGuard hNeed hp hn _
  let P := oracleLightPhysicalWorkspaceProgram core e ++ R
  have hGuard' : (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) := hGuard
  have hD : d+5 < lim.depth := by
    have h := hNeed.depth
    have hD := oracleLightPhysicalWorkspaceNeed_depth slabNeed (foldedScratchOracleTask.pars x)
    change d+(oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).depth ≤ lim.depth at h
    omega
  have hFit := hGuard'.2
  have hn₂ : 2 ≤ x.n := by have h := hFit.1; omega
  have hPN : x.p ≤ x.n^2 :=
    hGuard'.1.1.1.trans (by simpa [pow_two] using Nat.le_mul_of_pos_right x.n hn)
  have hMid := oracleLightPhysicalTrialFits_middle hCutoff hFit
  have getSlot (i : ℕ) (hi : i < 5) :
      P[core.length+i]? = (oracleLightPhysicalWorkspaceProcedures core.length e)[i]? := by
    change (oracleLightPhysicalWorkspaceProgram core e ++ R)[core.length+i]? = _
    rw [List.getElem?_append_left (by
      unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
      simp [oracleLightPhysicalWorkspaceProcedures]
      omega)]
    exact oracleLightPhysicalWorkspaceProcedures_get core e i hi
  have wc : P[core.length+5]? = some oracleLightPhysicalFinishDescriptorBody :=
    getElem?_append_of_eq_some (oracleLightPhysicalWorkspaceWriter_get core e) R
  have ha : ∀ {i body}, core[i]? = some body → P[i]? = some body :=
    fun h => getElem?_append_of_eq_some (oracleLightPhysicalWorkspaceCore_get h) R
  obtain ⟨start,t,live,ht,hRun,hRet,hDesc,hReady,hHigh,hHighLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalScratchSetupZero_fromInput x hp (P := P) (d := d+2) (ready := Set.Ico 0 (fr : ℤ))
      ((getSlot 0 (by decide)).trans rfl) ((getSlot 1 (by decide)).trans rfl)
      ((getSlot 2 (by decide)).trans rfl) (ha hFill) (ha hLog) (ha hDelta) (ha hCount)
      (ha hBits) (ha hPowers) wc (by omega) hNeed.space hPre hn₂ hPN hMid
      (oracleLightPhysicalWorkspaceNeed_word hNeed) (oracleLightPhysicalWorkspaceNeed_cells hNeed)
  have hPrefix :=
    oracleLightPhysicalWorkspaceProducer_fromPrefix x hp hn (P := P) (d := d+1)
      (slabFuel := slabTime (foldedScratchOracleTask.pars x)+
        selectorPositivePowerTime ((oracleUnitPackedLayout x 0 hp).middleBits+
          (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
            (oracleUnitPackedLayout x 0 hp).middleBits))+75)
      ((getSlot 3 (by decide)).trans rfl) (ha hSlabCode) (by omega) hNeed.space
      (oracleLightPhysicalScratchWorkspace_fits x hp hPre.2.2.1 hMid (oracleLightPhysicalWorkspaceNeed_cells hNeed))
      ⟨start,t,live,ht,hRun,hRet,hDesc,hReady,hHigh,hHighLive,hPow,hPowLive,hKeep⟩
      (hSlabs R lim d x source fr hPre hGuard' hp hn
        (oracleLightPhysicalWorkspaceNeed_stage hp hPre.2.2.1 hMid hNeed)
        (oracleLightPhysicalWorkspaceNeed_word hNeed))
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  have hClock : oracleLightPhysicalWorkspaceBuildTime slabTime (foldedScratchOracleTask.pars x) =
      oracleLightPhysicalResultSetupTime x.n x.s x.p+fillTime (x.len*(2*dim+1))+96+
        (slabTime (foldedScratchOracleTask.pars x)+selectorPositivePowerTime dim+75)+35 := by
    change oracleLightPhysicalResultSetupTime x.n x.s x.p+slabTime (foldedScratchOracleTask.pars x)+
      (fillTime (x.len*(2*dim+1))+selectorPositivePowerTime dim+206) = _
    omega
  rw [hClock]
  exact hPrefix

/-- The linked scratch program, with a verified slab stage and its
charged clock, yields the fixed unconditional APSP endpoint. -/
theorem fullFoldAPSP_of_physicalWorkspaceProgram
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      (oracleLightPhysicalWorkspaceProgram core e) (core.length+10)
      (oracleLightPhysicalCollapsedClock (oracleLightPhysicalWorkspaceBuildTime slabTime))
      (oracleLightPhysicalWorkspaceNeed slabNeed))
    (hNeed : PolyNeedN slabNeed)
    (hSlabCharge : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_physicalGuardProgram hSolve (oracleLightPhysicalWorkspaceNeed_poly hNeed) (oracleLightPhysicalScratchPipeline_charge hSlabCharge)

/-- Link the workspace stage, apply the prime-scheduled host ledger to
its actual clock, and run the fixed APSP reduction. -/
theorem fullFoldAPSP_of_physicalWorkspaceStage
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabBody : Stmt} {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need} {Region Job : Type*}
    (hCutoff : 4 ≤ cutoff)
    (hSlabCode : core[e.slabs]? = some slabBody)
    (hLog : core[e.log]? = some walshPackingLogBody)
    (hDelta : core[e.delta]? = some (oracleLightDenseSweepDeltaBody e.blockCount))
    (hCount : core[e.blockCount]? = some walshRuntimeBlockCountBody)
    (hBits : core[e.bits]? = some blockBitsBody) (hPowers : core[e.powers]? = some powTableBody)
    (hFill : core[e.fill]? = some fillBody) (hQuot : core[e.quotient]? = some exactQuotientBody)
    (hSlabs : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr →
      (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) →
      ∀ (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p],
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
        let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
        (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) →
        (2*x.n : ℤ)^132 ≤ lim.word →
        OracleLightPhysicalWorkspaceStage x hp hn lim (oracleLightPhysicalWorkspaceProgram core e ++ R)
          (d+2) fr (slabTime (foldedScratchOracleTask.pars x)) slabBody source Region)
    (hNeed : PolyNeedN slabNeed)
    (hWork : WalshHostWorkBound Job slabTime (fun p => p ≠ 1)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  have hNonunit : WalshHostWorkBound Job (oracleLightNonunitFuel slabTime) (fun p => p ≠ 1) := by
    intro threshold inflation degree hThreshold hInflation
    obtain ⟨slots,otherC,routeC,hC,hBudget⟩ := hWork threshold inflation degree hThreshold hInflation
    refine ⟨slots,otherC,routeC,hC,?_⟩
    filter_upwards [hBudget] with n hBudget
    intro U hU hDegree s guard floor factors hLen hPool hRun
    simpa [oracleLightNonunitFuel,hRun] using hBudget U hU hDegree factors hLen hPool hRun
  exact fullFoldAPSP_of_physicalWorkspaceProgram
    (oracleLightPhysicalWorkspaceProgram_solves hCutoff hSlabCode hLog hDelta hCount hBits
      hPowers hFill hQuot hSlabs) hNeed
    (walshHostOracle_charge_of_work hNonunit (by
      intro n U p hp
      have hp' : p = 1 := Classical.not_not.mp hp
      simp [oracleLightNonunitFuel,hp']))

end APSPResearch

end

/-! ### merged from `OracleLightLowRaggedReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators

/-- Pass the restored bank directly from the ragged decoder to the full
low readout. The last two arguments are the ragged bank and length bases. -/
def oracleLightRaggedToLowReadoutBody (pRestore pReadout : ℕ) : Stmt :=
  .call pRestore [v 11,v 3,v 0 *' v 2,v 4,v 12] 13 ;;
  .call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 0

/-- Compose the actual decoder and readout at the same native heap. -/
private theorem lowRaggedToReadout_compose
    {lim : Limits} {P : Program}
    {d pRestore pReadout pFill pPair pTables pPrepare
      endpoints table copies dense width sizes weights dst sites translations pas ragged lengths tR tL : ℕ}
    {μ : ℕ → ℤ} {restored low : State} {ready live final : Set ℤ}
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pFill pPair))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hDepth : d < lim.depth)
    (hWord : ∀ x ∈ [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
      ragged,lengths,endpoints*copies], (x : ℤ) ≤ lim.word)
    (hRestore : OracleNativeInitializedExec lim P (d+1) (selectorLowRaggedRestoreZeroBody pFill pPair)
      ⟨frame [ragged,dense,endpoints*copies,width,lengths],μ⟩ restored tR ready live)
    (hLow : OracleNativeInitializedExec lim P (d+1) (oracleLightFullFoldLowReadoutBody pTables pPrepare)
      ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas],restored.mem⟩
      low tL live final) :
    ∃ out, OracleNativeInitializedExec lim P d (oracleLightRaggedToLowReadoutBody pRestore pReadout)
      ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,ragged,lengths],μ⟩
      out ((9+tR)+(13+tL)) ready final ∧ out.mem = low.mem := by
  let start : State := ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
    ragged,lengths],μ⟩
  let mid : State := ⟨Function.update start.loc 13 (restored.loc 0),restored.mem⟩
  let out : State := ⟨Function.update mid.loc 0 (low.loc 0),low.mem⟩
  have hEndpoint := hWord endpoints (by simp)
  have hTable := hWord table (by simp)
  have hCopies := hWord copies (by simp)
  have hDense := hWord dense (by simp)
  have hWidth := hWord width (by simp)
  have hSizes := hWord sizes (by simp)
  have hWeights := hWord weights (by simp)
  have hDst := hWord dst (by simp)
  have hSites := hWord sites (by simp)
  have hTranslations := hWord translations (by simp)
  have hPas := hWord pas (by simp)
  have hRagged := hWord ragged (by simp)
  have hLengths := hWord lengths (by simp)
  have hJobs : (endpoints : ℤ)*copies ≤ lim.word := by
    simpa [Nat.cast_mul] using hWord (endpoints*copies) (by simp)
  have hJobs0 : 0 ≤ (endpoints : ℤ)*copies := by positivity
  have hFirst : OracleNativeInitializedExec lim P d
      (.call pRestore [v 11,v 3,v 0 *' v 2,v 4,v 12] 13) start mid (9+tR) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hr
    · exact hDepth
    · simpa [start,frame,Expr.val,Op.eval,Nat.cast_mul] using hRestore
  have hSecond : OracleNativeInitializedExec lim P d
      (.call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 0)
      mid out (13+tL) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [mid,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hl
    · exact hDepth
    · simpa [mid,start,frame,Expr.val] using hLow
  exact ⟨out,.seq hFirst hSecond,rfl⟩

set_option maxHeartbeats 1600000 in
/-- The actual ragged-to-low body restores the active coefficients,
builds the endpoint's tables and records, and writes the exact low
numerator at each original endpoint ordinal. -/
theorem oracleLightRaggedToLowReadout_ends
    {lim : Limits} {P : Program}
    {d pRestore pReadout pZero pRestoreCore pRestorePair pStrip
      pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pGlobal pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR ragged dense table sizes weights pas lengths dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hM : 0 < M)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B : ℤ) (hB : 0 ≤ B) (hBW : B ≤ lim.word)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pZero pRestoreCore))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hZero : P[pZero]? = some fillBody)
    (hRestore : P[pRestoreCore]? = some (selectorLowRaggedRestoreBody pRestorePair))
    (hPair : P[pRestorePair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pGlobal))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+7 < lim.depth) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let jobs := endpoints*copies
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
    let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
    let len (i : ℕ) := width-card i
    let active (j : ℕ) := len (j%copies)
    let packed := selectorLowRaggedPrefix active jobs
    let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    let read (e : ℕ) (c : Fin copies) (side : Bool) (i : ℕ) :=
      if he : e < endpoints then coeff ⟨e,he⟩ c side i else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let W := (2 : ℤ)^sites
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    let countTime := selectorLowChannelCardinalityTime sites translations width+
      selectorLowResidualWeightsTime sites width+prepTime+31
    ragged+packed ≤ lim.space → lengths+jobs ≤ lim.space →
    dense+bankLen ≤ lim.space → dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    sizes+copies ≤ lim.space → weights+width ≤ lim.space → pas+(sites+2) ≤ lim.space →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart ragged packed dense bankLen → Apart lengths jobs dense bankLen →
    Apart sizes copies weights width → Apart sizes copies pas (sites+2) →
    Apart weights width pas (sites+2) →
    Apart dense bankLen sizes copies → Apart dense bankLen weights width →
    Apart dense bankLen pas (sites+2) → Apart dense bankLen table (12*endpoints) →
    Apart table (12*endpoints) sizes copies → Apart table (12*endpoints) weights width →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints dense bankLen →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i else 0) →
    (∀ (e : Fin endpoints) (c : Fin copies) side i, i < len c.val → |coeff e c side i| ≤ B) →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width+countTime+22 ∧
      OracleNativeInitializedExec lim P d (oracleLightRaggedToLowReadoutBody pRestore pReadout)
        ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,ragged,lengths],μ⟩
        out t ready final ∧ oracleLightDenseSpan final dst endpoints ∧
        (∀ e : Fin endpoints, out.mem (dst+e.val) = value e) ∧
        ∀ z, Outside dst endpoints z → Outside dense bankLen z → Outside table (12*endpoints) z →
          Outside sizes copies z → Outside weights width z → Outside pas (sites+2) z →
          out.mem z = μ z := by
  intro sites width translations copies jobs chunk bankLen rank card len active packed coeff read value W
    prepTime countTime hRagged hLength hDense hDst hTable hSizes hWeight hPas hPow hShift hChunk hTwice
    hRD hLD hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT hDB hDC hDW hLiveR hLiveLen hLen hRead hCoeff hValue
    hDot hCopyWord hBatchWord
  have hSpace := std.space_le
  have hWidthPos : 0 < width := (selectorLowFullFoldCutoff_legal hM).1
  have hSmall : (2 : ℤ) ≤ lim.word := by omega
  have hEq : jobs*(2*width) = bankLen := by simp only [jobs,bankLen,chunk,Nat.mul_assoc]
  have hEq' : (endpoints*copies)*(2*width) = bankLen := hEq
  obtain ⟨restored,tR,live,hTimeR,hTraceR,hLiveB,hBank,hRestoreKeep⟩ :=
    oracleLightSelectorLowRaggedRestoreZero_ranked_ends (μ := μ) (ready := ready)
      (d := d+1) (requests := endpoints) (copies := copies) (width := width)
      (ragged := ragged) (dense := dense) (lengths := lengths) (fun _ c => len c)
      (fun e c side i (_ : ZMod 1) => read e c side i) hZero hRestore hPair hStrip
      (by omega : (d+1)+2 < lim.depth) hSpace hSmall hTwice hRagged
      (by simpa only [hEq'] using hDense) hLength (by simpa only [hEq'] using hRD)
      (by simpa only [hEq'] using hLD) hLiveR hLiveLen (fun j hj => ⟨Nat.sub_le ..,hLen j hj⟩) hRead
  have hBank' (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width) (hi : i.val < len c.val) :
      restored.mem (dense+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) = coeff e c side i.val := by
    simpa [read,e.isLt] using hBank e c side i hi
  have hReadRow (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) (hi : i < len c.val) :
      restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width c.val side+i) = coeff e c side i := by
    let index : Fin width := ⟨i,lt_of_lt_of_le hi (Nat.sub_le ..)⟩
    have h := hBank' e c side index hi
    rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val] at h
    have hAddr : dense+e.val*(copies*(2*(width*1)))+
        ((2*c.val+(if side then (1 : Fin 2) else 0).val)*(width*1)+(0 : Fin 1).val+1*index.val) =
      selectorLowScalarMatchedRow (dense+e.val*chunk) width c.val side+i := by
      cases side <;> simp [selectorLowScalarMatchedRow,chunk,index] <;> ring
    rw [← hAddr,← Nat.add_assoc]
    simpa only [Nat.add_assoc] using h
  have hReadWord (e : Fin endpoints) (i : ℕ) (hi : i < copies) (j : ℕ) (hj : j < len i) :
      |restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width i false+j)| ≤ B ∧
      |restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width i true+j)| ≤ B ∧
      |lowRunResidualWeight sites (card i+j) width| ≤ W := by
    exact ⟨by rw [hReadRow e ⟨i,hi⟩ false j hj]; exact hCoeff e ⟨i,hi⟩ false j hj,
      by rw [hReadRow e ⟨i,hi⟩ true j hj]; exact hCoeff e ⟨i,hi⟩ true j hj,
      lowRunResidualWeight_abs_le sites (card i+j) width⟩
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWW : W ≤ lim.word := by exact_mod_cast hPow
  have hReadyB : oracleLightDenseSpan live dense bankLen := by simpa only [hEq'] using hLiveB
  obtain ⟨low,tL,final,hTimeL,hTraceL,hSpan,hExact,_,hReadoutKeep⟩ :=
    oracleLightFullFoldLowReadout_ends (d := d+1) (μ := restored.mem) (ready := live) hM factors B W
      ht hp hCards hWeights hBinom hFill hRecords hRow he hLoad hRun hb hc hd std (by omega)
      hB hW hBW hWW hDense hDst hTable hSizes hWeight hPas hPow hShift hChunk hTwice
      hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT hDB hDC hDW hReadyB hValue hBank' hReadWord
      hDot hCopyWord hBatchWord
  have hJobs : jobs ≤ bankLen := by
    rw [← hEq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSiteWord : (sites : ℤ) ≤ lim.word := by omega
  have hWord : ∀ x ∈ [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
      ragged,lengths,endpoints*copies], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨out,hTrace,hMem⟩ := lowRaggedToReadout_compose hr hl (by omega) hWord hTraceR hTraceL
  change tL ≤ countTime at hTimeL
  change tR ≤ selectorLowRaggedRestoreZeroTime jobs width at hTimeR
  refine ⟨out,(9+tR)+(13+tL),final,by omega,hTrace,hSpan,(fun e => hMem ▸ hExact e),?_⟩
  intro z hd hDense hTable hSizes hWeight hPas
  rw [hMem]
  exact (hReadoutKeep z hd hTable hSizes hWeight hPas).trans (hRestoreKeep z (by simpa only [hEq'] using hDense))

/-- Compile the entire ragged decoder and low readout as the continuation
of the raw scatter. Return the exact singleton-translation numerator
slab in the order required by the count finisher. -/
theorem oracleLightRaggedToLowReadout_compiled
    {w : ℕ} (S : Compiler.Setting w)
    {d stack entry pos rawFuel tail pRestore pReadout requests dim dst cost T : ℕ}
    {start out : State} {initial mid : ℤ → BitVec w} {ready final : Set ℤ}
    (low : Fin requests → ℤ → ℤ)
    (hRaw : EndStatement.exec S.code ((tail+Compiler.stepsPerStep S.disp*T)+rawFuel) entry initial =
      EndStatement.exec S.code (tail+Compiler.stepsPerStep S.disp*T) pos mid)
    (hStart : Compiler.Start S d (oracleLightRaggedToLowReadoutBody pRestore pReadout) start pos stack mid)
    (hTrace : OracleNativeInitializedExec S.lim S.P d (oracleLightRaggedToLowReadoutBody pRestore pReadout)
      start out cost ready final)
    (hCost : cost ≤ T) :
    let runs := 2*dim+1
    let endpoints := requests*runs
    let rank : Fin requests × Fin runs ≃ Fin endpoints := finProdFinEquiv
    oracleLightDenseSpan final dst endpoints →
    (∀ e : Fin endpoints, out.mem (dst+e.val) = low (rank.symm e).1 (((rank.symm e).2.val : ℤ)-dim)) →
    ∃ (last : ℤ → BitVec w) (done : State) (slack : ℕ),
      slack ≤ Compiler.stepsPerStep S.disp*T ∧ Compiler.Framed S.toSizes done stack last ∧
      oracleLightDenseSpan final dst endpoints ∧
      (∀ (q : Fin requests) (i j : Fin 1) (r : Fin runs),
        done.mem (dst+q.val*runs+(selectorTranslatedRunRank 1 1 runs (i,j,r)).val) =
          low q ((r.val : ℤ)-dim)) ∧
      EndStatement.exec S.code ((tail+Compiler.stepsPerStep S.disp*T)+rawFuel) entry initial =
        EndStatement.exec S.code (tail+slack)
          (pos+(oracleLightRaggedToLowReadoutBody pRestore pReadout).size S.F) last := by
  intro runs endpoints rank hSpan hExact
  obtain ⟨last,done,slack,hSlack,hDone,hFrame,hExec⟩ := oracleCompiledContinuation_reserved
    (Q := fun b => b = out) S hRaw hStart ⟨out,cost,hTrace.exec,hCost,rfl⟩
  subst done
  refine ⟨last,out,slack,hSlack,hFrame,hSpan,?_,hExec⟩
  intro q i j r
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
  have hOrdinal : (rank (q,r)).val = q.val*runs+r.val := by
    change r.val+runs*q.val = _
    ring
  simpa [hOrdinal,selectorTranslatedRunRank_val,hi,hj,Nat.add_assoc] using hExact (rank (q,r))

end APSPResearch

end

/-! ### merged from `OracleLightLowWorkspaceReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The low producer's layout starts with a seven-word header, followed
by the width-strided coefficient bank, endpoint records, cards,
residual weights, and reusable Pascal row. -/
def oracleLightLowWorkspaceHeader
    (endpoints copies width sites translations ragged lengths : ℕ) : List ℤ :=
  [endpoints,copies,width,sites,translations,ragged,lengths]

def oracleLightLowWorkspaceArg (i : ℕ) : Expr := M (v 12 +' k i)

def oracleLightLowWorkspaceDense : Expr := v 12 +' k 7

def oracleLightLowWorkspaceTable : Expr :=
  oracleLightLowWorkspaceDense +'
    ((oracleLightLowWorkspaceArg 0 *' oracleLightLowWorkspaceArg 1) *' (k 2 *' oracleLightLowWorkspaceArg 2))

def oracleLightLowWorkspaceSizes : Expr := oracleLightLowWorkspaceTable +' k 12 *' oracleLightLowWorkspaceArg 0

def oracleLightLowWorkspaceWeights : Expr := oracleLightLowWorkspaceSizes +' oracleLightLowWorkspaceArg 1

def oracleLightLowWorkspacePascal : Expr := oracleLightLowWorkspaceWeights +' oracleLightLowWorkspaceArg 2

def oracleLightLowWorkspaceReadoutArgs : List Expr :=
  [oracleLightLowWorkspaceArg 0,oracleLightLowWorkspaceTable,oracleLightLowWorkspaceArg 1,
    oracleLightLowWorkspaceDense,oracleLightLowWorkspaceArg 2,oracleLightLowWorkspaceSizes,
    oracleLightLowWorkspaceWeights,v 9,oracleLightLowWorkspaceArg 3,oracleLightLowWorkspaceArg 4,
    oracleLightLowWorkspacePascal,oracleLightLowWorkspaceArg 5,oracleLightLowWorkspaceArg 6]

/-- The low readout consumes the prepared physical workspace ABI and
writes straight to its existing low slab base in slot nine. -/
def oracleLightLowWorkspaceReadoutBody (pLow : ℕ) : Stmt :=
  .call pLow oracleLightLowWorkspaceReadoutArgs 0

def oracleLightLowWorkspaceReadoutOverhead : ℕ :=
  (oracleLightLowWorkspaceReadoutArgs.map Expr.cost).sum+2

private theorem oracleLightLowWorkspaceArg_reads {a : State} {ready : Set ℤ} {i : ℕ}
    (h : oracleLightDenseSpan ready (a.loc 12) 7) (hi : i < 7) :
    OracleNativeExpressionReads a ready (oracleLightLowWorkspaceArg i) := by
  refine ⟨⟨trivial,trivial⟩,?_⟩
  exact h i (by positivity) (by exact_mod_cast hi)

set_option maxHeartbeats 1500000 in
/-- Derive workspace addresses from the actual header reads and execute
the ragged readout at that ABI. Every cell below free other than the low
output remains unchanged, and the workspace argument registers survive. -/
theorem oracleLightLowWorkspaceReadout_fromRun_ends
    {lim : Limits} {P : Program} {d pLow pRestore pReadout desc lo hi powers free
      endpoints copies width sites translations ragged lengths tick : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (original : List ℤ) (hOriginal : original.length = 8)
    (value : Fin endpoints → ℤ)
    (hCode : P[pLow]? = some (oracleLightRaggedToLowReadoutBody pRestore pReadout))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwelve : (12 : ℤ) ≤ lim.word)
    (hWPos : 0 < width) (hTwice : 2*(width : ℤ) ≤ lim.word) (hLowEnd : lo+endpoints ≤ free)
    (hHeader : Seg μ free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths))
    (hHeaderLive : oracleLightDenseSpan ready free 7) :
    let dense := free+7
    let table := dense+(endpoints*copies)*(2*width)
    let sizes := table+12*endpoints
    let weights := sizes+copies
    let pas := weights+width
    let args : List ℤ := original ++ ([(desc : ℤ),lo,hi,powers,free] : List ℤ)
    pas+sites+2 ≤ lim.space →
    (∃ low t final, t ≤ tick ∧
      OracleNativeInitializedExec lim P (d+1) (oracleLightRaggedToLowReadoutBody pRestore pReadout)
        ⟨frame [endpoints,table,copies,dense,width,sizes,weights,lo,sites,translations,pas,ragged,lengths],μ⟩
        low t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, low.mem (lo+e.val) = value e) ∧
      ∀ z, Outside lo endpoints z → Outside dense ((endpoints*copies)*(2*width)) z →
        Outside table (12*endpoints) z → Outside sizes copies z → Outside weights width z →
        Outside pas (sites+2) z → low.mem z = μ z) →
    ∃ out t final, t ≤ tick+oracleLightLowWorkspaceReadoutOverhead ∧
      OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
        ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, out.mem (lo+e.val) = value e) ∧
      (∀ z < free+7, Outside lo endpoints z → out.mem z = μ z) ∧
      ∀ j, 8 ≤ j → out.loc j = frame args j := by
  intro dense table sizes weights pas args hFit hWorker
  obtain ⟨low,t,final,hTime,hTrack,hSpan,hValue,hFrame⟩ := hWorker
  let start : State := ⟨frame args,μ⟩
  let out : State := ⟨Function.update start.loc 0 (low.loc 0),low.mem⟩
  have hFree : start.loc 12 = free := by
    simp [start,frame,args,List.getD_eq_getElem?_getD,hOriginal]
  have hLo : start.loc 9 = lo := by
    simp [start,frame,args,List.getD_eq_getElem?_getD,hOriginal]
  have hHeadEnd : free+7 ≤ lim.space := by dsimp [pas,weights,sizes,table,dense] at hFit; omega
  have hSafeArg (i : ℕ) (hi' : i < 7) : (oracleLightLowWorkspaceArg i).Safe lim start := by
    simp only [oracleLightLowWorkspaceArg,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hFree,true_and]
    rw [abs_of_nonneg (by positivity)]
    omega
  let header := oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths
  have hArgValue (i : ℕ) (hi' : i < 7) :
      (oracleLightLowWorkspaceArg i).val start = header[i]'(by simpa [header,oracleLightLowWorkspaceHeader] using hi') := by
    have hi'' : i < header.length := by simpa [header,oracleLightLowWorkspaceHeader] using hi'
    change μ (start.loc 12+(i : ℤ)).toNat = header[i]
    rw [hFree,← Nat.cast_add,Int.toNat_natCast]
    exact hHeader.get hi''
  have a0 : (oracleLightLowWorkspaceArg 0).val start = (endpoints : ℤ) := hArgValue 0 (by decide)
  have a1 : (oracleLightLowWorkspaceArg 1).val start = (copies : ℤ) := hArgValue 1 (by decide)
  have a2 : (oracleLightLowWorkspaceArg 2).val start = (width : ℤ) := hArgValue 2 (by decide)
  have a3 : (oracleLightLowWorkspaceArg 3).val start = (sites : ℤ) := hArgValue 3 (by decide)
  have a4 : (oracleLightLowWorkspaceArg 4).val start = (translations : ℤ) := hArgValue 4 (by decide)
  have a5 : (oracleLightLowWorkspaceArg 5).val start = (ragged : ℤ) := hArgValue 5 (by decide)
  have a6 : (oracleLightLowWorkspaceArg 6).val start = (lengths : ℤ) := hArgValue 6 (by decide)
  have vDense : oracleLightLowWorkspaceDense.val start = (dense : ℤ) := by
    simp [oracleLightLowWorkspaceDense,Expr.val,Op.eval,hFree,dense]
  have vTable : oracleLightLowWorkspaceTable.val start = (table : ℤ) := by
    simp [oracleLightLowWorkspaceTable,Expr.val,Op.eval,vDense,a0,a1,a2,table,Nat.cast_add,Nat.cast_mul]
  have vSizes : oracleLightLowWorkspaceSizes.val start = (sizes : ℤ) := by
    simp [oracleLightLowWorkspaceSizes,Expr.val,Op.eval,vTable,a0,sizes,Nat.cast_add,Nat.cast_mul]
  have vWeights : oracleLightLowWorkspaceWeights.val start = (weights : ℤ) := by
    simp [oracleLightLowWorkspaceWeights,Expr.val,Op.eval,vSizes,a1,weights,Nat.cast_add]
  have vPas : oracleLightLowWorkspacePascal.val start = (pas : ℤ) := by
    simp [oracleLightLowWorkspacePascal,Expr.val,Op.eval,vWeights,a2,pas,Nat.cast_add]
  have hEval :
      oracleLightLowWorkspaceReadoutArgs.map (·.val start) =
      [(endpoints : ℤ),table,copies,dense,width,sizes,weights,lo,sites,translations,pas,ragged,lengths] := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.map_cons,List.map_nil,
      a0,a1,a2,a3,a4,a5,a6,vDense,vTable,vSizes,vWeights,vPas,Expr.val,hLo]
  have hReads (e : Expr) (he : e ∈ oracleLightLowWorkspaceReadoutArgs) :
      OracleNativeExpressionReads start ready e := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    have hInit (i : ℕ) (hi' : i < 7) := oracleLightLowWorkspaceArg_reads (a := start)
      (by simpa only [hFree] using hHeaderLive) hi'
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact hInit _ (by decide)
      | simp only [oracleLightLowWorkspaceDense,oracleLightLowWorkspaceTable,oracleLightLowWorkspaceSizes,
          oracleLightLowWorkspaceWeights,oracleLightLowWorkspacePascal,OracleNativeExpressionReads]
        repeat' first | apply And.intro | exact hInit _ (by decide) | trivial
        all_goals
          simp only [Expr.val,Op.eval,hFree]
          exact hHeaderLive _ (by decide) (by decide)
  have hJobs : endpoints*copies ≤ (endpoints*copies)*(2*width) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hBind : (endpoints*copies)*(2*width) ≤ lim.space := by
    dsimp [pas,weights,sizes,table,dense] at hFit
    omega
  have hJobWord : ((endpoints*copies : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hJobs.trans hBind)).trans hSpace
  have hWidthWord : ((2*width : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hTwice
  have hRecordWord : ((12*endpoints : ℕ) : ℤ) ≤ lim.word := by
    dsimp [pas,weights,sizes] at hFit
    omega
  have hBindWord : (((endpoints*copies)*(2*width) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hBind).trans hSpace
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  have hDense : oracleLightLowWorkspaceDense.Safe lim start := by
    refine ⟨trivial,show (7 : ℤ) ≤ lim.word by omega,?_⟩
    change |oracleLightLowWorkspaceDense.val start| ≤ lim.word
    rw [vDense,abs_of_nonneg (by positivity)]
    dsimp [pas,weights,sizes,table] at hFit
    omega
  have hBank : ((oracleLightLowWorkspaceArg 0 *' oracleLightLowWorkspaceArg 1) *'
      (k 2 *' oracleLightLowWorkspaceArg 2)).Safe lim start := by
    refine ⟨⟨hSafeArg 0 (by decide),hSafeArg 1 (by decide),?_⟩,
      ⟨hTwo,hSafeArg 2 (by decide),?_⟩,?_⟩
    · rw [a0,a1,Op.eval,abs_of_nonneg (by positivity)]
      exact_mod_cast hJobWord
    · simp only [Expr.val,Op.eval,a2]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hWidthWord
    · simp only [Expr.val,Op.eval,a0,a1,a2]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hBindWord
  have hTable : oracleLightLowWorkspaceTable.Safe lim start := by
    refine ⟨hDense,hBank,?_⟩
    change |oracleLightLowWorkspaceTable.val start| ≤ lim.word
    rw [vTable,abs_of_nonneg (by positivity)]
    dsimp [pas,weights,sizes] at hFit
    omega
  have hSizes : oracleLightLowWorkspaceSizes.Safe lim start := by
    refine ⟨hTable,⟨hTwelve,hSafeArg 0 (by decide),?_⟩,?_⟩
    · simp only [Expr.val,Op.eval,a0]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hRecordWord
    · change |oracleLightLowWorkspaceSizes.val start| ≤ lim.word
      rw [vSizes,abs_of_nonneg (by positivity)]
      dsimp [pas,weights] at hFit
      omega
  have hWeights : oracleLightLowWorkspaceWeights.Safe lim start := by
    refine ⟨hSizes,hSafeArg 1 (by decide),?_⟩
    change |oracleLightLowWorkspaceWeights.val start| ≤ lim.word
    rw [vWeights,abs_of_nonneg (by positivity)]
    dsimp [pas] at hFit
    omega
  have hPas : oracleLightLowWorkspacePascal.Safe lim start := by
    refine ⟨hWeights,hSafeArg 2 (by decide),?_⟩
    change |oracleLightLowWorkspacePascal.val start| ≤ lim.word
    rw [vPas,abs_of_nonneg (by positivity)]
    omega
  have hSafe (e : Expr) (he : e ∈ oracleLightLowWorkspaceReadoutArgs) : e.Safe lim start := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hSafeArg _ (by decide) | assumption | trivial
  have hCall : OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
      start out (oracleLightLowWorkspaceReadoutOverhead+t) ready final :=
    .call hSafe hReads hCode hDepth (by rw [hEval]; exact hTrack)
  refine ⟨out,_,final,by omega,hCall,hSpan,hValue,?_,?_⟩
  · intro z hz hOff
    apply hFrame z hOff
    all_goals unfold Outside
    all_goals dsimp [pas,weights,sizes,table,dense]; omega
  · intro j hj
    simp [out,start,Function.update_of_ne (show j ≠ 0 by omega)]

/-- The prefix's original zeroed or accumulated high slab, powers,
descriptor, and source prefix survive the low stage. -/
theorem oracleLightLowWorkspace_preserve
    {lo hi powers desc free endpoints bits : ℕ}
    {μ₀ μ after : ℕ → ℤ} {ready final : Set ℤ}
    (highWords powerWords fields : List ℤ)
    (hHiLen : highWords.length = endpoints) (hPowerLen : powerWords.length = bits)
    (hDescLen : fields.length = 8)
    (hLo : lo+endpoints ≤ hi) (hHi : hi+endpoints ≤ powers)
    (hPower : powers+bits ≤ desc) (hDesc : desc+8 ≤ free)
    (hFrame : ∀ z < free, Outside lo endpoints z → after z = μ z)
    (hLive : ready ⊆ final)
    (hHigh : Seg μ hi highWords) (hPowers : Seg μ powers powerWords) (hFields : Seg μ desc fields)
    (hHighLive : oracleLightDenseSpan ready hi endpoints)
    (hPowerLive : oracleLightDenseSpan ready powers bits)
    (hFieldsLive : oracleLightDenseSpan ready desc 8)
    (hKept : Kept μ₀ μ lo) :
    Seg after hi highWords ∧ Seg after powers powerWords ∧ Seg after desc fields ∧
      oracleLightDenseSpan final hi endpoints ∧ oracleLightDenseSpan final powers bits ∧
      oracleLightDenseSpan final desc 8 ∧ Kept μ₀ after lo := by
  have kept (addr count i : ℕ) (hLeft : lo+endpoints ≤ addr) (hRight : addr+count ≤ free)
      (hi : i < count) : after (addr+i) = μ (addr+i) :=
    hFrame _ (by omega) (by unfold Outside; omega)
  refine ⟨hHigh.congr ?_,hPowers.congr ?_,hFields.congr ?_,
    (fun i hi hI => hLive (hHighLive i hi hI)),
    (fun i hi hI => hLive (hPowerLive i hi hI)),
    (fun i hi hI => hLive (hFieldsLive i hi hI)),?_⟩
  · intro i hi'
    exact kept hi endpoints i hLo (by omega) (by simpa only [hHiLen] using hi')
  · intro i hi'
    exact kept powers bits i (by omega) (by omega) (by simpa only [hPowerLen] using hi')
  · intro i hi'
    exact kept desc 8 i (by omega) hDesc (by simpa only [hDescLen] using hi')
  · intro z hz
    exact (hFrame z (by omega) (Or.inl hz)).trans (hKept z hz)

/-- Write the low header into the seven cells at the workspace cursor.
The caller can then use the original thirteen-word ABI unchanged. -/
def oracleLightLowWorkspaceHeaderBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4,v 5,v 6,v 7]

theorem oracleLightLowWorkspaceHeader_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d oracleLightLowWorkspaceHeaderBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d oracleLightLowWorkspaceHeaderBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 7 := by
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  change oracleLightDenseSpan final (a.loc 0+0) 7 at hSpan
  exact ⟨final,hTrack,by simpa using hSpan⟩

set_option maxHeartbeats 1500000 in
/-- Run the concrete checked ragged restore and low readout in workspace
scratch. Only the low slab is written below the incoming scratch cursor. -/
theorem oracleLightLowWorkspaceReadout_ends
    {lim : Limits} {P : Program}
    {d pLow pRestore pReadout pZero pRestoreCore pRestorePair pStrip
      pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pGlobal pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR ragged lengths desc lo hi powers free : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (original : List ℤ) (hOriginal : original.length = 8)
    (hM : 0 < M)
    (hCode : P[pLow]? = some (oracleLightRaggedToLowReadoutBody pRestore pReadout))
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B : ℤ) (hB : 0 ≤ B) (hBW : B ≤ lim.word)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pZero pRestoreCore))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hZero : P[pZero]? = some fillBody)
    (hRestore : P[pRestoreCore]? = some (selectorLowRaggedRestoreBody pRestorePair))
    (hPair : P[pRestorePair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pGlobal))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+8 < lim.depth) (hTwelve : (12 : ℤ) ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let jobs := endpoints*copies
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let dense := free+7
    let table := dense+bankLen
    let sizes := table+12*endpoints
    let weights := sizes+copies
    let pas := weights+width
    let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
    let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
    let len (i : ℕ) := width-card i
    let active (j : ℕ) := len (j%copies)
    let packed := selectorLowRaggedPrefix active jobs
    let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    let read (e : ℕ) (c : Fin copies) (side : Bool) (i : ℕ) :=
      if he : e < endpoints then coeff ⟨e,he⟩ c side i else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let W := (2 : ℤ)^sites
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    let countTime := selectorLowChannelCardinalityTime sites translations width+
      selectorLowResidualWeightsTime sites width+prepTime+31
    ragged+packed ≤ lim.space → lengths+jobs ≤ lim.space →
    pas+sites+2 ≤ lim.space → lo+endpoints ≤ free →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart ragged packed dense bankLen → Apart lengths jobs dense bankLen →
    Seg μ free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) →
    oracleLightDenseSpan ready free 7 →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i else 0) →
    (∀ (e : Fin endpoints) (c : Fin copies) side i, i < len c.val → |coeff e c side i| ≤ B) →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    let args : List ℤ := original ++ ([(desc : ℤ),lo,hi,powers,free] : List ℤ)
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width+countTime+22+
        oracleLightLowWorkspaceReadoutOverhead ∧
      OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
        ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, out.mem (lo+e.val) = value e) ∧
      (∀ z < free+7, Outside lo endpoints z → out.mem z = μ z) ∧
      ∀ j, 8 ≤ j → out.loc j = frame args j := by
  intro sites width translations copies jobs chunk bankLen dense table sizes weights pas rank card len
    active packed coeff read value W prepTime countTime hRagged hLength hArena hLow hPow hShift hChunk
    hTwice hRD hLD hHeader hHeaderLive hRaggedLive hLengthsLive hLengthWords hRead hCoeff hValue
    hDot hCopy hBatch args
  have hDense : dense+bankLen ≤ lim.space := by dsimp [pas,weights,sizes,table] at hArena; omega
  have hTable : table+12*endpoints ≤ lim.space := by dsimp [pas,weights,sizes] at hArena; omega
  have hSizes : sizes+copies ≤ lim.space := by dsimp [pas,weights] at hArena; omega
  have hWeights' : weights+width ≤ lim.space := by dsimp [pas] at hArena; omega
  have hLo : lo+endpoints ≤ lim.space := by dsimp [pas,weights,sizes,table,dense] at hArena; omega
  have hPasFit : pas+(sites+2) ≤ lim.space := by omega
  have hCardPas : Apart sizes copies pas (sites+2) :=
    Or.inl (by dsimp only [pas,weights]; omega)
  have hBankCard : Apart dense bankLen sizes copies :=
    Or.inl (by dsimp only [sizes,table]; omega)
  have hBankWeights : Apart dense bankLen weights width :=
    Or.inl (by dsimp only [weights,sizes,table]; omega)
  have hBankPas : Apart dense bankLen pas (sites+2) :=
    Or.inl (by dsimp only [pas,weights,sizes,table]; omega)
  have hTableWeights : Apart table (12*endpoints) weights width :=
    Or.inl (by dsimp only [weights,sizes]; omega)
  have hLoDense : lo+endpoints ≤ dense := by dsimp only [dense]; omega
  have hLoTable : lo+endpoints ≤ table := by dsimp only [table]; omega
  have hLoSizes : lo+endpoints ≤ sizes := by dsimp only [sizes]; omega
  have hLoWeights : lo+endpoints ≤ weights := by dsimp only [weights]; omega
  have hRun := oracleLightRaggedToLowReadout_ends
    (d := d+1) (dense := dense) (ragged := ragged) (lengths := lengths)
    (table := table) (sizes := sizes) (weights := weights) (pas := pas) (dst := lo)
    hM factors B hB hBW hr hl hZero hRestore hPair hStrip ht hp hCards hWeights hBinom hFill hRecords
    hRow he hLoad hRun hb hc hd std (by omega)
    hRagged hLength hDense hLo hTable hSizes hWeights' hPasFit hPow hShift hChunk hTwice hRD hLD
    (Or.inl le_rfl) hCardPas (Or.inl le_rfl) hBankCard hBankWeights hBankPas (Or.inl le_rfl)
    (Or.inl le_rfl) hTableWeights (Or.inl hLoTable) (Or.inl hLoDense) (Or.inl hLoSizes) (Or.inl hLoWeights)
    hRaggedLive hLengthsLive hLengthWords hRead hCoeff hValue hDot hCopy hBatch
  have hEq : (endpoints*copies)*(2*width) = bankLen := by simp only [bankLen,chunk,Nat.mul_assoc]
  apply oracleLightLowWorkspaceReadout_fromRun_ends (desc := desc) (hi := hi) (powers := powers)
    (tick := selectorLowRaggedRestoreZeroTime jobs width+countTime+22)
    original hOriginal value hCode (by omega) std.space_le hTwelve
    (selectorLowFullFoldCutoff_legal hM).1 hTwice hLow hHeader hHeaderLive
  · rw [hEq]
    exact hArena
  · rw [hEq]
    exact hRun

/-- Produce the actual initialized header consumed at free. The writer
touches only those seven cells. -/
theorem oracleLightLowWorkspaceHeader_ends
    {lim : Limits} {P : Program} {d free endpoints copies width sites translations ragged lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hFit : free+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [endpoints,copies,width,sites,translations,ragged,lengths], (i : ℤ) ≤ lim.word) :
    ∃ out t final, t ≤ 37 ∧
      OracleNativeInitializedExec lim P d oracleLightLowWorkspaceHeaderBody
        ⟨frame [free,endpoints,copies,width,sites,translations,ragged,lengths],μ⟩ out t ready final ∧
      Seg out.mem free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
      oracleLightDenseSpan final free 7 ∧ SameOutside μ out.mem free 7 := by
  let args : List ℤ := [free,endpoints,copies,width,sites,translations,ragged,lengths]
  let words := oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths
  let es : List Expr := [v 1,v 2,v 3,v 4,v 5,v 6,v 7]
  have hAddr : (free : ℤ) ≤ lim.word := by omega
  have h1 := hArgs endpoints (by simp)
  have h2 := hArgs copies (by simp)
  have h3 := hArgs width (by simp)
  have h4 := hArgs sites (by simp)
  have h5 := hArgs translations (by simp)
  have h6 := hArgs ragged (by simp)
  have h7 := hArgs lengths (by simp)
  have hRun := selectorArenaEmit_ends (P := P) (d := d) args (v 0) free 0 es words μ rfl
    (by simpa [es] using hFit) hSpace (by intro mem; light_side [args]) (by
      intro i hi mem
      change i < 7 at hi
      interval_cases i <;> light_side [args,words,es,oracleLightLowWorkspaceHeader])
  obtain ⟨out,t,hExec,hTime,hPost⟩ := hRun
  obtain ⟨final,hTrack,hLive⟩ := oracleLightLowWorkspaceHeader_initialized (ready := ready) hExec
  refine ⟨out,t,final,hTime,?_,?_,?_,?_⟩
  · simpa only [args] using hTrack
  · simpa using hPost.1
  · simpa [args,frame] using hLive
  · simpa [es] using hPost.2

/-- Interpret the native low readout's flat endpoint as a block-major
request followed by its signed-run ordinal. -/
noncomputable def oracleLightPhysicalLowEndpointFactors
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    Fin (x.len*(2*(M+k)+1)) → Fin plan.shiftsL.length → Fin plan.shiftsR.length →
      LowRunFactors ℤ M k :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
  fun e i j =>
    let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm e
    (oracleUnitPackedLayout x p.1.val hp).physicalFullFoldRunFactors source hn plan i j
      ((p.2.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates

theorem oracleLightPhysicalLowEndpointFactors_at
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    ∀ (q : Fin x.len) (r : Fin (2*(M+k)+1)) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length),
      oracleLightPhysicalLowEndpointFactors x hp hn source plan sourceGates (finProdFinEquiv (q,r)) i j =
        (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
          ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates := by
  intro M k q r i j
  let rank := finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)
  change (oracleUnitPackedLayout x (rank.symm (rank (q,r))).1.val hp).physicalFullFoldRunFactors
    source hn plan i j (((rank.symm (rank (q,r))).2.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates = _
  rw [rank.symm_apply_apply]

/-- The coefficient bank for the physical low endpoints has a uniform
bound for either operand, including phase-local masks. -/
theorem oracleLightPhysicalLowEndpointFactors_coeff_abs_le
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    ∀ (e : Fin (x.len*(2*(M+k)+1))) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
      (side : Bool) (channel : Finset (LowRunSite M)) (degree : ℕ),
      let f := oracleLightPhysicalLowEndpointFactors x hp hn source plan sourceGates e i j
      |(lowRunChannelPolynomial side (if side then f.right else f.left) channel).coeff degree| ≤
        (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) := by
  intro M k e i j side channel degree f
  let qr := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm e
  have h := (oracleUnitPackedLayout x qr.1.val hp).physicalFullFoldRunFactors_channel_abs_le
    source hn plan i j ((qr.2.val : ℤ)-((M+k : ℕ) : ℤ)) channel degree true sourceGates
  cases side
  · exact h.1
  · exact h.2

/-- Convert a flat native low readout into request-major signed-run
cells while retaining the oracle's input prefix. -/
theorem oracleLightPhysicalLowReadout_cells
    {requests runs fr free lo : ℕ} {source input out : ℕ → ℤ} {ready : Set ℤ}
    (value : Fin requests → Fin runs → ℤ)
    (hInput : Kept source input fr) (hFree : fr ≤ free) (hLo : fr ≤ lo)
    (hFrame : ∀ z < free+7, Outside lo (requests*runs) z → out z = input z)
    (hLive : oracleLightDenseSpan ready lo (requests*runs : ℕ))
    (hValues : ∀ e : Fin (requests*runs),
      out (lo+e.val) = value (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2) :
    Kept source out fr ∧ oracleLightDenseSpan ready lo (requests*runs : ℕ) ∧
      ∀ (q : Fin requests) (r : Fin runs), out (lo+q.val*runs+r.val) = value q r := by
  refine ⟨fun z hz => (hFrame z (hz.trans_le (hFree.trans (Nat.le_add_right free 7)))
    (Or.inl (hz.trans_le hLo))).trans (hInput z hz),hLive,?_⟩
  intro q r
  have h := hValues (finProdFinEquiv (q,r))
  have hAddr : lo+(finProdFinEquiv (q,r)).val = lo+q.val*runs+r.val := by
    change lo+(r.val+runs*q.val) = _
    ac_rfl
  simpa only [hAddr,Equiv.symm_apply_apply] using h

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalProductCatalog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open APSP.PriceCertificate
open scoped Matrix

/-- Order each retained and omitted coordinate by its local locator,
then pack the regional direct sum into physical coordinates. -/
def oracleLightProductLocatorIndex {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (Q : ∀ i, WalshBandBlock (m i) (k i)) : Fin M ⊕ Fin K ≃ Fin (M+K) :=
  (Equiv.sumCongr em.symm ek.symm).trans
    ((Equiv.sigmaSumDistrib (fun i => Fin (m i)) (fun i => Fin (k i))).symm.trans
      ((Equiv.sigmaCongrRight (fun i => binaryLocatorIndex (m i) (k i) (Q i))).trans ep))

/-- Retained columns of the packed direct-sum locator. -/
def oracleLightProductLocator {M K : ℕ} (e : Fin M ⊕ Fin K ≃ Fin (M+K)) :
    WalshBandBlock M K :=
  ⟨Finset.univ.map ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩,by simp⟩

theorem oracleLightProductLocator_mem {M K : ℕ} (e : Fin M ⊕ Fin K ≃ Fin (M+K))
    (p : Fin (M+K)) : p ∈ (oracleLightProductLocator e).val ↔ ∃ i : Fin M, e (.inl i) = p := by
  simp only [oracleLightProductLocator, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem oracleLightProductLocator_local_mem {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (Q : ∀ i, WalshBandBlock (m i) (k i)) (i : I) (p : Fin (m i+k i)) :
    ep ⟨i,p⟩ ∈ (oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)).val ↔
      p ∈ (Q i).val := by
  rw [oracleLightProductLocator_mem]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : ep ⟨(em.symm j).1,binaryLocatorIndex (m (em.symm j).1)
        (k (em.symm j).1) (Q (em.symm j).1) (.inl (em.symm j).2)⟩ = ep ⟨i,p⟩ := hj
    generalize hA : em.symm j = a at hj'
    rcases a with ⟨b,t⟩
    change ep ⟨b,binaryLocatorIndex (m b) (k b) (Q b) (.inl t)⟩ = ep ⟨i,p⟩ at hj'
    have hs := ep.injective hj'
    have hFirst : b = i := congrArg Sigma.fst hs
    subst i
    have he := (Sigma.mk.inj_iff.mp hs).2.eq
    rw [← he]
    exact binaryLocatorIndex_left _ _ _ _
  · intro hp
    obtain ⟨t,rfl⟩ := (binaryLocatorIndex (m i) (k i) (Q i)).surjective p
    cases t with
    | inl j =>
      refine ⟨em ⟨i,j⟩,?_⟩
      have he := em.symm_apply_apply ⟨i,j⟩
      change ep ⟨(em.symm (em ⟨i,j⟩)).1, binaryLocatorIndex _ _ (Q (em.symm (em ⟨i,j⟩)).1)
        (.inl (em.symm (em ⟨i,j⟩)).2)⟩ = _
      rw [he]
    | inr j => exact (binaryLocatorIndex_right _ _ _ _ hp).elim

open Classical in
/-- Pack the block-diagonal encoder matrices into the physical layout. -/
noncomputable def oracleLightProductLocatorMatrices {I : Type*} [DecidableEq I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i)) : BinaryLocatorMatrixPair M K :=
  (Matrix.reindex em ep (Matrix.blockDiagonal' fun i => (pair i).1),
   Matrix.reindex ek ep (Matrix.blockDiagonal' fun i => (pair i).2))

open Classical in
theorem oracleLightProductLocator_good {I : Type*} [Fintype I] [DecidableEq I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i))
    (Q : ∀ i, WalshBandBlock (m i) (k i))
    (hGood : ∀ i, binaryLocatorGood (pair i) (Q i) = true) :
    binaryLocatorGood (oracleLightProductLocatorMatrices em ek ep pair)
      (oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)) = true := by
  let e := oracleLightProductLocatorIndex em ek ep Q
  let A := oracleLightProductLocatorMatrices em ek ep pair
  let S := oracleLightProductLocator e
  have hL (j : Fin M) : e (.inl j) ∈ S.val :=
    (oracleLightProductLocator_mem e _).mpr ⟨j,rfl⟩
  have hR (j : Fin K) : e (.inr j) ∉ S.val := by
    intro h
    obtain ⟨i,hi⟩ := (oracleLightProductLocator_mem e _).mp h
    have hh : (Sum.inl i : Fin M ⊕ Fin K) = .inr j := e.injective hi
    cases hh
  rw [binaryLocatorGood_iff_index A S e hL hR,Bool.and_eq_true_iff]
  have hLoc (i : I) := Bool.and_eq_true_iff.mp
    ((binaryLocatorGood_iff_index (pair i) (Q i) _ (binaryLocatorIndex_left _ _ _)
      (binaryLocatorIndex_right _ _ _)).mp (hGood i))
  constructor
  · unfold goodRestriction
    rw [decide_eq_true_eq]
    let f (i : I) (j : Fin (m i)) := binaryLocatorIndex (m i) (k i) (Q i) (.inl j)
    have hB := blockBinaryRestriction_isUnit (fun i => ((pair i).1).submatrix id (f i))
      (fun i => of_decide_eq_true (hLoc i).1)
    have hc := hB.map (Matrix.reindexRingEquiv (R := ZMod 2) em)
    convert hc using 1
    rw [← blockBinaryRestriction_submatrix]
    ext i j
    have hE : e (.inl j) = ep ⟨(em.symm j).1,f (em.symm j).1 (em.symm j).2⟩ := rfl
    change (Matrix.blockDiagonal' fun a => (pair a).1) (em.symm i) (ep.symm (e (.inl j))) = _
    rw [hE,Equiv.symm_apply_apply]
    rfl
  · unfold goodRestriction
    rw [decide_eq_true_eq]
    let f (i : I) (j : Fin (k i)) := binaryLocatorIndex (m i) (k i) (Q i) (.inr j)
    have hB := blockBinaryRestriction_isUnit (fun i => ((pair i).2).submatrix id (f i))
      (fun i => of_decide_eq_true (hLoc i).2)
    have hc := hB.map (Matrix.reindexRingEquiv (R := ZMod 2) ek)
    convert hc using 1
    rw [← blockBinaryRestriction_submatrix]
    ext i j
    have hE : e (.inr j) = ep ⟨(ek.symm j).1,f (ek.symm j).1 (ek.symm j).2⟩ := rfl
    change (Matrix.blockDiagonal' fun a => (pair a).2) (ek.symm i) (ep.symm (e (.inr j))) = _
    rw [hE,Equiv.symm_apply_apply]
    rfl

/-- A tuple of local catalog entries uniquely identifies its packed locator. -/
def oracleLightProductLocatorEmbedding {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    (∀ i, ↥(localCatalog i)) ↪ WalshBandBlock M K where
  toFun tuple := oracleLightProductLocator
    (oracleLightProductLocatorIndex em ek ep fun i => (tuple i).val)
  inj' := by
    intro left right h
    funext i
    apply Subtype.ext
    apply Subtype.ext
    ext p
    rw [← oracleLightProductLocator_local_mem em ek ep (fun j => (left j).val),
      ← oracleLightProductLocator_local_mem em ek ep (fun j => (right j).val)]
    exact Iff.of_eq (congrArg (fun Q : WalshBandBlock M K => ep ⟨i,p⟩ ∈ Q.val) h)

open Classical in
noncomputable def oracleLightProductCatalog {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    Finset (WalshBandBlock M K) :=
  Finset.univ.map (oracleLightProductLocatorEmbedding em ek ep localCatalog)

open Classical in
theorem oracleLightProductCatalog_card {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    (oracleLightProductCatalog em ek ep localCatalog).card =
      ∏ i, (localCatalog i).card := by
  simp [oracleLightProductCatalog, Fintype.card_pi]

open Classical in
theorem oracleLightProductCatalog_good {I : Type*} [Fintype I] [DecidableEq I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i))
    (hGood : ∀ i q, q ∈ localCatalog i → binaryLocatorGood (pair i) q = true)
    {q : WalshBandBlock M K} (hq : q ∈ oracleLightProductCatalog em ek ep localCatalog) :
    binaryLocatorGood (oracleLightProductLocatorMatrices em ek ep pair) q = true := by
  obtain ⟨tuple, _, rfl⟩ := Finset.mem_map.mp hq
  exact oracleLightProductLocator_good em ek ep pair (fun i => (tuple i).val)
    (fun i => hGood i _ (tuple i).property)

open Classical in
theorem oracleLightProductCatalog_density {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) :
    (∏ i, (81/1024 : ℝ) * ((m i+k i).choose (m i) : ℕ)) ≤
      (oracleLightProductCatalog em ek ep (fun i => selectorPhysicalGoodCatalog (m i) (k i))).card := by
  rw [oracleLightProductCatalog_card, Nat.cast_prod]
  exact Finset.prod_le_prod (fun i _ => by positivity)
    (fun i _ => selectorPhysicalGoodCatalog_density (m i) (k i))

open Classical in
/-- Both the locator choices and the ordinary-site bits factor over regions. -/
theorem oracleLightProductCatalog_width {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    selectorPhysicalBandWidth (oracleLightProductCatalog em ek ep localCatalog) =
      ∏ i, selectorPhysicalBandWidth (localCatalog i) := by
  have hK : K = ∑ i, k i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr ek).symm
  simp only [selectorPhysicalBandWidth, oracleLightProductCatalog_card, Finset.prod_mul_distrib]
  congr 1
  rw [hK, Finset.prod_pow_eq_pow_sum]

open Classical in
theorem oracleLightProductCatalog_width_density {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) :
    (∏ i, (81/1024 : ℝ) * selectorPrivateBandWidth (m i+k i) (m i)) ≤
      selectorPhysicalBandWidth
        (oracleLightProductCatalog em ek ep (fun i => selectorPhysicalGoodCatalog (m i) (k i))) := by
  rw [oracleLightProductCatalog_width, Nat.cast_prod]
  exact Finset.prod_le_prod (fun i _ => by positivity)
    (fun i _ => selectorPhysicalBandWidth_density _ (selectorPhysicalGoodCatalog_density (m i) (k i)))

open Classical in
/-- The finite entropy loss is the sum of the regional binomial and catalog losses. -/
theorem oracleLightProductCatalog_log_width_bounds_of_density {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (hDensity : ∀ i, (81/1024 : ℝ)*((m i+k i).choose (m i) : ℕ) ≤ (localCatalog i).card) :
    let E i := selectorPrivateBandEntropy (m i+k i) (m i)
    let W := selectorPhysicalBandWidth
      (oracleLightProductCatalog em ek ep localCatalog)
    (∑ i, (E i - Real.log ((m i : ℝ) + k i + 1) + Real.log (81/1024))) ≤
      Real.log (W : ℝ) ∧ Real.log (W : ℝ) ≤ ∑ i, E i := by
  intro E W
  change _ ≤ Real.log ((selectorPhysicalBandWidth
    (oracleLightProductCatalog em ek ep localCatalog)) : ℝ) ∧
    Real.log ((selectorPhysicalBandWidth
      (oracleLightProductCatalog em ek ep localCatalog)) : ℝ) ≤ _
  have hPos i : 0 < (selectorPhysicalBandWidth (localCatalog i) : ℝ) :=
    by exact_mod_cast selectorPhysicalBandWidth_pos _ (hDensity i)
  rw [oracleLightProductCatalog_width, Nat.cast_prod, Real.log_prod (fun i _ => (hPos i).ne')]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have hMK : m i ≤ m i+k i := Nat.le_add_right _ _
    have hFull : 0 < (selectorPrivateBandWidth (m i+k i) (m i) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hMK) (by positivity : 0 < 4^(m i+k i-m i))
    have hFactor : (0 : ℝ) < 81/1024 := by norm_num
    have h := Real.log_le_log (mul_pos hFactor hFull)
      (selectorPhysicalBandWidth_density _ (hDensity i))
    rw [Real.log_mul hFactor.ne' hFull.ne'] at h
    have hLower := selectorPrivateBandWidth_log_lower hMK
    push_cast at hLower
    change selectorPrivateBandEntropy (m i+k i) (m i) - _ + _ ≤ _
    linarith
  · apply Finset.sum_le_sum
    intro i _
    exact (Real.log_le_log (hPos i) (selectorPhysicalBandWidth_le_entropy _)).trans_eq
      (Real.log_exp _)

open Classical in
theorem oracleLightProductCatalog_log_width_bounds {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) :
    let E i := selectorPrivateBandEntropy (m i+k i) (m i)
    let W := selectorPhysicalBandWidth
      (oracleLightProductCatalog em ek ep (fun i => selectorPhysicalGoodCatalog (m i) (k i)))
    (∑ i, (E i - Real.log ((m i : ℝ) + k i + 1) + Real.log (81/1024))) ≤
      Real.log (W : ℝ) ∧ Real.log (W : ℝ) ≤ ∑ i, E i :=
  oracleLightProductCatalog_log_width_bounds_of_density em ek ep _
    (fun i => selectorPhysicalGoodCatalog_density (m i) (k i))

open Classical in
/-- On the certificate grid, the regional entropy terms add to the original
band rate at the total number of private sites. -/
theorem oracleLightProductCatalog_log_width_grid {I : Type*} [Fintype I]
    (g : I → ℕ) (hg : ∀ i, 0 < g i) {M K : ℕ}
    (em : (Σ i, Fin (1000*g i)) ≃ Fin M)
    (ek : (Σ i, Fin (9107*g i)) ≃ Fin K)
    (ep : (Σ i, Fin (1000*g i+9107*g i)) ≃ Fin (M+K)) :
    let W := selectorPhysicalBandWidth
      (oracleLightProductCatalog em ek ep
        (fun i => selectorPhysicalGoodCatalog (1000*g i) (9107*g i)))
    let T := (M : ℝ)*Real.log 4*savedFullFoldBandRate
    T - (∑ i, (Real.log ((1000*g i : ℕ) + (9107*g i : ℕ) + 1) -
        Real.log (81/1024))) ≤ Real.log (W : ℝ) ∧ Real.log (W : ℝ) ≤ T := by
  intro W T
  have hM : M = ∑ i, 1000*g i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr em).symm
  have hSum : (∑ i, selectorPrivateBandEntropy (1000*g i+9107*g i) (1000*g i)) = T := by
    simp_rw [selectorPhysicalBand_entropy_grid (hg _)]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, ← hM]
  obtain ⟨hLower, hUpper⟩ := oracleLightProductCatalog_log_width_bounds em ek ep
  refine ⟨?_, hUpper.trans_eq hSum⟩
  convert hLower using 1
  rw [← hSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

open Classical in
theorem oracleLightProductCatalog_savedFit {I : Type*} [Fintype I]
    (g : I → ℕ) (hg : ∀ i, 0 < g i) {M K N : ℕ}
    (em : (Σ i, Fin (1000*g i)) ≃ Fin M)
    (ek : (Σ i, Fin (9107*g i)) ≃ Fin K)
    (ep : (Σ i, Fin (1000*g i+9107*g i)) ≃ Fin (M+K))
    (hFit : ((4 : ℝ)^M)^savedFullFoldBandRate ≤ (N : ℝ)) :
    selectorPhysicalBandWidth
      (oracleLightProductCatalog em ek ep
        (fun i => selectorPhysicalGoodCatalog (1000*g i) (9107*g i))) ≤ N := by
  let W := selectorPhysicalBandWidth
    (oracleLightProductCatalog em ek ep
      (fun i => selectorPhysicalGoodCatalog (1000*g i) (9107*g i)))
  have hPos : 0 < (W : ℝ) := by
    dsimp [W]
    rw [oracleLightProductCatalog_width, Nat.cast_prod]
    exact Finset.prod_pos (fun i _ => by
      exact_mod_cast selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _))
  have h := Real.exp_le_exp.mpr (oracleLightProductCatalog_log_width_grid g hg em ek ep).2
  rw [Real.exp_log hPos] at h
  have hExp : Real.exp ((M : ℝ)*Real.log 4*savedFullFoldBandRate) =
      ((4 : ℝ)^M)^savedFullFoldBandRate := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 4^M), Real.log_pow]
  rw [hExp] at h
  exact_mod_cast h.trans hFit

/-- Read a product locator by making one local lookup in each of the two
catalogs. The packed rank uses the second catalog size as the radix. -/
def oracleLightProductCatalogRead {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin 2 → ℕ)
    (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (count 0 * count 1)) : WalshBandBlock M K :=
  let ij : Fin (count 0) × Fin (count 1) := finProdFinEquiv.symm rank
  let ranks := (piFinTwoEquiv (fun i => Fin (count i))).symm ij
  oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep (fun i => read i (ranks i)))

open Classical in
theorem oracleLightProductCatalogRead_bijective {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin 2 → ℕ)
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (read : ∀ i, Fin (count i) ≃ ↥(localCatalog i)) :
    ∃ packed : Fin (count 0 * count 1) ≃ ↥(oracleLightProductCatalog em ek ep localCatalog),
      ∀ rank, (packed rank).val =
        oracleLightProductCatalogRead em ek ep count (fun i r => (read i r).val) rank := by
  letI : DecidableEq (Fin 2) := Classical.decEq _
  let e := (finProdFinEquiv.symm.trans (piFinTwoEquiv (fun i => Fin (count i))).symm).trans
    (Equiv.piCongrRight read)
  let emb := oracleLightProductLocatorEmbedding em ek ep localCatalog
  let f : Fin (count 0 * count 1) → ↥(oracleLightProductCatalog em ek ep localCatalog) :=
    fun r => ⟨emb (e r), Finset.mem_map.mpr ⟨e r, Finset.mem_univ _, rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b h
    exact e.injective (emb.injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨tuple, _, he⟩ : ∃ tuple ∈ Finset.univ, emb tuple = q.val :=
      Finset.mem_map.mp q.property
    refine ⟨e.symm tuple, Subtype.ext ?_⟩
    change emb (e (e.symm tuple)) = q.val
    rw [e.apply_symm_apply, he]

open Light Light.Filter2 in
/-- The existing RAM divmod routine implements the product reader's rank split. -/
theorem oracleLightProductCatalogRankSplit_meets
    {lim : Light.Limits} {P : Light.Program}
    {d entry pMod pQuot left right fr powers bits dst V : ℕ} {μ : ℕ → ℤ}
    (rank : Fin (left*right))
    (he : P[entry]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim right V fr)
    (hrank : rank.val ≤ V) (hbits : left ≤ 2^bits)
    (hmax : (right : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Light.Seg μ powers (powList 2 bits))
    (hregion : powers+bits ≤ fr) (hdst : dst < fr) :
    let ij : Fin left × Fin right := finProdFinEquiv.symm rank
    Light.Meets lim P entry d [rank.val,right,fr,powers,bits,dst] μ
      (selectorNatDivmodTime rank.val right bits) (fun ret out =>
        ret = (ij.1.val : ℤ) ∧ out dst = (ij.2.val : ℤ) ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  have hquot := (Nat.div_lt_iff_lt_mul hmod.mod_pos).2 rank.isLt
  simpa [finProdFinEquiv] using
    selectorNatDivmod_meets he hm hq hdepth hmod hrank (hquot.trans_le hbits)
      hmax hpow hregion hdst

open Light in
/-- ABI: [rank, rightCount, fr, powers, bits, dst, leftTable, rightTable].
Return the left locator mask and store the right mask at dst. -/
def oracleLightProductCatalogMasksBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .set 0 (M (v 6 +' v 8)) ;;
  .store (v 5) (M (v 7 +' M (v 5)))

open Light Light.Filter2 in
theorem oracleLightProductCatalogMasks_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot left right fr powers bits dst V ltab rtab : ℕ}
    {μ : ℕ → ℤ} (rank : Fin (left*right))
    (leftMask : Fin left → ℤ) (rightMask : Fin right → ℤ)
    (he : P[entry]? = some (oracleLightProductCatalogMasksBody pDivmod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth) (hmod : Emod.Pre lim right V fr)
    (hrank : rank.val ≤ V) (hbits : left ≤ 2^bits)
    (hmax : (right : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hdst : dst < fr) (hl : ltab+left ≤ fr) (hr : rtab+right ≤ fr)
    (hlSep : Outside ltab left dst) (hrSep : Outside rtab right dst)
    (hlMask : ∀ i, μ (ltab+i.val) = leftMask i)
    (hrMask : ∀ i, μ (rtab+i.val) = rightMask i)
    (hlWord : ∀ i, |leftMask i| ≤ lim.word)
    (hrWord : ∀ i, |rightMask i| ≤ lim.word) :
    let ij : Fin left × Fin right := finProdFinEquiv.symm rank
    Meets lim P entry d [rank.val,right,fr,powers,bits,dst,ltab,rtab] μ
      (selectorNatDivmodTime rank.val right bits+75) (fun ret out =>
        ret = leftMask ij.1 ∧ out dst = rightMask ij.2 ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  let ij : Fin left × Fin right := finProdFinEquiv.symm rank
  have hRun := oracleLightProductCatalogRankSplit_meets (μ := μ) (d := d+1) rank
    hd hm hq hdepth hmod hrank hbits hmax hpow hregion hdst
  have hLeft := ij.1.isLt
  have hRight := ij.2.isLt
  have hSpace := hmod.space
  have hFree := hmod.free
  have hWord := hmod.word
  apply Meets.of_body he
  unfold oracleLightProductCatalogMasksBody
  light_call hRun with ret mem post
  change ret = (ij.1.val : ℤ) ∧ mem dst = (ij.2.val : ℤ) ∧ _ at post
  obtain ⟨rfl,hRem,hKeep⟩ := post
  have hL : mem (ltab+ij.1.val) = leftMask ij.1 := by
    rw [hKeep _ (by omega) (by unfold Outside at hlSep; omega), hlMask]
  have hR : mem (rtab+ij.2.val) = rightMask ij.2 := by
    rw [hKeep _ (by omega) (by unfold Outside at hrSep; omega), hrMask]
  have hwL := hlWord ij.1
  have hwR := hrWord ij.2
  light_set (leftMask ij.1) using hL, Nat.cast_add
  light_store dst (rightMask ij.2) using hR, hRem, Nat.cast_add
  refine ⟨rfl, Function.update_self .., ?_⟩
  intro i hi hne
  change Function.update mem dst (rightMask ij.2) i = μ i
  rw [Function.update_of_ne hne, hKeep i hi hne]

/-- Concatenating two physical characteristic words is one multiply-add
on their little-endian masks. -/
theorem oracleLightProductCatalog_word_append {a b : ℕ}
    (u : Fin a → Bool) (v : Fin b → Bool) :
    (walshWordIndex (a+b) (fun i => Sum.elim u v (finSumFinEquiv.symm i))).val =
      (walshWordIndex a u).val + 2^a * (walshWordIndex b v).val := by
  let x := (walshWordIndex a u).val
  let y := (walshWordIndex b v).val
  have hx : x < 2^a := (walshWordIndex a u).isLt
  have hy : y < 2^b := (walshWordIndex b v).isLt
  have hpow : 0 < (2 : ℕ)^a := by positivity
  have hR : x+2^a*y < 2^(a+b) := by
    rw [pow_add]
    calc
      x+2^a*y < 2^a+2^a*y := Nat.add_lt_add_right hx _
      _ = 2^a*(y+1) := by ring
      _ ≤ 2^a*2^b := Nat.mul_le_mul_left _ hy
  have hMod : (x+2^a*y) % 2^a = x := by simp [Nat.mod_eq_of_lt hx]
  have hDiv : (x+2^a*y) / 2^a = y := by
    rw [Nat.mul_comm (2^a) y, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hx, zero_add]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < a+b
  · let p : Fin (a+b) := ⟨j,hj⟩
    change (walshWordIndex (a+b) (fun i => Sum.elim u v (finSumFinEquiv.symm i))).val.testBit p.val = (x+2^a*y).testBit p.val
    rw [walshWordIndex_testBit]
    obtain ⟨q,hq⟩ := finSumFinEquiv.surjective p
    rw [← hq, Equiv.symm_apply_apply]
    cases q with
    | inl i =>
      change u i = (x+2^a*y).testBit i.val
      have h := Nat.testBit_mod_two_pow (x+2^a*y) a i.val
      rw [hMod] at h
      simpa [i.isLt, x, walshWordIndex_testBit] using h
    | inr i =>
      change v i = (x+2^a*y).testBit (a+i.val)
      rw [Nat.add_comm a, Nat.testBit_add, hDiv]
      exact (walshWordIndex_testBit v i).symm
  · have hge : a+b ≤ j := Nat.le_of_not_gt hj
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    rw [Nat.testBit_lt_two_pow ((walshWordIndex _ _).isLt.trans_le hp),
      Nat.testBit_lt_two_pow (hR.trans_le hp)]

/-- For contiguous physical regions the catalog reader returns exactly
the two masks needed to reconstruct the existing physical locator key. -/
theorem oracleLightProductCatalog_mask_contiguous
    {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (hSize : (m 0+k 0)+(m 1+k 1) = M+K)
    (hLeft : ∀ p : Fin (m 0+k 0), ep ⟨0,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inl p)))
    (hRight : ∀ p : Fin (m 1+k 1), ep ⟨1,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inr p)))
    (Q : ∀ i, WalshBandBlock (m i) (k i)) :
    selectorPhysicalGoodMask
      (oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)) =
      selectorPhysicalGoodMask (Q 0) + 2^(m 0+k 0)*selectorPhysicalGoodMask (Q 1) := by
  let A := oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)
  let u : Fin (m 0+k 0) → Bool := fun p => decide (p ∈ (Q 0).val)
  let v : Fin (m 1+k 1) → Bool := fun p => decide (p ∈ (Q 1).val)
  have h := oracleLightProductCatalog_word_append u v
  change (walshWordIndex (M+K) (fun p => decide (p ∈ A.val))).val =
    (walshWordIndex _ u).val + 2^(m 0+k 0)*(walshWordIndex _ v).val
  rw [← h]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < M+K
  · let p : Fin (M+K) := ⟨j,hj⟩
    let p' := Fin.cast hSize.symm p
    change (walshWordIndex _ _).val.testBit p.val = (walshWordIndex _ _).val.testBit p'.val
    rw [walshWordIndex_testBit, walshWordIndex_testBit]
    obtain ⟨q,hq⟩ := finSumFinEquiv.surjective p'
    have hp : p = Fin.cast hSize (finSumFinEquiv q) := by
      rw [hq]
      apply Fin.ext
      rfl
    rw [← hq, Equiv.symm_apply_apply]
    cases q with
    | inl i =>
      rw [hp, ← hLeft]
      exact decide_eq_decide.mpr (oracleLightProductLocator_local_mem em ek ep Q 0 i)
    | inr i =>
      rw [hp, ← hRight]
      exact decide_eq_decide.mpr (oracleLightProductLocator_local_mem em ek ep Q 1 i)
  · have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hj)
    have hp' : 2^((m 0+k 0)+(m 1+k 1)) ≤ 2^j := hSize ▸ hp
    rw [Nat.testBit_lt_two_pow ((walshWordIndex _ _).isLt.trans_le hp),
      Nat.testBit_lt_two_pow ((walshWordIndex _ _).isLt.trans_le hp')]

open Light in
/-- Return the packed physical mask. Argument 8 is the power of two
that shifts the second region above the first. -/
def oracleLightProductCatalogPackedMaskBody (pMasks : ℕ) : Stmt :=
  .call pMasks [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0 ;;
  .set 0 (v 0 +' v 8 *' M (v 5))

open Light Light.Filter2 in
theorem oracleLightProductCatalogPackedMask_meets
    {lim : Limits} {P : Program}
    {d entry pMasks pDivmod pMod pQuot left right fr powers bits dst V ltab rtab shift : ℕ}
    {μ : ℕ → ℤ} (rank : Fin (left*right))
    (leftMask : Fin left → ℤ) (rightMask : Fin right → ℤ)
    (he : P[entry]? = some (oracleLightProductCatalogPackedMaskBody pMasks))
    (hMasks : P[pMasks]? = some (oracleLightProductCatalogMasksBody pDivmod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth) (hmod : Emod.Pre lim right V fr)
    (hrank : rank.val ≤ V) (hbits : left ≤ 2^bits)
    (hmax : (right : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hdst : dst < fr) (hl : ltab+left ≤ fr) (hr : rtab+right ≤ fr)
    (hlSep : Outside ltab left dst) (hrSep : Outside rtab right dst)
    (hlMask : ∀ i, μ (ltab+i.val) = leftMask i)
    (hrMask : ∀ i, μ (rtab+i.val) = rightMask i)
    (hlWord : ∀ i, |leftMask i| ≤ lim.word)
    (hrWord : ∀ i, |rightMask i| ≤ lim.word)
    (_hshift : (shift : ℤ) ≤ lim.word)
    (hNonnegL : ∀ i, 0 ≤ leftMask i)
    (hNonnegR : ∀ i, 0 ≤ rightMask i)
    (hPacked : let ij : Fin left × Fin right := finProdFinEquiv.symm rank
      leftMask ij.1 + (shift : ℤ)*rightMask ij.2 ≤ lim.word) :
    let ij : Fin left × Fin right := finProdFinEquiv.symm rank
    Meets lim P entry d [rank.val,right,fr,powers,bits,dst,ltab,rtab,shift] μ
      (selectorNatDivmodTime rank.val right bits+120) (fun ret out =>
        ret = leftMask ij.1 + (shift : ℤ)*rightMask ij.2 ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  let ij : Fin left × Fin right := finProdFinEquiv.symm rank
  have hRun := oracleLightProductCatalogMasks_meets (d := d+1) rank leftMask rightMask
    hMasks hd hm hq (by omega) hmod hrank hbits hmax hpow hregion hdst hl hr hlSep hrSep
    hlMask hrMask hlWord hrWord
  have hSpace := hmod.space
  have hFree := hmod.free
  have hWord := hmod.word
  have hwL := hlWord ij.1
  have hwR := hrWord ij.2
  have hL := hNonnegL ij.1
  have hR := hNonnegR ij.2
  have hProd := mul_nonneg (Int.natCast_nonneg shift) hR
  change leftMask ij.1 + (shift : ℤ)*rightMask ij.2 ≤ lim.word at hPacked
  apply Meets.of_body he
  unfold oracleLightProductCatalogPackedMaskBody
  light_call hRun with ret mem post
  change ret = leftMask ij.1 ∧ mem dst = rightMask ij.2 ∧ _ at post
  obtain ⟨rfl,hStored,hKeep⟩ := post
  light_set (leftMask ij.1 + (shift : ℤ)*rightMask ij.2) using hStored
  exact ⟨rfl,hKeep⟩

theorem oracleLightProductCatalogRead_mask
    {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (hSize : (m 0+k 0)+(m 1+k 1) = M+K)
    (hLeft : ∀ p : Fin (m 0+k 0), ep ⟨0,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inl p)))
    (hRight : ∀ p : Fin (m 1+k 1), ep ⟨1,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inr p)))
    (count : Fin 2 → ℕ)
    (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (count 0 * count 1)) :
    let ij : Fin (count 0) × Fin (count 1) := finProdFinEquiv.symm rank
    selectorPhysicalGoodMask (oracleLightProductCatalogRead em ek ep count read rank) =
      selectorPhysicalGoodMask (read 0 ij.1) + 2^(m 0+k 0)*selectorPhysicalGoodMask (read 1 ij.2) := by
  let ij : Fin (count 0) × Fin (count 1) := finProdFinEquiv.symm rank
  let ranks := (piFinTwoEquiv (fun i => Fin (count i))).symm ij
  have h := oracleLightProductCatalog_mask_contiguous em ek ep hSize hLeft hRight
    (fun i => read i (ranks i))
  have hr : (ranks 0, ranks 1) = ij :=
    (piFinTwoEquiv (fun i => Fin (count i))).apply_symm_apply ij
  have h₀ : ranks 0 = ij.1 := congrArg Prod.fst hr
  have h₁ : ranks 1 = ij.2 := congrArg Prod.snd hr
  rw [h₀, h₁] at h
  exact h

open Light Light.Filter2 in
theorem oracleLightProductCatalogRead_meets
    {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (hSize : (m 0+k 0)+(m 1+k 1) = M+K)
    (hLeft : ∀ p : Fin (m 0+k 0), ep ⟨0,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inl p)))
    (hRight : ∀ p : Fin (m 1+k 1), ep ⟨1,p⟩ =
      Fin.cast hSize (finSumFinEquiv (Sum.inr p)))
    (count : Fin 2 → ℕ)
    (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (count 0 * count 1))
    {lim : Limits} {P : Program}
    {d entry pMasks pDivmod pMod pQuot fr powers bits dst V ltab rtab : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightProductCatalogPackedMaskBody pMasks))
    (hMasks : P[pMasks]? = some (oracleLightProductCatalogMasksBody pDivmod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth) (hmod : Emod.Pre lim (count 1) V fr)
    (hrank : rank.val ≤ V) (hbits : count 0 ≤ 2^bits)
    (hmax : (count 1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hdst : dst < fr) (hl : ltab+count 0 ≤ fr) (hr : rtab+count 1 ≤ fr)
    (hlSep : Outside ltab (count 0) dst) (hrSep : Outside rtab (count 1) dst)
    (hlMask : ∀ i, μ (ltab+i.val) = (selectorPhysicalGoodMask (read 0 i) : ℤ))
    (hrMask : ∀ i, μ (rtab+i.val) = (selectorPhysicalGoodMask (read 1 i) : ℤ))
    (hWord : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d
      [rank.val,count 1,fr,powers,bits,dst,ltab,rtab,((2^(m 0+k 0) : ℕ) : ℤ)] μ
      (selectorNatDivmodTime rank.val (count 1) bits+120) (fun ret out =>
        ret = (selectorPhysicalGoodMask (oracleLightProductCatalogRead em ek ep count read rank) : ℤ) ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  have hMaskBound {A B : ℕ} (q : WalshBandBlock A B) (hle : A+B ≤ M+K) :
      (selectorPhysicalGoodMask q : ℤ) ≤ lim.word := by
    have h : selectorPhysicalGoodMask q < 2^(A+B) :=
      (walshWordIndex (A+B) (fun i => decide (i ∈ q.val))).isLt
    exact (Nat.cast_le.mpr (h.le.trans (Nat.pow_le_pow_right (by decide) hle))).trans hWord
  have hL : m 0+k 0 ≤ M+K := by omega
  have hR : m 1+k 1 ≤ M+K := by omega
  have hShift : ((2^(m 0+k 0) : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hL)).trans hWord
  have hPack := oracleLightProductCatalogRead_mask em ek ep hSize hLeft hRight count read rank
  have hPackZ := congrArg (fun x : ℕ => (x : ℤ)) hPack
  simp only [Nat.cast_add, Nat.cast_mul] at hPackZ
  have hRun := oracleLightProductCatalogPackedMask_meets rank
    (fun i => (selectorPhysicalGoodMask (read 0 i) : ℤ))
    (fun i => (selectorPhysicalGoodMask (read 1 i) : ℤ)) he hMasks hd hm hq hdepth hmod hrank
    hbits hmax hpow hregion hdst hl hr hlSep hrSep hlMask hrMask
    (fun i => by simpa using hMaskBound (read 0 i) hL)
    (fun i => by simpa using hMaskBound (read 1 i) hR)
    hShift (fun _ => by positivity) (fun _ => by positivity)
    (by dsimp only; rw [← hPackZ]; exact hMaskBound (oracleLightProductCatalogRead em ek ep count read rank) le_rfl)
  simpa only [← hPackZ] using hRun

/-- Keep the physical label-plane ABI while selecting locators in the order
of the regional reader. The route and operand tables can use this same order. -/
def oracleLightProductSuffixRank {M K blocks : ℕ} {good : Finset (WalshBandBlock M K)}
    (catalog : Fin blocks ≃ ↥good) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  let labels := (Equiv.prodCongr (walshWordIndex K) (walshWordIndex K)).trans finProdFinEquiv
  let packed := (Equiv.prodCongr catalog.symm labels).trans finProdFinEquiv
  packed.trans (finCongr (by
    have hBlocks : blocks = good.card := by
      simpa using Fintype.card_congr catalog
    rw [selectorPhysicalBandWidth, hBlocks, ← mul_pow]
    rfl))

theorem oracleLightProductSuffixRank_decode {M K blocks : ℕ}
    {good : Finset (WalshBandBlock M K)} (catalog : Fin blocks ≃ ↥good)
    (r : Fin (selectorPhysicalBandWidth good)) :
    let s := (oracleLightProductSuffixRank catalog).symm r
    (catalog.symm s.1).val = r.val/4^K ∧
      (walshWordIndex K s.2.1).val = r.val%4^K/2^K ∧
      (walshWordIndex K s.2.2).val = r.val%4^K%2^K := by
  simp only [oracleLightProductSuffixRank, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply, finProdFinEquiv_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.apply_symm_apply]
  rw [show (4 : ℕ)^K = 2^K*2^K by rw [← mul_pow]; rfl]
  exact ⟨rfl,rfl,rfl⟩

theorem oracleLightProductSuffixRank_locator {M K blocks : ℕ}
    {good : Finset (WalshBandBlock M K)} (catalog : Fin blocks ≃ ↥good)
    (r : Fin (selectorPhysicalBandWidth good)) :
    ∃ h : r.val/4^K < blocks,
      ((oracleLightProductSuffixRank catalog).symm r).1 = catalog ⟨r.val/4^K,h⟩ := by
  let s := (oracleLightProductSuffixRank catalog).symm r
  have hRank : (catalog.symm s.1).val = r.val/4^K :=
    (oracleLightProductSuffixRank_decode catalog r).1
  refine ⟨hRank ▸ (catalog.symm s.1).isLt, ?_⟩
  apply catalog.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext hRank

/-- The physical sites of a region are the image of its local coordinates. -/
def oracleLightProductRegionSites {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) (i : I) :
    Finset (Fin (M+K)) :=
  Finset.univ.map ⟨fun p => ep ⟨i,p⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (ep.injective h)).2.eq⟩

theorem oracleLightProductRegionSites_mem {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) (i : I) (p : Fin (M+K)) :
    p ∈ oracleLightProductRegionSites ep i ↔ ∃ j : Fin (m i+k i), ep ⟨i,j⟩ = p := by
  simp only [oracleLightProductRegionSites, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem oracleLightProductCatalog_quota {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightProductCatalog em ek ep localCatalog)
    (i : I) :
    (Q.val ∩ oracleLightProductRegionSites ep i).card = m i := by
  classical
  obtain ⟨tuple, _, rfl⟩ := Finset.mem_map.mp hQ
  let e : Fin (m i+k i) ↪ Fin (M+K) :=
    ⟨fun p => ep ⟨i,p⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (ep.injective h)).2.eq⟩
  let localQ j := (tuple j).val
  have h : (oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep localQ)).val ∩
      oracleLightProductRegionSites ep i = (localQ i).val.map e := by
    ext x
    rw [Finset.mem_inter, oracleLightProductRegionSites_mem, Finset.mem_map]
    constructor
    · rintro ⟨hx, p, rfl⟩
      exact ⟨p, (oracleLightProductLocator_local_mem em ek ep localQ i p).mp hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(oracleLightProductLocator_local_mem em ek ep localQ i p).mpr hp, p, rfl⟩
  change ((oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep localQ)).val ∩
    oracleLightProductRegionSites ep i).card = _
  rw [h, Finset.card_map]
  exact (localQ i).property

open Classical in
theorem oracleLightProductCatalog_volume {m k : Bool → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightProductCatalog em ek ep localCatalog)
    (cap : Bool → ℕ) :
    walshRegionalVolume Q Finset.univ (oracleLightProductRegionSites ep) cap =
      binaryBallVolume (m false) (cap false) * binaryBallVolume (m true) (cap true) := by
  apply walshRegionalVolume_two_of_card
  · intro x _
    obtain ⟨⟨i,p⟩,rfl⟩ := ep.surjective x
    cases i with
    | false => exact Or.inl ((oracleLightProductRegionSites_mem ep _ _).mpr ⟨p,rfl⟩)
    | true => exact Or.inr ((oracleLightProductRegionSites_mem ep _ _).mpr ⟨p,rfl⟩)
  · apply Finset.disjoint_left.mpr
    intro x h₀ h₁
    obtain ⟨p,rfl⟩ := (oracleLightProductRegionSites_mem ep _ _).mp h₀
    obtain ⟨q,hq⟩ := (oracleLightProductRegionSites_mem ep _ _).mp h₁
    exact Bool.noConfusion (congrArg Sigma.fst (ep.injective hq))
  · exact oracleLightProductCatalog_quota em ek ep localCatalog hQ false
  · exact oracleLightProductCatalog_quota em ek ep localCatalog hQ true

open Classical in
/-- Charge the cover rounds using the entropy losses of all regions,
including the polynomial factors from rounding the binomial counts. -/
theorem oracleLightProductCoverRounds_le {I : Type*} [Fintype I]
    (m cap : I → ℕ) (hCap : ∀ i, cap i ≤ m i) (requestBits : ℕ) :
    let volume := ∏ i, binaryBallVolume (m i) (cap i)
    let alphabet := 2^(∑ i, m i)
    (translationCoverRounds alphabet volume requestBits : ℝ) ≤
      ((∏ i, ((m i : ℝ)+1)) *
        Real.exp (∑ i, ((m i : ℝ)*Real.log 2-selectionEntropy (m i) (cap i))) + 1) *
        requestBits := by
  intro volume alphabet
  have hVol : 0 < volume := Finset.prod_pos (fun i _ => binaryBallVolume_pos _ _)
  have hDiv : ((alphabet / volume : ℕ) : ℝ) ≤ (alphabet : ℝ) / volume := by
    apply (le_div_iff₀ (show (0 : ℝ) < volume by exact_mod_cast hVol)).mpr
    exact_mod_cast Nat.div_mul_le_self alphabet volume
  have hRatio : (alphabet : ℝ) / volume ≤
      (∏ i, ((m i : ℝ)+1)) *
        Real.exp (∑ i, ((m i : ℝ)*Real.log 2-selectionEntropy (m i) (cap i))) := by
    dsimp [alphabet, volume]
    rw [← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
      Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _
    push_cast
    exact binaryTranslationRatio_upper (m i) (cap i) (hCap i)
  unfold translationCoverRounds
  push_cast
  exact mul_le_mul_of_nonneg_right (add_le_add (hDiv.trans hRatio) le_rfl) (by positivity)

open Classical in
/-- An exhaustive splitting of retained coordinates factors the acceptance volume. -/
theorem oracleLightRegionalVolume_of_split {I : Type*} [Fintype I] {M K : ℕ} {m : I → ℕ}
    (Q : WalshBandBlock M K) (split : (Σ i, Fin (m i)) ≃ Fin M)
    (sites : I → Finset (Fin (M+K))) (cap : I → ℕ)
    (hSites : ∀ i j, binaryLocatorIndex M K Q (.inl j) ∈ sites i ↔
      ∃ p : Fin (m i), split ⟨i,p⟩ = j) :
    walshRegionalVolume Q Finset.univ sites cap = ∏ i, binaryBallVolume (m i) (cap i) := by
  let e := binaryLocatorIndex M K Q
  have hweight {n : ℕ} (f : Fin n ↪ Fin M) (region : I)
      (hf : ∀ j, e (.inl j) ∈ sites region ↔ ∃ i, f i = j)
      (x : Fin M → ZMod 2) :
      ((sites region).filter fun i => Sum.elim x (0 : Fin K → ZMod 2)
        (e.symm i) ≠ 0).card = binaryWeight (x ∘ f) := by
    let embed : Fin n ↪ Fin (M+K) :=
      (f.trans Function.Embedding.inl).trans e.toEmbedding
    have heq : (sites region).filter (fun i => Sum.elim x (0 : Fin K → ZMod 2)
        (e.symm i) ≠ 0) = (Finset.univ.filter fun i => x (f i) ≠ 0).map embed := by
      ext z
      obtain ⟨j, rfl⟩ := e.surjective z
      cases j with
      | inl j =>
        simp only [Finset.mem_filter, Equiv.symm_apply_apply, Sum.elim_inl, hf,
          Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, rfl⟩, hx⟩
          exact ⟨i, hx, rfl⟩
        · rintro ⟨i, hx, hi⟩
          have hj : f i = j := Sum.inl.inj (e.injective hi)
          exact ⟨⟨i, hj⟩, hj ▸ hx⟩
      | inr j =>
        simp only [Finset.mem_filter, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply,
          ne_eq, not_true_eq_false, and_false, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨False.elim, ?_⟩
        rintro ⟨i, _, hi⟩
        have hh : Sum.inl (f i) = Sum.inr j := e.injective hi
        cases hh
    rw [heq, Finset.card_map]
    rfl
  let f (i : I) : Fin (m i) ↪ Fin M :=
    ⟨fun p => split ⟨i,p⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (split.injective h)).2.eq⟩
  let equiv : (Fin M → ZMod 2) ≃ (∀ i, Fin (m i) → ZMod 2) := {
    toFun x i p := x (split ⟨i,p⟩)
    invFun x p := x (split.symm p).1 (split.symm p).2
    left_inv x := by funext p; exact congrArg x (split.apply_symm_apply p)
    right_inv x := by
      funext i p
      change x (split.symm (split ⟨i,p⟩)).1 (split.symm (split ⟨i,p⟩)).2 = x i p
      rw [split.symm_apply_apply] }
  let restricted := Equiv.subtypeEquiv
    (p := fun x => ∀ i ∈ (Finset.univ : Finset I), ((sites i).filter fun p =>
      Sum.elim x (0 : Fin K → ZMod 2) (e.symm p) ≠ 0).card ≤ cap i)
    (q := fun x => ∀ i, binaryWeight (x i) ≤ cap i) equiv (by
      intro x
      simp only [Finset.mem_univ, true_implies]
      exact forall_congr' (fun i => by rw [hweight (f i) i (hSites i) x]; rfl))
  let pi : {x : ∀ i, Fin (m i) → ZMod 2 // ∀ i, binaryWeight (x i) ≤ cap i} ≃
      (∀ i, {x : Fin (m i) → ZMod 2 // binaryWeight x ≤ cap i}) :=
    { toFun := fun x i => ⟨x.val i,x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  convert (Fintype.card_congr (restricted.trans pi)) using 1
  · unfold walshRegionalVolume
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [e]
  · rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_subtype]
    unfold binaryBallVolume
    congr 1

open Classical in
theorem oracleLightProductCatalog_volume_finite {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightProductCatalog em ek ep localCatalog)
    (cap : I → ℕ) :
    walshRegionalVolume Q Finset.univ (oracleLightProductRegionSites ep) cap =
      ∏ i, binaryBallVolume (m i) (cap i) := by
  obtain ⟨tuple, _, rfl⟩ := Finset.mem_map.mp hQ
  let localQ i := (tuple i).val
  let a := oracleLightProductLocatorIndex em ek ep localQ
  let Q := oracleLightProductLocator a
  let e := binaryLocatorIndex M K Q
  let leftIndex (f : Fin M ⊕ Fin K ≃ Fin (M+K))
      (hm : ∀ i, f (.inl i) ∈ Q.val) (hr : ∀ j, f (.inr j) ∉ Q.val) :
      Fin M ≃ ↥Q.val :=
    Equiv.ofBijective (fun i => ⟨f (.inl i),hm i⟩)
      ⟨fun _ _ h => Sum.inl.inj (f.injective (congrArg Subtype.val h)), by
        rintro ⟨p,hp⟩
        obtain ⟨s,rfl⟩ := f.surjective p
        cases s with
        | inl j => exact ⟨j,rfl⟩
        | inr j => exact (hr j hp).elim⟩
  let ea := leftIndex a (fun i => (oracleLightProductLocator_mem a _).mpr ⟨i,rfl⟩)
    (fun j h => by
      obtain ⟨i,hi⟩ := (oracleLightProductLocator_mem a _).mp h
      exact Sum.inl_ne_inr (a.injective hi))
  let ee := leftIndex e (binaryLocatorIndex_left M K Q) (binaryLocatorIndex_right M K Q)
  let split := (em.trans ea).trans ee.symm
  change walshRegionalVolume Q _ _ _ = _
  apply oracleLightRegionalVolume_of_split Q split
  intro i j
  have hAt (p : Fin (m i)) : e (.inl (split ⟨i,p⟩)) =
      ep ⟨i,binaryLocatorIndex (m i) (k i) (localQ i) (.inl p)⟩ := by
    calc
      _ = a (.inl (em ⟨i,p⟩)) := congrArg Subtype.val (ee.apply_symm_apply (ea (em ⟨i,p⟩)))
      _ = _ := by
        change ep ⟨(em.symm (em ⟨i,p⟩)).1,binaryLocatorIndex _ _
          (localQ (em.symm (em ⟨i,p⟩)).1) (.inl (em.symm (em ⟨i,p⟩)).2)⟩ = _
        rw [em.symm_apply_apply]
  rw [oracleLightProductRegionSites_mem]
  constructor
  · rintro ⟨p,hp⟩
    have ha : p ∈ (localQ i).val :=
      (oracleLightProductLocator_local_mem em ek ep localQ i p).mp
        (hp ▸ binaryLocatorIndex_left M K Q j)
    obtain ⟨s,rfl⟩ := (binaryLocatorIndex (m i) (k i) (localQ i)).surjective p
    cases s with
    | inl t => exact ⟨t, Sum.inl.inj (e.injective ((hAt t).trans hp))⟩
    | inr t => exact (binaryLocatorIndex_right _ _ _ _ ha).elim
  · rintro ⟨p,rfl⟩
    exact ⟨_, (hAt p).symm⟩

open Classical in
/-- The product catalog admits a shared cover at the exact finite-region
volume, with the existing greedy search charged for every tested shift. -/
theorem oracleLightProductCatalog_axisCover
    {I : Type*} [Fintype I] {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i))
    (hGood : ∀ i q, q ∈ localCatalog i → binaryLocatorGood (pair i) q = true)
    (cap : I → ℕ) (hCap : ∀ i, cap i ≤ m i) :
    let good := oracleLightProductCatalog em ek ep localCatalog
    let Γ := (oracleLightProductLocatorMatrices em ek ep pair).1
    let sites := oracleLightProductRegionSites ep
    let requests := walshTranslationRequests good
    let accept := fun q : WalshBandBlock M K × (Fin M → Bool) =>
      walshRegionalTranslationGood Γ q.1 Finset.univ sites cap (walshVectorEquiv M q.2)
    let cost := fun (q : WalshBandBlock M K × (Fin M → Bool)) t =>
      (walshRegionalTranslationGoodWithWork Γ q.1 Finset.univ sites cap
        (walshVectorEquiv M q.2) t).2
    let volume := ∏ i, binaryBallVolume (m i) (cap i)
    let rounds := translationCoverRounds (2^M) volume (2*M+K+1)
    let shifts := translationCover (binaryColumnCandidates M) 0 accept rounds requests
    shifts.length ≤ rounds ∧ shifts.length ≤ 2^M ∧
      (shifts.length : ℝ) ≤
        ((∏ i, ((m i : ℝ)+1)) *
          Real.exp (∑ i, ((m i : ℝ)*Real.log 2-selectionEntropy (m i) (cap i))) + 1) *
          (↑(2*M+K+1 : ℕ) : ℝ) ∧
      (∀ Q ∈ good, ∀ q, ∃ t ∈ shifts, accept (Q,q) t = true) ∧
      translationCoverWork (binaryColumnCandidates M) 0 accept cost rounds requests ≤
        (2^M+1)*requests.card*rounds*(M+(M+1)^3+Fintype.card I*(M+K+1)) := by
  intro good Γ sites requests accept cost volume rounds shifts
  have hM : M = ∑ i, m i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr em).symm
  have hVol : 0 < volume := Finset.prod_pos (fun i _ => binaryBallVolume_pos _ _)
  have hVolLe : volume ≤ 2^M := by
    rw [hM, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ => binaryBallVolume_le _ _)
  have hRestriction : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex M K q.1) Γ = true := by
    intro q hq
    have hBoth := oracleLightProductCatalog_good em ek ep localCatalog pair hGood
      (Finset.mem_product.mp hq).1
    exact (Bool.and_eq_true_iff.mp
      ((binaryLocatorGood_iff_index _ q.1 _ (binaryLocatorIndex_left M K q.1)
        (binaryLocatorIndex_right M K q.1)).mp hBoth)).1
  have hVolume : ∀ q ∈ requests, volume ≤ walshRegionalVolume q.1 Finset.univ sites cap := by
    intro q hq
    rw [oracleLightProductCatalog_volume_finite em ek ep localCatalog (Finset.mem_product.mp hq).1 cap]
  have hCard : good.card ≤ 2^(M+K) := by
    have h := Finset.card_le_card_of_injOn (fun Q : WalshBandBlock M K => Q.val)
      (s := good) (t := (Finset.univ : Finset (Finset (Fin (M+K)))))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
    simpa only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] using h
  have hSize : requests.card < 2^(2*M+K+1) := by
    rw [show requests.card = good.card*2^M from walshTranslationRequests_card good]
    calc
      _ ≤ 2^(M+K)*2^M := Nat.mul_le_mul_right _ hCard
      _ = 2^(2*M+K) := by rw [← pow_add]; congr 1; omega
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have hCover := walshRegionalTranslationCover Γ Prod.fst
    (fun q : WalshBandBlock M K × (Fin M → Bool) => walshVectorEquiv M q.2)
    Finset.univ sites cap requests volume (2*M+K+1) hRestriction hVol hVolLe hVolume hSize
  have hAlphabet : shifts.length ≤ 2^M := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      translationCover_length_le_alphabet (binaryColumnCandidates M) 0
        (mem_binaryColumnCandidates M) accept volume rounds requests hVol (fun q hq => by
          rw [show accept q = _ from rfl, walshRegionalTranslationGood_card Γ q.1 (hRestriction q hq)]
          exact hVolume q hq)
  have hRounds : (rounds : ℝ) ≤
        ((∏ i, ((m i : ℝ)+1)) *
          Real.exp (∑ i, ((m i : ℝ)*Real.log 2-selectionEntropy (m i) (cap i))) + 1) *
          (↑(2*M+K+1 : ℕ) : ℝ) := by
    have h := oracleLightProductCoverRounds_le m cap hCap (2*M+K+1)
    simpa only [← hM] using h
  have hLen : (shifts.length : ℝ) ≤ (rounds : ℝ) := by exact_mod_cast hCover.1
  refine ⟨hCover.1, hAlphabet, hLen.trans hRounds, ?_, ?_⟩
  · intro Q hQ q
    exact hCover.2 (Q,q) (Finset.mem_product.mpr ⟨hQ,Finset.mem_univ _⟩)
  · refine (translationCoverWork_le _ _ _ _ (M+(M+1)^3+Fintype.card I*(M+K+1)) _ _ ?_).trans ?_
    · intro q _ t
      simpa [cost] using (walshRegionalTranslationGoodWithWork_spec Γ q.1 Finset.univ sites cap
        (walshVectorEquiv M q.2) t).2
    · apply Nat.mul_le_mul_right
      refine (translationCoverTests_le _ _ _ _ _).trans ?_
      rw [binaryColumnCandidates_length]
      exact Nat.mul_le_mul_left _ hCover.1

open Classical in
/-- The native planner enumerates shift ranks. Its population of accepted
ranks is exactly the product volume, for any address and catalog entry. -/
theorem oracleLightProductCatalog_packedVolume {I : Type*} [Fintype I] [DecidableEq I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i))
    (hGood : ∀ i q, q ∈ localCatalog i → binaryLocatorGood (pair i) q = true)
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightProductCatalog em ek ep localCatalog)
    (cap : I → ℕ) (address : Fin M → ZMod 2) :
    let Γ := (oracleLightProductLocatorMatrices em ek ep pair).1
    let volume := ∏ i, binaryBallVolume (m i) (cap i)
    0 < volume ∧ volume ≤ 2^M ∧
      (Finset.univ.filter fun rank : Fin (2^M) =>
        walshRegionalTranslationGood Γ Q Finset.univ (oracleLightProductRegionSites ep)
          cap address (walshVectorEquiv M ((walshWordIndex M).symm rank)) = true).card = volume := by
  intro Γ volume
  have hM : M = ∑ i, m i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr em).symm
  have hVol : volume ≤ 2^M := by
    rw [hM, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => binaryBallVolume_le _ _)
  have hBoth := oracleLightProductCatalog_good em ek ep localCatalog pair hGood hQ
  have hL : goodRestriction (binaryLocatorIndex M K Q) Γ = true :=
    (Bool.and_eq_true_iff.mp ((binaryLocatorGood_iff_index _ Q _
      (binaryLocatorIndex_left M K Q) (binaryLocatorIndex_right M K Q)).mp hBoth)).1
  refine ⟨Finset.prod_pos (fun _ _ => binaryBallVolume_pos _ _), hVol, ?_⟩
  let convert := (walshWordIndex M).symm.trans (walshVectorEquiv M)
  let accept := walshRegionalTranslationGood Γ Q Finset.univ (oracleLightProductRegionSites ep)
    cap address
  have hCounts :
      (Finset.univ.filter fun rank : Fin (2^M) => accept (convert rank) = true).card =
        (Finset.univ.filter fun shift => accept shift = true).card := by
    apply Finset.card_equiv convert
    intro rank
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (Finset.univ.filter fun rank : Fin (2^M) => accept (convert rank) = true).card = volume
  rw [hCounts, walshRegionalTranslationGood_card Γ Q hL,
    oracleLightProductCatalog_volume_finite em ek ep localCatalog hQ cap]

/-- The native table builder scans a consecutive range of region records.
Reindexing that range by the geometric partition preserves acceptance. -/
theorem oracleLightRegionalTranslationGood_of_numbering
    {I : Type*} [Fintype I] {count M K : ℕ}
    (numbering : Fin count ≃ I)
    (Γ : Matrix (Fin M) (Fin (M+K)) (ZMod 2)) (Q : WalshBandBlock M K)
    (sites : I → Finset (Fin (M+K))) (cap : I → ℕ)
    (nativeSites : ℕ → Finset (Fin (M+K))) (nativeCap : ℕ → ℕ)
    (hSites : ∀ i : Fin count, nativeSites i.val = sites (numbering i))
    (hCap : ∀ i : Fin count, nativeCap i.val = cap (numbering i))
    (address shift : Fin M → ZMod 2) :
    walshRegionalTranslationGood Γ Q (Finset.range count) nativeSites nativeCap address shift =
      walshRegionalTranslationGood Γ Q Finset.univ sites cap address shift := by
  unfold walshRegionalTranslationGood
  dsimp only
  cases decodeBinaryAddress (binaryLocatorIndex M K Q) Γ 0 (address + shift) with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    apply decide_eq_decide.mpr
    constructor
    · intro h i _
      obtain ⟨j,rfl⟩ := numbering.surjective i
      simpa only [hSites j, hCap j] using h j.val (Finset.mem_range.mpr j.isLt)
    · intro h j hj
      let i : Fin count := ⟨j,Finset.mem_range.mp hj⟩
      simpa only [← hSites i, ← hCap i] using h (numbering i) (Finset.mem_univ _)

open Classical in
/-- Applying the half-weight cap in each of a fixed number of regions
costs at most a constant factor in the number of greedy cover rounds. -/
theorem oracleLightProductCoverRounds_half {I : Type*} [Fintype I]
    (m cap : I → ℕ) (hHalf : ∀ i, m i/2 ≤ cap i) (requestBits : ℕ) :
    translationCoverRounds (2^(∑ i, m i)) (∏ i, binaryBallVolume (m i) (cap i)) requestBits ≤
      (2^Fintype.card I+1)*requestBits := by
  let volume := ∏ i, binaryBallVolume (m i) (cap i)
  let loss := 2^Fintype.card I
  have hv : 0 < volume := Finset.prod_pos (fun _ _ => binaryBallVolume_pos _ _)
  have hRatio : 2^(∑ i, m i) ≤ loss*volume := by
    rw [← Finset.prod_pow_eq_pow_sum]
    change (∏ i, 2^m i) ≤ 2^Fintype.card I * ∏ i, binaryBallVolume (m i) (cap i)
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun i _ => binaryBallVolume_half_lower _ _ (hHalf i))
  have hDiv : 2^(∑ i, m i)/volume ≤ loss := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hv).mpr
    rw [Nat.succ_mul]
    omega
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hDiv 1)

open Classical in
theorem oracleLightProductCoverRounds_half_clock {I : Type*} [Fintype I]
    {m cap : I → ℕ} {M K L R : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (hHalf : ∀ i, m i/2 ≤ cap i)
    (hL : 1 ≤ L) (hM : M ≤ L) (hDim : M+K ≤ 11*M) (hRegions : Fintype.card I ≤ R) :
    translationCoverRounds (2^M) (∏ i, binaryBallVolume (m i) (cap i)) (2*M+K+1) ≤
      (13*(2^R+1))*L := by
  have hSum : (∑ i, m i) = M := by
    simpa [Fintype.card_sigma] using Fintype.card_congr em
  have h := oracleLightProductCoverRounds_half m cap hHalf (2*M+K+1)
  rw [hSum] at h
  calc
    _ ≤ (2^Fintype.card I+1)*(2*M+K+1) := h
    _ ≤ (2^R+1)*(13*L) := Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hRegions) 1) (by omega)
    _ = _ := by ring

/-- Balance the physical and private sizes independently, then take their
difference. Monotonicity ensures each region has room for its quota. -/
def oracleLightBalancedOrdinarySize (F M K : ℕ) (i : Fin F) : ℕ :=
  balancedPartSize F (M+K) i - balancedPartSize F M i

theorem oracleLightBalancedPart_siteSize (F M K : ℕ) (i : Fin F) :
    balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i =
      balancedPartSize F (M+K) i := by
  exact Nat.add_sub_of_le (balancedPartSize_mono (Nat.le_add_right M K) i)

def oracleLightBalancedPartSites (F M K : ℕ) [NeZero F] :
    (Σ i : Fin F, Fin (balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i)) ≃
      Fin (M+K) :=
  (Equiv.sigmaCongrRight (fun i => finCongr (oracleLightBalancedPart_siteSize F M K i))).trans
    (balancedPartsEquiv F (M+K)).symm

theorem oracleLightBalancedOrdinarySize_sum (F M K : ℕ) [NeZero F] :
    ∑ i : Fin F, oracleLightBalancedOrdinarySize F M K i = K := by
  have h : (∑ i : Fin F, (balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i)) =
      M+K := by
    simp_rw [oracleLightBalancedPart_siteSize]
    exact balancedPartSize_sum F (M+K)
  rw [Finset.sum_add_distrib, balancedPartSize_sum] at h
  exact Nat.add_left_cancel h

theorem oracleLightBalancedOrdinarySize_error (F M K : ℕ) (i : Fin F) :
    |(oracleLightBalancedOrdinarySize F M K i : ℝ)-(K : ℝ)/F| ≤ 2 := by
  have hSite := congrArg (fun n : ℕ => (n : ℝ)) (oracleLightBalancedPart_siteSize F M K i)
  push_cast at hSite
  have hFull := abs_le.mp (balancedPartSize_error F (M+K) i)
  have hPrivate := abs_le.mp (balancedPartSize_error F M i)
  push_cast at hFull
  rw [add_div] at hFull
  exact abs_le.mpr ⟨by linarith [hFull.1,hPrivate.2], by linarith [hFull.2,hPrivate.1]⟩

noncomputable def oracleLightBalancedOrdinaryIndex (F M K : ℕ) [NeZero F] :
    (Σ i : Fin F, Fin (oracleLightBalancedOrdinarySize F M K i)) ≃ Fin K :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      oracleLightBalancedOrdinarySize_sum F M K)

noncomputable def oracleLightBalancedGoodCatalog (F M K : ℕ) [NeZero F] :
    Finset (WalshBandBlock M K) :=
  oracleLightProductCatalog (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    (fun i => selectorPhysicalGoodCatalog (balancedPartSize F M i)
      (oracleLightBalancedOrdinarySize F M K i))

theorem oracleLightBalancedGoodCatalog_rounded_le_saved (F : ℕ) [NeZero F]
    {M : ℕ} (hM : 0 < M) :
    let g := selectorPhysicalBandCount M 1000
    let K := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    (selectorPhysicalBandWidth (oracleLightBalancedGoodCatalog F M K) : ℝ) ≤
      ((4 : ℝ)^(1000*g))^savedFullFoldBandRate := by
  exact selectorPhysicalBandWidth_rounded_le_saved hM _

noncomputable def oracleLightBalancedLocatorMatrices (F M K : ℕ) [NeZero F] :
    BinaryLocatorMatrixPair M K :=
  oracleLightProductLocatorMatrices (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    (fun i => deterministicBinaryLocatorMatrices (balancedPartSize F M i)
      (oracleLightBalancedOrdinarySize F M K i) Finset.univ)

theorem oracleLightBalancedGoodCatalog_good {F M K : ℕ} [NeZero F]
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightBalancedGoodCatalog F M K) :
    binaryLocatorGood (oracleLightBalancedLocatorMatrices F M K) Q = true := by
  exact oracleLightProductCatalog_good (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    _ _ (fun _ _ h => (Finset.mem_filter.mp h).2) hQ

theorem oracleLightBalancedGoodCatalog_quota {F M K : ℕ} [NeZero F]
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightBalancedGoodCatalog F M K) (i : Fin F) :
    (Q.val ∩ oracleLightProductRegionSites (oracleLightBalancedPartSites F M K) i).card =
      balancedPartSize F M i :=
  oracleLightProductCatalog_quota (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K) _ hQ i

theorem oracleLightBalancedGoodCatalog_half_volume {F M K : ℕ} [NeZero F]
    {Q : WalshBandBlock M K} (hQ : Q ∈ oracleLightBalancedGoodCatalog F M K) :
    walshRegionalVolume Q Finset.univ (oracleLightProductRegionSites (oracleLightBalancedPartSites F M K))
      (fun i => balancedPartSize F M i/2) =
      ∏ i : Fin F, binaryBallVolume (balancedPartSize F M i) (balancedPartSize F M i/2) :=
  oracleLightProductCatalog_volume_finite (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K) _ hQ _

/-- A mixed-radix catalog rank selects one local entry in every geometric part. -/
def oracleLightFiniteProductCatalogRead {F M K : ℕ} {m k : Fin F → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin F → ℕ) (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (∏ i, count i)) : WalshBandBlock M K :=
  oracleLightProductLocator
    (oracleLightProductLocatorIndex em ek ep (fun i => read i (finPiFinEquiv.symm rank i)))

open Classical in
theorem oracleLightFiniteProductCatalogRead_bijective {F M K : ℕ} {m k : Fin F → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin F → ℕ) (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (read : ∀ i, Fin (count i) ≃ ↥(localCatalog i)) :
    ∃ packed : Fin (∏ i, count i) ≃ ↥(oracleLightProductCatalog em ek ep localCatalog),
      ∀ rank, (packed rank).val =
        oracleLightFiniteProductCatalogRead em ek ep count (fun i r => (read i r).val) rank := by
  letI : DecidableEq (Fin F) := Classical.decEq _
  let e := finPiFinEquiv.symm.trans (Equiv.piCongrRight read)
  let emb := oracleLightProductLocatorEmbedding em ek ep localCatalog
  let f : Fin (∏ i, count i) → ↥(oracleLightProductCatalog em ek ep localCatalog) :=
    fun r => ⟨emb (e r), Finset.mem_map.mpr ⟨e r, Finset.mem_univ _, rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b h
    exact e.injective (emb.injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨tuple, _, he⟩ : ∃ tuple ∈ Finset.univ, emb tuple = q.val :=
      Finset.mem_map.mp q.property
    refine ⟨e.symm tuple, Subtype.ext ?_⟩
    change emb (e (e.symm tuple)) = q.val
    rw [e.apply_symm_apply, he]

/-- A local catalog rank is the remainder after dividing by the product
of the preceding catalog sizes. -/
theorem oracleLightFiniteProductCatalog_digit {F : ℕ} (count : Fin F → ℕ)
    (rank : Fin (∏ i, count i)) (i : Fin F) :
    ((finPiFinEquiv.symm rank) i).val =
      (rank.val / ∏ j : Fin i.val, count (Fin.castLE i.isLt.le j)) % count i := rfl

open Classical in
theorem oracleLightFiniteProductCatalogRead_atSuffix {F M K : ℕ} {m k : Fin F → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin F → ℕ) (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (read : ∀ i, Fin (count i) ≃ ↥(localCatalog i)) :
    let good := oracleLightProductCatalog em ek ep localCatalog
    ∃ packed : Fin (∏ i, count i) ≃ ↥good,
      ∀ r : Fin (selectorPhysicalBandWidth good), ∃ h : r.val/4^K < ∏ i, count i,
        (((oracleLightProductSuffixRank packed).symm r).1).val =
          oracleLightFiniteProductCatalogRead em ek ep count (fun i j => (read i j).val)
            ⟨r.val/4^K,h⟩ := by
  obtain ⟨packed,hRead⟩ := oracleLightFiniteProductCatalogRead_bijective em ek ep count localCatalog read
  refine ⟨packed, ?_⟩
  intro r
  obtain ⟨h,he⟩ := oracleLightProductSuffixRank_locator packed r
  exact ⟨h,(congrArg Subtype.val he).trans (hRead _)⟩

open Light in
/-- ABI: [rank, prefixProduct, radix, fr, powers, bits, scratch].
Return the local catalog rank at one mixed-radix coordinate. -/
def oracleLightFiniteProductDigitBody (pDivmod pMod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .call pMod [v 7,v 2,v 3] 0

open Light Light.Filter2 in
theorem oracleLightFiniteProductDigit_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {F : ℕ}
    (count : Fin F → ℕ) (rank : Fin (∏ i, count i)) (i : Fin F)
    {d entry pDivmod pMod pQuot fr powers bits scratch V : ℕ}
    (he : P[entry]? = some (oracleLightFiniteProductDigitBody pDivmod pMod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPreR : Emod.Pre lim (count i) V fr)
    (hRank : rank.val ≤ V) (hBits : rank.val < 2^bits)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hScratch : scratch < fr) :
    let radixPlace := ∏ j : Fin i.val, count (Fin.castLE i.isLt.le j)
    Emod.Pre lim radixPlace V fr → (radixPlace : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Meets lim P entry d [rank.val,radixPlace,count i,fr,powers,bits,scratch] μ
      (selectorNatDivmodTime rank.val radixPlace bits+emodTime (rank.val/radixPlace) (count i)+60)
      (fun ret out => ret = (((finPiFinEquiv.symm rank) i).val : ℤ) ∧
        ∀ x < fr, x ≠ scratch → out x = μ x) := by
  intro radixPlace hPreP hMax
  have hQ : rank.val/radixPlace ≤ rank.val := Nat.div_le_self _ _
  have hSpace := hPreP.space
  have hWord := hPreP.word
  have hFree := hPreP.free
  have hWordR := hPreR.word
  have hRun := selectorNatDivmod_meets (d := d+1) (μ := μ) hd hm hq hDepth hPreP
    hRank (hQ.trans_lt hBits) hMax hPow hRegion hScratch
  apply Meets.of_body he
  unfold oracleLightFiniteProductDigitBody
  light_call hRun with ret mem post
  obtain ⟨rfl,_,hKeep⟩ := post
  have hQabs : |((rank.val/radixPlace : ℕ) : ℤ)| ≤ (V : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hQ.trans hRank
  have hRem := emod_meets (d := d+1) (μ := mem) hm hPreR hQabs
  light_call hRem using Int.natAbs_natCast with ret out post
  obtain ⟨hRet,hFrame⟩ := post
  refine ⟨?_, fun x hx hne => (hFrame x hx).trans (hKeep x hx hne)⟩
  change ret = ((rank.val/radixPlace % count i : ℕ) : ℤ)
  simpa only [Int.natCast_emod] using hRet

open Light in
/-- The first seven arguments match the digit reader. Argument 7 is
the base of the current region's mask table. -/
def oracleLightFiniteProductReadMaskBody (pDigit : ℕ) : Stmt :=
  .call pDigit [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (M (v 7 +' v 8))

open Light Light.Filter2 in
theorem oracleLightFiniteProductReadMask_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {F : ℕ}
    (count : Fin F → ℕ) (rank : Fin (∏ i, count i)) (i : Fin F)
    (mask : Fin (count i) → ℤ)
    {d entry pDigit pDivmod pMod pQuot fr powers bits scratch V table : ℕ}
    (he : P[entry]? = some (oracleLightFiniteProductReadMaskBody pDigit))
    (hDigit : P[pDigit]? = some (oracleLightFiniteProductDigitBody pDivmod pMod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hPreR : Emod.Pre lim (count i) V fr)
    (hRank : rank.val ≤ V) (hBits : rank.val < 2^bits)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hScratch : scratch < fr)
    (hTable : table+count i ≤ fr) (hSep : Outside table (count i) scratch)
    (hData : ∀ j, μ (table+j.val) = mask j)
    (hDataWord : ∀ j, |mask j| ≤ lim.word) :
    let radixPlace := ∏ j : Fin i.val, count (Fin.castLE i.isLt.le j)
    Emod.Pre lim radixPlace V fr → (radixPlace : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Meets lim P entry d [rank.val,radixPlace,count i,fr,powers,bits,scratch,table] μ
      (selectorNatDivmodTime rank.val radixPlace bits+emodTime (rank.val/radixPlace) (count i)+100)
      (fun ret out => ret = mask (finPiFinEquiv.symm rank i) ∧
        ∀ x < fr, x ≠ scratch → out x = μ x) := by
  intro radixPlace hPreP hMax
  let j := finPiFinEquiv.symm rank i
  have hj := j.isLt
  have hSpace := hPreP.space
  have hWord := hPreP.word
  have hFree := hPreP.free
  have hWordR := hPreR.word
  have hRun := oracleLightFiniteProductDigit_meets (d := d+1) count rank i
    hDigit hd hm hq (by omega) hPreR hRank hBits hPow hRegion hScratch hPreP hMax
  change Meets lim P pDigit (d+1) [rank.val,radixPlace,count i,fr,powers,bits,scratch] μ
    (selectorNatDivmodTime rank.val radixPlace bits+emodTime (rank.val/radixPlace) (count i)+60) _ at hRun
  apply Meets.of_body he
  unfold oracleLightFiniteProductReadMaskBody
  light_call hRun with ret mem post
  change ret = (j.val : ℤ) ∧ _ at post
  obtain ⟨rfl,hFrame⟩ := post
  have hMask : mem (table+j.val) = mask j := by
    rw [hFrame _ (by omega) (by unfold Outside at hSep; omega), hData]
  have hMaskWord := hDataWord j
  light_set (mask j) using hMask, Nat.cast_add
  exact ⟨rfl,hFrame⟩

/-- A physical site's bit comes from its local catalog mask, regardless
of how the regions are interleaved in the physical layout. -/
theorem oracleLightFiniteProductCatalogRead_bit {F M K : ℕ} {m k : Fin F → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin F → ℕ) (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (∏ i, count i)) (site : Fin (M+K)) :
    let p := ep.symm site
    (selectorPhysicalGoodMask (oracleLightFiniteProductCatalogRead em ek ep count read rank)).testBit site.val =
      (selectorPhysicalGoodMask (read p.1 (finPiFinEquiv.symm rank p.1))).testBit p.2.val := by
  let Q i := read i (finPiFinEquiv.symm rank i)
  let product := oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)
  let p := ep.symm site
  change (walshWordIndex _ (fun i => decide (i ∈ product.val))).val.testBit site.val =
    (walshWordIndex _ (fun i => decide (i ∈ (Q p.1).val))).val.testBit p.2.val
  rw [walshWordIndex_testBit, walshWordIndex_testBit]
  have hSite : ep ⟨p.1,p.2⟩ = site := ep.apply_symm_apply site
  exact decide_eq_decide.mpr (hSite ▸ oracleLightProductLocator_local_mem em ek ep Q p.1 p.2)

/-- The rounded balanced layout uses remainder for the region and
quotient for its local physical bit position. -/
theorem oracleLightBalancedPartSites_address (F M K : ℕ) [NeZero F]
    (site : Fin (M+K)) :
    let p := (oracleLightBalancedPartSites F M K).symm site
    p.1.val = site.val % F ∧ p.2.val = site.val / F := by
  exact ⟨rfl,rfl⟩

theorem oracleLightBalancedFiniteCatalogRead_bit {F M K : ℕ} [NeZero F]
    (count : Fin F → ℕ)
    (read : ∀ i, Fin (count i) →
      WalshBandBlock (balancedPartSize F M i) (oracleLightBalancedOrdinarySize F M K i))
    (rank : Fin (∏ i, count i)) (site : Fin (M+K)) :
    let region : Fin F := ⟨site.val % F, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne F))⟩
    (selectorPhysicalGoodMask (oracleLightFiniteProductCatalogRead (balancedPartsEquiv F M).symm
      (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
      count read rank)).testBit site.val =
      (selectorPhysicalGoodMask (read region (finPiFinEquiv.symm rank region))).testBit (site.val / F) :=
  oracleLightFiniteProductCatalogRead_bit (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    count read rank site

theorem oracleLightWalshWordIndex_eq_sum {n : ℕ} (word : Fin n → Bool) :
    (walshWordIndex n word).val = ∑ j : Fin n, (if word j then 2^j.val else 0) := by
  induction n with
  | zero =>
    have h : (walshWordIndex 0 word).val < 1 := (walshWordIndex 0 word).isLt
    simp only [Fin.sum_univ_zero]
    omega
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self word, walshWordIndex_snoc, ih]
    rw [Fin.sum_univ_castSucc]
    rfl

open Light in
/-- Reuse the signed dot-product routine to pack little-endian bits with
the existing powers table. The full binary word bound pays for every partial sum. -/
theorem oracleLightPackPhysicalWord_meets {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry bits powers n : ℕ} (word : Fin n → Bool)
    (he : P[entry]? = some selectorLowDotBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBits : bits+n ≤ lim.space) (hPowers : powers+n ≤ lim.space)
    (hLoadBits : ∀ j : Fin n, μ (bits+j.val) = walshLocatorBitWord (word j))
    (hLoadPowers : ∀ j : Fin n, μ (powers+j.val) = ((2^j.val : ℕ) : ℤ))
    (hWord : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [bits,powers,n] μ (selectorLowDotTime n)
      (fun ret out => ret = ((walshWordIndex n word).val : ℤ) ∧ out = μ) := by
  have hTerm (j : Fin n) :
      μ (bits+j.val)*μ (powers+j.val) = ((if word j then 2^j.val else 0 : ℕ) : ℤ) := by
    rw [hLoadBits j,hLoadPowers j]
    cases h : word j <;> simp [walshLocatorBitWord]
  have hSum :
      (∑ j ∈ Finset.range n, μ (bits+j)*μ (powers+j)) = ((walshWordIndex n word).val : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range, oracleLightWalshWordIndex_eq_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hTerm j)
  have hAcc :
      (∑ j ∈ Finset.range n, |μ (bits+j)*μ (powers+j)|) ≤ lim.word := by
    have hEq : (∑ j ∈ Finset.range n, |μ (bits+j)*μ (powers+j)|) =
        ∑ j ∈ Finset.range n, μ (bits+j)*μ (powers+j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_of_nonneg]
      exact (hTerm ⟨j,Finset.mem_range.mp hj⟩).symm ▸ Int.natCast_nonneg _
    rw [hEq,hSum]
    exact (Nat.cast_le.mpr (walshWordIndex n word).isLt.le).trans hWord
  refine (selectorLowDot_meets he hSpace hBits hPowers ?_ hAcc).mono le_rfl ?_
  · intro j hj
    let i : Fin n := ⟨j,hj⟩
    change |μ (bits+i.val)| ≤ lim.word ∧ |μ (powers+i.val)| ≤ lim.word
    rw [hLoadBits i,hLoadPowers i,abs_of_nonneg (Int.natCast_nonneg _)]
    refine ⟨?_, (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj.le)).trans hWord⟩
    have hOne : (1 : ℤ) ≤ lim.word := by
      exact (Nat.cast_le.mpr (Nat.one_le_pow _ _ (by decide))).trans hWord
    cases h : word i <;> simp [walshLocatorBitWord] <;> omega
  · intro ret out h
    exact ⟨h.1.trans hSum,h.2⟩

open Light in
theorem oracleLightPackBalancedCatalogMask_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {F M K : ℕ} [NeZero F]
    {d entry bits powers : ℕ} (count : Fin F → ℕ)
    (read : ∀ i, Fin (count i) →
      WalshBandBlock (balancedPartSize F M i) (oracleLightBalancedOrdinarySize F M K i))
    (rank : Fin (∏ i, count i))
    (he : P[entry]? = some selectorLowDotBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBits : bits+(M+K) ≤ lim.space) (hPowers : powers+(M+K) ≤ lim.space)
    (hLoad : ∀ site : Fin (M+K),
      let region : Fin F := ⟨site.val % F, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne F))⟩
      μ (bits+site.val) = walshLocatorBitWord
        ((selectorPhysicalGoodMask (read region (finPiFinEquiv.symm rank region))).testBit (site.val/F)))
    (hLoadPowers : ∀ j : Fin (M+K), μ (powers+j.val) = ((2^j.val : ℕ) : ℤ))
    (hWord : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word) :
    let Q := oracleLightFiniteProductCatalogRead (balancedPartsEquiv F M).symm
      (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
      count read rank
    Meets lim P entry d [bits,powers,((M+K : ℕ) : ℤ)] μ (selectorLowDotTime (M+K))
      (fun ret out => ret = (selectorPhysicalGoodMask Q : ℤ) ∧ out = μ) := by
  intro Q
  refine oracleLightPackPhysicalWord_meets (fun j => decide (j ∈ Q.val)) he hSpace hBits hPowers
    ?_ hLoadPowers hWord
  intro j
  rw [hLoad j, ← oracleLightBalancedFiniteCatalogRead_bit count read rank j]
  change walshLocatorBitWord ((walshWordIndex _ (fun p => decide (p ∈ Q.val))).val.testBit j.val) = _
  rw [walshWordIndex_testBit]

open Light Light.Filter2 in
/-- The mixed-radix digit routine also extracts any bit of a local
catalog mask, with the radix fixed to two. -/
theorem oracleLightPhysicalMaskBit_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pDivmod pMod pQuot fr powers bits scratch V n mask : ℕ}
    (site : Fin n) (hMask : mask < 2^n)
    (he : P[entry]? = some (oracleLightFiniteProductDigitBody pDivmod pMod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPreR : Emod.Pre lim 2 V fr) (hPreP : Emod.Pre lim (2^site.val) V fr)
    (hRank : mask ≤ V) (hBits : mask < 2^bits)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hScratch : scratch < fr) (hMax : ((2^site.val : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [mask,((2^site.val : ℕ) : ℤ),2,fr,powers,bits,scratch] μ
      (selectorNatDivmodTime mask (2^site.val) bits+emodTime (mask/2^site.val) 2+60)
      (fun ret out => ret = walshLocatorBitWord (mask.testBit site.val) ∧
        ∀ x < fr, x ≠ scratch → out x = μ x) := by
  let count : Fin n → ℕ := fun _ => 2
  have hProd : (∏ i, count i) = 2^n := by simp [count]
  let rank : Fin (∏ i, count i) := ⟨mask,hProd.symm ▸ hMask⟩
  have hPlace : (∏ j : Fin site.val, count (Fin.castLE site.isLt.le j)) = 2^site.val := by
    simp [count]
  have hRun := oracleLightFiniteProductDigit_meets count rank site he hd hm hq hDepth
    hPreR hRank hBits hPow hRegion hScratch (hPlace.symm ▸ hPreP) (hPlace.symm ▸ hMax)
  have hRun' : Meets lim P entry d [mask,((2^site.val : ℕ) : ℤ),2,fr,powers,bits,scratch] μ
      (selectorNatDivmodTime mask (2^site.val) bits+emodTime (mask/2^site.val) 2+60)
      (fun ret out => ret = (((finPiFinEquiv.symm rank) site).val : ℤ) ∧
        ∀ x < fr, x ≠ scratch → out x = μ x) := by
    simpa only [hPlace,count,rank,Nat.cast_ofNat] using hRun
  refine hRun'.mono le_rfl ?_
  intro ret out h
  refine ⟨h.1.trans ?_,h.2⟩
  rw [oracleLightFiniteProductCatalog_digit, hPlace, Nat.testBit_eq_decide_div_mod_eq]
  change ((mask/2^site.val % 2 : ℕ) : ℤ) =
    walshLocatorBitWord (decide (mask/2^site.val % 2 = 1))
  have hMod : mask/2^site.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hCases : mask/2^site.val % 2 = 0 ∨ mask/2^site.val % 2 = 1 := by omega
  rcases hCases with h0 | h1
  · simp [h0,walshLocatorBitWord]
  · simp [h1,walshLocatorBitWord]

open Light in
/-- The two descriptor arrays hold the selected local mask and the
power for each physical site. Use that site's output cell as scratch. -/
def oracleLightPhysicalMaskBitsBody (pBit : ℕ) : Stmt :=
  .for 7 (v 6) (
    .call pBit [M (v 0 +' v 7),M (v 1 +' v 7),k 2,v 2,v 3,v 4,v 5 +' v 7] 8 ;;
    .store (v 5 +' v 7) (v 8)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalMaskBits_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pBit masks places fr powers bits dst n fuel : ℕ}
    (word : Fin n → Bool) (mask place : Fin n → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalMaskBitsBody pBit))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+n ≤ fr)
    (hMasks : masks+n ≤ fr) (hPlaces : places+n ≤ fr)
    (hSepM : Apart dst n masks n) (hSepP : Apart dst n places n)
    (_hTwo : 2 ≤ lim.word) (_hPowers : powers ≤ fr) (_hBits : (bits : ℤ) ≤ lim.word)
    (hMasksData : ∀ j : Fin n, μ (masks+j.val) = (mask j : ℤ))
    (hPlacesData : ∀ j : Fin n, μ (places+j.val) = (place j : ℤ))
    (hWords : ∀ j : Fin n, (mask j : ℤ) ≤ lim.word ∧ (place j : ℤ) ≤ lim.word)
    (hBit : ∀ j : Fin n, ∀ mem,
      (∀ x < fr, Outside dst n x → mem x = μ x) →
      Meets lim P pBit (d+1) [mask j,place j,2,fr,powers,bits,dst+j.val] mem fuel
        (fun ret out => ret = walshLocatorBitWord (word j) ∧
          ∀ x < fr, x ≠ dst+j.val → out x = mem x)) :
    Meets lim P entry d [masks,places,fr,powers,bits,dst,n] μ
      (n*(fuel+85)+25) (fun ret out => ret = 0 ∧
        (∀ j : Fin n, out (dst+j.val) = walshLocatorBitWord (word j)) ∧
        ∀ x < fr, Outside dst n x → out x = μ x) := by
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin n, j.val < t → mem (dst+j.val) = walshLocatorBitWord (word j)) ∧
    ∀ x < fr, Outside dst n x → mem x = μ x
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalMaskBitsBody
  refine Ends.next (n*(fuel+85)+15) (Ends.forScratch [8] Inv n (fuel+75)
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩ ?_ ?_
    (by intros; light_side) (by simp) (by simp) hN ?_) ?_
  · intro t loc mem ht hm
    let j : Fin n := ⟨t,ht⟩
    have hM : mem (masks+t) = (mask j : ℤ) := by
      rw [hm.2 _ (by omega) (by unfold Apart at hSepM; unfold Outside; omega)]
      exact hMasksData j
    have hP : mem (places+t) = (place j : ℤ) := by
      rw [hm.2 _ (by omega) (by unfold Apart at hSepP; unfold Outside; omega)]
      exact hPlacesData j
    obtain ⟨hMW,hPW⟩ := hWords j
    have hCall := hBit j mem hm.2
    light_call hCall using j,hM,hP,Nat.cast_add with ret out hPost
    obtain ⟨rfl,hKeep⟩ := hPost
    have hVal : |walshLocatorBitWord (word j)| ≤ lim.word := by
      cases word j <;> simp [walshLocatorBitWord] <;> omega
    light_store (dst+t) (walshLocatorBitWord (word j)) using Nat.cast_add
    constructor
    · intro i hi
      change Function.update out (dst+t) (walshLocatorBitWord (word j)) (dst+i.val) = _
      by_cases hij : i = j
      · subst i
        exact Function.update_self ..
      · have hne : i.val ≠ t := fun h => hij (Fin.ext h)
        rw [Function.update_of_ne (by omega), hKeep _ (by have := i.isLt; omega) (by omega)]
        exact hm.1 i (by omega)
    · intro x hx hOutside
      change Function.update out (dst+t) (walshLocatorBitWord (word j)) x = μ x
      have hne : x ≠ dst+t := by unfold Outside at hOutside; omega
      rw [Function.update_of_ne hne, hKeep _ hx hne, hm.2 _ hx hOutside]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light Light.Filter2 in
theorem oracleLightPhysicalMaskBitsConcrete_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pBit pDivmod pMod pQuot masks places fr powers bits dst n fuel V : ℕ}
    (height : Fin n → ℕ) (site : ∀ j, Fin (height j)) (mask : Fin n → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalMaskBitsBody pBit))
    (hDigit : P[pBit]? = some (oracleLightFiniteProductDigitBody pDivmod pMod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hPreR : Emod.Pre lim 2 V fr)
    (hDst : dst+n ≤ fr) (hMasks : masks+n ≤ fr) (hPlaces : places+n ≤ fr)
    (hPowRegion : powers+bits ≤ fr)
    (hSepM : Apart dst n masks n) (hSepP : Apart dst n places n)
    (hSepPow : Apart dst n powers bits)
    (hPow : Seg μ powers (powList 2 bits))
    (hBits : (bits : ℤ) ≤ lim.word)
    (hMasksData : ∀ j : Fin n, μ (masks+j.val) = (mask j : ℤ))
    (hPlacesData : ∀ j : Fin n, μ (places+j.val) = ((2^(site j).val : ℕ) : ℤ))
    (hMask : ∀ j, mask j < 2^(height j) ∧ mask j ≤ V ∧ mask j < 2^bits)
    (hPlace : ∀ j, Emod.Pre lim (2^(site j).val) V fr)
    (hMax : ∀ j, ((2^(site j).val : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFuel : ∀ j, selectorNatDivmodTime (mask j) (2^(site j).val) bits +
      emodTime (mask j / 2^(site j).val) 2 + 60 ≤ fuel) :
    Meets lim P entry d [masks,places,fr,powers,bits,dst,n] μ
      (n*(fuel+85)+25) (fun ret out => ret = 0 ∧
        (∀ j : Fin n, out (dst+j.val) = walshLocatorBitWord ((mask j).testBit (site j).val)) ∧
        ∀ x < fr, Outside dst n x → out x = μ x) := by
  have hSpace := hPreR.space
  have hFree := hPreR.free
  have hWord := hPreR.word
  refine oracleLightPhysicalMaskBits_meets _ mask (fun j => 2^(site j).val) he (by omega)
    hSpace (by omega) hDst hMasks hPlaces hSepM hSepP (by omega) (by omega)
    hBits hMasksData hPlacesData (fun j => ?_) ?_
  · have hw := (hPlace j).word
    have hv := (hMask j).2.1
    omega
  · intro j mem hFrame
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      exact hFrame _ (by omega) (by unfold Apart at hSepPow; unfold Outside; omega)
    exact (oracleLightPhysicalMaskBit_meets (d := d+1) (site j) (hMask j).1 hDigit hd hm hq
      (by omega) hPreR (hPlace j) (hMask j).2.1 (hMask j).2.2 hPow' hPowRegion
      (by have := j.isLt; omega) (hMax j)).mono (hFuel j) (fun _ _ h => h)

open Light in
/-- Generate site bits into the temporary buffer and return the packed word. -/
def oracleLightPhysicalMaskAssembleBody (pBits pPack : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7 ;;
  .call pPack [v 5,v 3,v 6] 0

open Light in
theorem oracleLightPhysicalMaskAssemble_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pBits pPack masks places fr powers bits dst n fuel : ℕ}
    (word : Fin n → Bool)
    (he : P[entry]? = some (oracleLightPhysicalMaskAssembleBody pBits pPack))
    (hPack : P[pPack]? = some selectorLowDotBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+n ≤ fr) (hPowers : powers+n ≤ fr)
    (hSep : Apart dst n powers n)
    (_hMasks : masks ≤ fr) (_hPlaces : places ≤ fr) (_hBits : (bits : ℤ) ≤ lim.word)
    (hPowerData : ∀ j : Fin n, μ (powers+j.val) = ((2^j.val : ℕ) : ℤ))
    (hWord : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hGenerate : Meets lim P pBits (d+1) [masks,places,fr,powers,bits,dst,n] μ fuel
      (fun ret out => ret = 0 ∧
        (∀ j : Fin n, out (dst+j.val) = walshLocatorBitWord (word j)) ∧
        ∀ x < fr, Outside dst n x → out x = μ x)) :
    Meets lim P entry d [masks,places,fr,powers,bits,dst,n] μ
      (fuel+selectorLowDotTime n+70)
      (fun ret out => ret = ((walshWordIndex n word).val : ℤ) ∧
        ∀ x < fr, Outside dst n x → out x = μ x) := by
  apply Meets.of_body he
  unfold oracleLightPhysicalMaskAssembleBody
  light_call hGenerate with ret mem hPost
  obtain ⟨_,hData,hKeep⟩ := hPost
  have hPowRead (j : Fin n) : mem (powers+j.val) = ((2^j.val : ℕ) : ℤ) := by
    have hj := j.isLt
    rw [hKeep _ (by omega) (by unfold Apart at hSep; unfold Outside; omega)]
    exact hPowerData j
  have hRun := oracleLightPackPhysicalWord_meets (d := d+1) word hPack hSpace
    (hDst.trans hFr) (hPowers.trans hFr) hData hPowRead hWord
  light_call hRun with ret out hPost
  obtain ⟨hRet,rfl⟩ := hPost
  exact ⟨hRet,hKeep⟩

open Light in
theorem oracleLightBalancedMaskAssemble_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {F M K : ℕ} [NeZero F]
    {d entry pBits pPack masks places fr powers bits dst fuel : ℕ}
    (count : Fin F → ℕ)
    (read : ∀ i, Fin (count i) →
      WalshBandBlock (balancedPartSize F M i) (oracleLightBalancedOrdinarySize F M K i))
    (rank : Fin (∏ i, count i))
    (he : P[entry]? = some (oracleLightPhysicalMaskAssembleBody pBits pPack))
    (hPack : P[pPack]? = some selectorLowDotBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+(M+K) ≤ fr) (hPowers : powers+(M+K) ≤ fr)
    (hSep : Apart dst (M+K) powers (M+K))
    (hMasks : masks ≤ fr) (hPlaces : places ≤ fr) (hBits : (bits : ℤ) ≤ lim.word)
    (hPowerData : ∀ j : Fin (M+K), μ (powers+j.val) = ((2^j.val : ℕ) : ℤ))
    (hWord : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word)
    (hGenerate : Meets lim P pBits (d+1) [masks,places,fr,powers,bits,dst,((M+K : ℕ) : ℤ)] μ fuel
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (M+K),
          let region : Fin F := ⟨j.val % F, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne F))⟩
          out (dst+j.val) = walshLocatorBitWord
            ((selectorPhysicalGoodMask (read region (finPiFinEquiv.symm rank region))).testBit (j.val/F))) ∧
        ∀ x < fr, Outside dst (M+K) x → out x = μ x)) :
    let Q := oracleLightFiniteProductCatalogRead (balancedPartsEquiv F M).symm
      (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K) count read rank
    Meets lim P entry d [masks,places,fr,powers,bits,dst,((M+K : ℕ) : ℤ)] μ
      (fuel+selectorLowDotTime (M+K)+70)
      (fun ret out => ret = (selectorPhysicalGoodMask Q : ℤ) ∧
        ∀ x < fr, Outside dst (M+K) x → out x = μ x) := by
  intro Q
  refine oracleLightPhysicalMaskAssemble_meets (fun j => decide (j ∈ Q.val)) he hPack hDepth hSpace
    hFr hDst hPowers hSep hMasks hPlaces hBits hPowerData hWord (hGenerate.mono le_rfl ?_)
  intro ret out h
  refine ⟨h.1, ?_, h.2.2⟩
  intro j
  have hAt := h.2.1 j
  dsimp only at hAt
  rw [← oracleLightBalancedFiniteCatalogRead_bit count read rank j] at hAt
  change out (dst+j.val) = walshLocatorBitWord
    ((walshWordIndex _ (fun p => decide (p ∈ Q.val))).val.testBit j.val) at hAt
  rwa [walshWordIndex_testBit] at hAt

open Light in
/-- ABI: [regionMasks, regions, fr, powers, bits, masks, places, sites].
Each physical site reads one selected regional mask and its local place. -/
def oracleLightBalancedMaskDescriptorsBody (pDivmod : ℕ) : Stmt :=
  .for 8 (v 7) (
    .call pDivmod [v 8,v 1,v 2,v 3,v 4,v 6 +' v 8] 9 ;;
    .store (v 5 +' v 8) (M (v 0 +' M (v 6 +' v 8))) ;;
    .store (v 6 +' v 8) (M (v 3 +' v 9))) ;;
  .set 0 (k 0)

open Light Light.Filter2 in
theorem oracleLightBalancedMaskDescriptors_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pDivmod pMod pQuot source F fr powers bits masks places n V fuel : ℕ}
    (he : P[entry]? = some (oracleLightBalancedMaskDescriptorsBody pDivmod))
    (hd : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hPre : Emod.Pre lim F V fr)
    (hN : n ≤ V) (hBound : ∀ j < n, j/F < bits ∧ j/F < 2^bits)
    (hMax : (F : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hSrc : source+F ≤ fr) (hPowReg : powers+bits ≤ fr)
    (hMasks : masks+n ≤ fr) (hPlaces : places+n ≤ fr)
    (hMP : Apart masks n places n)
    (hMS : Apart masks n source F) (hPS : Apart places n source F)
    (hMW : Apart masks n powers bits) (hPW : Apart places n powers bits)
    (hPow : Seg μ powers (powList 2 bits))
    (hVal : ∀ i < F, |μ (source+i)| ≤ lim.word)
    (hPowerWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hFuel : ∀ j < n, selectorNatDivmodTime j F bits ≤ fuel) :
    Meets lim P entry d [source,F,fr,powers,bits,masks,places,n] μ
      (n*(fuel+140)+25) (fun ret out => ret = 0 ∧
        (∀ j < n, out (masks+j) = μ (source+j%F) ∧ out (places+j) = ((2^(j/F) : ℕ) : ℤ)) ∧
        ∀ x < fr, Outside masks n x → Outside places n x → out x = μ x) := by
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < t, mem (masks+j) = μ (source+j%F) ∧ mem (places+j) = ((2^(j/F) : ℕ) : ℤ)) ∧
    ∀ x < fr, Outside masks n x → Outside places n x → mem x = μ x
  have hFree := hPre.free
  have hSpace := hPre.space
  have hWord := hPre.word
  have hF := hPre.mod_pos
  have hNWord : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightBalancedMaskDescriptorsBody
  refine Ends.next (n*(fuel+140)+15) (Ends.forScratch [9] Inv n (fuel+130)
    ⟨by omega,fun _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hNWord ?_) ?_
  · intro t loc mem ht hInv
    have hR := Nat.mod_lt t hF
    have hQ := (hBound t ht).1
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      exact hInv.2 _ (by omega)
        (by unfold Apart at hMW; unfold Outside; omega)
        (by unfold Apart at hPW; unfold Outside; omega)
    have hRun := selectorNatDivmod_meets (d := d+1) (μ := mem) (dst := places+t)
      hd hm hq hDepth hPre (by omega) (hBound t ht).2 hMax hPow' hPowReg (by omega)
    have hRun := hRun.mono (hFuel t ht) (fun _ _ h => h)
    light_call hRun using Nat.cast_add with ret out hPost
    obtain ⟨rfl,hRem,hKeep⟩ := hPost
    have hMask : out (source+t%F) = μ (source+t%F) := by
      rw [hKeep _ (by omega) (by unfold Apart at hPS; omega)]
      exact hInv.2 _ (by omega) (by unfold Apart at hMS; unfold Outside; omega)
        (by unfold Apart at hPS; unfold Outside; omega)
    have hPowerInside : powers+t/F < powers+bits := Nat.add_lt_add_left hQ _
    have hPowerAfter : powers ≤ powers+t/F := Nat.le_add_right _ _
    have hPower : out (powers+t/F) = ((2^(t/F) : ℕ) : ℤ) := by
      have hNe : powers+t/F ≠ places+t := by rcases hPW with h | h <;> omega
      rw [hKeep (powers+t/F) (by omega) hNe]
      simpa [powList, hQ] using hPow' (t/F) (by simpa only [length_powList] using hQ)
    have hMaskFit := hVal _ hR
    have hPowerFit : ((2^(t/F) : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hQ.le)).trans hPowerWord
    have hMaskAddr : ((source : ℤ)+((t%F : ℕ) : ℤ)).toNat = source+t%F := by omega
    have hMaskAddrZ : ((source : ℤ)+(t : ℤ) % (F : ℤ)).toNat = source+t%F := by
      simpa only [Int.natCast_emod] using hMaskAddr
    light_store (masks+t) (μ (source+t%F)) using hMask,hRem,hMaskAddr,hMaskAddrZ,Nat.cast_add
    have hPowerKeep : Function.update out (masks+t) (μ (source+t%F)) (powers+t/F) =
        ((2^(t/F) : ℕ) : ℤ) := by
      have hNe : powers+t/F ≠ masks+t := by rcases hMW with h | h <;> omega
      rw [Function.update_of_ne hNe, hPower]
    have hPowAddr : ((powers : ℤ)+((t/F : ℕ) : ℤ)).toNat = powers+t/F := by
      rw [← Nat.cast_add, Int.toNat_natCast]
    have hPowAddrZ : ((powers : ℤ)+(t : ℤ)/(F : ℤ)).toNat = powers+t/F := by
      simpa only [Int.natCast_ediv] using hPowAddr
    light_store (places+t) ((2^(t/F) : ℕ) : ℤ) using hPowerKeep,hPowAddr,hPowAddrZ,Nat.cast_add
    let finalMem := Function.update (Function.update out (masks+t) (μ (source+t%F)))
      (places+t) ((2^(t/F) : ℕ) : ℤ)
    change Inv (t+1) finalMem
    constructor
    · intro j hj
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · have hmj : masks+j ≠ places+t := by unfold Apart at hMP; omega
        have hpj : places+j ≠ masks+t := by unfold Apart at hMP; omega
        refine ⟨?_,?_⟩
        · dsimp [finalMem]
          rw [Function.update_of_ne hmj, Function.update_of_ne (by omega),
            hKeep _ (by omega) hmj]
          exact (hInv.1 j hlt).1
        · dsimp [finalMem]
          rw [Function.update_of_ne (by omega), Function.update_of_ne hpj,
            hKeep _ (by omega) (by omega)]
          exact (hInv.1 j hlt).2
      · exact ⟨by
          dsimp [finalMem]
          rw [Function.update_of_ne (by unfold Apart at hMP; omega),Function.update_self],
          Function.update_self ..⟩
    · intro x hx hOutM hOutP
      have hm' : x ≠ masks+t := by unfold Outside at hOutM; omega
      have hp' : x ≠ places+t := by unfold Outside at hOutP; omega
      dsimp [finalMem]
      rw [Function.update_of_ne hp', Function.update_of_ne hm', hKeep _ hx hp',
        hInv.2 _ hx hOutM hOutP]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- ABI: [rank, regions, counts, radixPlaces, tables, fr, powers, bits, dst].
Read one mask per region, using the destination cell as the lookup scratch. -/
def oracleLightFiniteProductReadMasksBody (pRead : ℕ) : Stmt :=
  .for 9 (v 1) (
    .call pRead [v 0,M (v 3 +' v 9),M (v 2 +' v 9),v 5,v 6,v 7,
      v 8 +' v 9,M (v 4 +' v 9)] 10 ;;
    .store (v 8 +' v 9) (v 10)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightFiniteProductReadMasks_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {F : ℕ}
    (count : Fin F → ℕ) (rank : Fin (∏ i, count i))
    (mask : ∀ i, Fin (count i) → ℤ) (table : Fin F → ℕ)
    {d entry pRead counts radixPlaces tables fr powers bits dst fuel : ℕ}
    (he : P[entry]? = some (oracleLightFiniteProductReadMasksBody pRead))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+F ≤ fr)
    (hCounts : counts+F ≤ fr) (hPlaces : radixPlaces+F ≤ fr) (hTables : tables+F ≤ fr)
    (hSepC : Apart dst F counts F) (hSepP : Apart dst F radixPlaces F) (hSepT : Apart dst F tables F)
    (_hPow : powers ≤ fr) (_hBits : (bits : ℤ) ≤ lim.word)
    (_hRank : (rank.val : ℤ) ≤ lim.word) :
    let radixPlace (i : Fin F) := ∏ j : Fin i.val, count (Fin.castLE i.isLt.le j)
    (∀ i : Fin F, μ (counts+i.val) = (count i : ℤ) ∧
      μ (radixPlaces+i.val) = (radixPlace i : ℤ) ∧ μ (tables+i.val) = (table i : ℤ)) →
    (∀ i : Fin F, (count i : ℤ) ≤ lim.word ∧ (radixPlace i : ℤ) ≤ lim.word ∧
      (table i : ℤ) ≤ lim.word ∧ |mask i (finPiFinEquiv.symm rank i)| ≤ lim.word) →
    (∀ i : Fin F, ∀ mem, (∀ x < fr, Outside dst F x → mem x = μ x) →
      Meets lim P pRead (d+1)
        [rank.val,radixPlace i,count i,fr,powers,bits,dst+i.val,table i] mem fuel
        (fun ret out => ret = mask i (finPiFinEquiv.symm rank i) ∧
          ∀ x < fr, x ≠ dst+i.val → out x = mem x)) →
    Meets lim P entry d [rank.val,F,counts,radixPlaces,tables,fr,powers,bits,dst] μ
      (F*(fuel+135)+25) (fun ret out => ret = 0 ∧
        (∀ i : Fin F, out (dst+i.val) = mask i (finPiFinEquiv.symm rank i)) ∧
        ∀ x < fr, Outside dst F x → out x = μ x) := by
  intro radixPlace hData hWord hRead
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ i : Fin F, i.val < t → mem (dst+i.val) = mask i (finPiFinEquiv.symm rank i)) ∧
    ∀ x < fr, Outside dst F x → mem x = μ x
  have hF : (F : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightFiniteProductReadMasksBody
  refine Ends.next (F*(fuel+135)+15) (Ends.forScratch [10] Inv F (fuel+125)
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩ ?_ ?_
    (by intros; light_side) (by simp) (by simp) hF ?_) ?_
  · intro t loc mem ht hInv
    let i : Fin F := ⟨t,ht⟩
    obtain ⟨hCount,hPlace,hTable⟩ := hData i
    have hC : mem (counts+t) = (count i : ℤ) := by
      rw [hInv.2 _ (by omega) (by unfold Apart at hSepC; unfold Outside; omega)]
      exact hCount
    have hP : mem (radixPlaces+t) = (radixPlace i : ℤ) := by
      rw [hInv.2 _ (by omega) (by unfold Apart at hSepP; unfold Outside; omega)]
      exact hPlace
    have hT : mem (tables+t) = (table i : ℤ) := by
      rw [hInv.2 _ (by omega) (by unfold Apart at hSepT; unfold Outside; omega)]
      exact hTable
    obtain ⟨hCW,hPW,hTW,hMaskFit⟩ := hWord i
    have hRun := hRead i mem hInv.2
    light_call hRun using i,hC,hP,hT,Nat.cast_add with ret out hPost
    obtain ⟨rfl,hFrame⟩ := hPost
    light_store (dst+t) (mask i (finPiFinEquiv.symm rank i)) using Nat.cast_add
    constructor
    · intro j hj
      change Function.update out (dst+t) (mask i (finPiFinEquiv.symm rank i)) (dst+j.val) = _
      by_cases hij : j = i
      · subst j
        exact Function.update_self ..
      · have hne : j.val ≠ t := fun h => hij (Fin.ext h)
        rw [Function.update_of_ne (by omega), hFrame _ (by have := j.isLt; omega) (by omega)]
        exact hInv.1 j (by omega)
    · intro x hx ho
      have hne : x ≠ dst+t := by unfold Outside at ho; omega
      change Function.update out (dst+t) (mask i (finPiFinEquiv.symm rank i)) x = μ x
      rw [Function.update_of_ne hne,hFrame _ hx hne,hInv.2 _ hx ho]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i => h.1 i i.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Produce a packed catalog mask using regional lookups, descriptor
expansion, and bit assembly in that order. -/
def oracleLightBalancedCatalogMaskBody (pRead pDescriptors pAssemble : ℕ) : Stmt :=
  .call pRead [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pDescriptors [v 8,v 1,v 5,v 6,v 7,v 9,v 10,v 12] 13 ;;
  .call pAssemble [v 9,v 10,v 5,v 6,v 7,v 11,v 12] 0

open Light in
theorem oracleLightBalancedCatalogMask_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pRead pDescriptors pAssemble rank F counts radixPlaces tables fr powers bits
      source masks places dst n readFuel descriptorFuel assembleFuel : ℕ}
    (selected : Fin F → ℕ)
    {result : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightBalancedCatalogMaskBody pRead pDescriptors pAssemble))
    (hDepth : d < lim.depth)
    (hWords : ∀ z ∈ ([rank,F,counts,radixPlaces,tables,fr,powers,bits,
      source,masks,places,dst,n] : List ℤ), |z| ≤ lim.word)
    (hRead : Meets lim P pRead (d+1) [rank,F,counts,radixPlaces,tables,fr,powers,bits,source] μ
      readFuel (fun ret out => ret = 0 ∧
        (∀ i : Fin F, out (source+i.val) = (selected i : ℤ)) ∧
        ∀ x < fr, Outside source F x → out x = μ x))
    (hFpos : 0 < F) (hSource : source+F ≤ fr) (hSepM : Apart source F masks n) (hSepP : Apart source F places n)
    (hDescriptors : ∀ mem, (∀ i : Fin F, mem (source+i.val) = (selected i : ℤ)) →
      (∀ x < fr, Outside source F x → mem x = μ x) →
      Meets lim P pDescriptors (d+1) [source,F,fr,powers,bits,masks,places,n] mem descriptorFuel
        (fun ret out => ret = 0 ∧
          (∀ j < n, out (masks+j) = mem (source+j%F) ∧
            out (places+j) = ((2^(j/F) : ℕ) : ℤ)) ∧
          ∀ x < fr, Outside masks n x → Outside places n x → out x = mem x))
    (hAssemble : ∀ mem,
      (∀ i : Fin F, mem (source+i.val) = (selected i : ℤ)) →
      (∀ j < n, mem (masks+j) = mem (source+j%F) ∧
        mem (places+j) = ((2^(j/F) : ℕ) : ℤ)) →
      (∀ x < fr, Outside masks n x → Outside places n x → Outside source F x → mem x = μ x) →
      Meets lim P pAssemble (d+1) [masks,places,fr,powers,bits,dst,n] mem assembleFuel result) :
    Meets lim P entry d [rank,F,counts,radixPlaces,tables,fr,powers,bits,source,masks,places,dst,n] μ
      (readFuel+descriptorFuel+assembleFuel+130) result := by
  have hr := hWords _ (by simp : (rank : ℤ) ∈ _)
  have hF := hWords _ (by simp : (F : ℤ) ∈ _)
  have hc := hWords _ (by simp : (counts : ℤ) ∈ _)
  have hpl := hWords _ (by simp : (radixPlaces : ℤ) ∈ _)
  have ht := hWords _ (by simp : (tables : ℤ) ∈ _)
  have hf := hWords _ (by simp : (fr : ℤ) ∈ _)
  have hp := hWords _ (by simp : (powers : ℤ) ∈ _)
  have hb := hWords _ (by simp : (bits : ℤ) ∈ _)
  have hs := hWords _ (by simp : (source : ℤ) ∈ _)
  have hms := hWords _ (by simp : (masks : ℤ) ∈ _)
  have hps := hWords _ (by simp : (places : ℤ) ∈ _)
  have hd := hWords _ (by simp : (dst : ℤ) ∈ _)
  have hn := hWords _ (by simp : (n : ℤ) ∈ _)
  apply Meets.of_body he
  unfold oracleLightBalancedCatalogMaskBody
  light_call hRead with ret mem hPost
  light_call (hDescriptors mem hPost.2.1 hPost.2.2) with ret out hDesc
  have hSaved (i : Fin F) : out (source+i.val) = (selected i : ℤ) := by
    have hi := i.isLt
    rw [hDesc.2.2 _ (by omega) (by unfold Apart at hSepM; unfold Outside; omega)
      (by unfold Apart at hSepP; unfold Outside; omega)]
    exact hPost.2.1 i
  have hFrame : ∀ x < fr, Outside masks n x → Outside places n x →
      Outside source F x → out x = μ x :=
    fun x hx hm hp hs => (hDesc.2.2 x hx hm hp).trans (hPost.2.2 x hx hs)
  have hDesc' : ∀ j < n, out (masks+j) = out (source+j%F) ∧
      out (places+j) = ((2^(j/F) : ℕ) : ℤ) := by
    intro j hj
    have h := hDesc.2.1 j hj
    have hSrc : out (source+j%F) = mem (source+j%F) := by
      have hmod := Nat.mod_lt j hFpos
      exact hDesc.2.2 _ (by omega)
        (by unfold Apart at hSepM; unfold Outside; omega)
        (by unfold Apart at hSepP; unfold Outside; omega)
    exact ⟨h.1.trans hSrc.symm,h.2⟩
  light_call (hAssemble out hSaved hDesc' hFrame) with ret out hPost
  exact hPost

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate

/-- The compact catalog follows the exact combination-visitor order.
A zero result from the tester is omitted. -/
def selectorGoodCatalogPrefix (tag : ℕ → ℤ) (j : ℕ) : List ℤ :=
  ((List.range j).map tag).filter (fun z => 0 < z)

theorem selectorGoodCatalogPrefix_succ (tag : ℕ → ℤ) (j : ℕ) :
    selectorGoodCatalogPrefix tag (j+1) =
      selectorGoodCatalogPrefix tag j ++ (if 0 < tag j then [tag j] else []) := by
  rw [selectorGoodCatalogPrefix,List.range_succ,List.map_append,List.filter_append]
  by_cases h : 0 < tag j <;> simp [selectorGoodCatalogPrefix,h]

theorem selectorGoodCatalogPrefix_length (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length =
      ((Finset.range j).filter (fun i => 0 < tag i)).card := by
  induction j with
  | zero => simp [selectorGoodCatalogPrefix]
  | succ j ih =>
    rw [selectorGoodCatalogPrefix_succ,List.length_append,ih,Finset.range_add_one,Finset.filter_insert]
    have hn : j ∉ (Finset.range j).filter (fun i => 0 < tag i) := by simp
    by_cases h : 0 < tag j <;> simp [h,Finset.card_insert_of_notMem hn,Nat.add_comm]

private theorem selectorGoodCatalogPrefix_length_le (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length ≤ j := by
  rw [selectorGoodCatalogPrefix_length]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

set_option maxHeartbeats 1800000 in
/-- An executable binomial sweep retains the exact good tags without a
preloaded decision column. The supplied online tester only writes its
own scratch and consumes the current subset through the native ABI. -/
theorem selectorVisitGoodCatalog_meets
    {lim : Limits} {P : Program}
    {d entry pInit pLoop pEmit pStep pPivot pSuffix pTest pSink k n ptr ctx cursor dst scratch span T : ℕ}
    {μ : ℕ → ℤ} (tag : ℕ → ℤ) (hk : k ≤ n)
    (he : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pEmit pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hEmit : P[pEmit]? = some (selectorEmitMaskVisitBody pTest pSink))
    (hSink : P[pSink]? = some selectorAppendMaskTagBody)
    (hPtr : ptr+k ≤ lim.space) (hN : (n : ℤ) ≤ lim.word)
    (hCtx : ctx+18 ≤ lim.space) (hCur : cursor < lim.space)
    (hDst : dst+n.choose k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hDepth : d+3 < lim.depth)
    (hCurDst : Apart cursor 1 dst (n.choose k))
    (hCurPtr : Apart cursor 1 ptr k)
    (hDstPtr : Apart dst (n.choose k) ptr k)
    (hCurScratch : Apart cursor 1 scratch span)
    (hDstScratch : Apart dst (n.choose k) scratch span)
    (hPtrScratch : Apart ptr k scratch span)
    (hCtxPtr : Apart ctx 18 ptr k) (hCtxScratch : Apart ctx 18 scratch span)
    (hCtxCur : Apart ctx 18 cursor 1) (hCtxDst : Apart ctx 18 dst (n.choose k))
    (hInitCur : μ cursor = 0)
    (hCurField : μ (ctx+16) = (cursor : ℤ)) (hDstField : μ (ctx+17) = (dst : ℤ))
    (hTag : ∀ j < n.choose k, |tag j| ≤ lim.word)
    (hTest : ∀ j < n.choose k, ∀ mem : ℕ → ℤ,
      (∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
        Outside dst (n.choose k) x → mem x = μ x) →
      (∀ i < k, mem (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)) →
      Meets lim P pTest (d+3) [k,ptr,ctx] mem T
        (fun ret out => ret = tag j ∧ SameOutside mem out scratch span)) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+n.choose k*(T+60*k+215)+65) (fun _ out =>
        SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag (n.choose k)) out ∧
        ∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
          Outside dst (n.choose k) x → out x = μ x) := by
  let stable (mem : ℕ → ℤ) := ∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
    Outside dst (n.choose k) x → mem x = μ x
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag j) mem ∧ stable mem
  have hInitInv (mem : ℕ → ℤ) (hf : SameOutside μ mem ptr k) : inv 0 mem := by
    refine ⟨⟨?_,by simp [selectorGoodCatalogPrefix]⟩,fun x hx _ _ _ => hf x hx⟩
    exact (hf _ (by unfold Apart at hCurPtr; unfold Outside; omega)).trans hInitCur
  have hStepInv (j : ℕ) (_ : j ≤ n.choose k) (mem out : ℕ → ℤ)
      (h : inv j mem) (hf : SameOutside mem out ptr k) : inv j out := by
    refine ⟨selectorTagStream_preserved h.1 hf
      (by unfold Apart at hCurPtr; omega) ?_,fun x hx hs hc hd => (hf x hx).trans (h.2 x hx hs hc hd)⟩
    have hj := (selectorGoodCatalogPrefix_length_le tag j).trans ‹j ≤ n.choose k›
    unfold Apart at hDstPtr ⊢
    omega
  have hRun := selectorVisitAllSubsets_meets (d := d) (ctx := ctx) (fun _ => T+80) inv he hInit hLoop hStep hPivot hSuffix
    hInitInv hk hPtr hN (by omega) hSpace (by omega) (by omega) ?_ hStepInv
  · refine hRun.mono ?_ (fun _ _ h => h)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact le_of_eq (by ring)
  · intro j hj mem h hCoords
    have hCap := (selectorGoodCatalogPrefix_length_le tag j).trans_lt hj
    have hTagFrame := selectorEmitMaskTag_stream (lookupTime := T) (d := d+2) (add := k) (innerPtr := ptr) (selectorGoodCatalogPrefix tag j) (tag j)
      hEmit hSink hCtx hCur hDst (fun _ => hCap) hCurDst hCurScratch
      (by unfold Apart at hDstScratch ⊢; omega) hCtxScratch
      (μ := mem) (scratch := scratch) (span := span)
    have hCtxKeep (i : ℕ) (hi : i < 18) : mem (ctx+i) = μ (ctx+i) := by
      apply h.2
      all_goals unfold Apart at hCtxPtr hCtxScratch hCtxCur hCtxDst
      all_goals try unfold Outside
      all_goals omega
    have hCall := hTagFrame ((hCtxKeep 16 (by decide)).trans hCurField)
      ((hCtxKeep 17 (by decide)).trans hDstField) h.1 (by omega) (by omega) hSpace hSmall
      (hTag j hj) (by omega) (hTest j hj mem h.2 hCoords)
    refine hCall.mono (by omega) ?_
    intro _ out hResult
    obtain ⟨_,hStream,hFrame⟩ := hResult
    refine ⟨⟨by rwa [selectorGoodCatalogPrefix_succ],?_⟩,?_⟩
    · intro x hp hScr hc hd
      refine (hFrame x hScr (fun _ => ⟨hc,?_⟩)).trans (h.2 x hp hScr hc hd)
      unfold Outside at hd
      omega
    · intro i hi
      have hPAddr : Outside scratch span (ptr+i) := by unfold Apart Outside at *; omega
      have hPC : ptr+i ≠ cursor := by unfold Apart at hCurPtr; omega
      have hPD : ptr+i ≠ dst+(selectorGoodCatalogPrefix tag j).length := by
        unfold Apart at hDstPtr
        omega
      exact (hFrame _ hPAddr (fun _ => ⟨hPC,hPD⟩)).trans (hCoords i hi)


/-- Reset the live count before scanning the subset family and return the
actual count from the cursor. ABI adds the cursor to the visitor inputs. -/
def selectorBuildGoodCatalogBody (pVisit : ℕ) : Stmt :=
  .store (v 4) (k 0) ;;
  .call pVisit [v 0,v 1,v 2,v 3] 5 ;;
  .set 0 (M (v 4))

theorem selectorBuildGoodCatalog_meets
    {lim : Limits} {P : Program} {d entry pVisit k n ptr ctx cursor dst T : ℕ}
    {μ : ℕ → ℤ} {tags : List ℤ} {R : (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorBuildGoodCatalogBody pVisit))
    (hDepth : d < lim.depth) (hCur : cursor < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ w ∈ ([k,n,ptr,ctx] : List ℤ), |w| ≤ lim.word)
    (_hCount : (tags.length : ℤ) ≤ lim.word)
    (hVisit : Meets lim P pVisit (d+1) [k,n,ptr,ctx] (Function.update μ cursor 0) T
      (fun _ out => SelectorTagStream cursor dst tags out ∧ R out)) :
    Meets lim P entry d [k,n,ptr,ctx,cursor] μ (T+35)
      (fun ret out => ret = (tags.length : ℤ) ∧ SelectorTagStream cursor dst tags out ∧ R out) := by
  apply Meets.of_body he
  unfold selectorBuildGoodCatalogBody
  light_store cursor 0
  have hk : (k : ℤ) ≤ lim.word := (abs_le.mp (hArgs k (by simp))).2
  have hn : (n : ℤ) ≤ lim.word := (abs_le.mp (hArgs n (by simp))).2
  have hp : (ptr : ℤ) ≤ lim.word := (abs_le.mp (hArgs ptr (by simp))).2
  have hx : (ctx : ℤ) ≤ lim.word := (abs_le.mp (hArgs ctx (by simp))).2
  refine Ends.callToThen hVisit ?_ (by light_side) hDepth (by light_time)
  intro ret mem h
  have hRead := h.1.1
  exact Ends.setTo (tags.length : ℤ) ⟨rfl,h.1,h.2⟩ (by light_side [hRead]) (by light_time)


/-- Translate the actual subset visitor's rank into the mathematical
restriction consumed by the binary locator test. -/
noncomputable def selectorGoodLocatorRank (m k : ℕ) :
    Fin ((m+k).choose m) ≃ WalshBandBlock m k :=
  ((SelectorSubset.enumerate (m+k) m).toEquiv.trans
    (SelectorSubset.embeddingEquiv (m+k) m)).trans Set.powersetCard.ofFinEmbEquiv

theorem selectorGoodLocatorRank_mem {m k j : ℕ} (hm : m ≤ m+k)
    (hj : j < (m+k).choose m) (site : Fin (m+k)) :
    site ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔
      ∃ i < m, (selectorSubsetSequence hm j).coords i = site.val := by
  change site ∈ (Set.powersetCard.ofFinEmbEquiv
    (SelectorSubset.embeddingEquiv _ _ (SelectorSubset.enumerate _ _ ⟨j,hj⟩))).val ↔ _
  refine (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ site).trans ?_
  have hIndex : selectorSubsetSequence hm j = SelectorSubset.enumerate _ _ ⟨j,hj⟩ := by
    unfold selectorSubsetSequence
    congr 2
    exact min_eq_left (by omega)
  rw [hIndex]
  let a := SelectorSubset.enumerate (m+k) m ⟨j,hj⟩
  have hCoord (i : Fin m) : a.coords i.val = ((SelectorSubset.embeddingEquiv _ _ a) i).val := by
    rw [SelectorSubset.coords,dif_pos i.isLt]
    rfl
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,(hCoord i).trans (congrArg Fin.val hi)⟩
  · rintro ⟨i,hi,hSite⟩
    exact ⟨⟨i,hi⟩,Fin.ext ((hCoord ⟨i,hi⟩).symm.trans hSite)⟩

noncomputable def selectorGoodLocatorTag {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (j : ℕ) : ℤ :=
  if h : j < (m+k).choose m then
    let s := selectorGoodLocatorRank m k ⟨j,h⟩
    if binaryLocatorGood matrices s then (selectorPhysicalGoodMask s : ℤ)+1 else 0
  else 0

theorem selectorGoodLocatorTag_positive {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    {j : ℕ} (hj : j < (m+k).choose m) :
    0 < selectorGoodLocatorTag matrices j ↔ binaryLocatorGood matrices (selectorGoodLocatorRank m k ⟨j,hj⟩) = true := by
  unfold selectorGoodLocatorTag
  rw [dif_pos hj]
  cases he : binaryLocatorGood matrices (selectorGoodLocatorRank m k ⟨j,hj⟩) <;> simp [he]

/-- The runtime cursor at the end of the good-only scan equals the
cardinality of the mathematical good locator family. -/
theorem selectorGoodLocatorCatalog_card {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k) :
    (selectorGoodCatalogPrefix (selectorGoodLocatorTag matrices) ((m+k).choose m)).length =
      (Finset.univ.filter (fun s : WalshBandBlock m k => binaryLocatorGood matrices s)).card := by
  classical
  rw [selectorGoodCatalogPrefix_length]
  let count := (m+k).choose m
  let rank := selectorGoodLocatorRank m k
  have hBound (j : ℕ) (hj : j ∈ (Finset.range count).filter (fun i => 0 < selectorGoodLocatorTag matrices i)) :
      j < count := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  refine Finset.card_bij (fun j hj => rank ⟨j,hBound j hj⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (selectorGoodLocatorTag_positive matrices (hBound j hj)).mp
      (Finset.mem_filter.mp hj).2⟩
  · intro i hi j hj he
    exact congrArg Fin.val (rank.injective he)
  · intro s hs
    let j := rank.symm s
    have hj : j.val ∈ (Finset.range count).filter (fun i => 0 < selectorGoodLocatorTag matrices i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,?_⟩
      apply (selectorGoodLocatorTag_positive matrices j.isLt).mpr
      exact (rank.apply_symm_apply s).symm ▸ (Finset.mem_filter.mp hs).2
    exact ⟨j.val,hj,rank.apply_symm_apply s⟩

end APSPResearch

end

/-! ### merged from `SelectorGoodBinaryRowRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Add a pivot row to a distinct destination row over GF(2), in place.
Both rows have one Boolean word per column. -/
def selectorGoodBinaryRowAddBody : Stmt :=
  .for 3 (v 2) (
    .ite (M (v 0 +' v 3) =' M (v 1 +' v 3))
      (.store (v 0 +' v 3) (k 0)) (.store (v 0 +' v 3) (k 1))) ;;
  .set 0 (k 0)

def selectorGoodBinaryRowAddTime (width : ℕ) : ℕ := 45*width+20

def selectorGoodBinaryWord (a : Bool) : ℤ := if a then 1 else 0

theorem selectorGoodBinaryWord_xor (a b : Bool) :
    selectorGoodBinaryWord (xor a b) = if selectorGoodBinaryWord a = selectorGoodBinaryWord b then 0 else 1 := by
  decide +revert

set_option maxHeartbeats 800000 in
theorem selectorGoodBinaryRowAdd_meets
    {lim : Limits} {P : Program} {d entry row pivot width : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → Bool)
    (he : P[entry]? = some selectorGoodBinaryRowAddBody)
    (hRow : row+width ≤ lim.space) (hPivot : pivot+width ≤ lim.space)
    (hApart : Apart row width pivot width)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hA : ∀ i < width, μ (row+i) = selectorGoodBinaryWord (a i))
    (hB : ∀ i < width, μ (pivot+i) = selectorGoodBinaryWord (b i)) :
    Meets lim P entry d [row,pivot,width] μ (selectorGoodBinaryRowAddTime width)
      (fun ret out => ret = 0 ∧
        (∀ i < width, out (row+i) = selectorGoodBinaryWord (xor (a i) (b i))) ∧
        SameOutside μ out row width) := by
  let f (i : ℕ) := selectorGoodBinaryWord (xor (a i) (b i))
  have hw (x : Bool) : |selectorGoodBinaryWord x| ≤ lim.word := by
    cases x <;> simp [selectorGoodBinaryWord] <;> omega
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryRowAddBody selectorGoodBinaryRowAddTime
  refine Ends.next (45*width+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ row f i) width 35 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi h
    subst mem
    have hReadA : wrote μ row f i (row+i) = selectorGoodBinaryWord (a i) :=
      (wrote_rest (by unfold Outside; omega)).trans (hA i hi)
    have hReadB : wrote μ row f i (pivot+i) = selectorGoodBinaryWord (b i) :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hB i hi)
    have hAddr (base : ℕ) : ((base : ℤ)+(i : ℤ)).toNat = base+i := by omega
    have hAW := abs_le.mp (hw (a i))
    have hBW := abs_le.mp (hw (b i))
    refine Ends.iteLast ?_ ?_ (by light_side [hAddr,hReadA,hReadB]) (by light_time)
    · intro hEq
      have hEq' : selectorGoodBinaryWord (a i) = selectorGoodBinaryWord (b i) := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hAddr,hReadA,hReadB] using hEq
      have hValue : f i = 0 := by simp [f,selectorGoodBinaryWord_xor,hEq']
      exact Ends.storeTo (row+i) 0 (by rw [← hValue]; exact wrote_succ (μ := μ) (dst := row) (f := f) (j := i))
        (by light_side) (by light_time)
    · intro hNe
      have hNe' : selectorGoodBinaryWord (a i) ≠ selectorGoodBinaryWord (b i) := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hAddr,hReadA,hReadB] using hNe
      have hValue : f i = 1 := by simp [f,selectorGoodBinaryWord_xor,hNe']
      exact Ends.storeTo (row+i) 1 (by rw [← hValue]; exact wrote_succ (μ := μ) (dst := row) (f := f) (j := i))
        (by light_side) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,?_,sameOutside_wrote (μ := μ) (dst := row) (f := f) le_rfl⟩
      (by light_side) (by light_time)
    exact fun i hi => wrote_done (μ := μ) (dst := row) (f := f) hi
  · rintro _ _ _ _ rfl
    light_side
  · light_time
  · light_time


/-- Find the first nonzero entry in a strided binary column, returning the
number of rows when no pivot exists. -/
def selectorGoodBinaryPivotBody : Stmt :=
  .set 4 (v 2) ;;
  .for 5 (v 2)
    (.ite (v 4 =' v 2)
      (.ite (M (v 0 +' v 5 *' v 1) =' k 1) (.set 4 (v 5)) .skip)
      .skip) ;;
  .set 0 (v 4)

def selectorGoodBinaryPivotTime (rows : ℕ) : ℕ := 45*rows+25

def SelectorGoodBinaryFirst (bit : ℕ → Bool) (rows seen pivot : ℕ) : Prop :=
  (pivot = rows ∧ ∀ i < seen, bit i = false) ∨
    (pivot < seen ∧ bit pivot = true ∧ ∀ i < pivot, bit i = false)

set_option maxHeartbeats 1400000 in
theorem selectorGoodBinaryPivot_meets
    {lim : Limits} {P : Program} {d entry base stride rows : ℕ} {μ : ℕ → ℤ}
    (bit : ℕ → Bool)
    (he : P[entry]? = some selectorGoodBinaryPivotBody)
    (hRoom : base+rows*stride ≤ lim.space) (hStride : 0 < stride)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hStrideWord : (stride : ℤ) ≤ lim.word)
    (hRead : ∀ i < rows, μ (base+i*stride) = selectorGoodBinaryWord (bit i)) :
    Meets lim P entry d [base,stride,rows] μ (selectorGoodBinaryPivotTime rows)
      (fun ret out => ∃ pivot : ℕ, ret = (pivot : ℤ) ∧ out = μ ∧
        SelectorGoodBinaryFirst bit rows rows pivot) := by
  have hRowsSp : rows ≤ lim.space :=
    (Nat.le_mul_of_pos_right rows hStride).trans (by omega)
  have hRows : (rows : ℤ) ≤ lim.word := by omega
  let state (j pivot : ℕ) := State.mk (frame [base,stride,rows,0,pivot,j]) μ
  let inv (j : ℕ) (σ : State) := ∃ pivot, σ = state j pivot ∧ SelectorGoodBinaryFirst bit rows j pivot
  apply Meets.of_body he
  unfold selectorGoodBinaryPivotBody selectorGoodBinaryPivotTime
  light_set (rows : ℤ)
  refine Ends.next (45*rows+10)
    (Ends.for inv rows 35 ?_ ?_ ?_ ?_ hRows ?_) ?_
  · refine ⟨rows,?_,Or.inl ⟨rfl,by simp⟩⟩
    congr 1
    funext i
    by_cases h4 : i = 4 <;> by_cases h5 : i = 5 <;>
      simp_all [frame,Function.update_of_ne]
    exact congrFun (frame_append_zeros [↑base,↑stride,↑rows,0,↑rows] 1).symm i
  · rintro j _ hj _ ⟨pivot,rfl,hInv⟩
    have hPivotFit : (pivot : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (hInv.elim (fun h => h.1.le) (fun h => h.1.le.trans hj.le))).trans hRows
    have hProd : j*stride+stride ≤ rows*stride := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    have hAddr : ((base : ℤ)+(j : ℤ)*stride).toNat = base+j*stride := by omega
    have hRead' : μ ((base : ℤ)+(j : ℤ)*stride).toNat = selectorGoodBinaryWord (bit j) := by
      rw [hAddr]
      exact hRead j hj
    have hRead0 := hRead j hj
    have hw : |selectorGoodBinaryWord (bit j)| ≤ lim.word := by
      cases bit j <;> simp [selectorGoodBinaryWord] <;> omega
    have hw' := abs_le.mp hw
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hEq
      have hEq' : pivot = rows := by simpa [Cond.Holds,Expr.val,frame,state] using hEq
      subst pivot
      have hNo : ∀ i < j, bit i = false := by
        rcases hInv with h | h
        · exact h.2
        · omega
      refine Ends.iteLast ?_ ?_ (by light_side [state,hRead',hAddr]) (by light_time)
      · intro hBit
        have hBit' : bit j = true := by
          cases he : bit j <;> simp [Cond.Holds,Expr.val,Op.eval,frame,state,hRead0,hAddr,selectorGoodBinaryWord,he] at hBit ⊢
        refine Ends.setTo (j : ℤ) ?_ (by light_side [state]) (by light_time)
        exact ⟨by rfl,j,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],Or.inr ⟨by omega,hBit',hNo⟩⟩
      · intro hBit
        have hBit' : bit j = false := by
          cases he : bit j <;> simp [Cond.Holds,Expr.val,Op.eval,frame,state,hRead0,hAddr,selectorGoodBinaryWord,he] at hBit ⊢
        refine Ends.skip ⟨by rfl,rows,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],Or.inl ⟨rfl,?_⟩⟩
        intro i hi
        by_cases hij : i = j
        · exact hij.symm ▸ hBit'
        · exact hNo i (by omega)
    · intro hNe
      have hNe' : pivot ≠ rows := by simpa [Cond.Holds,Expr.val,frame,state] using hNe
      rcases hInv with h | h
      · exact (hNe' h.1).elim
      · exact Ends.skip ⟨by rfl,pivot,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],
          Or.inr ⟨by omega,h.2⟩⟩
  · rintro _ _ ⟨pivot,rfl,h⟩
    have hp : (pivot : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (h.elim (fun h => h.1.le) (fun h => h.1.le))).trans hRows
    exact Ends.setTo (pivot : ℤ) ⟨pivot,rfl,rfl,h⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨pivot,rfl,_⟩
    light_side [state]
  · light_time
  · light_time


/-- Exact row-major representation of a square binary restriction. -/
def SelectorGoodBinaryMatrixLoaded {n : ℕ} (μ : ℕ → ℤ) (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ i j : Fin n, μ (base+i.val*n+j.val) = ((A i j).val : ℤ)

private theorem selectorGoodBinaryWord_zmod (x : ZMod 2) :
    selectorGoodBinaryWord (decide (x ≠ 0)) = (x.val : ℤ) := by decide +revert

private theorem selectorGoodBinaryWord_add (x y : ZMod 2) :
    selectorGoodBinaryWord (xor (decide (x ≠ 0)) (decide (y ≠ 0))) =
      ((x+y).val : ℤ) := by decide +revert

set_option maxHeartbeats 1000000 in
/-- The native XOR implements the elementary row update and retains
the determinant of the loaded restriction. -/
theorem selectorGoodBinaryMatrixRowAdd_meets
    {lim : Limits} {P : Program} {d entry base n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (row pivot : Fin n) (hne : row ≠ pivot)
    (he : P[entry]? = some selectorGoodBinaryRowAddBody)
    (hRoom : base+n*n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+row.val*n : ℕ) : ℤ),((base+pivot.val*n : ℕ) : ℤ),n] μ
      (selectorGoodBinaryRowAddTime n) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.updateRow row (A row+A pivot)) ∧
        (A.updateRow row (A row+A pivot)).det = A.det ∧
        SameOutside μ out (base+row.val*n) n) := by
  let a (j : ℕ) : Bool := if hj : j < n then decide (A row ⟨j,hj⟩ ≠ 0) else false
  let b (j : ℕ) : Bool := if hj : j < n then decide (A pivot ⟨j,hj⟩ ≠ 0) else false
  have hEnd (r : Fin n) : base+r.val*n+n ≤ lim.space := by
    have hr := Nat.mul_le_mul_right n r.isLt
    rw [Nat.succ_mul] at hr
    omega
  have hApart (r s : Fin n) (h : r ≠ s) : Apart (base+r.val*n) n (base+s.val*n) n := by
    unfold Apart
    rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun he => h (Fin.ext he)) with hlt | hgt
    · left
      have hp := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hp
      omega
    · right
      have hp := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at hp
      omega
  have hA (j : ℕ) (hj : j < n) :
      μ (base+row.val*n+j) = selectorGoodBinaryWord (a j) := by
    rw [show a j = decide (A row ⟨j,hj⟩ ≠ 0) by simp [a,hj],selectorGoodBinaryWord_zmod]
    exact hLoad row ⟨j,hj⟩
  have hB (j : ℕ) (hj : j < n) :
      μ (base+pivot.val*n+j) = selectorGoodBinaryWord (b j) := by
    rw [show b j = decide (A pivot ⟨j,hj⟩ ≠ 0) by simp [b,hj],selectorGoodBinaryWord_zmod]
    exact hLoad pivot ⟨j,hj⟩
  refine (selectorGoodBinaryRowAdd_meets a b he (hEnd row) (hEnd pivot) (hApart row pivot hne)
    hSpace hOne hA hB).mono le_rfl ?_
  rintro ret out ⟨hRet,hRow,hFrame⟩
  refine ⟨hRet,?_,Matrix.det_updateRow_add_self A hne,hFrame⟩
  intro i j
  by_cases hi : i = row
  · subst i
    rw [Matrix.updateRow_self]
    have hValue := hRow j.val j.isLt
    change out (base+row.val*n+j.val) = selectorGoodBinaryWord (xor (a j.val) (b j.val)) at hValue
    unfold a b at hValue
    rw [dif_pos j.isLt,dif_pos j.isLt] at hValue
    exact hValue.trans (selectorGoodBinaryWord_add (A row j) (A pivot j))
  · have hout := hFrame (base+i.val*n+j.val) (by
      have h := hApart row i (fun h => hi h.symm)
      unfold Apart at h
      unfold Outside
      have hj := j.isLt
      omega)
    simpa [Matrix.updateRow_ne hi] using hout.trans (hLoad i j)

end APSPResearch

end

/-! ### merged from `SelectorGoodBinarySwapRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Exchange two rows through a temporary row. All three transfers use
the existing disjoint native copy. -/
def selectorGoodBinarySwapBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 2,v 3] 4 ;;
  .call pCopy [v 1,v 0,v 3] 4 ;;
  .call pCopy [v 2,v 1,v 3] 4 ;;
  .set 0 (k 0)

def selectorGoodBinarySwapTime (width : ℕ) : ℕ := 3*copyTime width+70

theorem selectorGoodBinarySwap_meets
    {lim : Limits} {P : Program} {d entry pCopy left right scratch width : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+width ≤ lim.space) (hR : right+width ≤ lim.space) (hS : scratch+width ≤ lim.space)
    (hLR : Apart left width right width) (hLS : Apart left width scratch width)
    (hRS : Apart right width scratch width) :
    Meets lim P entry d [left,right,scratch,width] μ (selectorGoodBinarySwapTime width)
      (fun ret out => ret = 0 ∧
        (∀ i < width, out (left+i) = μ (right+i)) ∧
        (∀ i < width, out (right+i) = μ (left+i)) ∧
        ∀ z, Outside left width z → Outside right width z → Outside scratch width z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorGoodBinarySwapBody selectorGoodBinarySwapTime
  have hLW : (left : ℤ) ≤ lim.word := by omega
  have hRW : (right : ℤ) ≤ lim.word := by omega
  have hSW : (scratch : ℤ) ≤ lim.word := by omega
  have hWW : (width : ℤ) ≤ lim.word := by omega
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hL hS hLS) ?_
    (by light_side) hDepth (by light_time)
  intro _ mid hFirst
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hR hL hLR.symm) ?_
    (by light_side) hDepth (by light_time)
  intro _ mid' hSecond
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hS hR hRS.symm) ?_
    (by light_side) hDepth (by light_time)
  intro _ out hThird
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    exact (hThird.2 _ (by unfold Apart Outside at *; omega)).trans
      ((hSecond.1 i hi).trans (hFirst.2 _ (by unfold Apart Outside at *; omega)))
  · intro i hi
    exact (hThird.1 i hi).trans ((hSecond.2 _ (by unfold Apart Outside at *; omega)).trans (hFirst.1 i hi))
  · intro z h1 h2 h3
    exact (hThird.2 z h2).trans ((hSecond.2 z h1).trans (hFirst.2 z h3))

/-- A row transposition leaves a binary determinant invariant because
the transposition sign is one in GF(2). -/
theorem selectorGoodBinarySwap_det {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (A.submatrix (Equiv.swap i j) id).det = A.det := by
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.det_permute,Equiv.Perm.sign_swap h]
    have hNeg : (-1 : ZMod 2) = 1 := by decide
    simpa only [Int.cast_neg, Int.cast_one, Units.val_neg, Units.val_one, one_mul] using congrArg (· * A.det) hNeg

/-- A failed pivot implies singularity when every earlier pivot column
has been reduced to its standard basis vector. -/
theorem selectorGoodBinaryPivot_missing_det_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (hEarlier : ∀ c : Fin n, c < p → ∀ i : Fin n, A i c = if i = c then 1 else 0)
    (hMissing : ∀ i : Fin n, p ≤ i → A i p = 0) : A.det = 0 := by
  let w (c : Fin n) : ZMod 2 := if c = p then 1 else if c < p then -A c p else 0
  have hNonzero : w ≠ 0 := by
    intro h
    have he := congrFun h p
    simp [w] at he
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w,hNonzero,?_⟩
  ext i
  have hTerm (c : Fin n) : A i c*w c =
      (if c = p then A i p else 0) - (if c = i ∧ i < p then A i p else 0) := by
    by_cases hcp : c = p
    · subst c
      by_cases hip : p = i
      · subst i
        simp [w]
      · simp [w,hip]
    · by_cases hc : c < p
      · rw [hEarlier c hc i]
        by_cases hci : c = i
        · subst c
          simp [w,hcp,hc]
        · simp [w,hcp,hc,hci,Ne.symm hci]
      · have hNot : ¬ (c = i ∧ i < p) := fun ⟨hci,hi⟩ => hc (hci.symm ▸ hi)
        simp [w,hcp,hc,hNot]
  change (∑ c, A i c*w c) = 0
  simp only [hTerm,Finset.sum_sub_distrib]
  by_cases hi : i < p
  · simp [hi]
  · simp [hi,hMissing i (le_of_not_gt hi)]


/-- Link the native swap to an exact row permutation of a loaded binary
restriction and expose the determinant invariant. -/
theorem selectorGoodBinaryMatrixSwap_meets
    {lim : Limits} {P : Program} {d entry pCopy base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) (hne : i ≠ j)
    (he : P[entry]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody) (hDepth : d < lim.depth)
    (hRoom : base+n*n ≤ lim.space) (hScratch : scratch+n ≤ lim.space)
    (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+i.val*n : ℕ) : ℤ),((base+j.val*n : ℕ) : ℤ),scratch,n] μ
      (selectorGoodBinarySwapTime n) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.submatrix (Equiv.swap i j) id) ∧
        (A.submatrix (Equiv.swap i j) id).det = A.det ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  have hRowEnd (r : Fin n) : r.val*n+n ≤ n*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ r.isLt
  have hDisj (r s : Fin n) (h : r ≠ s) : Apart (base+r.val*n) n (base+s.val*n) n := by
    unfold Apart
    rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun he => h (Fin.ext he)) with hlt | hgt
    · left
      have hp := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hp
      omega
    · right
      have hp := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at hp
      omega
  have hRowScratch (r : Fin n) : Apart (base+r.val*n) n scratch n := by
    have hEnd := hRowEnd r
    unfold Apart at hApart ⊢
    omega
  have hLE := hRowEnd i
  have hRE := hRowEnd j
  refine (selectorGoodBinarySwap_meets he hc hDepth hSpace (by omega) (by omega) hScratch
    (hDisj i j hne) (hRowScratch i) (hRowScratch j)).mono le_rfl ?_
  rintro _ out ⟨hRet,hL,hR,hFrame⟩
  refine ⟨hRet,?_,selectorGoodBinarySwap_det A i j,?_⟩
  · intro r c
    by_cases hri : r = i
    · subst r
      simpa [Matrix.submatrix_apply] using (hL c.val c.isLt).trans (hLoad j c)
    · by_cases hrj : r = j
      · subst r
        simpa [Matrix.submatrix_apply] using (hR c.val c.isLt).trans (hLoad i c)
      · have hLeft := hDisj r i hri
        have hRight := hDisj r j hrj
        have hEnd := hRowEnd r
        have hc' := c.isLt
        have hKeep := hFrame (base+r.val*n+c.val) (by unfold Apart Outside at *; omega)
          (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hri hrj] using
          hKeep.trans (hLoad r c)
  · intro z hz hs
    exact hFrame z (by unfold Outside at *; omega) (by unfold Outside at *; omega) hs

end APSPResearch

end

/-! ### merged from `SelectorGoodBinaryEliminateRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Clear the pivot column in every other row, using its current bit
to decide whether to apply the verified native row addition. -/
def selectorGoodBinaryEliminateBody (pAdd : ℕ) : Stmt :=
  .for 3 (v 1)
    (.ite (v 3 =' v 2) .skip
      (.ite (M (v 0 +' v 3 *' v 1 +' v 2) =' k 1)
        (.call pAdd [v 0 +' v 3 *' v 1,v 0 +' v 2 *' v 1,v 1] 4) .skip)) ;;
  .set 0 (k 0)

def selectorGoodBinaryEliminateTime (n : ℕ) : ℕ :=
  n*(selectorGoodBinaryRowAddTime n+65)+25

def selectorGoodBinaryEliminatePrefix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (seen : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i.val < seen ∧ i ≠ p ∧ A i p = 1 then A i j+A p j else A i j

private theorem eliminatePrefix_step {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p i : Fin n) :
    selectorGoodBinaryEliminatePrefix A p (i.val+1) =
      if i ≠ p ∧ A i p = 1 then
        (selectorGoodBinaryEliminatePrefix A p i.val).updateRow i (A i+A p)
      else selectorGoodBinaryEliminatePrefix A p i.val := by
  ext r c
  by_cases hr : r = i
  · subst r
    by_cases hi : i ≠ p ∧ A i p = 1 <;>
      simp [selectorGoodBinaryEliminatePrefix,hi]
  · have hLt : r ≤ i ↔ r < i := ⟨fun h => lt_of_le_of_ne h hr,le_of_lt⟩
    by_cases hi : i ≠ p ∧ A i p = 1 <;>
      simp [selectorGoodBinaryEliminatePrefix,hi,hLt,Matrix.updateRow_ne hr]

private theorem eliminatePrefix_pivot {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (p : Fin n) (seen : ℕ) : selectorGoodBinaryEliminatePrefix A p seen p = A p := by
  funext j
  simp [selectorGoodBinaryEliminatePrefix]

private theorem eliminatePrefix_nextRow {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (p i : Fin n) : selectorGoodBinaryEliminatePrefix A p i.val i = A i := by
  funext j
  simp [selectorGoodBinaryEliminatePrefix]

set_option maxHeartbeats 1700000 in
theorem selectorGoodBinaryEliminate_meets
    {lim : Limits} {P : Program} {d entry pAdd base n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryEliminateBody pAdd))
    (ha : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d < lim.depth) (hRoom : base+n*n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,p.val] μ (selectorGoodBinaryEliminateTime n)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (selectorGoodBinaryEliminatePrefix A p n) ∧
        (selectorGoodBinaryEliminatePrefix A p n).det = A.det ∧ SameOutside μ out base (n*n)) := by
  let B := selectorGoodBinaryEliminatePrefix A p
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    SelectorGoodBinaryMatrixLoaded mem base (B seen) ∧ (B seen).det = A.det ∧ SameOutside μ mem base (n*n)
  have hBase : (base : ℤ) ≤ lim.word := by omega
  have hNsp : n ≤ lim.space := (Nat.le_mul_of_pos_right n p.isLt.pos).trans (by omega)
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hP : (p.val : ℤ) ≤ lim.word := by have := p.isLt; omega
  apply Meets.of_body he
  unfold selectorGoodBinaryEliminateBody selectorGoodBinaryEliminateTime
  refine Ends.next (n*(selectorGoodBinaryRowAddTime n+65)+15)
    (Ends.forScratch [4] inv n (selectorGoodBinaryRowAddTime n+55)
      ?_ ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · have hZero : B 0 = A := by ext i j; simp [B,selectorGoodBinaryEliminatePrefix]
    exact ⟨hZero.symm ▸ hLoad,by rw [hZero],fun _ _ => rfl⟩
  · intro j loc mem hj hInv
    let i : Fin n := ⟨j,hj⟩
    have hI : i.val = j := rfl
    have hRowEnd : j*n+n ≤ n*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hPivEnd : p.val*n+n ≤ n*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p.isLt
    have hAddr : ((base : ℤ)+(j : ℤ)*n+p.val).toNat = base+j*n+p.val := by omega
    have hRead : mem (base+j*n+p.val) = ((A i p).val : ℤ) := by
      have h := hInv.1 i p
      change mem (base+j*n+p.val) = _ at h
      have hRow : (B j) i = A i := eliminatePrefix_nextRow A p i
      rwa [hRow] at h
    have hBit (x : ZMod 2) : (x.val : ℤ) = 1 ↔ x = 1 := by decide +revert
    have hWord (x : ZMod 2) : (x.val : ℤ) ≤ lim.word := by have h := x.val_lt; omega
    have hSkip (hNo : ¬ (i ≠ p ∧ A i p = 1)) : inv (j+1) mem := by
      have hEq := eliminatePrefix_step A p i
      rw [if_neg hNo] at hEq
      change B (j+1) = B j at hEq
      unfold inv at hInv ⊢
      rwa [hEq]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hSame
      have hEq : i = p := by
        apply Fin.ext
        have hZ : (j : ℤ) = p.val := by
          simpa [Cond.Holds,Expr.val,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne] using hSame
        exact_mod_cast hZ
      exact Ends.skip (hSkip (fun h => h.1 hEq))
    · intro hNotSame
      have hNe : i ≠ p := by
        intro hEq
        have hEq' : j = p.val := congrArg Fin.val hEq
        apply hNotSame
        simp [Cond.Holds,Expr.val,frame,hEq']
      have hWord' := hWord (A i p)
      refine Ends.iteLast ?_ ?_ (by light_side [hAddr,hRead]) (by light_time)
      · intro hVal
        have hZ : ((A i p).val : ℤ) = 1 := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne,hAddr,hRead]
            using hVal
        have hStep := eliminatePrefix_step A p i
        rw [if_pos ⟨hNe,(hBit _).mp hZ⟩] at hStep
        change B (j+1) = (B j).updateRow i (A i+A p) at hStep
        have hAdd := selectorGoodBinaryMatrixRowAdd_meets (d := d+1) (B j) i p hNe ha hRoom hSpace hOne hInv.1
        refine Ends.callTo hAdd ?_ (by light_side [hI,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
        intro _ out hp
        have hRow : (B j) i = A i := eliminatePrefix_nextRow A p i
        have hPivot : (B j) p = A p := eliminatePrefix_pivot A p j
        rw [← hRow,← hPivot] at hStep
        unfold inv
        rw [hStep]
        refine ⟨hp.2.1,hp.2.2.1.trans hInv.2.1,fun z hz => ?_⟩
        have hOut : Outside (base+j*n) n z := by unfold Outside at *; omega
        exact (hp.2.2.2 z hOut).trans (hInv.2.2 z hz)
      · intro hVal
        have hZ : ((A i p).val : ℤ) ≠ 1 := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne,hAddr,hRead]
            using hVal
        exact Ends.skip (hSkip (fun h => hZ ((hBit _).mpr h.2)))
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- With a selected unit pivot, the completed forward scan makes the
pivot column the corresponding standard basis vector. -/
theorem selectorGoodBinaryEliminate_column {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (hp : A p p = 1) :
    ∀ i : Fin n, selectorGoodBinaryEliminatePrefix A p n i p = if i = p then 1 else 0 := by
  intro i
  by_cases hEq : i = p
  · subst i
    simp [selectorGoodBinaryEliminatePrefix,hp]
  · have hZero (x : ZMod 2) : x ≠ 1 → x = 0 := by decide +revert
    by_cases hOne : A i p = 1
    · simp [selectorGoodBinaryEliminatePrefix,i.isLt,hEq,hOne,hp,show (1+1 : ZMod 2) = 0 by decide]
    · simp [selectorGoodBinaryEliminatePrefix,i.isLt,hEq,hOne,hZero _ hOne]

/-- Clearing the current pivot column preserves previously reduced
columns, since the pivot row is zero in all of them. -/
theorem selectorGoodBinaryEliminate_earlier {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p c : Fin n) (hc : c ≠ p)
    (hBasis : ∀ i, A i c = if i = c then 1 else 0) :
    ∀ i, selectorGoodBinaryEliminatePrefix A p n i c = if i = c then 1 else 0 := by
  intro i
  have h0 : A p c = 0 := by simp [hBasis,Ne.symm hc]
  simp [selectorGoodBinaryEliminatePrefix,h0,hBasis]

end APSPResearch

end

/-! ### merged from `SelectorGoodBinaryStageRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- An equal pair of row addresses requires no exchange. -/
def selectorGoodBinaryMaybeSwapBody (pSwap : ℕ) : Stmt :=
  .ite (v 0 =' v 1) (.set 0 (k 0)) (.call pSwap [v 0,v 1,v 2,v 3] 0)

private theorem maybeSwap_meets
    {lim : Limits} {P : Program} {d entry pSwap pCopy base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody) (hDepth : d+1 < lim.depth)
    (hRoom : base+n*n ≤ lim.space) (hScratch : scratch+n ≤ lim.space)
    (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+i.val*n : ℕ) : ℤ),((base+j.val*n : ℕ) : ℤ),scratch,n] μ
      (selectorGoodBinarySwapTime n+30) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.submatrix (Equiv.swap i j) id) ∧
        (A.submatrix (Equiv.swap i j) id).det = A.det ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  have hN : 0 < n := i.isLt.pos
  have hEnd (r : Fin n) : r.val*n+n ≤ n*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ r.isLt
  have hi := hEnd i
  have hj := hEnd j
  have hWords : (base+i.val*n : ℕ) ≤ lim.space ∧
      (base+j.val*n : ℕ) ≤ lim.space ∧ scratch ≤ lim.space ∧ n ≤ lim.space := by
    have hNN := Nat.le_mul_of_pos_right n hN
    omega
  have hiW : ((base+i.val*n : ℕ) : ℤ) ≤ lim.word := by omega
  have hjW : ((base+j.val*n : ℕ) : ℤ) ≤ lim.word := by omega
  have hsW : (scratch : ℤ) ≤ lim.word := by omega
  have hnW : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryMaybeSwapBody
  have hDistinct : (base+i.val*n : ℤ) = (base+j.val*n : ℤ) ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      have hNat : base+i.val*n = base+j.val*n := by exact_mod_cast h
      exact (Nat.mul_right_cancel_iff hN).mp (Nat.add_left_cancel hNat)
    · rintro rfl
      rfl
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hEq
    have h := hDistinct.mp (by simpa [Cond.Holds,Expr.val,frame,Nat.cast_add,Nat.cast_mul] using hEq)
    subst j
    exact Ends.setTo 0 ⟨rfl,by simpa using hLoad,selectorGoodBinarySwap_det A i i,fun _ _ _ => rfl⟩
      (by light_side) (by light_time)
  · intro hNe
    have h : i ≠ j := fun hEq => hNe (by
      simpa [Cond.Holds,Expr.val,frame,Nat.cast_add,Nat.cast_mul] using hDistinct.mpr hEq)
    refine Ends.callTo (selectorGoodBinaryMatrixSwap_meets (d := d+1) A i j h hSwap hc
      (by omega) hRoom hScratch hApart hSpace hLoad) (fun _ _ h => h)
      (by light_side) (by omega) (by light_time)

/-- Try one Gauss–Jordan pivot. The pivot scan reads only the tail rows.
On a hit the selected row is swapped into place, then the column is
cleared in all other rows. -/
def selectorGoodBinaryStageBody (pFind pSwap pEliminate : ℕ) : Stmt :=
  .call pFind [v 0 +' v 3 *' v 1 +' v 3,v 1,v 1 -' v 3] 4 ;;
  .ite (v 4 =' (v 1 -' v 3)) (.set 0 (k 0))
    (.call pSwap [v 0 +' v 3 *' v 1,v 0 +' (v 3 +' v 4) *' v 1,v 2,v 1] 5 ;;
      .call pEliminate [v 0,v 1,v 3] 5 ;;
      .set 0 (k 1))

def selectorGoodBinaryStageTime (n : ℕ) : ℕ :=
  selectorGoodBinaryPivotTime n+selectorGoodBinarySwapTime n+selectorGoodBinaryEliminateTime n+200

def SelectorGoodBinaryReduced {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (first : ℕ) : Prop :=
  ∀ c : Fin n, c.val < first → ∀ i : Fin n, A i c = if i = c then 1 else 0

private theorem swap_reduced {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} {p q : Fin n}
    (h : SelectorGoodBinaryReduced A p.val) (hpq : p ≤ q) :
    SelectorGoodBinaryReduced (A.submatrix (Equiv.swap p q) id) p.val := by
  intro c hc r
  have hcp : c ≠ p := fun he => by subst c; omega
  have hcq : c ≠ q := fun he => by
    subst c
    exact (not_lt_of_ge hpq) hc
  change A (Equiv.swap p q r) c = _
  rw [h c hc]
  have hFix : Equiv.swap p q c = c := Equiv.swap_apply_of_ne_of_ne hcp hcq
  have hCond : Equiv.swap p q r = c ↔ r = c := by
    exact ⟨fun h => (Equiv.swap p q).injective (h.trans hFix.symm),fun h => h ▸ hFix⟩
  simp [hCond]

set_option maxHeartbeats 1800000 in
theorem selectorGoodBinaryStage_structural_meets
    {lim : Limits} {P : Program} {d entry pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+2 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) (hReduced : SelectorGoodBinaryReduced A p.val) :
    Meets lim P entry d [base,n,scratch,p.val] μ (selectorGoodBinaryStageTime n) (fun ret out =>
      (ret = 0 ∧ A.det = 0 ∧ out = μ ∧ ∀ i : Fin n, p.val ≤ i.val → A i p = 0) ∨
      (ret = 1 ∧ ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), SelectorGoodBinaryMatrixLoaded out base B ∧ B.det = A.det ∧
        SelectorGoodBinaryReduced B (p.val+1) ∧
        (∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) ∧
        ∃ q : Fin n, B = selectorGoodBinaryEliminatePrefix (A.submatrix (Equiv.swap p q) id) p n)) := by
  let bit (i : ℕ) : Bool := if hi : p.val+i < n then decide (A ⟨p.val+i,hi⟩ p = 1) else false
  have hBin (x : ZMod 2) : selectorGoodBinaryWord (decide (x = 1)) = (x.val : ℤ) := by decide +revert
  have hZero (x : ZMod 2) : x ≠ 1 → x = 0 := by decide +revert
  have hN : 0 < n := p.isLt.pos
  have hLow : p.val < n := p.isLt
  have hSub : (n : ℤ)-p.val = ((n-p.val : ℕ) : ℤ) := by omega
  have hStart : p.val*n + (n-p.val)*n = n*n := by rw [← Nat.add_mul,Nat.add_sub_of_le hLow.le]
  have hSize : ∀ r < n, r*n+n ≤ n*n := by
    intro r hr
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hr
  have hw (v : ℕ) (hv : v ≤ lim.space) : (v : ℤ) ≤ lim.word := by omega
  have hb := hw base (by omega)
  have hn := hw n (by omega)
  have hs := hw scratch (by omega)
  have hp := hw p.val (by omega)
  have hRow := hSize p.val p.isLt
  have hProd := hw (p.val*n) (by omega)
  have hRead : ∀ j < n-p.val, μ (base+p.val*n+p.val+j*n) = selectorGoodBinaryWord (bit j) := by
    intro j hj
    have hValid : p.val+j < n := by omega
    rw [show base+p.val*n+p.val+j*n = base+(p.val+j)*n+p.val by ring]
    simpa only [bit,dif_pos hValid,hBin] using hLoad ⟨p.val+j,hValid⟩ p
  have hFindRun := selectorGoodBinaryPivot_meets (d := d+1) bit hFind
    (base := base+p.val*n+p.val) (stride := n) (rows := n-p.val)
    (by omega) hN hSpace hOne hn hRead
  have hTime : selectorGoodBinaryPivotTime (n-p.val) ≤ selectorGoodBinaryPivotTime n := by
    unfold selectorGoodBinaryPivotTime
    omega
  rw [← hSub] at hFindRun
  apply Meets.of_body he
  unfold selectorGoodBinaryStageBody selectorGoodBinaryStageTime
  refine Ends.callToThen hFindRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega) ?_
  · intro _ mid hPost
    obtain ⟨offset,rfl,rfl,hPivot⟩ := hPost
    have ho : offset ≤ n-p.val := hPivot.elim (fun h => h.1.le) (fun h => h.1.le)
    have hoW := hw offset (by omega)
    refine Ends.iteLast ?_ ?_ (by light_side) ?_
    · intro hNo
      have hNone : offset = n-p.val := by
        change (offset : ℤ) = (n : ℤ)-p.val at hNo
        rw [hSub] at hNo
        exact_mod_cast hNo
      have hBits : ∀ j < n-p.val, bit j = false := by
        rcases hPivot with h | h
        · exact h.2
        · omega
      have hColumn : ∀ r : Fin n, p.val ≤ r.val → A r p = 0 := by
        intro r hr
        have hRank : p.val+(r.val-p.val) = r.val := Nat.add_sub_of_le hr
        have hGood := hBits (r.val-p.val) (by omega)
        have hValid : p.val+(r.val-p.val) < n := by omega
        have hFin : (⟨p.val+(r.val-p.val),hValid⟩ : Fin n) = r := Fin.ext hRank
        apply hZero
        simpa [bit,hValid,hFin] using hGood
      have hDet := selectorGoodBinaryPivot_missing_det_zero A p hReduced hColumn
      exact Ends.setTo 0 (Or.inl ⟨rfl,hDet,rfl,hColumn⟩) (by light_side) (by light_time)
    · intro hYes
      have hSome : offset ≠ n-p.val := by
        change (offset : ℤ) ≠ (n : ℤ)-p.val at hYes
        rw [hSub] at hYes
        exact_mod_cast hYes
      obtain ⟨hOff,hGood,_⟩ : offset < n-p.val ∧ bit offset = true ∧ (∀ j < offset, bit j = false) :=
        hPivot.elim (fun h => (hSome h.1).elim) id
      have hValid : p.val+offset < n := by omega
      let q : Fin n := ⟨p.val+offset,hValid⟩
      let B := A.submatrix (Equiv.swap p q) id
      have hQ : A q p = 1 := by simpa [bit,hValid,q] using hGood
      have hBP : B p p = 1 := by simp [B,hQ]
      have hKeep := swap_reduced (q := q) hReduced (by show p.val ≤ p.val+offset; omega)
      have hRowQ := hSize (p.val+offset) hValid
      have hIndexWord := hw (p.val+offset) (by omega)
      have hMulWord := hw ((p.val+offset)*n) (by omega)
      have hMulWordZ : ((p.val : ℤ)+offset)*n ≤ lim.word := by exact_mod_cast hMulWord
      have hMulNonneg : 0 ≤ ((p.val : ℤ)+offset)*n := by positivity
      have hAddressWord : (base : ℤ)+((p.val : ℤ)+offset)*n ≤ lim.word := by
        exact_mod_cast hw (base+(p.val+offset)*n) (by omega)
      have hSwapRun := maybeSwap_meets (d := d+1) A p q hChooseSwap hSwap hCopy (by omega)
        (hRoom := by omega) hScratch hApart hSpace hLoad
      refine Ends.callToThen hSwapRun ?_ (by light_side [q,Nat.cast_add,Nat.cast_mul]) (by omega) ?_
      · rintro _ mid ⟨_,hBLoad,hBDet,hBFrame⟩
        have hElim := selectorGoodBinaryEliminate_meets (d := d+1) B p hEliminate hAdd
          (by omega) (by omega) hSpace hOne hBLoad
        refine Ends.callToThen hElim ?_ (by light_side) (by omega) ?_
        · rintro _ out ⟨_,hCLoad,hCDet,hCFrame⟩
          refine Ends.setTo 1 (Or.inr ⟨rfl,_,hCLoad,hCDet.trans hBDet,?_,?_,⟨q,rfl⟩⟩)
            (by light_side) (by light_time)
          · intro c hc
            by_cases hEq : c = p
            · subst c
              exact selectorGoodBinaryEliminate_column B p hBP
            · exact selectorGoodBinaryEliminate_earlier B p c hEq (hKeep c (by
                have hNe : c.val ≠ p.val := fun h => hEq (Fin.ext h)
                omega))
          · intro z hM hS
            exact (hCFrame z hM).trans (hBFrame z hM hS)
        · light_time
      · light_time
    · light_time
  · light_time

theorem selectorGoodBinaryStage_meets
    {lim : Limits} {P : Program} {d entry pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+2 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) (hReduced : SelectorGoodBinaryReduced A p.val) :
    Meets lim P entry d [base,n,scratch,p.val] μ (selectorGoodBinaryStageTime n) (fun ret out =>
      (ret = 0 ∧ A.det = 0 ∧ out = μ) ∨
      (ret = 1 ∧ ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), SelectorGoodBinaryMatrixLoaded out base B ∧ B.det = A.det ∧
        SelectorGoodBinaryReduced B (p.val+1) ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z)) := by
  refine (selectorGoodBinaryStage_structural_meets A p he hFind hChooseSwap hSwap hCopy
    hEliminate hAdd hDepth hRoom hScratch hApart hSpace hOne hLoad hReduced).mono le_rfl ?_
  intro ret out h
  rcases h with ⟨hRet,hDet,hOut,_⟩ | ⟨hRet,B,hLoadB,hDet,hRed,hFrame,_⟩
  · exact Or.inl ⟨hRet,hDet,hOut⟩
  · exact Or.inr ⟨hRet,B,hLoadB,hDet,hRed,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorGoodBinaryDeterminantRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Test a loaded binary restriction for invertibility with a single
deterministic Gauss–Jordan sweep. After a failed pivot later rounds
are skipped. -/
def selectorGoodBinaryDeterminantBody (pStage : ℕ) : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.ite (v 3 =' k 1) (.call pStage [v 0,v 1,v 2,v 4] 3) .skip) ;;
  .set 0 (v 3)

def selectorGoodBinaryDeterminantTime (n : ℕ) : ℕ :=
  n*(selectorGoodBinaryStageTime n+50)+35

private theorem reduced_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : SelectorGoodBinaryReduced A n) : A = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact h j j.isLt i

set_option maxHeartbeats 1700000 in
theorem selectorGoodBinaryDeterminant_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (he : P[entry]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+3 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,scratch] μ (selectorGoodBinaryDeterminantTime n) (fun ret out =>
      ret = (if A.det = 0 then 0 else 1) ∧
      ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  let state (j : ℕ) (ok : ℤ) (mem : ℕ → ℤ) := State.mk (frame [base,n,scratch,ok,j]) mem
  let survivor (j : ℕ) (mem : ℕ → ℤ) := ∃ B : Matrix (Fin n) (Fin n) (ZMod 2),
    SelectorGoodBinaryMatrixLoaded mem base B ∧ B.det = A.det ∧ SelectorGoodBinaryReduced B j
  let frameMem (mem : ℕ → ℤ) := ∀ z, Outside base (n*n) z → Outside scratch n z → mem z = μ z
  let inv (j : ℕ) (σ : State) := ∃ ok mem, σ = state j ok mem ∧ frameMem mem ∧
    ((ok = 0 ∧ A.det = 0) ∨ (ok = 1 ∧ survivor j mem))
  have hb : (base : ℤ) ≤ lim.word := by omega
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hs : (scratch : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryDeterminantBody selectorGoodBinaryDeterminantTime
  light_set (1 : ℤ)
  refine Ends.next (n*(selectorGoodBinaryStageTime n+50)+15)
    (Ends.for inv n (selectorGoodBinaryStageTime n+40) ?_ ?_ ?_ ?_ hn ?_) ?_
  · refine ⟨1,μ,?_,fun _ _ _ => rfl,Or.inr ⟨rfl,A,hLoad,rfl,by simp [SelectorGoodBinaryReduced]⟩⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j σ hj _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hfit : |ok| ≤ lim.word := hState.elim (fun h => h.1.symm ▸ by simp; omega)
      (fun h => h.1.symm ▸ by simp; omega)
    have hLow := abs_le.mp hfit
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hOn
      have hOk : ok = 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOn
      subst ok
      have hSurvive : survivor j mem := hState.elim (fun h => by omega) (·.2)
      obtain ⟨B,hB,hDet,hRed⟩ := hSurvive
      let p : Fin n := ⟨j,hj⟩
      have hCall := selectorGoodBinaryStage_meets (d := d+1) B p hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) hRoom hScratch hApart hSpace hOne hB hRed
      refine Ends.callTo hCall ?_ (by light_side [state,p]) (by omega) (by light_time)
      intro ret out hPost
      rcases hPost with ⟨rfl,hZero,rfl⟩ | ⟨rfl,C,hC,hCDet,hCRed,hCFrame⟩
      · refine ⟨by rfl,0,out,?_,hFrame,Or.inl ⟨rfl,hDet.symm.trans hZero⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
      · refine ⟨by rfl,1,out,?_,fun z h1 h2 => (hCFrame z h1 h2).trans (hFrame z h1 h2),
          Or.inr ⟨rfl,C,hC,hCDet.trans hDet,hCRed⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
    · intro hOff
      have hNot : ok ≠ 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOff
      obtain ⟨rfl,hDet⟩ := hState.elim id (fun h => (hNot h.1).elim)
      refine Ends.skip ⟨by rfl,0,mem,?_,hFrame,Or.inl ⟨rfl,hDet⟩⟩
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
  · rintro _ _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hVal : ok = if A.det = 0 then 0 else 1 := by
      rcases hState with ⟨rfl,hZero⟩ | ⟨rfl,B,_,hDet,hRed⟩
      · simp [hZero]
      · rw [reduced_eq_one hRed,Matrix.det_one] at hDet
        simp [← hDet]
    have hfit : |ok| ≤ lim.word := by rw [hVal]; split <;> simp <;> omega
    have hLow := abs_le.mp hfit
    exact Ends.setTo ok ⟨hVal,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ok,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


theorem selectorGoodBinaryDeterminantTime_le (n : ℕ) :
    selectorGoodBinaryDeterminantTime n ≤ 700*(n+1)^3 := by
  unfold selectorGoodBinaryDeterminantTime selectorGoodBinaryStageTime selectorGoodBinaryPivotTime
    selectorGoodBinarySwapTime selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime copyTime
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end APSPResearch

end

/-! ### merged from `SelectorGoodRestrictionRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Gather one row of a binary restriction through the current list of
selected column indices. ABI [source row, destination row, size, sites]. -/
def selectorGoodRestrictionRowBody : Stmt :=
  .for 4 (v 2)
    (.store (v 1 +' v 4) (M (v 0 +' M (v 3 +' v 4)))) ;;
  .set 0 (k 0)

def selectorGoodRestrictionRowTime (size : ℕ) : ℕ := 38*size+20

theorem selectorGoodRestrictionRow_meets
    {lim : Limits} {P : Program} {d entry src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} (site : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorGoodRestrictionRowBody)
    (hSource : src+columns ≤ lim.space) (hDest : dst+size ≤ lim.space)
    (hSites : sites+size ≤ lim.space)
    (hRowSep : Apart dst size src columns) (hSiteSep : Apart dst size sites size)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSiteRead : ∀ i < size, μ (sites+i) = (site i : ℤ))
    (hSiteFit : ∀ i < size, site i < columns)
    (hValueRead : ∀ j < columns, μ (src+j) = value j)
    (hValueFit : ∀ j < columns, |value j| ≤ lim.word) :
    Meets lim P entry d [src,dst,size,sites] μ (selectorGoodRestrictionRowTime size)
      (fun ret out => ret = 0 ∧
        (∀ i < size, out (dst+i) = value (site i)) ∧ SameOutside μ out dst size) := by
  let f (i : ℕ) := value (site i)
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSrc : (src : ℤ) ≤ lim.word := by omega
  have hDst : (dst : ℤ) ≤ lim.word := by omega
  have hSite : (sites : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionRowBody selectorGoodRestrictionRowTime
  refine Ends.next (38*size+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ dst f i) size 28 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    subst mem
    have hJ := hSiteFit i hi
    have hRead : wrote μ dst f i (sites+i) = (site i : ℤ) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans (hSiteRead i hi)
    have hRead' : wrote μ dst f i (src+site i) = value (site i) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans (hValueRead _ hJ)
    have hAddr (base j : ℕ) : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hSiteWord : (site i : ℤ) ≤ lim.word := by omega
    have hVal := abs_le.mp (hValueFit _ hJ)
    exact Ends.storeTo (dst+i) (f i) (wrote_succ (μ := μ) (dst := dst) (f := f) (j := i))
      (by light_side [f,hAddr,hRead,hRead']) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Materialize a square restriction from a row-major binary matrix
and an ordered list of selected columns. The visiter's selected sites
are read in place. -/
def selectorGoodRestrictionBody (pRow : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pRow [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodRestrictionTime (size : ℕ) := size*(selectorGoodRestrictionRowTime size+45)+25

set_option maxHeartbeats 1300000 in
theorem selectorGoodRestriction_meets
    {lim : Limits} {P : Program} {d entry pRow source columns size sites dst : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin size → Fin columns)
    (he : P[entry]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size ≤ lim.space)
    (hSites : sites+size ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites size)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin size, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst] μ (selectorGoodRestrictionTime size)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (A.submatrix id select) ∧
        SameOutside μ out dst (size*size)) := by
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i j : Fin size, i.val < seen →
      mem (dst+i.val*size+j.val) = ((A i (select j)).val : ℤ)) ∧
    SameOutside μ mem dst (size*size)
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSrc : (source : ℤ) ≤ lim.word := by omega
  have hDst : (dst : ℤ) ≤ lim.word := by omega
  have hSite : (sites : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionBody selectorGoodRestrictionTime
  refine Ends.next (size*(selectorGoodRestrictionRowTime size+45)+12)
    (Ends.forScratch [6] inv size (selectorGoodRestrictionRowTime size+35)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi hInv
    let row : Fin size := ⟨i,hi⟩
    let pick (j : ℕ) := if hj : j < size then (select ⟨j,hj⟩).val else 0
    let val (j : ℕ) : ℤ := if hj : j < columns then (A row ⟨j,hj⟩).val else 0
    have hSrcEnd : i*columns+columns ≤ size*columns := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hDstEnd : i*size+size ≤ size*size := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hSrcProd : ((i*columns : ℕ) : ℤ) ≤ lim.word := by omega
    have hDstProd : ((i*size : ℕ) : ℤ) ≤ lim.word := by omega
    have hSiteData (j : ℕ) (hj : j < size) : mem (sites+j) = (pick j : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega)]
      simpa [pick,hj] using hSiteRead ⟨j,hj⟩
    have hSrcData (j : ℕ) (hj : j < columns) : mem (source+i*columns+j) = val j := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega)]
      simpa [val,hj,row] using hA row ⟨j,hj⟩
    have hPick (j : ℕ) (hj : j < size) : pick j < columns := by
      simp [pick,hj]
    have hVal (j : ℕ) (hj : j < columns) : |val j| ≤ lim.word := by
      have hh := (A row ⟨j,hj⟩).val_lt
      simp only [val,dif_pos hj,abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    have hRun := selectorGoodRestrictionRow_meets (d := d+1) (μ := mem) pick val hRow
      (src := source+i*columns) (dst := dst+i*size) (by omega) (by omega) hSites
      (by unfold Apart at *; omega) (by unfold Apart at *; omega) hSpace hSiteData hPick hSrcData hVal
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨_,hRow,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro r j hr
    by_cases hEq : r = row
    · subst r
      have hp := (select j).isLt
      simpa [pick,val,row,j.isLt,hp] using hRow j.val j.isLt
    · have hR : r.val < i := by
        have hNe : r.val ≠ i := fun he => hEq (Fin.ext he)
        omega
      have hPrev : r.val*size+size ≤ i*size := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hR
      have hj := j.isLt
      exact (hFrame _ (by unfold Outside; omega)).trans (hInv.1 r j hR)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i j => h.1 i j i.isLt,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Materialize and test a single restriction in the same linked call.
ABI [source,columns,size,sites,destination,scratch]. -/
def selectorGoodRestrictionTestBody (pRestrict pDet : ℕ) : Stmt :=
  .call pRestrict [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .call pDet [v 4,v 2,v 5] 0

def selectorGoodRestrictionTestTime (size : ℕ) :=
  selectorGoodRestrictionTime size+selectorGoodBinaryDeterminantTime size+60

set_option maxHeartbeats 1300000 in
theorem selectorGoodRestrictionTest_meets
    {lim : Limits} {P : Program} {d entry pRestrict pRow pDet pStage pFind pChooseSwap pSwap pCopy
      pEliminate pAdd source columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin size → Fin columns)
    (he : P[entry]? = some (selectorGoodRestrictionTestBody pRestrict pDet))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size+size ≤ lim.space)
    (hSites : sites+size ≤ lim.space) (hScratch : scratch+size ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites size)
    (hScratchSep : Apart dst (size*size) scratch size)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin size, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst,scratch] μ
      (selectorGoodRestrictionTestTime size)
      (fun ret out => ret = (if (A.submatrix id select).det = 0 then 0 else 1) ∧
        SameOutside2 μ out dst (size*size) scratch size) := by
  have hSrcW : (source : ℤ) ≤ lim.word := by omega
  have hSiteW : (sites : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hScratchW : (scratch : ℤ) ≤ lim.word := by omega
  have hSizeW : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionTestBody selectorGoodRestrictionTestTime
  refine Ends.callToThen
    (selectorGoodRestriction_meets (d := d+1) A select hRestrict hRow (by omega)
      hSpace hOne hColumns hSource (by omega) hSites hSourceSep hSiteSep hA hSiteRead)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨_,hLoaded,hFrame⟩
  refine Ends.callTo
    (selectorGoodBinaryDeterminant_meets (d := d+1) (A.submatrix id select) hDet hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hDest hScratch hScratchSep hSpace hOne hLoaded)
    ?_ (by light_side) (by omega) (by light_time)
  intro ret out hPost
  exact ⟨hPost.1,fun z h => (hPost.2 z h.1 h.2).trans (hFrame z h.1)⟩

open APSP.PriceCertificate in
/-- The two determinant predicates used by the native tester are
exactly the mathematical good-locator predicate. The common ordering
is determined by any enumeration of the selected and omitted sites. -/
theorem selectorGoodLocator_determinants_iff {m k : ℕ} (M : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (s : WalshBandBlock m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val) :
    APSP.PriceCertificate.binaryLocatorGood M s = true ↔
      (M.1.submatrix id (fun j => e (.inl j))).det ≠ 0 ∧
      (M.2.submatrix id (fun j => e (.inr j))).det ≠ 0 := by
  rw [binaryLocatorGood_iff_index M s e hl hr, Bool.and_eq_true]
  classical
  simp only [goodRestriction,decide_eq_true_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rfl

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalCommonLCM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Build the power table once and return the shared LCM. The two
consumers can use the returned integer and different prefixes of the table. -/
def oracleLightPhysicalCommonLCMBody : Stmt :=
  .call 52 [v 0,v 1] 4 ;;
  .call 49 [v 2,v 3,v 1,v 4 -' k 2] 0

def oracleLightPhysicalCommonLCMProgram : Program :=
  oracleLightLCMPowerSetupProcedures ++ [oracleLightPhysicalCommonLCMBody]

def oracleLightPhysicalCommonLCMTime (n H : ℕ) : ℕ :=
  oracleLightLCMPowerSetupTime n+
    walshLCMTime H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1)+13

theorem oracleLightPhysicalCommonLCMTime_log_le {n H : ℕ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1)) :
    oracleLightPhysicalCommonLCMTime n H ≤ 122000*(Nat.log 2 n+1)^3 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hPow : L ≤ L^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 3)
  have hOne : 1 ≤ L^3 := hL.trans hPow
  have hLCM := walshLCMTime_log_le (n := n) hH
  change walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 at hLCM
  unfold oracleLightPhysicalCommonLCMTime
  rw [oracleLightLCMPowerSetupTime_eq hn]
  change 1040*L+128+walshLCMTime H (2^(60*L)) (60*L+1)+13 ≤ 122000*L^3
  omega

theorem oracleLightPhysicalCommonLCM_ends
    {lim : Limits} {suffix : Program} {d n powers H scratch : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+2 < lim.depth)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hFree : scratch+(Nat.log 2 (2^(60*(Nat.log 2 n+1))+1)+2) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightPhysicalCommonLCMTime n H ∧
      OracleNativeInitializedExec lim (oracleLightPhysicalCommonLCMProgram ++ suffix) d
        oracleLightPhysicalCommonLCMBody ⟨frame [n,powers,H,scratch],μ⟩ out t ready final ∧
      out.loc 0 = (Nat.lcmUpto H : ℤ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      ∀ i < scratch, Outside powers (oracleLightLCMPowerCount n) i → out.mem i = μ i := by
  let P := oracleLightPhysicalCommonLCMProgram ++ suffix
  let bits := 60*(Nat.log 2 n+1)+1
  let V := (2 : ℕ)^(60*(Nat.log 2 n+1))
  have hPowerCode : P[52]? = some oracleLightLCMPowerSetupBody := rfl
  have hLCM : P[49]? = some (walshLCMBody 48 32) := rfl
  have hGcd : P[48]? = some (walshGcdBody 4) := rfl
  have hMod : P[4]? = some emodBody := rfl
  have hQuot : P[32]? = some exactQuotientBody := rfl
  have hPowerFit : powers+oracleLightLCMPowerCount n ≤ lim.space := by omega
  obtain ⟨before,t,live,ht,hSetup,hTableLive,hRet,hSeg,hFrame⟩ :=
    oracleLightLCMPowerSetup_ends (d := d+1) (μ := μ) (ready := ready)
      (suffix := oracleLightPhysicalCommonLCMBody::suffix)
      hn (by omega) hPowerFit hSpace hWord
  simp only [oracleLightPhysicalCommonLCMProgram,List.append_assoc,List.singleton_append] at *
  have hSetup' : OracleNativeInitializedExec lim P (d+1) oracleLightLCMPowerSetupBody
      ⟨frame [n,powers],μ⟩ before t ready live := by
    simpa [P,oracleLightPhysicalCommonLCMProgram,List.append_assoc] using hSetup
  let a : State := ⟨frame [n,powers,H,scratch],μ⟩
  let b : State := ⟨Function.update a.loc 4 (before.loc 0),before.mem⟩
  have hCallSetup := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 0,v 1]) (x := 4) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hPowerCode (by omega) (by exact hSetup')
  obtain ⟨hNormPow,hNormLive,_,_⟩ := oracleLightLCMPowers_restrict hn hH hSeg hTableLive
  obtain ⟨hHV,hVal,hLCMBits,hLCMWord,hLCMProd⟩ := walshLCM_parameters_fit hn hH hWord
  have hBitsEnd : powers+bits ≤ scratch := by
    rw [oracleLightLCMPowerCount_eq hn] at hPowers
    dsimp [bits]
    omega
  obtain ⟨body,hCode,computed,u,hExec,hu,hLCMRet,hKept⟩ :=
    walshLCM_meets (d := d+1) (μ := before.mem) (V := V) hLCM hGcd hMod hQuot
      hDepth hSpace hLCMWord hLCMProd hFree hNormPow hBitsEnd hHV hVal hLCMBits
  rw [hLCM,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack⟩ := oracleLightWalshLCM_initialized hMod hGcd hQuot hExec
    (by simpa [frame] using hNormLive)
  change u ≤ walshLCMTime H V bits at hu
  have hBit : (oracleLightLCMPowerCount n : ℤ)-2 = (bits : ℤ) := by
    rw [oracleLightLCMPowerCount_eq hn]
    dsimp [bits]
    omega
  have hBitWord : (bits : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show bits ≤ lim.space by omega)).trans hSpace
  have hArgs : ([v 2,v 3,v 1,v 4 -' k 2] : List Expr).map (·.val b) =
      [(H : ℤ),scratch,powers,bits] := by
    simp [a,b,Expr.val,Op.eval,frame,hRet,hBit]
  have hSafe : ∀ e ∈ ([v 2,v 3,v 1,v 4 -' k 2] : List Expr), e.Safe lim b := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [a,b,Expr.Safe,Expr.val,Op.eval,hRet,hBit]
    omega
  have hCallLCM := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := b) (x := 0) (r := live)
    hSafe (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _) hLCM (by omega) (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update b.loc 0 (computed.loc 0),computed.mem⟩
  refine ⟨out,4+t+(8+u),final,?_,.seq hCallSetup hCallLCM,?_,?_,?_,?_⟩
  · change _ ≤ oracleLightLCMPowerSetupTime n+walshLCMTime H V bits+13
    omega
  · simpa [out] using hLCMRet
  · intro j hj
    have hj' : j < oracleLightLCMPowerCount n := by simpa using hj
    exact (hKept (powers+j) (by omega)).trans (hSeg j hj)
  · intro j hj hj'
    exact hTrack.keeps (hTableLive j hj hj')
  · intro i hi hOutside
    exact (hKept i hi).trans (hFrame i hOutside)

/-- Produce one exact weight row from the existing shared LCM and
power table. The LCM routine is outside this per-row path. -/
theorem oracleLightPhysicalSharedWeights_ends
    {lim : Limits} {P : Program} {d entry pQuot n a H powers dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[entry]? = some (walshRedistributionWeightsBody pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1)) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (oracleLightLCMPowerCount n)))
    (hLive : oracleLightDenseSpan ready powers (oracleLightLCMPowerCount n))
    (hPowerEnd : powers+oracleLightLCMPowerCount n ≤ lim.space)
    (hDst : dst+H+1 ≤ lim.space)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n)) :
    ∃ out t final, t ≤ walshRedistributionWeightsTime a H (walshRedistributionWeightBits H) ∧
      OracleNativeInitializedExec lim P d (walshRedistributionWeightsBody pQuot)
        ⟨frame [a,H,Nat.lcmUpto H,powers,walshRedistributionWeightBits H,dst],μ⟩ out t ready final ∧
      (∀ j < H-a+1, out.mem (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      SameOutside μ out.mem (dst+a) (H-a+1) := by
  let bits := walshRedistributionWeightBits H
  have hBitLimit : H+2 ≤ bits := by unfold bits walshRedistributionWeightBits; omega
  have hPrefix : bits ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    unfold bits walshRedistributionWeightBits
    omega
  have hPowEnd := (Nat.add_le_add_left hPrefix powers).trans hPowerEnd
  have hShortApart : Apart (dst+a) (H-a+1) powers bits :=
    hApart.imp id (fun h => (Nat.add_le_add_left hPrefix powers).trans h)
  have hLCM : Nat.lcmUpto H < 2^bits :=
    (walshRedistribution_lcm_le H).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by unfold bits walshRedistributionWeightBits; omega))
  have hProd : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word := calc
    _ = (2 : ℤ)^(2*bits) := by rw [two_mul,pow_add]
    _ ≤ (2*n : ℤ)^126 := by
      exact_mod_cast walshRedistributionWeightSetup_word_le hn hH
    _ ≤ (2*n : ℤ)^132 := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ _ := hWord
  obtain ⟨_,_,hShort,hShortLive⟩ := oracleLightLCMPowers_restrict hn hH hTable hLive
  obtain ⟨body,hBody,out,t,hExec,ht,_,hValues,hFrame⟩ :=
    walshRedistributionWeights_meets hCode hQuot ha hDepth hSpace hShort hPowEnd hDst hShortApart
      hBitLimit hLCM hProd
  rw [hCode,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hReady⟩ := oracleLightWalshRedistributionWeights_initialized hQuot hExec
    (by simpa [frame] using hShortLive)
  have hCount : ((H-a+1 : ℕ) : ℤ) = (H : ℤ)-a+1 := by simp [Nat.cast_sub ha]
  refine ⟨out,t,final,ht,hTrack,hValues,?_,?_,?_,hFrame⟩
  · simpa [frame,Nat.cast_add,hCount] using hReady
  · intro j hj
    have hj' : j < oracleLightLCMPowerCount n := by simpa using hj
    have hOutside : Outside (dst+a) (H-a+1) (powers+j) := by
      unfold Outside
      rcases hApart with h | h <;> omega
    exact (hFrame (powers+j) hOutside).trans (hTable j hj)
  · intro j hj hj'
    exact hTrack.keeps (hLive j hj hj')

/-- Initialize the common state and seed the first high-weight row.
The LCM stays in the return register for later rows and finalization. -/
def oracleLightPhysicalCommonWeightBody : Stmt :=
  .call 53 [v 0,v 1,v 2,v 3] 0 ;;
  .call 54 [v 4,v 2,v 0,v 1,k 10 *' v 2 +' k 3,v 5] 7

def oracleLightPhysicalCommonWeightProgram : Program :=
  oracleLightPhysicalCommonLCMProgram ++ [walshRedistributionWeightsBody 32,oracleLightPhysicalCommonWeightBody]

theorem oracleLightPhysicalCommonWeight_ends
    {lim : Limits} {suffix : Program} {d n powers H scratch a dst : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+3 < lim.depth)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hFree : scratch+(Nat.log 2 (2^(60*(Nat.log 2 n+1))+1)+2) ≤ lim.space)
    (hDst : dst+H+1 ≤ scratch)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightPhysicalCommonLCMTime n H+
        walshRedistributionWeightsTime a H (walshRedistributionWeightBits H)+18 ∧
      OracleNativeInitializedExec lim (oracleLightPhysicalCommonWeightProgram ++ suffix) d
        oracleLightPhysicalCommonWeightBody ⟨frame [n,powers,H,scratch,a,dst],μ⟩ out t ready final ∧
      out.loc 0 = (Nat.lcmUpto H : ℤ) ∧
      (∀ j < H-a+1, out.mem (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      ∀ i < scratch, Outside powers (oracleLightLCMPowerCount n) i →
        Outside (dst+a) (H-a+1) i → out.mem i = μ i := by
  let P := oracleLightPhysicalCommonWeightProgram ++ suffix
  have hCommon : P[53]? = some oracleLightPhysicalCommonLCMBody := rfl
  have hWeights : P[54]? = some (walshRedistributionWeightsBody 32) := rfl
  have hQuot : P[32]? = some exactQuotientBody := rfl
  obtain ⟨common,t,live,ht,hSetup,hRet,hTable,hReady,hKeep⟩ :=
    oracleLightPhysicalCommonLCM_ends (d := d+1) (μ := μ) (ready := ready)
      (suffix := walshRedistributionWeightsBody 32::oracleLightPhysicalCommonWeightBody::suffix)
      hn hH hDepth hPowers hFree hSpace hWord
  have hSetup' : OracleNativeInitializedExec lim P (d+1) oracleLightPhysicalCommonLCMBody
      ⟨frame [n,powers,H,scratch],μ⟩ common t ready live := by
    simpa [P,oracleLightPhysicalCommonWeightProgram,List.append_assoc] using hSetup
  let start : State := ⟨frame [n,powers,H,scratch,a,dst],μ⟩
  let middle : State := ⟨Function.update start.loc 0 (common.loc 0),common.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := start) (x := 0)
    (args := [v 0,v 1,v 2,v 3]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hCommon (by omega) (by exact hSetup')
  obtain ⟨weighted,u,final,hu,hTrack,hValues,hWeightReady,hPow,hPowReady,hFrame⟩ :=
    oracleLightPhysicalSharedWeights_ends (d := d+1) hWeights hQuot hn ha hH (by omega) hSpace hWord
      hTable hReady (by omega) (by omega) hApart
  let args : List Expr := [v 4,v 2,v 0,v 1,k 10 *' v 2 +' k 3,v 5]
  have hBits : 10*H+3 ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    omega
  have hBitsWord : ((10*H+3 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show 10*H+3 ≤ lim.space by omega)).trans hSpace
  have hTen : (10 : ℤ) ≤ lim.word := by
    have hSize : 0 < Nat.size n := Nat.size_pos.mpr (by omega)
    have h := (Int.ofNat_le.mpr (show oracleLightLCMPowerCount n ≤ lim.space by omega)).trans hSpace
    unfold oracleLightLCMPowerCount at h
    push_cast at h
    omega
  have hArgs : args.map (·.val middle) =
      [(a : ℤ),H,Nat.lcmUpto H,powers,walshRedistributionWeightBits H,dst] := by
    simp [args,start,middle,Expr.val,Op.eval,frame,hRet,walshRedistributionWeightBits,Nat.cast_add,Nat.cast_mul]
  have hSafe : ∀ e ∈ args, e.Safe lim middle := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [start,middle,frame,Expr.Safe,Expr.val,Op.eval,abs_le]
    push_cast at hBitsWord
    omega
  have hSecond := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := middle) (x := 7)
    (args := args) (r := live) hSafe (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hWeights (by omega)
      (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update middle.loc 7 (weighted.loc 0),weighted.mem⟩
  refine ⟨out,6+t+(12+u),final,?_,.seq hCall hSecond,?_,hValues,hWeightReady,hPow,hPowReady,?_⟩
  · omega
  · simpa [out,middle] using hRet
  · intro i hi hp hw
    exact (hFrame i hw).trans (hKeep i hi hp)

/-- Retain the shared LCM at a separately allocated address. The high
stages and the finalizer can load it without depending on caller registers. -/
def oracleLightPhysicalPublishedWeightsBody : Stmt :=
  .call 55 [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .store (v 6) (v 7) ;;
  .set 0 (v 7)

def oracleLightPhysicalPublishedWeightsProgram : Program :=
  oracleLightPhysicalCommonWeightProgram ++ [oracleLightPhysicalPublishedWeightsBody]

theorem oracleLightPhysicalPublishedWeights_ends
    {lim : Limits} {suffix : Program} {d n powers H scratch a dst slot : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+4 < lim.depth)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hFree : scratch+(Nat.log 2 (2^(60*(Nat.log 2 n+1))+1)+2) ≤ lim.space)
    (hDst : dst+H+1 ≤ scratch)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n))
    (hSlot : slot < scratch)
    (hApartPow : Outside powers (oracleLightLCMPowerCount n) slot)
    (hApartWeight : Outside (dst+a) (H-a+1) slot)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightPhysicalCommonLCMTime n H+
        walshRedistributionWeightsTime a H (walshRedistributionWeightBits H)+31 ∧
      OracleNativeInitializedExec lim (oracleLightPhysicalPublishedWeightsProgram ++ suffix) d
        oracleLightPhysicalPublishedWeightsBody ⟨frame [n,powers,H,scratch,a,dst,slot],μ⟩ out t ready final ∧
      out.loc 0 = (Nat.lcmUpto H : ℤ) ∧ out.mem slot = (Nat.lcmUpto H : ℤ) ∧ (slot : ℤ) ∈ final ∧
      (∀ j < H-a+1, out.mem (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      ∀ i < scratch, i ≠ slot → Outside powers (oracleLightLCMPowerCount n) i →
        Outside (dst+a) (H-a+1) i → out.mem i = μ i := by
  let P := oracleLightPhysicalPublishedWeightsProgram ++ suffix
  have hCode : P[55]? = some oracleLightPhysicalCommonWeightBody := rfl
  obtain ⟨weighted,t,live,ht,hRun,hRet,hValues,hWeights,hTable,hPowerReady,hKeep⟩ :=
    oracleLightPhysicalCommonWeight_ends (d := d+1) (μ := μ) (ready := ready)
      (suffix := oracleLightPhysicalPublishedWeightsBody::suffix)
      hn ha hH hDepth hPowers hFree hDst hApart hSpace hWord
  have hRun' : OracleNativeInitializedExec lim P (d+1) oracleLightPhysicalCommonWeightBody
      ⟨frame [n,powers,H,scratch,a,dst],μ⟩ weighted t ready live := by
    simpa [P,oracleLightPhysicalPublishedWeightsProgram,List.append_assoc] using hRun
  let before : State := ⟨frame [n,powers,H,scratch,a,dst,slot],μ⟩
  let after : State := ⟨Function.update before.loc 7 (weighted.loc 0),weighted.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := before) (x := 7)
    (args := [v 0,v 1,v 2,v 3,v 4,v 5]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hCode (by omega) (by exact hRun')
  have hSlotVal : (v 6).val after = (slot : ℤ) := by simp [before,after,Expr.val,frame]
  have hValue : (v 7).val after = (Nat.lcmUpto H : ℤ) := by simp [after,Expr.val,hRet]
  have hAddress : Limits.Addr lim ((v 6).val after) := by
    rw [hSlotVal]
    exact ⟨by positivity,by exact_mod_cast (show slot < lim.space by omega)⟩
  have hStore := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
    (by trivial : (v 6).Safe lim after) (by trivial : (v 7).Safe lim after)
    hAddress (by trivial) (by trivial)
  let outMem := Function.update weighted.mem slot (Nat.lcmUpto H : ℤ)
  let stored : State := ⟨after.loc,outMem⟩
  let final := insert (slot : ℤ) live
  have hStore' : OracleNativeInitializedExec lim P d (.store (v 6) (v 7)) after stored 3 live final := by
    simpa only [stored,outMem,final,hSlotVal,hValue,Int.toNat_natCast,Expr.cost,v,show after.mem = weighted.mem from rfl] using hStore
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final) (x := 0)
    (σ := stored) (e := v 7) (by trivial) (by trivial)
  let out : State := ⟨Function.update stored.loc 0 ((v 7).val stored),outMem⟩
  refine ⟨out,8+t+(3+2),final,?_,.seq hCall (.seq hStore' hSet),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · exact hValue
  · simp [out,outMem]
  · exact Set.mem_insert _ _
  · intro j hj
    have hNe : dst+a+j ≠ slot := by unfold Outside at hApartWeight; omega
    simp only [out,outMem,Function.update_of_ne hNe]
    exact hValues j hj
  · intro j hj hj'
    exact Set.mem_insert_of_mem _ (hWeights j hj hj')
  · intro j hj
    have hJ : j < oracleLightLCMPowerCount n := by simpa using hj
    have hNe : powers+j ≠ slot := by unfold Outside at hApartPow; omega
    simp only [out,outMem,Function.update_of_ne hNe]
    exact hTable j hj
  · intro j hj hj'
    exact Set.mem_insert_of_mem _ (hPowerReady j hj hj')
  · intro i hi hNe hp hw
    simp only [out,outMem,Function.update_of_ne hNe]
    exact hKeep i hi hp hw

/-- Later rows read the authenticated shared LCM from its slot. -/
def oracleLightPhysicalStoredWeightBody (pWeight : ℕ) : Stmt :=
  .call pWeight [v 0,v 1,M (v 2),v 3,v 4,v 5] 0

theorem oracleLightPhysicalStoredWeight_ends
    {lim : Limits} {P : Program} {d pWeight pQuot n a H slot powers dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[pWeight]? = some (walshRedistributionWeightsBody pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1)) (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (oracleLightLCMPowerCount n)))
    (hLive : oracleLightDenseSpan ready powers (oracleLightLCMPowerCount n))
    (hPowerEnd : powers+oracleLightLCMPowerCount n ≤ lim.space)
    (hDst : dst+H+1 ≤ lim.space)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n))
    (hSlot : slot < lim.space) (hReady : (slot : ℤ) ∈ ready)
    (hValue : μ slot = (Nat.lcmUpto H : ℤ)) (hKeep : Outside (dst+a) (H-a+1) slot) :
    ∃ out t final, t ≤ walshRedistributionWeightsTime a H (walshRedistributionWeightBits H)+9 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalStoredWeightBody pWeight)
        ⟨frame [a,H,slot,powers,walshRedistributionWeightBits H,dst],μ⟩ out t ready final ∧
      out.mem slot = (Nat.lcmUpto H : ℤ) ∧ (slot : ℤ) ∈ final ∧
      (∀ j < H-a+1, out.mem (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      SameOutside μ out.mem (dst+a) (H-a+1) := by
  obtain ⟨written,t,final,ht,hTrack,hValues,hReadyWeights,hPower,hPowerLive,hFrame⟩ :=
    oracleLightPhysicalSharedWeights_ends (d := d+1) hCode hQuot hn ha hH (by omega) hSpace hWord
      hTable hLive hPowerEnd hDst hApart
  let initial : State := ⟨frame [a,H,slot,powers,walshRedistributionWeightBits H,dst],μ⟩
  let args : List Expr := [v 0,v 1,M (v 2),v 3,v 4,v 5]
  have hArgs : args.map (·.val initial) =
      [(a : ℤ),H,Nat.lcmUpto H,powers,walshRedistributionWeightBits H,dst] := by
    simp [args,initial,Expr.val,frame,hValue]
  have hSafe : ∀ e ∈ args, e.Safe lim initial := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [initial,Expr.Safe,Expr.val,frame,Limits.Addr]
    exact_mod_cast hSlot
  have hReads : ∀ e ∈ args, OracleNativeExpressionReads initial ready e := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [initial,OracleNativeExpressionReads,Expr.val,frame]
    exact hReady
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (x := 0)
    (args := args) hSafe hReads hCode (by omega) (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update initial.loc 0 (written.loc 0),written.mem⟩
  refine ⟨out,9+t,final,?_,hCall,(hFrame slot hKeep).trans hValue,hTrack.keeps hReady,
    hValues,hReadyWeights,hPower,hPowerLive,hFrame⟩
  omega

end APSPResearch

end

/-! ### merged from `SelectorLowCanonicalPackedKeyBatchSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize the shared key tables once and run the existing packed-key
sweep. ABI `[context,base,count,k,powers,radices]`. -/
def selectorLowCanonicalPackedKeyBatchSetupBody (pPower pFill pBatch : ℕ) : Stmt :=
  .call pPower [v 4,k 2 *' v 3 +' k 1,k 2] 6 ;;
  .call pFill [v 5,k 2 *' v 3,k 2] 6 ;;
  .call pBatch [v 0,v 1,v 2,k 4,k 0] 0

def selectorLowCanonicalPackedKeyBatchSetupTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedKeyInput k) : ℕ :=
  powTableTime (k+k+1)+fillTime (k+k)+selectorLowCanonicalPackedKeyBatchTime request+45

theorem selectorLowCanonicalPackedKeyBatchSetup_meets {lim : Limits} {P : Program}
    {d entry pPower pFill pBatch pJob pKeys pRank pSlot pMasked pEmit context base count k powers radices : ℕ}
    {μ : ℕ → ℤ}
    (request : Fin count → SelectorLowPackedKeyInput k) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowCanonicalPackedKeyBatchSetupBody pPower pFill pBatch))
    (hPower : P[pPower]? = some powTableBody) (hFill : P[pFill]? = some fillBody)
    (hBatch : P[pBatch]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pKeys))
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+3 < lim.depth)
    (hContext : context+8*count ≤ lim.space) (hTable : base+4*count ≤ lim.space)
    (hPowers : powers+(k+k)+1 ≤ lim.space) (hRadices : radices+(k+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hFit : ((2^(k+k+1) : ℕ) : ℤ) ≤ lim.word)
    (hTableSep : Apart powers (k+k+1) radices (k+k))
    (hPowersOut : Apart powers (k+k+1) base (4*count))
    (hRadicesOut : Apart radices (k+k) base (4*count))
    (hKeepScratch : ∀ z, keep z → Outside powers (k+k+1) z ∧ Outside radices (k+k) z)
    (hKeepOut : ∀ z, keep z → Outside base (4*count) z)
    (hKeepRecord : ∀ i : Fin count, ∀ j<8, keep (context+8*i.val+j))
    (hKeepInput : ∀ i z, (request i).InputCell z → keep z)
    (hLoaded : ∀ i, (request i).Loaded μ)
    (hRow : ∀ i : Fin count, Seg μ (context+8*i.val) ((request i).args powers radices))
    (hInputFit : ∀ i, (request i).Fits lim) :
    Meets lim P entry d [context,base,count,k,powers,radices] μ (selectorLowCanonicalPackedKeyBatchSetupTime request)
      (fun _ out => (∀ i : Fin count, Seg out (base+4*i.val) (request i).keys) ∧
        (∀ j ≤ k+k, out (powers+j) = ((2^j : ℕ) : ℤ)) ∧
        (∀ j < k+k, out (radices+j) = 2) ∧
        ∀ z, keep z → out z = μ z) := by
  let keep' (z : ℕ) := keep z ∨ ¬ Outside powers (k+k+1) z ∨ ¬ Outside radices (k+k) z
  have hPowWord (j : ℕ) (hj : j≤k+k+1) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hFit
  have hPowSpace : powers+(k+k+1) ≤ lim.space := by omega
  have hDim : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  have hDim1 : (2 : ℤ)*(k : ℤ)+1 = ((k+k+1 : ℕ) : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowCanonicalPackedKeyBatchSetupBody selectorLowCanonicalPackedKeyBatchSetupTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (b := 2) hPower hSpace
    hPowSpace hPowWord) ?_ (by light_side [hDim1]) (by omega) (by light_time)
  intro _ mid ⟨hPowerTable,hMid⟩
  refine Ends.callToThen (fill_meets (d := d+1) (μ := mid) (x := 2) hFill hSpace hRadices)
    ?_ (by light_side [hDim]) (by omega) (by light_time)
  intro _ ready ⟨hTwos,hReady⟩
  have hFrame (z : ℕ) (hz : keep z) : ready z = μ z :=
    (hReady z (hKeepScratch z hz).2).trans (hMid z (hKeepScratch z hz).1)
  have hPowerRead (i : ℕ) (hi : i≤k+k) : ready (powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hReady _ (by unfold Apart Outside at *; omega)]
    have hLt : i < (powList 2 (k+k+1)).length := by simpa [length_powList] using Nat.lt_succ_of_le hi
    simpa [powList] using hPowerTable.get hLt
  have hRadixRead (i : ℕ) (hi : i<k+k) : ready (radices+i) = 2 := by
    have hLt : i < (List.replicate (k+k) (2 : ℤ)).length := by simpa using hi
    simpa using hTwos.get hLt
  have hProtectOut (z : ℕ) (hz : keep' z) : Outside base (4*count) z := by
    rcases hz with h | h | h
    · exact hKeepOut z h
    · unfold Apart at hPowersOut
      unfold Outside at h ⊢
      omega
    · unfold Apart at hRadicesOut
      unfold Outside at h ⊢
      omega
  have hKeepPow (i : ℕ) (hi : i≤k+k) : keep' (powers+i) :=
    Or.inr (Or.inl (by unfold Outside; omega))
  have hKeepRad (i : ℕ) (hi : i<k+k) : keep' (radices+i) :=
    Or.inr (Or.inr (by unfold Outside; omega))
  have hRow' (i : Fin count) : Seg ready (context+8*i.val) ((request i).args powers radices) := by
    intro j hj
    exact (hFrame _ (hKeepRecord i j hj)).trans (hRow i j hj)
  have hRun := selectorLowCanonicalPackedKeyBatch_meets (d := d+1) request keep' hBatch hJob hKeys
    hRank hSlot hMasked hEmit hDepth hContext hTable hPowers hRadices hSpace hSmall
    (hPowWord (k+k) (by omega)) hProtectOut
    (fun i j hj => Or.inl (hKeepRecord i j hj)) (fun i z hz => Or.inl (hKeepInput i z hz))
    hKeepPow hKeepRad (fun i => (hLoaded i).frame (fun z hz => hFrame z (hKeepInput i z hz)))
    hRow' hInputFit hPowerRead hRadixRead
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out hOut
  exact ⟨hOut.1,
    fun i hi => (hOut.2 _ (hKeepPow i hi)).trans (hPowerRead i hi),
    fun i hi => (hOut.2 _ (hKeepRad i hi)).trans (hRadixRead i hi),
    fun z hz => (hOut.2 z (Or.inl hz)).trans (hFrame z hz)⟩

end APSPResearch

end

-- ported by pkg/scripts/port.py

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Submission.M32
import Submission.M37
import Submission.M4
import Submission.M41
import Submission.M44
import Submission.M45
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M65
import Submission.M66
import Submission.M68
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M74
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M79

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorHighOwnerEventTriples` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert one batch of rank pairs to the descriptor ABI. The tag is
constant over each incidence, base-cap, or query-cap batch. -/
def selectorHighOwnerEventTriplesBody : Stmt :=
  .for 7 (v 2) (
    .set 8 (v 0 +' k 2 *' v 7) ;;
    .set 9 (v 1 +' k 3 *' v 7) ;;
    .set 10 (v 4 +' v 6 *' M (v 8)) ;;
    .set 11 (v 5 +' v 6 *' M (v 8 +' k 1)) ;;
    .store (v 9) (v 3) ;;
    .store (v 9 +' k 1) (v 10) ;;
    .store (v 9 +' k 2) (v 11)) ;;
  .set 0 (k 0)

private theorem eventTripleStore (base : ℕ) (mem : ℕ → ℤ) (tag q b : ℤ) :
    let out := Function.update (Function.update (Function.update mem base tag) (base+1) q) (base+2) b
    Seg out base [tag,q,b] ∧ SameOutside mem out base 3 := by
  intro out
  constructor
  · intro i hi
    have h : i < 3 := hi
    interval_cases i <;> simp (disch := omega) [out,Function.update_of_ne]
  · intro i hi
    unfold Outside at hi
    simp only [out,Function.update_of_ne (show i ≠ base+2 by omega),
      Function.update_of_ne (show i ≠ base+1 by omega),Function.update_of_ne (show i ≠ base by omega)]

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerEventTriples_meets {lim : Limits} {P : Program}
    {d entry src dst count tag queryBase baseBase size : ℕ} {μ : ℕ → ℤ}
    (qRank bRank : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerEventTriplesBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hTag : (tag : ℤ) ≤ lim.word) (hSize : (size : ℤ) ≤ lim.word)
    (hSrc : src+2*count ≤ lim.space) (hDst : dst+3*count ≤ lim.space)
    (hQuery : queryBase ≤ lim.space) (hBase : baseBase ≤ lim.space)
    (hSep : Apart src (2*count) dst (3*count))
    (hRead : ∀ i < count, μ (src+2*i) = (qRank i : ℤ) ∧ μ (src+2*i+1) = (bRank i : ℤ))
    (hRanks : ∀ i < count, (qRank i : ℤ) ≤ lim.word ∧ (bRank i : ℤ) ≤ lim.word)
    (hEnds : ∀ i < count, queryBase+size*qRank i ≤ lim.space ∧ baseBase+size*bRank i ≤ lim.space) :
    Meets lim P entry d [src,dst,count,tag,queryBase,baseBase,size] μ (95*count+20)
      (fun _ out =>
        (∀ i < count, Seg out (dst+3*i)
          [tag,(queryBase+size*qRank i : ℕ),(baseBase+size*bRank i : ℕ)]) ∧
        SameOutside μ out dst (3*count)) := by
  apply Meets.of_body he
  unfold selectorHighOwnerEventTriplesBody
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+3*i) [tag,(queryBase+size*qRank i : ℕ),(baseBase+size*bRank i : ℕ)]) ∧
    SameOutside μ mem dst (3*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  refine Ends.next (95*count+10)
    (Ends.forScratch [8,9,10,11] inv count 80 ⟨by simp,SameOn.refl⟩
      ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    let source := src+2*j
    let dest := dst+3*j
    let q := queryBase+size*qRank j
    let b := baseBase+size*bRank j
    have hQRead : mem source = (qRank j : ℤ) :=
      (hInv.2 _ (by dsimp [source]; unfold Apart Outside at *; omega)).trans (hRead j hj).1
    have hBRead : mem (source+1) = (bRank j : ℤ) :=
      (hInv.2 _ (by dsimp [source]; unfold Apart Outside at *; omega)).trans (hRead j hj).2
    have hSourceToNat : (source : ℤ).toNat = source := Int.toNat_natCast _
    have hSourceNext : ((source : ℤ)+1).toNat = source+1 := by omega
    have hSourceFit : source+1 < lim.space := by dsimp [source]; omega
    have hDestFit : dest+2 < lim.space := by dsimp [dest]; omega
    obtain ⟨hQRank,hBRank⟩ := hRanks j hj
    obtain ⟨hQEnd,hBEnd⟩ := hEnds j hj
    have hQFit : (q : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hQEnd).trans hSpace
    have hBFit : (b : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hBEnd).trans hSpace
    have hQMul : (size : ℤ)*qRank j ≤ lim.word := by
      have hz : ((queryBase : ℤ)+(size : ℤ)*qRank j) ≤ lim.word := by
        simpa [q,Nat.cast_add,Nat.cast_mul] using hQFit
      omega
    have hBMul : (size : ℤ)*bRank j ≤ lim.word := by
      have hz : ((baseBase : ℤ)+(size : ℤ)*bRank j) ≤ lim.word := by
        simpa [b,Nat.cast_add,Nat.cast_mul] using hBFit
      omega
    have hQNonneg : 0 ≤ (size : ℤ)*qRank j := by positivity
    have hBNonneg : 0 ≤ (size : ℤ)*bRank j := by positivity
    light_set (source : ℤ) using source,Nat.cast_add,Nat.cast_mul
    light_set (dest : ℤ) using dest,Nat.cast_add,Nat.cast_mul
    light_set (q : ℤ) using q,Nat.cast_add,Nat.cast_mul,hQRead,hSourceToNat
    light_set (b : ℤ) using b,Nat.cast_add,Nat.cast_mul,hBRead,hSourceNext
    light_store dest (tag : ℤ)
    light_store (dest+1) (q : ℤ)
    light_store (dest+2) (b : ℤ)
    obtain ⟨hNew,hOutside⟩ := eventTripleStore dest mem tag q b
    refine ⟨?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact hNew
      · apply (hInv.1 i hlt).congr
        intro k hk
        have hk' : k < 3 := hk
        exact hOutside _ (Or.inl (by dsimp [dest]; omega))
    · intro i hi
      exact (hOutside _ (by unfold Outside at *; dsimp [dest]; omega)).trans (hInv.2 i hi)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]; omega
  · light_time

/-- The native rank-pair expansion supplies the exact descriptor precondition. -/
theorem selectorHighOwnerEventTriples_authenticate {size count tag dst : ℕ}
    {mem : ℕ → ℤ} (event : ℕ → SelectorHighOwnerLabelEvent size) (q b : ℕ → ℕ)
    (hTag : ∀ i < count, selectorHighOwnerEventTag (event i) = tag)
    (hTriples : ∀ i < count, Seg mem (dst+3*i) [tag,q i,b i]) :
    ∀ i < count, Seg mem (dst+3*i) [selectorHighOwnerEventTag (event i),q i,b i] := by
  intro i hi
  rw [hTag i hi]
  exact hTriples i hi

structure SelectorHighOwnerEventRankBatch where
  src : ℕ
  count : ℕ
  queryBase : ℕ
  baseBase : ℕ
  qRank : ℕ → ℕ
  bRank : ℕ → ℕ

def SelectorHighOwnerEventRankBatch.args (b : SelectorHighOwnerEventRankBatch) : List ℤ :=
  [b.src,b.count,b.queryBase,b.baseBase]

def SelectorHighOwnerEventRankBatch.q (b : SelectorHighOwnerEventRankBatch) (size i : ℕ) :=
  b.queryBase+size*b.qRank i

def SelectorHighOwnerEventRankBatch.b (b : SelectorHighOwnerEventRankBatch) (size i : ℕ) :=
  b.baseBase+size*b.bRank i

def SelectorHighOwnerEventRankBatch.Read (b : SelectorHighOwnerEventRankBatch) (mem : ℕ → ℤ) : Prop :=
  ∀ i < b.count, mem (b.src+2*i) = (b.qRank i : ℤ) ∧ mem (b.src+2*i+1) = (b.bRank i : ℤ)

structure SelectorHighOwnerEventRankBatch.Ready (b : SelectorHighOwnerEventRankBatch)
    (lim : Limits) (dst total size : ℕ) : Prop where
  input : b.src+2*b.count ≤ lim.space
  query : b.queryBase ≤ lim.space
  base : b.baseBase ≤ lim.space
  split : Apart b.src (2*b.count) dst (3*total)
  ranks : ∀ i < b.count, (b.qRank i : ℤ) ≤ lim.word ∧ (b.bRank i : ℤ) ≤ lim.word
  addresses : ∀ i < b.count, b.q size i ≤ lim.space ∧ b.b size i ≤ lim.space

def SelectorHighOwnerEventRankBatch.Written (b : SelectorHighOwnerEventRankBatch)
    (mem : ℕ → ℤ) (dst size tag : ℕ) : Prop :=
  ∀ i < b.count, Seg mem (dst+3*i) [tag,b.q size i,b.b size i]

private theorem selectorEventRankRead_frame (b : SelectorHighOwnerEventRankBatch)
    {mem out : ℕ → ℤ} {dst count : ℕ} (hRead : b.Read mem)
    (hSep : Apart b.src (2*b.count) dst count) (hKeep : SameOutside mem out dst count) :
    b.Read out := by
  intro i hi
  have h₀ : Outside dst count (b.src+2*i) := by unfold Apart Outside at *; omega
  have h₁ : Outside dst count (b.src+2*i+1) := by unfold Apart Outside at *; omega
  exact ⟨(hKeep _ h₀).trans (hRead i hi).1,(hKeep _ h₁).trans (hRead i hi).2⟩

private theorem selectorEventRankWritten_frame (b : SelectorHighOwnerEventRankBatch)
    {mem out : ℕ → ℤ} {dst size tag start span : ℕ} (hRows : b.Written mem dst size tag)
    (hSep : dst+3*b.count ≤ start) (hKeep : SameOutside mem out start span) :
    b.Written out dst size tag := by
  intro i hi
  apply (hRows i hi).congr
  intro k hk
  have hk' : k < 3 := hk
  exact hKeep _ (Or.inl (by omega))

/-- Emit the three event kinds in consecutive source intervals. Existing
rank producers may furnish the three disjoint input streams in any order. -/
def selectorHighOwnerEventTriplesAllBody (pBatch : ℕ) : Stmt :=
  .call pBatch [v 2,v 0,v 3,k 0,v 4,v 5,v 1] 14 ;;
  .set 15 (v 0 +' k 3 *' v 3) ;;
  .call pBatch [v 6,v 15,v 7,k 1,v 8,v 9,v 1] 14 ;;
  .set 15 (v 15 +' k 3 *' v 7) ;;
  .call pBatch [v 10,v 15,v 11,k 2,v 12,v 13,v 1] 0

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerEventTriplesAll_meets {lim : Limits} {P : Program}
    {d entry pBatch dst size : ℕ} {μ : ℕ → ℤ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (he : P[entry]? = some (selectorHighOwnerEventTriplesAllBody pBatch))
    (hBatch : P[pBatch]? = some selectorHighOwnerEventTriplesBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hSize : (size : ℤ) ≤ lim.word)
    (hDst : dst+3*(cover.count+base.count+query.count) ≤ lim.space)
    (hCover : cover.Ready lim dst (cover.count+base.count+query.count) size)
    (hBase : base.Ready lim dst (cover.count+base.count+query.count) size)
    (hQuery : query.Ready lim dst (cover.count+base.count+query.count) size)
    (hCoverRead : cover.Read μ) (hBaseRead : base.Read μ) (hQueryRead : query.Read μ) :
    let dstB := dst+3*cover.count
    let dstQ := dstB+3*base.count
    Meets lim P entry d ([(dst : ℤ),size]++cover.args++base.args++query.args) μ
      (95*(cover.count+base.count+query.count)+120) (fun _ out =>
        cover.Written out dst size 0 ∧ base.Written out dstB size 1 ∧ query.Written out dstQ size 2 ∧
        SameOutside μ out dst (3*(cover.count+base.count+query.count))) := by
  intro dstB dstQ
  have hSmall₀ : dst+3*cover.count ≤ lim.space := by omega
  have hSmall₁ : dstB+3*base.count ≤ lim.space := by dsimp [dstB]; omega
  have hSmall₂ : dstQ+3*query.count ≤ lim.space := by dsimp [dstQ,dstB]; omega
  have hSep (b : SelectorHighOwnerEventRankBatch)
      (h : b.Ready lim dst (cover.count+base.count+query.count) size)
      (a n : ℕ) (ha : dst ≤ a) (hn : a+n ≤ dst+3*(cover.count+base.count+query.count)) :
      Apart b.src (2*b.count) a n := by
    have hh := h.split
    unfold Apart at *
    omega
  have hFit := hCover.input
  have hBFit := hBase.input
  have hQFit := hQuery.input
  have hCB := hCover.base
  have hCQ := hCover.query
  have hBB := hBase.base
  have hBQ := hBase.query
  have hQB := hQuery.base
  have hQQ := hQuery.query
  have hDstB : (dstB : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega)).trans hSpace
  have hDstQ : (dstQ : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega)).trans hSpace
  apply Meets.of_body he
  unfold selectorHighOwnerEventTriplesAllBody
  have hRunC := selectorHighOwnerEventTriples_meets (d := d+1) (tag := 0)
    cover.qRank cover.bRank hBatch hSpace hThree (by omega) hSize hCover.input hSmall₀
    hCover.query hCover.base (hSep cover hCover _ _ le_rfl (by omega)) hCoverRead hCover.ranks hCover.addresses
  light_call hRunC using SelectorHighOwnerEventRankBatch.args with _ memC hPostC
  obtain ⟨hRowsC,hKeepC⟩ := hPostC
  light_set (dstB : ℤ) using dstB,SelectorHighOwnerEventRankBatch.args,Nat.cast_mul,Nat.cast_add
  have hRunB := selectorHighOwnerEventTriples_meets (d := d+1) (tag := 1)
    base.qRank base.bRank hBatch hSpace hThree (by omega) hSize hBase.input hSmall₁
    hBase.query hBase.base (hSep base hBase _ _ (by dsimp [dstB]; omega) (by dsimp [dstB]; omega))
    (selectorEventRankRead_frame base hBaseRead (hSep base hBase _ _ le_rfl (by omega)) hKeepC)
    hBase.ranks hBase.addresses
  light_call hRunB using SelectorHighOwnerEventRankBatch.args with _ memB hPostB
  obtain ⟨hRowsB,hKeepB⟩ := hPostB
  light_set (dstQ : ℤ) using dstQ,SelectorHighOwnerEventRankBatch.args,Nat.cast_mul,Nat.cast_add
  have hReadQ := selectorEventRankRead_frame query
    (selectorEventRankRead_frame query hQueryRead (hSep query hQuery _ _ le_rfl (by omega)) hKeepC)
    (hSep query hQuery dstB _ (by dsimp [dstB]; omega) (by dsimp [dstB]; omega)) hKeepB
  have hRunQ := selectorHighOwnerEventTriples_meets (d := d+1) (tag := 2)
    query.qRank query.bRank hBatch hSpace hThree (by omega) hSize hQuery.input hSmall₂
    hQuery.query hQuery.base (hSep query hQuery _ _ (by dsimp [dstQ,dstB]; omega) (by dsimp [dstQ,dstB]; omega))
    hReadQ hQuery.ranks hQuery.addresses
  refine Ends.callTo hRunQ ?_ (by light_side [SelectorHighOwnerEventRankBatch.args]) hDepth (by light_time)
  rintro _ out ⟨hRowsQ,hKeepQ⟩
  refine ⟨?_,?_,hRowsQ,?_⟩
  · exact selectorEventRankWritten_frame cover
      (selectorEventRankWritten_frame cover hRowsC (by rfl) hKeepB)
      (by dsimp [dstQ,dstB]; omega) hKeepQ
  · exact selectorEventRankWritten_frame base hRowsB (by rfl) hKeepQ
  · intro i hi
    unfold Outside at hi
    have hC : Outside dst (3*cover.count) i := by unfold Outside; omega
    have hB : Outside dstB (3*base.count) i := by unfold Outside; dsimp [dstB]; omega
    have hQ : Outside dstQ (3*query.count) i := by unfold Outside; dsimp [dstQ,dstB]; omega
    exact (hKeepQ _ hQ).trans ((hKeepB _ hB).trans (hKeepC _ hC))

/-- Map a global event index to its batch and local rank-pair index. -/
def selectorHighOwnerEventRankBatchAt
    (cover base query : SelectorHighOwnerEventRankBatch) (i : ℕ) :=
  if i < cover.count then (cover,i)
  else if i < cover.count+base.count then (base,i-cover.count)
  else (query,i-(cover.count+base.count))

theorem selectorHighOwnerEventTriplesAll_authenticate {size dst : ℕ} {mem : ℕ → ℤ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (event : ℕ → SelectorHighOwnerLabelEvent size)
    (hCoverTag : ∀ i < cover.count, selectorHighOwnerEventTag (event i) = 0)
    (hBaseTag : ∀ i < base.count, selectorHighOwnerEventTag (event (cover.count+i)) = 1)
    (hQueryTag : ∀ i < query.count, selectorHighOwnerEventTag (event (cover.count+base.count+i)) = 2)
    (hCover : cover.Written mem dst size 0)
    (hBase : base.Written mem (dst+3*cover.count) size 1)
    (hQuery : query.Written mem (dst+3*cover.count+3*base.count) size 2) :
    ∀ i < cover.count+base.count+query.count,
      let batch := selectorHighOwnerEventRankBatchAt cover base query i
      Seg mem (dst+3*i) [selectorHighOwnerEventTag (event i),batch.1.q size batch.2,batch.1.b size batch.2] := by
  intro i hi
  by_cases hc : i < cover.count
  · simpa only [selectorHighOwnerEventRankBatchAt,if_pos hc,hCoverTag i hc] using hCover i hc
  · by_cases hb : i < cover.count+base.count
    · let j := i-cover.count
      have hj : j < base.count := by dsimp [j]; omega
      have hIndex : cover.count+j = i := by dsimp [j]; omega
      have hTag := hBaseTag j hj
      rw [hIndex] at hTag
      have hAddr : dst+3*cover.count+3*j = dst+3*i := by dsimp [j]; omega
      simpa only [selectorHighOwnerEventRankBatchAt,if_neg hc,if_pos hb,hTag,← hAddr] using hBase j hj
    · let j := i-(cover.count+base.count)
      have hj : j < query.count := by dsimp [j]; omega
      have hIndex : cover.count+base.count+j = i := by dsimp [j]; omega
      have hTag := hQueryTag j hj
      rw [hIndex] at hTag
      have hAddr : dst+3*cover.count+3*base.count+3*j = dst+3*i := by dsimp [j]; omega
      simpa only [selectorHighOwnerEventRankBatchAt,if_neg hc,if_neg hb,hTag,← hAddr] using hQuery j hj

/-- Interpret the physical incidence and cap batches as one semantic
event sequence, in the order their native writer uses. -/
def selectorHighOwnerEventsOfRankBatches {size : ℕ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (i : ℕ) : SelectorHighOwnerLabelEvent size :=
  if i < cover.count then .inl (coverQ (cover.qRank i),coverB (cover.bRank i))
  else if i < cover.count+base.count then .inr (.inl (baseB (base.bRank (i-cover.count))))
  else .inr (.inr (queryQ (query.qRank (i-(cover.count+base.count)))))

/-- The native three-stream writer returns a source table satisfying the
descriptor batch's exact `Seg` premise. Its tags follow from the semantic
interpretation of the stream order. -/
theorem selectorHighOwnerEventTriples_source_meets {lim : Limits} {P : Program}
    {d entry pBatch dst size : ℕ} {μ : ℕ → ℤ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (he : P[entry]? = some (selectorHighOwnerEventTriplesAllBody pBatch))
    (hBatch : P[pBatch]? = some selectorHighOwnerEventTriplesBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hSize : (size : ℤ) ≤ lim.word)
    (hDst : dst+3*(cover.count+base.count+query.count) ≤ lim.space)
    (hCover : cover.Ready lim dst (cover.count+base.count+query.count) size)
    (hBase : base.Ready lim dst (cover.count+base.count+query.count) size)
    (hQuery : query.Ready lim dst (cover.count+base.count+query.count) size)
    (hCoverRead : cover.Read μ) (hBaseRead : base.Read μ) (hQueryRead : query.Read μ) :
    let event := selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ
    let batch := selectorHighOwnerEventRankBatchAt cover base query
    Meets lim P entry d ([(dst : ℤ),size]++cover.args++base.args++query.args) μ
      (95*(cover.count+base.count+query.count)+120) (fun _ out =>
        (∀ i < cover.count+base.count+query.count, Seg out (dst+3*i)
          [selectorHighOwnerEventTag (event i),(batch i).1.q size (batch i).2,
            (batch i).1.b size (batch i).2]) ∧
        SameOutside μ out dst (3*(cover.count+base.count+query.count))) := by
  intro event batch
  have hRun := selectorHighOwnerEventTriplesAll_meets cover base query he hBatch hDepth
    hSpace hThree hSize hDst hCover hBase hQuery hCoverRead hBaseRead hQueryRead
  apply hRun.mono le_rfl
  rintro _ out ⟨hC,hB,hQ,hKeep⟩
  refine ⟨selectorHighOwnerEventTriplesAll_authenticate cover base query event ?_ ?_ ?_ hC hB hQ,hKeep⟩
  · intro i hi
    simp [event,selectorHighOwnerEventsOfRankBatches,hi,selectorHighOwnerEventTag]
  · intro i hi
    have hlt : cover.count+i < cover.count+base.count := by omega
    have hge : ¬ cover.count+i < cover.count := by omega
    simp [event,selectorHighOwnerEventsOfRankBatches,hlt,hge,selectorHighOwnerEventTag]
  · intro i hi
    have hn₀ : ¬ cover.count+base.count+i < cover.count := by omega
    have hn₁ : ¬ cover.count+base.count+i < cover.count+base.count := by omega
    simp [event,selectorHighOwnerEventsOfRankBatches,hn₀,hn₁,selectorHighOwnerEventTag]

/-- Emit event triples and immediately consume them in the descriptor
and candidate/event table passes. -/
def selectorHighOwnerEventTriplesThenInputBody (pTriples pInput : ℕ) : Stmt :=
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 26 ;;
  .call pInput [v 14,v 0,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25] 0

set_option maxHeartbeats 650000 in
theorem selectorHighOwnerEventTriplesThenInput_meets {lim : Limits} {P : Program}
    {d entry pTriples pInput src size zeroBase j₀ j₁ desc bases ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (c : SelectorHighOwnerCacheConfig)
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (he : P[entry]? = some (selectorHighOwnerEventTriplesThenInputBody pTriples pInput))
    (hDepth : d < lim.depth)
    (hCount : c.events = cover.count+base.count+query.count)
    (hFrameWord : ∀ z ∈ ([(src : ℤ),size]++cover.args++base.args++query.args : List ℤ),
      0 ≤ z ∧ z ≤ lim.word)
    (hLaterWord : ∀ z ∈ ([c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,
      c.origin,c.width,ctx,c.input,c.count] : List ℕ), (z : ℤ) ≤ lim.word)
    (hTriples : let event := selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ
      let batch := selectorHighOwnerEventRankBatchAt cover base query
      Meets lim P pTriples (d+1) ([(src : ℤ),size]++cover.args++base.args++query.args) μ
        (95*(cover.count+base.count+query.count)+120) (fun _ out =>
          (∀ i < cover.count+base.count+query.count, Seg out (src+3*i)
            [selectorHighOwnerEventTag (event i),(batch i).1.q size (batch i).2,
              (batch i).1.b size (batch i).2]) ∧
          SameOutside μ out src (3*(cover.count+base.count+query.count))))
    (hInput : let event := selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ
      let batch := selectorHighOwnerEventRankBatchAt cover base query
      ∀ out, (∀ i < c.events, Seg out (src+3*i)
        [selectorHighOwnerEventTag (event i),(batch i).1.q size (batch i).2,
          (batch i).1.b size (batch i).2]) →
      SameOutside μ out src (3*c.events) →
      Meets lim P pInput (d+1) [c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,
        c.origin,c.width,ctx,c.input,c.count] out fuel Post) :
    Meets lim P entry d ([(src : ℤ),size]++cover.args++base.args++query.args++
      [(c.events : ℤ),zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,c.origin,c.width,ctx,c.input,c.count]) μ
      (95*(cover.count+base.count+query.count)+fuel+165) Post := by
  have hFW (z : ℤ)
      (hz : z ∈ ([(src : ℤ),size]++cover.args++base.args++query.args : List ℤ)) :
      z ≤ lim.word := (hFrameWord z hz).2
  have hSize := hFW (size : ℤ) (by simp)
  have hCC := hFW (cover.count : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hCS := hFW (cover.src : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hCQ := hFW (cover.queryBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hCB := hFW (cover.baseBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hBC := hFW (base.count : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hBS := hFW (base.src : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hBQ := hFW (base.queryBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hBB := hFW (base.baseBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hQC := hFW (query.count : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hQS := hFW (query.src : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hQQ := hFW (query.queryBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hQB := hFW (query.baseBase : ℤ) (by simp [SelectorHighOwnerEventRankBatch.args])
  have hEv := hLaterWord c.events (by simp)
  have hSrc := hLaterWord src (by simp)
  have hZ := hLaterWord zeroBase (by simp)
  have hJ₀ := hLaterWord j₀ (by simp)
  have hJ₁ := hLaterWord j₁ (by simp)
  have hDesc := hLaterWord desc (by simp)
  have hBases := hLaterWord bases (by simp)
  have hCo := hLaterWord (c.splitLayout lim.space).cover (by simp)
  have hOrigin := hLaterWord c.origin (by simp)
  have hWidth := hLaterWord c.width (by simp)
  have hCtx := hLaterWord ctx (by simp)
  have hIn := hLaterWord c.input (by simp)
  have hCnt := hLaterWord c.count (by simp)
  apply Meets.of_body he
  unfold selectorHighOwnerEventTriplesThenInputBody
  refine Ends.callToThen hTriples ?_ (by light_side [SelectorHighOwnerEventRankBatch.args]) hDepth (by light_time)
  rintro _ out ⟨hRows,hKeep⟩
  have hReady := hInput out (by simpa only [hCount] using hRows) (by simpa only [hCount] using hKeep)
  exact Ends.callTo hReady (fun _ _ h => h) (by light_side [SelectorHighOwnerEventRankBatch.args]) hDepth (by light_time)

/-- Generate the two cap streams by listing their catalog ranks. The
base-cap query address comes from the single zero word. The query-cap
pair points twice to the same query catalog row. -/
def selectorHighOwnerCapRankPairsBody : Stmt :=
  .for 3 (v 1) (
    .set 4 (v 0 +' k 2 *' v 3) ;;
    .store (v 4) (v 2 *' v 3) ;;
    .store (v 4 +' k 1) (v 3)) ;;
  .set 0 (k 0)

def selectorHighOwnerCapRankBatch (src count queryBase baseBase : ℕ) (queryCap : Bool) :
    SelectorHighOwnerEventRankBatch :=
  { src, count, queryBase, baseBase, qRank := fun i => if queryCap then i else 0, bRank := id }

set_option maxHeartbeats 650000 in
theorem selectorHighOwnerCapRankPairs_meets {lim : Limits} {P : Program}
    {d entry src count queryBase baseBase : ℕ} {μ : ℕ → ℤ}
    (queryCap : Bool) (he : P[entry]? = some selectorHighOwnerCapRankPairsBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hFit : src+2*count ≤ lim.space) :
    Meets lim P entry d [src,count,(if queryCap then 1 else 0)] μ (50*count+20)
      (fun _ out => (selectorHighOwnerCapRankBatch src count queryBase baseBase queryCap).Read out ∧
        SameOutside μ out src (2*count)) := by
  let batch := selectorHighOwnerCapRankBatch src count queryBase baseBase queryCap
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, mem (src+2*i) = (batch.qRank i : ℤ) ∧ mem (src+2*i+1) = (i : ℤ)) ∧
    SameOutside μ mem src (2*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerCapRankPairsBody
  refine Ends.next (50*count+10)
    (Ends.forScratch [4] inv count 35 ⟨by simp,SameOn.refl⟩
      ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    let addr := src+2*j
    have hAddr : addr+1 < lim.space := by dsimp [addr]; omega
    have hJ : (j : ℤ) ≤ lim.word := by omega
    have hRank : ((if queryCap then 1 else 0) : ℤ)*j = (batch.qRank j : ℤ) := by
      cases queryCap <;> simp [batch,selectorHighOwnerCapRankBatch]
    have hWord : (batch.qRank j : ℤ) ≤ lim.word := by
      cases queryCap <;> simp [batch,selectorHighOwnerCapRankBatch] <;> omega
    light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
    light_store addr (batch.qRank j : ℤ) using hRank
    light_store (addr+1) (j : ℤ)
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only [State.mem]
      obtain rfl | hlt : i = j ∨ i < j := by omega
      · exact ⟨by rw [Function.update_of_ne (by dsimp [addr]; omega),Function.update_self],
          Function.update_self _ _ _⟩
      · obtain ⟨hQ,hB⟩ := hInv.1 i hlt
        exact ⟨by rw [Function.update_of_ne (by dsimp [addr]; omega),
          Function.update_of_ne (by dsimp [addr]; omega)]; exact hQ,
          by rw [Function.update_of_ne (by dsimp [addr]; omega),
            Function.update_of_ne (by dsimp [addr]; omega)]; exact hB⟩
    · intro i hi
      unfold Outside at hi
      simp only [Function.update_of_ne (show i ≠ addr+1 by dsimp [addr]; omega),
        Function.update_of_ne (show i ≠ addr by dsimp [addr]; omega)]
      exact hInv.2 i hi
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · cases queryCap <;> simp <;> omega
  · light_time

def selectorHighOwnerCapRankStreamsBody (pRanks : ℕ) : Stmt :=
  .call pRanks [v 0,v 1,k 0] 4 ;;
  .call pRanks [v 2,v 3,k 1] 0

/-- Produce both rank streams without requiring preloaded numeric IDs. -/
theorem selectorHighOwnerCapRankStreams_meets {lim : Limits} {P : Program}
    {d entry pRanks srcB countB srcQ countQ zeroBase baseTable queryTable : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerCapRankStreamsBody pRanks))
    (hRanks : P[pRanks]? = some selectorHighOwnerCapRankPairsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hBFit : srcB+2*countB ≤ lim.space) (hQFit : srcQ+2*countQ ≤ lim.space)
    (hSep : Apart srcB (2*countB) srcQ (2*countQ)) :
    let base := selectorHighOwnerCapRankBatch srcB countB zeroBase baseTable false
    let query := selectorHighOwnerCapRankBatch srcQ countQ queryTable queryTable true
    Meets lim P entry d [srcB,countB,srcQ,countQ] μ (50*(countB+countQ)+60)
      (fun _ out => base.Read out ∧ query.Read out ∧
        ∀ i, Outside srcB (2*countB) i → Outside srcQ (2*countQ) i → out i = μ i) := by
  intro base query
  apply Meets.of_body he
  unfold selectorHighOwnerCapRankStreamsBody
  have hB := selectorHighOwnerCapRankPairs_meets (d := d+1) (μ := μ) (queryBase := zeroBase)
    (baseBase := baseTable) false hRanks hSpace hTwo hBFit
  light_call hB with _ mid hBPost
  have hQ := selectorHighOwnerCapRankPairs_meets (d := d+1) (μ := mid) (queryBase := queryTable)
    (baseBase := queryTable) true hRanks hSpace hTwo hQFit
  refine Ends.callTo hQ ?_ (by light_side) hDepth (by light_time)
  rintro _ out ⟨hQRead,hQKeep⟩
  exact ⟨selectorEventRankRead_frame base hBPost.1 hSep hQKeep,hQRead,fun i h₁ h₂ =>
    (hQKeep i h₂).trans (hBPost.2 i h₁)⟩

/-- Derive the cap streams' native pointer bounds from the two
catalog extents and the rank-pair allocation. -/
theorem selectorHighOwnerCapRankBatch_ready {lim : Limits}
    {src count queryBase baseBase dst total size : ℕ} (queryCap : Bool)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hInput : src+2*count ≤ lim.space)
    (hQuery : queryBase+(if queryCap then size*count else 0) ≤ lim.space)
    (hBase : baseBase+size*count ≤ lim.space)
    (hSep : Apart src (2*count) dst (3*total)) :
    (selectorHighOwnerCapRankBatch src count queryBase baseBase queryCap).Ready lim dst total size := by
  refine ⟨hInput,?_,?_,hSep,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans hQuery
  · exact (Nat.le_add_right _ _).trans hBase
  · intro i hi
    change i < count at hi
    have hiW : (i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega)).trans hSpace
    have hZero : 0 ≤ lim.word := by omega
    cases queryCap <;> simp [selectorHighOwnerCapRankBatch,hiW,hZero]
  · intro i hi
    change i < count at hi
    have hProd := Nat.mul_le_mul_left size hi.le
    cases queryCap <;> simp [SelectorHighOwnerEventRankBatch.q,SelectorHighOwnerEventRankBatch.b,
      selectorHighOwnerCapRankBatch] at hQuery ⊢ <;> omega

/-- Generate both cap streams before emitting the descriptor source,
using the same argument frame as the event-triple writer. -/
def selectorHighOwnerCapsThenTriplesBody (pCaps pTriples : ℕ) : Stmt :=
  .call pCaps [v 6,v 7,v 10,v 11] 14 ;;
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0

set_option maxHeartbeats 650000 in
theorem selectorHighOwnerCapsThenTriples_meets {lim : Limits} {P : Program}
    {d entry pCaps pRanks pTriples srcB countB srcQ countQ zeroBase baseTable queryTable
      dst size fuel : ℕ} {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (cover : SelectorHighOwnerEventRankBatch)
    (he : P[entry]? = some (selectorHighOwnerCapsThenTriplesBody pCaps pTriples))
    (hCaps : P[pCaps]? = some (selectorHighOwnerCapRankStreamsBody pRanks))
    (hRanks : P[pRanks]? = some selectorHighOwnerCapRankPairsBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hBFit : srcB+2*countB ≤ lim.space) (hQFit : srcQ+2*countQ ≤ lim.space)
    (hSep : Apart srcB (2*countB) srcQ (2*countQ))
    (hCoverB : Apart cover.src (2*cover.count) srcB (2*countB))
    (hCoverQ : Apart cover.src (2*cover.count) srcQ (2*countQ))
    (hCover : cover.Read μ)
    (hWord : ∀ z ∈ ([dst,size,cover.src,cover.count,cover.queryBase,cover.baseBase,srcB,countB,
      zeroBase,baseTable,srcQ,countQ,queryTable] : List ℕ), (z : ℤ) ≤ lim.word)
    (hTriples : let base := selectorHighOwnerCapRankBatch srcB countB zeroBase baseTable false
      let query := selectorHighOwnerCapRankBatch srcQ countQ queryTable queryTable true
      ∀ out, cover.Read out → base.Read out → query.Read out →
      (∀ i, Outside srcB (2*countB) i → Outside srcQ (2*countQ) i → out i = μ i) →
      Meets lim P pTriples (d+1) ([(dst : ℤ),size]++cover.args++base.args++query.args) out fuel Post) :
    let base := selectorHighOwnerCapRankBatch srcB countB zeroBase baseTable false
    let query := selectorHighOwnerCapRankBatch srcQ countQ queryTable queryTable true
    Meets lim P entry d ([(dst : ℤ),size]++cover.args++base.args++query.args) μ
      (50*(countB+countQ)+fuel+95) Post := by
  intro base query
  have hDst := hWord dst (by simp)
  have hSz := hWord size (by simp)
  have hCS := hWord cover.src (by simp)
  have hCC := hWord cover.count (by simp)
  have hCQ := hWord cover.queryBase (by simp)
  have hCB := hWord cover.baseBase (by simp)
  have hSB := hWord srcB (by simp)
  have hNB := hWord countB (by simp)
  have hZ := hWord zeroBase (by simp)
  have hTB := hWord baseTable (by simp)
  have hSQ := hWord srcQ (by simp)
  have hNQ := hWord countQ (by simp)
  have hTQ := hWord queryTable (by simp)
  apply Meets.of_body he
  unfold selectorHighOwnerCapsThenTriplesBody
  have hCapRun := selectorHighOwnerCapRankStreams_meets (d := d+1) (μ := μ)
    (zeroBase := zeroBase) (baseTable := baseTable) (queryTable := queryTable)
    hCaps hRanks hDepth hSpace hTwo hBFit hQFit hSep
  refine Ends.callToThen hCapRun ?_ ?_ (by omega) (by light_time)
  · rintro _ mid ⟨hBase,hQuery,hKeep⟩
    have hCoverRead : cover.Read mid := by
      intro i hi
      have hCB₀ : Outside srcB (2*countB) (cover.src+2*i) := by unfold Apart Outside at *; omega
      have hCB₁ : Outside srcB (2*countB) (cover.src+2*i+1) := by unfold Apart Outside at *; omega
      have hCQ₀ : Outside srcQ (2*countQ) (cover.src+2*i) := by unfold Apart Outside at *; omega
      have hCQ₁ : Outside srcQ (2*countQ) (cover.src+2*i+1) := by unfold Apart Outside at *; omega
      exact ⟨(hKeep _ hCB₀ hCQ₀).trans (hCover i hi).1,(hKeep _ hCB₁ hCQ₁).trans (hCover i hi).2⟩
    refine Ends.callTo (hTriples mid hCoverRead hBase hQuery hKeep) (fun _ _ h => h) ?_ (by omega) (by light_time)
    light_side [base,query,selectorHighOwnerCapRankBatch,SelectorHighOwnerEventRankBatch.args]
  · light_side [base,query,selectorHighOwnerCapRankBatch,SelectorHighOwnerEventRankBatch.args]

/-- The event sequence of a three-stream invocation has no duplicate
when each native rank stream enumerates distinct semantic records. -/
theorem selectorHighOwnerEventsOfRankBatches_nodup {size : ℕ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (hCover : Function.Injective (fun i : Fin cover.count =>
      (coverQ (cover.qRank i.val),coverB (cover.bRank i.val))))
    (hBase : Function.Injective (fun i : Fin base.count => baseB (base.bRank i.val)))
    (hQuery : Function.Injective (fun i : Fin query.count => queryQ (query.qRank i.val))) :
    (List.ofFn (fun i : Fin (cover.count+base.count+query.count) =>
      selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ i.val)).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  let c := cover.count
  let b := base.count
  let q := query.count
  have hi : i.val < c+b+q := i.isLt
  have hj : j.val < c+b+q := j.isLt
  change selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ i.val =
    selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ j.val at h
  unfold selectorHighOwnerEventsOfRankBatches at h
  change (if i.val < c then _ else if i.val < c+b then _ else _) =
    (if j.val < c then _ else if j.val < c+b then _ else _) at h
  by_cases hci : i.val < c
  · by_cases hcj : j.val < c
    · simp only [if_pos hci,if_pos hcj] at h
      have he := hCover (show
        (coverQ (cover.qRank (⟨i.val,hci⟩ : Fin c).val),coverB (cover.bRank i.val)) =
        (coverQ (cover.qRank (⟨j.val,hcj⟩ : Fin c).val),coverB (cover.bRank j.val)) from Sum.inl.inj h)
      have heV := congrArg Fin.val he
      exact Fin.ext heV
    · simp only [if_pos hci,if_neg hcj] at h
      split at h <;> cases h
  · by_cases hcj : j.val < c
    · simp only [if_neg hci,if_pos hcj] at h
      split at h <;> cases h
    · simp only [if_neg hci,if_neg hcj] at h
      by_cases hbi : i.val < c+b
      · by_cases hbj : j.val < c+b
        · simp only [if_pos hbi,if_pos hbj] at h
          have hEq := hBase (show baseB (base.bRank (⟨i.val-c,by omega⟩ : Fin b).val) =
            baseB (base.bRank (⟨j.val-c,by omega⟩ : Fin b).val) from Sum.inl.inj (Sum.inr.inj h))
          have he := congrArg Fin.val hEq
          apply Fin.ext
          change i.val-c = j.val-c at he
          omega
        · simp only [if_pos hbi,if_neg hbj] at h
          cases h
      · by_cases hbj : j.val < c+b
        · simp only [if_neg hbi,if_pos hbj] at h
          cases h
        · simp only [if_neg hbi,if_neg hbj] at h
          have hEq := hQuery (show queryQ (query.qRank (⟨i.val-(c+b),by omega⟩ : Fin q).val) =
            queryQ (query.qRank (⟨j.val-(c+b),by omega⟩ : Fin q).val) from Sum.inr.inj (Sum.inr.inj h))
          have he := congrArg Fin.val hEq
          apply Fin.ext
          change i.val-(c+b) = j.val-(c+b) at he
          omega

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCoverStream` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Filter the authenticated incidence rank pairs in their existing order.
The read-only gate returns one for an eligible pair and zero otherwise. -/
def selectorHighOwnerCoverStreamBody (pTest : ℕ) : Stmt :=
  .for 4 (v 1) (
    .call pTest [v 4,v 3] 6 ;;
    .ite (v 6 =' k 0) .skip
      (.store (v 2 +' k 2 *' v 5) (M (v 0 +' k 2 *' v 4)) ;;
       .store (v 2 +' k 2 *' v 5 +' k 1) (M (v 0 +' k 2 *' v 4 +' k 1)) ;;
       .set 5 (v 5 +' k 1))) ;;
  .set 0 (v 5)

def selectorHighOwnerCoverFlag (eligible : ℕ → Bool) (i : ℕ) : ℤ :=
  if eligible i then 1 else 0

def selectorHighOwnerCoverPrefix (eligible : ℕ → Bool) :=
  selectorLowLocalSupportCount (selectorHighOwnerCoverFlag eligible)

set_option maxHeartbeats 1000000 in
theorem selectorHighOwnerCoverStream_meets {lim : Limits} {P : Program}
    {d entry pTest src count dst ctx tick : ℕ} {μ : ℕ → ℤ}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool)
    (he : P[entry]? = some (selectorHighOwnerCoverStreamBody pTest))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word)
    (hSrc : src+2*count ≤ lim.space) (hDst : dst+2*count ≤ lim.space)
    (hSep : Apart src (2*count) dst (2*count))
    (hRead : ∀ i < count, μ (src+2*i) = (qRank i : ℤ) ∧ μ (src+2*i+1) = (bRank i : ℤ))
    (hRank : ∀ i < count, (qRank i : ℤ) ≤ lim.word ∧ (bRank i : ℤ) ≤ lim.word)
    (hTest : ∀ i < count, ∀ mem, SameOutside μ mem dst (2*count) →
      Meets lim P pTest (d+1) [i,ctx] mem tick
        (fun ret out => ret = selectorHighOwnerCoverFlag eligible i ∧ out = mem)) :
    let sz := selectorHighOwnerCoverPrefix eligible
    Meets lim P entry d [src,count,dst,ctx] μ ((tick+100)*count+20)
      (fun ret out => ret = (sz count : ℤ) ∧
        (∀ i < count, eligible i = true →
          out (dst+2*sz i) = (qRank i : ℤ) ∧ out (dst+2*sz i+1) = (bRank i : ℤ)) ∧
        SameOutside μ out dst (2*count)) := by
  intro sz
  let args (j : ℕ) (flag : ℤ) : List ℤ := [src,count,dst,ctx,j,sz j,flag]
  let Inv (j : ℕ) (σ : State) :=
    ∃ (flag : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args j flag),mem⟩ ∧
      (∀ i < j, eligible i = true →
        mem (dst+2*sz i) = (qRank i : ℤ) ∧ mem (dst+2*sz i+1) = (bRank i : ℤ)) ∧
      SameOutside μ mem dst (2*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hSz (j : ℕ) : sz j ≤ j := selectorLowLocalSupportCount_le _ j
  have hMono : Monotone sz := selectorLowLocalSupportCount_mono _
  have hStep (j : ℕ) : sz (j+1) = sz j + (eligible j).toNat := by
    cases hj : eligible j <;> simp [sz,selectorHighOwnerCoverPrefix,selectorLowLocalSupportCount,
      selectorHighOwnerCoverFlag,hj]
  apply Meets.of_body he
  unfold selectorHighOwnerCoverStreamBody
  refine Ends.pieceThen (T₁ := (tick+100)*count+10)
    (Ends.for (Q := Inv count) Inv count (tick+90) ?_ ?_ ?_ ?_ hCount ?_) ?_ ?_
  · refine ⟨0,μ,?_,by simp,SameOn.refl⟩
    change (⟨Function.update (frame [↑src,↑count,↑dst,↑ctx]) 4 0,μ⟩ : State) = ⟨frame (args 0 0),μ⟩
    rw [update_frame_setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑src,↑count,↑dst,↑ctx,0] 2).symm
  · intro j σ hj _ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    let source := src+2*j
    let dest := dst+2*sz j
    have hSource : source+1 < lim.space := by dsimp [source]; omega
    have hRankJ := hSz j
    have hRankNext := hSz (j+1)
    have hDest : dest+1 < lim.space := by dsimp [dest]; omega
    have hQ := (hFrame source (by dsimp [source]; unfold Apart Outside at *; omega)).trans (hRead j hj).1
    have hB := (hFrame (source+1) (by dsimp [source]; unfold Apart Outside at *; omega)).trans (hRead j hj).2
    have hqAddr : ((src : ℤ)+2*j).toNat = source := by dsimp [source]; omega
    have hbAddr : ((src : ℤ)+2*j+1).toNat = source+1 := by dsimp [source]; omega
    obtain ⟨hQWord,hBWord⟩ := hRank j hj
    have hTestRun := hTest j hj mem hFrame
    light_call hTestRun using args with ret mid hPost
    obtain ⟨hRet,hMid⟩ := hPost
    subst mid
    have hFlag : 0 ≤ selectorHighOwnerCoverFlag eligible j ∧
        selectorHighOwnerCoverFlag eligible j ≤ 1 := by
      unfold selectorHighOwnerCoverFlag
      split <;> omega
    refine Ends.iteLast ?_ ?_ (by light_side [args,update_frame_setLocal,setLocal,hRet]) (by light_time)
    · intro hFalse
      have hZero : selectorHighOwnerCoverFlag eligible j = 0 := by
        simpa [args,Cond.Holds,Expr.val,Op.eval,setLocal,hRet] using hFalse
      have hNot : eligible j = false := by
        cases hh : eligible j <;> simp_all [selectorHighOwnerCoverFlag]
      have hSame : sz (j+1) = sz j := by simp [hStep,hNot]
      apply Ends.skip
      refine ⟨rfl,ret,mem,?_,?_,hFrame⟩
      · simp [args,hSame,setLocal,update_frame_setLocal]
      · intro i hi hi'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
        · simp [hNot] at hi'
        · exact hWritten i hi hi'
    · intro hTrue
      have hNonzero : selectorHighOwnerCoverFlag eligible j ≠ 0 := by
        simpa [args,Cond.Holds,Expr.val,Op.eval,setLocal,hRet] using hTrue
      have hYes : eligible j = true := by
        cases hh : eligible j <;> simp_all [selectorHighOwnerCoverFlag]
      have hNext : sz (j+1) = sz j+1 := by simp [hStep,hYes]
      have hNextZ : (sz (j+1) : ℤ) = (sz j : ℤ)+1 := by exact_mod_cast hNext
      have hKeep : source+1 ≠ dest := by dsimp [source,dest]; unfold Apart at hSep; omega
      light_store dest (qRank j : ℤ) using args,setLocal, dest,hqAddr,hQ,Nat.cast_add,Nat.cast_mul
      have hB' : Function.update mem dest (qRank j : ℤ) (source+1) = (bRank j : ℤ) :=
        (Function.update_of_ne hKeep ..).trans hB
      light_store (dest+1) (bRank j : ℤ) using args,setLocal,dest,hbAddr,hB',Nat.cast_add,Nat.cast_mul
      refine Ends.setTo (sz (j+1) : ℤ) ?_ (by light_side [args,setLocal,hNextZ]) (by light_time)
      refine ⟨rfl,ret,Function.update (Function.update mem dest (qRank j : ℤ)) (dest+1) (bRank j : ℤ),?_,?_,?_⟩
      · simp [args,setLocal,update_frame_setLocal]
      · intro i hi hi'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
        · change Function.update (Function.update mem dest (qRank i : ℤ)) (dest+1) (bRank i : ℤ) dest = _ ∧
            Function.update (Function.update mem dest (qRank i : ℤ)) (dest+1) (bRank i : ℤ) (dest+1) = _
          exact ⟨by rw [Function.update_of_ne (by omega),Function.update_self],Function.update_self ..⟩
        · have hOld := hWritten i hi hi'
          have hIStep : sz (i+1) = sz i+1 := by simp [hStep,hi']
          have hLE : sz (i+1) ≤ sz j := hMono (by omega)
          exact ⟨by rw [Function.update_of_ne (by dsimp [dest]; omega),
            Function.update_of_ne (by dsimp [dest]; omega)]; exact hOld.1,
            by rw [Function.update_of_ne (by dsimp [dest]; omega),
              Function.update_of_ne (by dsimp [dest]; omega)]; exact hOld.2⟩
      · intro i hi
        exact (Function.update_of_ne (by dsimp [dest]; unfold Outside at hi; omega) ..).trans
          ((Function.update_of_ne (by dsimp [dest]; unfold Outside at hi; omega) ..).trans (hFrame i hi))
  · intro σ _ hInv
    exact hInv
  · intro j σ hj _ hInv
    obtain ⟨flag,mem,rfl,_,_⟩ := hInv
    light_side [args]
  · light_time
  · intro σ hInv
    obtain ⟨flag,mem,rfl,hWritten,hFrame⟩ := hInv
    have hSize := hSz count
    exact Ends.setTo (sz count : ℤ) ⟨rfl,hWritten,hFrame⟩
      (by light_side [args]) (by light_time)
  · light_time

theorem selectorHighOwnerCoverPrefix_step {eligible : ℕ → Bool} {i : ℕ}
    (hi : eligible i = true) :
    selectorHighOwnerCoverPrefix eligible (i+1) = selectorHighOwnerCoverPrefix eligible i+1 := by
  simp [selectorHighOwnerCoverPrefix,selectorLowLocalSupportCount,selectorHighOwnerCoverFlag,hi]

noncomputable def selectorHighOwnerCoverIndex (eligible : ℕ → Bool) (n : ℕ) :
    {i : Fin n // eligible i.val = true} ≃ Fin (selectorHighOwnerCoverPrefix eligible n) := by
  let sz := selectorHighOwnerCoverPrefix eligible
  have hMono : Monotone sz := selectorLowLocalSupportCount_mono _
  let f (i : {i : Fin n // eligible i.val = true}) : Fin (sz n) :=
    ⟨sz i.val.val,by
      have hLE : sz (i.val.val+1) ≤ sz n := hMono (Nat.succ_le_of_lt i.val.isLt)
      have hStep : sz (i.val.val+1) = sz i.val.val+1 := selectorHighOwnerCoverPrefix_step i.property
      rw [hStep] at hLE
      exact Nat.lt_of_succ_le hLE⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j hij
    have hEq : sz i.val.val = sz j.val.val := congrArg Fin.val hij
    apply Subtype.ext
    apply Fin.ext
    apply le_antisymm
    · by_contra! hn
      have hLE : sz (j.val.val+1) ≤ sz i.val.val := hMono (Nat.succ_le_of_lt hn)
      have hStep : sz (j.val.val+1) = sz j.val.val+1 := selectorHighOwnerCoverPrefix_step j.property
      rw [hStep] at hLE
      exact (Nat.ne_of_lt (Nat.lt_of_succ_le hLE)) hEq.symm
    · by_contra! hn
      have hLE : sz (i.val.val+1) ≤ sz j.val.val := hMono (Nat.succ_le_of_lt hn)
      have hStep : sz (i.val.val+1) = sz i.val.val+1 := selectorHighOwnerCoverPrefix_step i.property
      rw [hStep] at hLE
      exact (Nat.ne_of_lt (Nat.lt_of_succ_le hLE)) hEq
  · intro j
    obtain ⟨i,hi,hw,hPos⟩ := selectorLowLocalSupportCount_covers
      (selectorHighOwnerCoverFlag eligible) n j.val j.isLt
    have hTrue : eligible i = true := by cases h : eligible i <;> simp_all [selectorHighOwnerCoverFlag]
    exact ⟨⟨⟨i,hi⟩,hTrue⟩,Fin.ext hPos⟩

noncomputable def selectorHighOwnerFilteredRankBatch (src n queryBase baseBase : ℕ)
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool) : SelectorHighOwnerEventRankBatch :=
  let read (rank : ℕ → ℕ) (i : ℕ) :=
    if hi : i < selectorHighOwnerCoverPrefix eligible n then
      rank ((selectorHighOwnerCoverIndex eligible n).symm ⟨i,hi⟩).val.val
    else 0
  { src, count := selectorHighOwnerCoverPrefix eligible n, queryBase, baseBase,
    qRank := read qRank, bRank := read bRank }

/-- The verified compactor's postcondition is exactly the descriptor
stage's input rank stream, with the accepted rows counted once each. -/
theorem selectorHighOwnerCoverStream_rankBatch {src n queryBase baseBase : ℕ} {mem : ℕ → ℤ}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool)
    (hRows : ∀ i < n, eligible i = true →
      mem (src+2*selectorHighOwnerCoverPrefix eligible i) = (qRank i : ℤ) ∧
      mem (src+2*selectorHighOwnerCoverPrefix eligible i+1) = (bRank i : ℤ)) :
    (selectorHighOwnerFilteredRankBatch src n queryBase baseBase qRank bRank eligible).Read mem := by
  intro j hj
  change j < selectorHighOwnerCoverPrefix eligible n at hj
  let i := (selectorHighOwnerCoverIndex eligible n).symm ⟨j,hj⟩
  have hI : selectorHighOwnerCoverPrefix eligible i.val.val = j := by
    exact congrArg Fin.val ((selectorHighOwnerCoverIndex eligible n).apply_symm_apply ⟨j,hj⟩)
  have h := hRows i.val.val i.val.isLt i.property
  rw [hI] at h
  simpa only [selectorHighOwnerFilteredRankBatch,dif_pos hj,i] using h

/-- Resolve an occurrence index to its two rank words and reuse the
native single-mask quota checker for the keep decision. -/
def selectorHighOwnerCoverMaskGateBody (pLaunch : ℕ) : Stmt :=
  .set 2 (M (v 1) +' k 2 *' v 0) ;;
  .call pLaunch [M (v 2),M (v 2 +' k 1),M (v 1 +' k 1),k 0] 0

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerCoverMaskGate_meets {lim : Limits} {P : Program}
    {d entry pLaunch pQuota pV pR pA pVSite pRSite pASite
      i gateCtx src ctx size qr br qTable bTable maskBits codes remove add : ℕ}
    {μ : ℕ → ℤ}
    (Q B O : Finset (Fin size)) [Decidable (AlignedOwnerMaskEligible Q B O remove add)]
    (he : P[entry]? = some (selectorHighOwnerCoverMaskGateBody pLaunch))
    (hLaunch : P[pLaunch]? = some (selectorHighOwnerLabelLaunchBody pQuota))
    (hQuota : P[pQuota]? = some (selectorHighOwnerMaskQuotaBody pV pR pA))
    (hV : P[pV]? = some (selectorHighOwnerSiteFoldBody pVSite))
    (hR : P[pR]? = some (selectorHighOwnerSiteFoldBody pRSite))
    (hA : P[pA]? = some (selectorHighOwnerSiteFoldBody pASite))
    (hVSite : P[pVSite]? = some selectorHighOwnerMaskViolationBody)
    (hRSite : P[pRSite]? = some selectorHighOwnerMaskRemoveBody)
    (hASite : P[pASite]? = some selectorHighOwnerMaskAddBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hGate : gateCtx+2 ≤ lim.space) (hPair : src+2*i+2 ≤ lim.space)
    (hCtx : ctx+8 ≤ lim.space) (hCodes : codes+1 ≤ lim.space)
    (hQ : qTable+(qr+1)*size ≤ lim.space) (hB : bTable+(br+1)*size ≤ lim.space)
    (hO : maskBits+size ≤ lim.space)
    (hSize : (size : ℤ) ≤ lim.word) (hRWord : (remove : ℤ) ≤ lim.word) (hAWord : (add : ℤ) ≤ lim.word)
    (hQR : (qr : ℤ) ≤ lim.word) (hBR : (br : ℤ) ≤ lim.word)
    (hCtxRead : Seg μ gateCtx [src,ctx])
    (hLaunchRead : Seg μ ctx [size,qTable,bTable,maskBits,codes,remove,add,0])
    (hCodeRead : μ codes = 1)
    (hRankRead : μ (src+2*i) = (qr : ℤ) ∧ μ (src+2*i+1) = (br : ℤ))
    (hColumns : ∀ j : Fin size,
      μ (qTable+qr*size+j.val) = (if j ∈ Q then 1 else 0) ∧
      μ (bTable+br*size+j.val) = (if j ∈ B then 1 else 0) ∧
      μ (maskBits+j.val) = (if j ∈ O then 1 else 0)) :
    Meets lim P entry d [i,gateCtx] μ (3*selectorHighOwnerSiteFoldTime size 12+190)
      (fun ret out => ret = (if AlignedOwnerMaskEligible Q B O remove add then 1 else 0) ∧ out = μ) := by
  let addr := src+2*i
  have h0 : μ gateCtx = (src : ℤ) := hCtxRead 0 (by simp)
  have h1 : μ (gateCtx+1) = (ctx : ℤ) := hCtxRead 1 (by simp)
  have hg : ((gateCtx : ℤ)+1).toNat = gateCtx+1 := by omega
  have ha : ((src : ℤ)+2*i).toNat = src+2*i := by omega
  have ha' : ((src : ℤ)+2*i+1).toNat = src+2*i+1 := by omega
  have hSrc : (src : ℤ) ≤ lim.word := by omega
  have hCtxW : (ctx : ℤ) ≤ lim.word := by omega
  have hi : (i : ℤ) ≤ lim.word := by omega
  have hFitA : addr+1 < lim.space := by dsimp [addr]; omega
  have hAddrEq : (addr : ℤ) = (src : ℤ)+2*i := by push_cast [addr]; rfl
  have hGateData (j : ℕ) (hj : j < 8) := hLaunchRead j hj
  have hNativeQuota := selectorHighOwnerMaskQuota_candidate_meets (d := d+2)
    (q := qTable+qr*size) (b := bTable+br*size) (code := 1) (sentinel := 0) (remove := remove) (add := add) (μ := μ)
    Q B O hQuota hV hR hA hVSite hRSite hASite (by omega)
    (by simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hQ)
    (by simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB)
    hO hSpace (by omega) (by omega) (by omega) hColumns
  have hNativeLaunch := selectorHighOwnerLabelLaunch_meets (d := d+1) (ordinal := 0)
    hLaunch (by omega) hSpace hSmall hCtx hQ hB (by simpa using hO) (by simpa using hCodes)
    hSize hRWord hAWord (by omega : (1 : ℤ) ≤ lim.word) (by omega : (0 : ℤ) ≤ lim.word)
    (hGateData 0 (by decide)) (hGateData 1 (by decide)) (hGateData 2 (by decide))
    (hGateData 3 (by decide)) (hGateData 4 (by decide)) (hGateData 5 (by decide))
    (hGateData 6 (by decide)) (hGateData 7 (by decide)) (by simpa using hCodeRead)
    (by simpa using hNativeQuota)
  apply Meets.of_body he
  unfold selectorHighOwnerCoverMaskGateBody
  light_set (addr : ℤ) using h0,hAddrEq
  refine Ends.callTo hNativeLaunch (fun _ _ h => h) ?_ (by omega) (by light_time)
  light_side [h1,hg,ha,ha',hRankRead.1,hRankRead.2,addr,Nat.cast_add,Nat.cast_mul]

/-- The physically compacted rank stream enumerates exactly the
eligible incidence pairs. The index equivalence supplies both directions. -/
theorem selectorHighOwnerCoverRankBatch_exact {size src n queryBase baseBase remove add : ℕ}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool)
    (query base : ℕ → SelectorHighOwnerLabelWord size) (mask : Finset (Fin size))
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (hInput : ∀ p, p ∈ incidences ↔ ∃ i : Fin n, (query (qRank i.val),base (bRank i.val)) = p)
    (hEligible : ∀ i : Fin n, eligible i.val = true ↔
      AlignedOwnerMaskEligible (alignedBasePrivateSites (query (qRank i.val)))
        (alignedBasePrivateSites (base (bRank i.val))) mask remove add)
    (p : SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size) :
    let batch := selectorHighOwnerFilteredRankBatch src n queryBase baseBase qRank bRank eligible
    (∃ i : Fin batch.count, (query (batch.qRank i.val),base (batch.bRank i.val)) = p) ↔
      p ∈ incidences ∧ AlignedOwnerMaskEligible (alignedBasePrivateSites p.1)
        (alignedBasePrivateSites p.2) mask remove add := by
  intro batch
  constructor
  · rintro ⟨i,hi⟩
    let j := (selectorHighOwnerCoverIndex eligible n).symm i
    have hi' : i.val < selectorHighOwnerCoverPrefix eligible n := i.isLt
    have hiEq : (⟨i.val,hi'⟩ : Fin (selectorHighOwnerCoverPrefix eligible n)) = i := Fin.ext rfl
    have hp : (query (qRank j.val.val),base (bRank j.val.val)) = p := by
      simpa only [batch,selectorHighOwnerFilteredRankBatch,dif_pos hi',j,hiEq] using hi
    refine ⟨(hInput p).mpr ⟨j.val,hp⟩,?_⟩
    rw [← hp]
    exact (hEligible j.val).mp j.property
  · rintro ⟨hp,he⟩
    obtain ⟨j,hPair⟩ := (hInput p).mp hp
    have hj : eligible j.val = true :=
      (hEligible j).mpr (by rw [← hPair] at he; exact he)
    let i := selectorHighOwnerCoverIndex eligible n ⟨j,hj⟩
    have hi : i.val < selectorHighOwnerCoverPrefix eligible n := i.isLt
    refine ⟨i,?_⟩
    simpa only [batch,selectorHighOwnerFilteredRankBatch,dif_pos hi,i,Fin.eta,
      Equiv.symm_apply_apply] using hPair

open scoped Classical in
/-- Stitch the semantic cover, base-cap and query-cap certificates
into the exact finite event set used by the conditioned sampler. -/
theorem selectorHighOwnerEventsOfRankBatches_exact {size remove add : ℕ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (mask : Finset (Fin size))
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (bases queries : Finset (SelectorHighOwnerLabelWord size))
    (hCover : ∀ p, (∃ i : Fin cover.count,
      (coverQ (cover.qRank i.val),coverB (cover.bRank i.val)) = p) ↔
        p ∈ incidences ∧ AlignedOwnerMaskEligible (alignedBasePrivateSites p.1)
          (alignedBasePrivateSites p.2) mask remove add)
    (hBase : ∀ b, (∃ i : Fin base.count, baseB (base.bRank i.val) = b) ↔ b ∈ bases)
    (hQuery : ∀ q, (∃ i : Fin query.count, queryQ (query.qRank i.val) = q) ↔ q ∈ queries) :
    (List.ofFn (fun i : Fin (cover.count+base.count+query.count) =>
      selectorHighOwnerEventsOfRankBatches cover base query coverQ coverB baseB queryQ i.val)).toFinset =
      selectorHighOwnerLabelSampleEvents incidences bases queries mask remove add := by
  letI : DecidablePred (fun p : SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size =>
      AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask remove add) :=
    fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  ext e
  simp only [List.mem_toFinset,List.mem_ofFn,selectorHighOwnerLabelSampleEvents]
  rcases e with p | (b | q)
  · rw [Finset.inl_mem_disjSum,Finset.mem_filter,← hCover]
    constructor
    · rintro ⟨i,hi⟩
      unfold selectorHighOwnerEventsOfRankBatches at hi
      by_cases h : i.val < cover.count
      · rw [if_pos h] at hi
        exact ⟨⟨i.val,h⟩,Sum.inl.inj hi⟩
      · rw [if_neg h] at hi
        split at hi <;> cases hi
    · rintro ⟨i,hi⟩
      let j : Fin (cover.count+base.count+query.count) := ⟨i.val,by have := i.isLt; omega⟩
      exact ⟨j,by simpa only [selectorHighOwnerEventsOfRankBatches,j,if_pos i.isLt,Sum.inl.injEq] using hi⟩
  · rw [Finset.inr_mem_disjSum,Finset.inl_mem_disjSum,← hBase]
    constructor
    · rintro ⟨i,hi⟩
      unfold selectorHighOwnerEventsOfRankBatches at hi
      by_cases hc : i.val < cover.count
      · rw [if_pos hc] at hi
        cases hi
      · rw [if_neg hc] at hi
        by_cases hb : i.val < cover.count+base.count
        · rw [if_pos hb] at hi
          exact ⟨⟨i.val-cover.count,by omega⟩,Sum.inl.inj (Sum.inr.inj hi)⟩
        · rw [if_neg hb] at hi
          cases hi
    · rintro ⟨i,hi⟩
      let j : Fin (cover.count+base.count+query.count) := ⟨cover.count+i.val,by have := i.isLt; omega⟩
      have hc : ¬ j.val < cover.count := by dsimp [j]; omega
      have hb : j.val < cover.count+base.count := by dsimp [j]; have := i.isLt; omega
      have hIndex : j.val-cover.count = i.val := by dsimp [j]; omega
      exact ⟨j,by simp only [selectorHighOwnerEventsOfRankBatches,if_neg hc,if_pos hb,
        hIndex,Sum.inr.injEq,Sum.inl.injEq,hi]⟩
  · rw [Finset.inr_mem_disjSum,Finset.inr_mem_disjSum,← hQuery]
    constructor
    · rintro ⟨i,hi⟩
      unfold selectorHighOwnerEventsOfRankBatches at hi
      by_cases hc : i.val < cover.count
      · rw [if_pos hc] at hi
        cases hi
      · rw [if_neg hc] at hi
        by_cases hb : i.val < cover.count+base.count
        · rw [if_pos hb] at hi
          cases hi
        · rw [if_neg hb] at hi
          have hb' := i.isLt
          exact ⟨⟨i.val-(cover.count+base.count),by omega⟩,Sum.inr.inj (Sum.inr.inj hi)⟩
    · rintro ⟨i,hi⟩
      let j : Fin (cover.count+base.count+query.count) :=
        ⟨cover.count+base.count+i.val,by have := i.isLt; omega⟩
      have hc : ¬ j.val < cover.count := by dsimp [j]; omega
      have hb : ¬ j.val < cover.count+base.count := by dsimp [j]; omega
      have hIndex : j.val-(cover.count+base.count) = i.val := by dsimp [j]; omega
      exact ⟨j,by simp only [selectorHighOwnerEventsOfRankBatches,if_neg hc,if_neg hb,
        hIndex,Sum.inr.injEq,hi]⟩

private theorem selectorHighOwnerCover_preserveSeg {μ mem : ℕ → ℤ} {dst n ptr : ℕ}
    {words : List ℤ} (hKeep : SameOutside μ mem dst n) (hSeg : Seg μ ptr words)
    (hApart : Apart ptr words.length dst n) : Seg mem ptr words := by
  apply hSeg.congr
  intro j hj
  exact hKeep _ (by unfold Apart Outside at *; omega)

set_option maxHeartbeats 1000000 in
/-- Run the native mask quota gate on every incidence pair and feed the
resulting compacted rank stream into the descriptor ABI. -/
theorem selectorHighOwnerCoverStream_native_meets {lim : Limits} {P : Program}
    {d entry pTest pLaunch pQuota pV pR pA pVSite pRSite pASite
      src n dst gateCtx ctx size qTable bTable maskBits codes remove add wordQ wordB : ℕ}
    {μ : ℕ → ℤ}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool)
    (query base : ℕ → SelectorHighOwnerLabelWord size) (mask : Finset (Fin size))
    (he : P[entry]? = some (selectorHighOwnerCoverStreamBody pTest))
    (hTest : P[pTest]? = some (selectorHighOwnerCoverMaskGateBody pLaunch))
    (hLaunch : P[pLaunch]? = some (selectorHighOwnerLabelLaunchBody pQuota))
    (hQuota : P[pQuota]? = some (selectorHighOwnerMaskQuotaBody pV pR pA))
    (hV : P[pV]? = some (selectorHighOwnerSiteFoldBody pVSite))
    (hR : P[pR]? = some (selectorHighOwnerSiteFoldBody pRSite))
    (hA : P[pA]? = some (selectorHighOwnerSiteFoldBody pASite))
    (hVSite : P[pVSite]? = some selectorHighOwnerMaskViolationBody)
    (hRSite : P[pRSite]? = some selectorHighOwnerMaskRemoveBody)
    (hASite : P[pASite]? = some selectorHighOwnerMaskAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hSrc : src+2*n ≤ lim.space) (hDst : dst+2*n ≤ lim.space)
    (hGate : gateCtx+2 ≤ lim.space) (hCtx : ctx+8 ≤ lim.space) (hCodes : codes+1 ≤ lim.space)
    (hO : maskBits+size ≤ lim.space)
    (hSize : (size : ℤ) ≤ lim.word) (hRWord : (remove : ℤ) ≤ lim.word) (hAWord : (add : ℤ) ≤ lim.word)
    (hSrcSep : Apart src (2*n) dst (2*n)) (hGateSep : Apart gateCtx 2 dst (2*n))
    (hCtxSep : Apart ctx 8 dst (2*n)) (hCodeSep : Apart codes 1 dst (2*n))
    (hOSep : Apart maskBits size dst (2*n))
    (hCtxRead : Seg μ gateCtx [src,ctx])
    (hLaunchRead : Seg μ ctx [size,qTable,bTable,maskBits,codes,remove,add,0])
    (hCodeRead : μ codes = 1)
    (hRead : ∀ i < n, μ (src+2*i) = (qRank i : ℤ) ∧ μ (src+2*i+1) = (bRank i : ℤ))
    (hRank : ∀ i < n, (qRank i : ℤ) ≤ lim.word ∧ (bRank i : ℤ) ≤ lim.word)
    (hFit : ∀ i < n, qTable+(qRank i+1)*size ≤ lim.space ∧ bTable+(bRank i+1)*size ≤ lim.space)
    (hSep : ∀ i < n,
      Apart (qTable+qRank i*size) size dst (2*n) ∧ Apart (bTable+bRank i*size) size dst (2*n))
    (hColumns : ∀ i < n, ∀ j : Fin size,
      μ (qTable+qRank i*size+j.val) = (if j ∈ alignedBasePrivateSites (query (qRank i)) then 1 else 0) ∧
      μ (bTable+bRank i*size+j.val) = (if j ∈ alignedBasePrivateSites (base (bRank i)) then 1 else 0) ∧
      μ (maskBits+j.val) = (if j ∈ mask then 1 else 0))
    (hEligible : ∀ i < n, eligible i = true ↔
      AlignedOwnerMaskEligible (alignedBasePrivateSites (query (qRank i)))
        (alignedBasePrivateSites (base (bRank i))) mask remove add) :
    let tick := 3*selectorHighOwnerSiteFoldTime size 12+190
    let batch := selectorHighOwnerFilteredRankBatch dst n wordQ wordB qRank bRank eligible
    Meets lim P entry d [src,n,dst,gateCtx] μ ((tick+100)*n+20)
      (fun ret out => ret = (batch.count : ℤ) ∧ batch.Read out ∧ SameOutside μ out dst (2*n)) := by
  classical
  intro tick batch
  have hTestReady (i : ℕ) (hi : i < n) (mem : ℕ → ℤ) (hKeep : SameOutside μ mem dst (2*n)) :
      Meets lim P pTest (d+1) [i,gateCtx] mem tick
        (fun ret out => ret = selectorHighOwnerCoverFlag eligible i ∧ out = mem) := by
    have hRankRead : mem (src+2*i) = (qRank i : ℤ) ∧ mem (src+2*i+1) = (bRank i : ℤ) := by
      exact ⟨(hKeep _ (by unfold Apart Outside at *; omega)).trans (hRead i hi).1,
        (hKeep _ (by unfold Apart Outside at *; omega)).trans (hRead i hi).2⟩
    have hColumns' (j : Fin size) :
        mem (qTable+qRank i*size+j.val) = (if j ∈ alignedBasePrivateSites (query (qRank i)) then 1 else 0) ∧
        mem (bTable+bRank i*size+j.val) = (if j ∈ alignedBasePrivateSites (base (bRank i)) then 1 else 0) ∧
        mem (maskBits+j.val) = (if j ∈ mask then 1 else 0) := by
      obtain ⟨hq,hb⟩ := hSep i hi
      have hj := j.isLt
      exact ⟨(hKeep _ (by unfold Apart Outside at *; omega)).trans (hColumns i hi j).1,
        (hKeep _ (by unfold Apart Outside at *; omega)).trans (hColumns i hi j).2.1,
        (hKeep _ (by unfold Apart Outside at *; omega)).trans (hColumns i hi j).2.2⟩
    have hCtxRead' := selectorHighOwnerCover_preserveSeg hKeep hCtxRead (by simpa using hGateSep)
    have hLaunchRead' := selectorHighOwnerCover_preserveSeg hKeep hLaunchRead (by simpa using hCtxSep)
    have hCodeRead' := (hKeep codes (by unfold Apart Outside at *; omega)).trans hCodeRead
    have hRun := selectorHighOwnerCoverMaskGate_meets
      (d := d+1) (remove := remove) (add := add) (alignedBasePrivateSites (query (qRank i)))
      (alignedBasePrivateSites (base (bRank i))) mask hTest hLaunch hQuota hV hR hA hVSite hRSite
      hASite (by omega) hSpace hSmall hGate (by omega) hCtx hCodes (hFit i hi).1 (hFit i hi).2
      hO hSize hRWord hAWord (hRank i hi).1 (hRank i hi).2 hCtxRead' hLaunchRead' hCodeRead'
      hRankRead hColumns'
    apply hRun.mono le_rfl
    rintro _ _ ⟨hr,hm⟩
    exact ⟨hr.trans (by simp [selectorHighOwnerCoverFlag,hEligible i hi]),hm⟩
  have hRun := selectorHighOwnerCoverStream_meets qRank bRank eligible he (by omega) hSpace (by omega)
    (by omega) hSrc hDst hSrcSep hRead hRank hTestReady
  apply hRun.mono le_rfl
  rintro _ out ⟨hCount,hRows,hKeep⟩
  exact ⟨hCount,selectorHighOwnerCoverStream_rankBatch qRank bRank eligible hRows,hKeep⟩

/-- Pass the runtime cover count directly to the verified event-input
producer. Local three is filled by the compactor before the second call. -/
def selectorHighOwnerCoverThenTriplesBody (pCover pTriples : ℕ) : Stmt :=
  .call pCover [v 14,v 15,v 2,v 16] 3 ;;
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerCoverThenTriples_meets {lim : Limits} {P : Program}
    {d entry pCover pTriples src n coverSrc gateCtx dst size wordQ wordB coverFuel tripleFuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool)
    (base query : SelectorHighOwnerEventRankBatch)
    (he : P[entry]? = some (selectorHighOwnerCoverThenTriplesBody pCover pTriples))
    (hDepth : d < lim.depth)
    (hWord : ∀ z ∈ ([dst,size,wordQ,wordB,base.src,base.count,base.queryBase,base.baseBase,
      query.src,query.count,query.queryBase,query.baseBase,src,n,coverSrc,gateCtx] : List ℕ), (z : ℤ) ≤ lim.word)
    (hCover : let cover := selectorHighOwnerFilteredRankBatch coverSrc n wordQ wordB qRank bRank eligible
      Meets lim P pCover (d+1) [src,n,coverSrc,gateCtx] μ coverFuel
        (fun ret out => ret = (cover.count : ℤ) ∧ cover.Read out ∧ SameOutside μ out coverSrc (2*n)))
    (hTriples : let cover := selectorHighOwnerFilteredRankBatch coverSrc n wordQ wordB qRank bRank eligible
      ∀ out, cover.Read out → SameOutside μ out coverSrc (2*n) →
      Meets lim P pTriples (d+1) ([(dst : ℤ),size]++cover.args++base.args++query.args)
        out tripleFuel Post) :
    Meets lim P entry d ([(dst : ℤ),size,coverSrc,0,wordQ,wordB]++base.args++query.args++
      [(src : ℤ),n,gateCtx]) μ (coverFuel+tripleFuel+35) Post := by
  let cover := selectorHighOwnerFilteredRankBatch coverSrc n wordQ wordB qRank bRank eligible
  have hCount : (cover.count : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowLocalSupportCount_le (selectorHighOwnerCoverFlag eligible) n)).trans
      (hWord n (by simp))
  have hDst := hWord dst (by simp)
  have hSz := hWord size (by simp)
  have hC := hWord coverSrc (by simp)
  have hCQ := hWord wordQ (by simp)
  have hCB := hWord wordB (by simp)
  have hBS := hWord base.src (by simp)
  have hBC := hWord base.count (by simp)
  have hBQ := hWord base.queryBase (by simp)
  have hBB := hWord base.baseBase (by simp)
  have hQS := hWord query.src (by simp)
  have hQC := hWord query.count (by simp)
  have hQQ := hWord query.queryBase (by simp)
  have hQB := hWord query.baseBase (by simp)
  have hSrc := hWord src (by simp)
  have hN := hWord n (by simp)
  have hCtx := hWord gateCtx (by simp)
  apply Meets.of_body he
  unfold selectorHighOwnerCoverThenTriplesBody
  refine Ends.callToThen hCover ?_ (by light_side [SelectorHighOwnerEventRankBatch.args]) hDepth (by light_time)
  rintro _ out ⟨rfl,hRead,hFrame⟩
  refine Ends.callTo (hTriples out hRead hFrame) (fun _ _ h => h) ?_ hDepth (by light_time)
  light_side [cover,selectorHighOwnerFilteredRankBatch,SelectorHighOwnerEventRankBatch.args]

def selectorHighOwnerCSRRankPair {rows groups : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : ℕ) : ℕ × ℕ :=
  if hi : i < (ownerRouteIncidences route).length then
    let pair := (ownerRouteIncidenceVector route).get ⟨i,hi⟩
    (pair.1.val,pair.2.val)
  else (0,0)

/-- The canonical CSR emitter produces the actual unfiltered input
read by the native cover-mask compactor. -/
theorem selectorHighOwnerCoverCSRInput_meets {lim : Limits} {P : Program}
    {d entry pBucket pRow rows groups ptr ids ctx dst : ℕ} {μ : ℕ → ℤ}
    (route : Fin rows → Finset (Fin groups))
    (hEntry : P[entry]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pRow))
    (hCode : P[pRow]? = some selectorEmitIncidenceRowBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hPtr : ∀ j ≤ rows, μ (ptr+j) = (selectorIncidenceCSRStart route j : ℤ))
    (hInput : ∀ (r : Fin rows) (j : Fin (route r).card),
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      μ (ids+selectorIncidenceCSRStart route r.val+j.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word)
    (hCtxDst : μ ctx = (dst : ℤ)) (hCtxIds : μ (ctx+1) = (ids : ℤ))
    (hPtrSpace : ptr+rows+1 ≤ lim.space) (hIdsSpace : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxSpace : ctx+2 ≤ lim.space) (hDstSpace : dst+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrSep : Apart dst (2*(ownerRouteIncidences route).length) ptr (rows+1))
    (hIdsSep : Apart dst (2*(ownerRouteIncidences route).length) ids (ownerRouteIncidences route).length)
    (hCtxSep : Apart dst (2*(ownerRouteIncidences route).length) ctx 2) :
    let n := (ownerRouteIncidences route).length
    Meets lim P entry d [rows,ptr,ids,ctx] μ (60*n+150*rows+10) (fun _ out =>
      (∀ i < n, out (dst+2*i) = ((selectorHighOwnerCSRRankPair route i).1 : ℤ) ∧
        out (dst+2*i+1) = ((selectorHighOwnerCSRRankPair route i).2 : ℤ)) ∧
      SameOutside μ out dst (2*n)) := by
  intro n
  have h := selectorEmitCanonicalIncidences_meets route hEntry hBucket hCode hSpace hTwo hDepth
    hPtr hInput hCtxDst hCtxIds hPtrSpace hIdsSpace hCtxSpace hDstSpace hPtrSep hIdsSep hCtxSep
  apply h.mono le_rfl
  rintro _ out ⟨hRows,hFrame⟩
  refine ⟨?_,hFrame⟩
  intro i hi
  have hi' : i < (ownerRouteIncidences route).length := hi
  simpa only [selectorHighOwnerCSRRankPair,dif_pos hi'] using hRows ⟨i,hi'⟩

/-- Every and only the semantic incidences specified by the canonical routes
are present in their emitted rank-pair stream. -/
theorem selectorHighOwnerCoverCSRInput_exact {rows groups size : ℕ}
    (route : Fin rows → Finset (Fin groups))
    (query base : ℕ → SelectorHighOwnerLabelWord size)
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (hRoute : ∀ p, p ∈ incidences ↔ ∃ r : Fin rows, ∃ g ∈ route r, (query r.val,base g.val) = p)
    (p : SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size) :
    p ∈ incidences ↔ ∃ i : Fin (ownerRouteIncidences route).length,
      (query (selectorHighOwnerCSRRankPair route i.val).1,base (selectorHighOwnerCSRRankPair route i.val).2) = p := by
  rw [hRoute p]
  constructor
  · rintro ⟨r,g,hg,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ownerRouteIncidences_mem route r g).mpr hg)
    have hNative : (ownerRouteIncidenceVector route).get i = (r,g) := hi
    exact ⟨i,by simp [selectorHighOwnerCSRRankPair,i.isLt,hNative]⟩
  · rintro ⟨i,hi⟩
    let pair := (ownerRouteIncidenceVector route).get i
    have hMem : pair ∈ ownerRouteIncidences route :=
      List.mem_iff_get.mpr ⟨i,rfl⟩
    have hRouteMem : pair.2 ∈ route pair.1 :=
      (ownerRouteIncidences_mem route pair.1 pair.2).mp hMem
    exact ⟨pair.1,pair.2,hRouteMem,by simpa [selectorHighOwnerCSRRankPair,i.isLt,pair] using hi⟩

/-- The cover filter reads the occurrence count from the final CSR
pointer. This keeps its loop bound tied to the actual emitter input. -/
def selectorHighOwnerCoverCSRThenFilterBody (pEmit pFilter : ℕ) : Stmt :=
  .call pEmit [v 0,v 1,v 2,v 3] 7 ;;
  .call pFilter [v 4,M (v 1 +' v 0),v 5,v 6] 0

theorem selectorHighOwnerCoverCSRThenFilter_meets {lim : Limits} {P : Program}
    {d entry pEmit pFilter rows groups ptr ids csrCtx src dst gateCtx emitFuel filterFuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (route : Fin rows → Finset (Fin groups))
    (he : P[entry]? = some (selectorHighOwnerCoverCSRThenFilterBody pEmit pFilter))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPtr : ptr+rows+1 ≤ lim.space)
    (hPtrRead : μ (ptr+rows) = ((ownerRouteIncidences route).length : ℤ))
    (hPtrSep : Apart ptr (rows+1) src (2*(ownerRouteIncidences route).length))
    (hWord : ∀ z ∈ ([rows,ptr,ids,csrCtx,src,dst,gateCtx,(ownerRouteIncidences route).length] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hEmit : let n := (ownerRouteIncidences route).length
      Meets lim P pEmit (d+1) [rows,ptr,ids,csrCtx] μ emitFuel (fun _ out =>
        (∀ i < n, out (src+2*i) = ((selectorHighOwnerCSRRankPair route i).1 : ℤ) ∧
          out (src+2*i+1) = ((selectorHighOwnerCSRRankPair route i).2 : ℤ)) ∧
        SameOutside μ out src (2*n)))
    (hFilter : let n := (ownerRouteIncidences route).length
      ∀ out, (∀ i < n, out (src+2*i) = ((selectorHighOwnerCSRRankPair route i).1 : ℤ) ∧
          out (src+2*i+1) = ((selectorHighOwnerCSRRankPair route i).2 : ℤ)) →
      SameOutside μ out src (2*n) →
      Meets lim P pFilter (d+1) [src,n,dst,gateCtx] out filterFuel Post) :
    Meets lim P entry d [rows,ptr,ids,csrCtx,src,dst,gateCtx] μ (emitFuel+filterFuel+30) Post := by
  have hRows := hWord rows (by simp)
  have hPtrW := hWord ptr (by simp)
  have hIds := hWord ids (by simp)
  have hCtx := hWord csrCtx (by simp)
  have hSrc := hWord src (by simp)
  have hDst := hWord dst (by simp)
  have hGate := hWord gateCtx (by simp)
  have hN := hWord (ownerRouteIncidences route).length (by simp)
  apply Meets.of_body he
  unfold selectorHighOwnerCoverCSRThenFilterBody
  refine Ends.callToThen hEmit ?_ (by light_side) hDepth (by light_time)
  rintro _ out ⟨hRowsOut,hKeep⟩
  have hCount := (hKeep (ptr+rows) (by unfold Apart Outside at *; omega)).trans hPtrRead
  have hAt : ((ptr : ℤ)+rows).toNat = ptr+rows := by omega
  exact Ends.callTo (hFilter out hRowsOut hKeep) (fun _ _ h => h)
    (by light_side [hAt,hCount]) hDepth (by light_time)

theorem selectorHighOwnerCoverCSRInput_injective {rows groups size : ℕ}
    (route : Fin rows → Finset (Fin groups))
    (query base : ℕ → SelectorHighOwnerLabelWord size)
    (hQuery : Function.Injective (fun i : Fin rows => query i.val))
    (hBase : Function.Injective (fun i : Fin groups => base i.val)) :
    Function.Injective (fun i : Fin (ownerRouteIncidences route).length =>
      (query (selectorHighOwnerCSRRankPair route i.val).1,base (selectorHighOwnerCSRRankPair route i.val).2)) := by
  intro i j h
  let vi := (ownerRouteIncidenceVector route).get i
  let vj := (ownerRouteIncidenceVector route).get j
  have hEq : (query vi.1.val,base vi.2.val) = (query vj.1.val,base vj.2.val) := by
    simpa only [selectorHighOwnerCSRRankPair,dif_pos i.isLt,dif_pos j.isLt,vi,vj] using h
  have hRanks : vi = vj := Prod.ext (hQuery (congrArg Prod.fst hEq)) (hBase (congrArg Prod.snd hEq))
  apply Fin.ext
  exact (ownerRouteIncidences_nodup route).getElem_inj_iff.mp hRanks

theorem selectorHighOwnerFilteredRankBatch_injective {size src n queryBase baseBase : ℕ}
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool) (query base : ℕ → SelectorHighOwnerLabelWord size)
    (hInj : Function.Injective (fun i : Fin n => (query (qRank i.val),base (bRank i.val)))) :
    let batch := selectorHighOwnerFilteredRankBatch src n queryBase baseBase qRank bRank eligible
    Function.Injective (fun i : Fin batch.count => (query (batch.qRank i.val),base (batch.bRank i.val))) := by
  intro batch i j h
  let E := selectorHighOwnerCoverIndex eligible n
  have hi : i.val < selectorHighOwnerCoverPrefix eligible n := i.isLt
  have hj : j.val < selectorHighOwnerCoverPrefix eligible n := j.isLt
  have hiEq : (⟨i.val,hi⟩ : Fin (selectorHighOwnerCoverPrefix eligible n)) = i := Fin.ext rfl
  have hjEq : (⟨j.val,hj⟩ : Fin (selectorHighOwnerCoverPrefix eligible n)) = j := Fin.ext rfl
  apply E.symm.injective
  apply Subtype.ext
  apply hInj
  simpa only [batch,selectorHighOwnerFilteredRankBatch,dif_pos hi,dif_pos hj,hiEq,hjEq,E] using h

/-- Native cost of CSR emission followed by the cover quota filter. -/
theorem selectorHighOwnerCoverCSRThenFilter_time (rows occurrences size : ℕ) :
    (60*occurrences+150*rows+10)+((3*selectorHighOwnerSiteFoldTime size 12+190+100)*occurrences+20)+30 =
      (171*size+440)*occurrences+150*rows+60 := by
  unfold selectorHighOwnerSiteFoldTime
  ring

end APSPResearch

end

/-! ### merged from `OracleLightHighOwnerScatterLayout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The native CSR stream lists each routed request/owner pair exactly once. -/
noncomputable def ownerRouteIncidencePairEquiv {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    Fin (ownerRouteIncidences route).length ≃ Σ q : Fin rows, ↥(route q) := by
  let erase : (Σ q : Fin rows, ↥(route q)) → Fin rows × Fin groups :=
    fun x => (x.1, x.2.val)
  have erase_inj : Function.Injective erase := by
    rintro ⟨q,g⟩ ⟨q',g'⟩ h
    have eq : q = q' := congrArg Prod.fst h
    subst q'
    have eqg : g = g' := Subtype.ext (congrArg Prod.snd h)
    subst g'
    rfl
  let lift : Fin (ownerRouteIncidences route).length → Σ q : Fin rows, ↥(route q) :=
    fun i =>
      let p := (ownerRouteIncidences route).get i
      ⟨p.1, ⟨p.2, (ownerRouteIncidences_mem route _ _).mp
        (List.mem_iff_get.mpr ⟨i, rfl⟩)⟩⟩
  have get_eq (i : Fin (ownerRouteIncidences route).length) :
      erase (lift i) = (ownerRouteIncidences route).get i := by
    rfl
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro i j h
    have he := congrArg erase h
    rw [get_eq, get_eq] at he
    exact (ownerRouteIncidences_nodup route).get_inj_iff.mp he
  · rintro ⟨q,g⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((ownerRouteIncidences_mem route q g).mpr g.property)
    exact ⟨i, erase_inj (get_eq i |>.trans hi)⟩

/-- Scatter to a shared run cell partitions by the original requests in the
CSR stream before summing over their routed groups. -/
theorem selectorHighScatter_sum_ownerCSR {w total rows groups : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin rows → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (targetOf : Fin rows → ℤ) (rowValue : (q : Fin rows) → ↥(route q) → ℤ)
    (hTarget : ∀ r, r.target = targetOf ((ownerRouteIncidencePairEquiv route) (scheduled r)).1)
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (z : ℤ) :
    (∑ j ∈ Finset.range total, (jobs j).contribution z) =
      ∑ q : {q : Fin rows // targetOf q = z}, ∑ g : ↥(route q.val), rowValue q.val g := by
  classical
  let e := scheduled.trans (ownerRouteIncidencePairEquiv route)
  let f : {r : SelectorScheduledRow (total := total) jobs // r.target = z} ≃
      {x : (Σ q : Fin rows, ↥(route q)) // targetOf x.1 = z} :=
    Equiv.subtypeEquiv e (fun r => by rw [hTarget r]; rfl)
  let g : {x : (Σ q : Fin rows, ↥(route q)) // targetOf x.1 = z} ≃
      Σ q : {q : Fin rows // targetOf q = z}, ↥(route q.val) :=
    { toFun := fun ⟨⟨q,r⟩,hq⟩ => ⟨⟨q,hq⟩,r⟩
      invFun := fun ⟨⟨q,hq⟩,r⟩ => ⟨⟨q,r⟩,hq⟩
      left_inv := by rintro ⟨⟨q,r⟩,hq⟩; rfl
      right_inv := by rintro ⟨⟨q,hq⟩,r⟩; rfl }
  rw [selectorHighScatter_sum]
  calc
    _ = ∑ x : Σ q : {q : Fin rows // targetOf q = z}, ↥(route q.val), rowValue x.1.val x.2 :=
      Fintype.sum_equiv (f.trans g) _ _ (fun r => hValue r.val)
    _ = _ := Fintype.sum_sigma _

/-- The original shifts remain distinct in the CSR but share their signed-run
target. Reindexing the target fiber recovers exactly both shift sums. -/
theorem selectorHighScatter_sum_shiftPairs {w total rows groups left right : ℕ}
    {Run : Type*}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin rows → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (requests : Fin rows ≃ Run × (Fin left × Fin right))
    (target : Run → ℤ) (hInject : Function.Injective target)
    (rowValue : (q : Fin rows) → ↥(route q) → ℤ)
    (hTarget : ∀ r, r.target =
      target (requests ((ownerRouteIncidencePairEquiv route) (scheduled r)).1).1)
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (run : Run) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (target run)) =
      ∑ i : Fin left, ∑ j : Fin right,
        ∑ g : ↥(route (requests.symm (run, i, j))), rowValue (requests.symm (run, i, j)) g := by
  classical
  rw [selectorHighScatter_sum_ownerCSR jobs route scheduled (fun q => target (requests q).1)
    rowValue hTarget hValue]
  let e : {q : Fin rows // target (requests q).1 = target run} ≃ Fin left × Fin right :=
    { toFun := fun q => (requests q.val).2
      invFun := fun p => ⟨requests.symm (run, p), by simp⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply requests.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (hInject q.property).symm rfl
      right_inv := by intro p; simp }
  calc
    _ = ∑ p : Fin left × Fin right,
        ∑ g : ↥(route (requests.symm (run, p))), rowValue (requests.symm (run, p)) g := by
      exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

theorem ownerRouteIncidencePairEquiv_record {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (i : Fin (ownerRouteIncidences route).length) :
    selectorHighOwnerCSRRankPair route i =
      (((ownerRouteIncidencePairEquiv route) i).1.val,
        ((ownerRouteIncidencePairEquiv route) i).2.val.val) := by
  simp only [selectorHighOwnerCSRRankPair, dif_pos i.isLt]
  rfl

/-- The high scatter uses the same singleton-shift slab addresses as the
count loop, while retaining the original shifts in its routed rows. -/
def selectorHighSignedRunTarget {requests dim : ℕ} (hi : ℕ)
    (run : Fin requests × Fin (2*dim+1)) : ℤ :=
  selectorHighCountRunCell hi run.1 (0 : Fin 1) (0 : Fin 1) run.2

theorem selectorHighSignedRunTarget_injective {requests dim : ℕ} (hi : ℕ) :
    Function.Injective (selectorHighSignedRunTarget (requests := requests) (dim := dim) hi) := by
  intro a b he
  have hnat : selectorHighCountRunCell hi a.1 (0 : Fin 1) (0 : Fin 1) a.2 =
      selectorHighCountRunCell hi b.1 (0 : Fin 1) (0 : Fin 1) b.2 := by
    unfold selectorHighSignedRunTarget at he
    exact_mod_cast he
  have h := Nat.add_left_cancel (by
    simpa [selectorHighCountRunCell, selectorTranslatedRunRank_val, Nat.add_assoc] using hnat :
    hi+(a.1.val*(2*dim+1)+a.2.val) = hi+(b.1.val*(2*dim+1)+b.2.val))
  apply (finProdFinEquiv (m := requests) (n := 2*dim+1)).injective
  apply Fin.ext
  change a.2.val+(2*dim+1)*a.1.val = b.2.val+(2*dim+1)*b.1.val
  simpa [Nat.add_comm, Nat.mul_comm] using h

/-- Discharging each original request against the dictionary contraction
discharges the shared integer scatter sum used by the native count slab. -/
theorem selectorHighScatter_signedRun_lcmSum
    {w total rows groups requests dim left right : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin rows → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (decode : Fin rows ≃ (Fin requests × Fin (2*dim+1)) × (Fin left × Fin right))
    (hi H : ℕ) (rowValue : (q : Fin rows) → ↥(route q) → ℤ)
    (high : Fin requests → Fin left → Fin right → Fin (2*dim+1) → ℤ)
    (hTarget : ∀ r, r.target = selectorHighSignedRunTarget hi
      (decode ((ownerRouteIncidencePairEquiv route) (scheduled r)).1).1)
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hReadout : ∀ q i j r,
      (∑ g : ↥(route (decode.symm ((q,r),i,j))), rowValue (decode.symm ((q,r),i,j)) g) =
        (Nat.lcmUpto H : ℤ) * high q i j r)
    (q : Fin requests) (r : Fin (2*dim+1)) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (selectorHighSignedRunTarget hi (q,r))) =
      (Nat.lcmUpto H : ℤ) * ∑ i : Fin left, ∑ j : Fin right, high q i j r := by
  rw [selectorHighScatter_sum_shiftPairs jobs route scheduled decode _
    (selectorHighSignedRunTarget_injective hi) rowValue hTarget hValue]
  simp only [hReadout, Finset.mul_sum]

end APSPResearch

end

/-! ### merged from `OracleLightHighOwnerTileCoverage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp

/-- A complete traversal of the clipped tiles enumerates each canonical
CSR occurrence and column exactly once. -/
def selectorOwnerRaggedRowMajorCoverage {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let arrange := selectorGroupedRaggedTileEquiv (selectorOwnerGroupRows route)
    columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaProdDistrib (fun g => Fin (selectorOwnerGroupRows route g)) (Fin columns)).symm.trans
    (Equiv.prodCongr (selectorOwnerGroupIncidenceEquiv route) (Equiv.refl _))
  let row := fun job : Fin total => let t := tiles job
    (finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (selectorOwnerGroupRows route t.1)
      columns (tileRows t.1) (tileColumns t.1) t.2)
  ((Equiv.sigmaCongr tiles row).trans arrange.symm).trans owner

theorem selectorOwnerRaggedRowMajorCoverage_eq_assignment {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    (selectorOwnerRaggedRowMajorCoverage jobs route tileRows tileColumns hRows hCols tiles hCount).toEmbedding =
      selectorOwnerRaggedRowMajorAssignment jobs route tileRows tileColumns hRows hCols tiles.toEmbedding hCount := by
  apply Function.Embedding.ext
  intro r
  rfl

/-- A shift batch with one selected job column covers exactly the native
owner incidence stream. -/
def selectorOwnerRaggedSingleColumnCoverage {w total requests groups : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows route) 1 tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength 1 (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length :=
  (selectorOwnerRaggedRowMajorCoverage jobs route tileRows tileColumns hRows hCols tiles hCount).trans
    { toFun := Prod.fst
      invFun := fun i => (i,0)
      left_inv := by intro p; exact Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }

/-- The concrete router ID postcondition authenticates the scatter address
because the high job uses that same ID to load its scatter descriptor. -/
theorem selectorHighJobRouteReady_scatterTarget {w requests groups : ℕ}
    (job : SelectorTileScheduledJob w) {lim : Light.Limits} {mem : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    (occ : Fin job.b.count → Fin (ownerRouteIncidences route).length)
    (hReady : SelectorHighJobRouteReady job lim mem)
    (hRouted : ∀ i : Fin job.b.count, mem (job.ids+i.val).toNat =
      (((ownerRouteIncidenceVector route).get (occ i)).1.val : ℤ))
    (i : Fin job.b.count) :
    job.scatter.base + job.request i.val =
      job.scatter.base + (((ownerRouteIncidenceVector route).get (occ i)).1.val : ℤ) := by
  rw [← (hReady.1 i.val i.isLt).2, hRouted]

/-- In a shift-local CSR namespace, the router's emitted request ordinal
already is the signed-run offset in the common output slab. -/
theorem selectorHighJobRouteReady_signedRunTarget
    {w total requests groups dim : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (hi : ℕ)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    {lim : Light.Limits} (mem : Fin total → ℕ → ℤ)
    (hBase : ∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ))
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (r : SelectorScheduledRow (total := total) jobs) :
    r.target = selectorHighSignedRunTarget hi
      (finProdFinEquiv.symm ((ownerRouteIncidenceVector route).get (scheduled r)).1) := by
  let k := ((ownerRouteIncidenceVector route).get (scheduled r)).1
  let p := (finProdFinEquiv (m := requests) (n := 2*dim+1)).symm k
  have hIndex : p.1.val*(2*dim+1)+p.2.val = k.val := by
    have he := congrArg Fin.val
      ((finProdFinEquiv (m := requests) (n := 2*dim+1)).apply_symm_apply k)
    change p.2.val+(2*dim+1)*p.1.val = k.val at he
    rw [Nat.mul_comm p.1.val, Nat.add_comm]
    exact he
  change (jobs r.1.val).scatter.base+(jobs r.1.val).request r.2.val =
    selectorHighSignedRunTarget hi p
  have hID : (jobs r.1.val).request r.2.val = (k.val : ℤ) :=
    ((hReady r.1).1 _ r.2.isLt).2.symm.trans (hRouted r)
  rw [hBase, hID, selectorHighSignedRunTarget, selectorHighCountRunCell,
    selectorTranslatedRunRank_val]
  simp only [Fin.val_zero, zero_mul, zero_add, one_mul, Nat.add_assoc]
  rw [hIndex, Nat.cast_add]

/-- Each real stable-sort bucket contains every occurrence of its key
once, with the sorted ID table carrying the corresponding original ranks. -/
theorem selectorHighSortedBucket_coverage {n dst : ℕ} {mem : ℕ → ℤ}
    (key : ℕ → ℕ) (tag : ℕ)
    (hSorted : ∀ i < n, mem (dst+sortPos key n i) = (i : ℤ)) :
    let lo := cntLt key tag n
    let hi := cntLt key (tag+1) n
    ∃ occ : Fin (hi-lo) ≃ {i : Fin n // key i.val = tag},
      ∀ j, mem (dst+lo+j.val) = ((occ j).val.val : ℤ) := by
  dsimp only
  let lo := cntLt key tag n
  let hi := cntLt key (tag+1) n
  let position (i : {i : Fin n // key i.val = tag}) :
      lo ≤ sortPos key n i.val.val ∧ sortPos key n i.val.val < hi :=
    (selectorSortPos_in_bucket_iff key i.val.isLt).mpr i.property
  let f (i : {i : Fin n // key i.val = tag}) : Fin (hi-lo) :=
    ⟨sortPos key n i.val.val-lo, by have h := position i; omega⟩
  have idx (i : {i : Fin n // key i.val = tag}) : lo+(f i).val = sortPos key n i.val.val := by
    exact Nat.add_sub_of_le (position i).1
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    apply eq_of_sortPos_eq (kf := key) i.val.isLt j.val.isLt
    rw [← idx i, ← idx j, h]
  have onto : Function.Surjective f := by
    intro j
    have hj := j.isLt
    obtain ⟨i,⟨hin,hkey,hpos,_⟩,_⟩ :=
      selectorBucket_request_at hSorted (b := tag) (pos := lo+j.val)
        (by change lo ≤ lo+j.val; omega) (by change lo+j.val < hi; omega)
    let q : {i : Fin n // key i.val = tag} := ⟨⟨i,hin⟩,hkey⟩
    refine ⟨q, Fin.ext ?_⟩
    have h := idx q
    change lo+(f q).val = sortPos key n i at h
    omega
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  refine ⟨e.symm, ?_⟩
  intro j
  have he : f (e.symm j) = j := e.apply_symm_apply j
  have hAddr : lo+j.val = sortPos key n (e.symm j).val.val :=
    (congrArg (fun pos : Fin (hi-lo) => lo+pos.val) he).symm.trans (idx _)
  rw [Nat.add_assoc, hAddr]
  exact hSorted _ (e.symm j).val.isLt

/-- The occupied-group sorter supplies the live group lengths and a
complete group-local to canonical-CSR decoder from its actual ID table. -/
theorem selectorHighOwnerSortedBucket_coverage {rows groups dst : ℕ} {mem : ℕ → ℤ}
    (route : Fin rows → Finset (Fin groups))
    (C : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length,
      C.group i = tag ((ownerRouteIncidenceVector route).get i).2)
    (hSorted : ∀ i < (ownerRouteIncidences route).length,
      mem (dst+sortPos C.groupRank (ownerRouteIncidences route).length i) = (i : ℤ))
    (g : Fin groups) :
    let n := (ownerRouteIncidences route).length
    let key := (alignedSampledGroupRanks C.masks C.labels (tag g)).val
    let lo := cntLt C.groupRank key n
    let hi := cntLt C.groupRank (key+1) n
    hi-lo = selectorOwnerGroupRows route g ∧
      ∃ occ : Fin (hi-lo) ≃ {i : Fin n // ((ownerRouteIncidenceVector route).get i).2 = g},
        ∀ i, mem (dst+lo+i.val) = ((occ i).val.val : ℤ) := by
  dsimp only
  let key := (alignedSampledGroupRanks C.masks C.labels (tag g)).val
  let n := (ownerRouteIncidences route).length
  obtain ⟨occ,hRead⟩ := selectorHighSortedBucket_coverage C.groupRank key hSorted
  let e : {i : Fin n // C.groupRank i.val = key} ≃
      {i : Fin n // ((ownerRouteIncidenceVector route).get i).2 = g} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun i => by
      change C.groupRank i.val = key ↔ ((ownerRouteIncidenceVector route).get i).2 = g
      rw [C.groupRank_at i]
      change (alignedSampledGroupRanks C.masks C.labels (C.group i)).val = key ↔ _
      rw [hGroup i]
      constructor
      · intro h
        exact tag.injective ((alignedSampledGroupRanks C.masks C.labels).injective (Fin.ext h))
      · intro h
        rw [h])
  let decoded := occ.trans e
  let model := SelectorCoefficientBuckets.indexedEquiv
    (fun i => ((ownerRouteIncidenceVector route).get i).2) (ownerRouteBuckets route) rfl g
  refine ⟨?_, ⟨decoded,hRead⟩⟩
  simpa only [Fintype.card_fin, selectorOwnerGroupRows, key] using Fintype.card_congr (decoded.trans model.symm)

/-- Row-major decoding using the actual position-to-incidence decoder
of each stable bucket, so no agreement with an independent bucket order
is needed. -/
def selectorHighSortedOwnerTileCoverage {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (rows tileRows tileColumns : Fin groups → ℕ)
    (physical : ∀ g, Fin (rows g) ≃
      {i : Fin (ownerRouteIncidences route).length // ((ownerRouteIncidenceVector route).get i).2 = g})
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃ SelectorGroupedTileKey rows columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count = selectorTileLiveLength (rows t.1) (tileRows t.1) t.2.1.val *
        selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let tag := fun i => ((ownerRouteIncidenceVector route).get i).2
  let arrange := selectorGroupedRaggedTileEquiv rows columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaCongrRight physical).trans (Equiv.sigmaFiberEquiv tag)
  let row := fun job : Fin total => let t := tiles job
    (finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (rows t.1)
      columns (tileRows t.1) (tileColumns t.1) t.2)
  ((Equiv.sigmaCongr tiles row).trans arrange.symm).trans
    ((Equiv.sigmaProdDistrib (fun g => Fin (rows g)) (Fin columns)).symm.trans
      (Equiv.prodCongr owner (Equiv.refl _)))

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileBankReadback` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler EndStatement
open scoped BigOperators

/-- Each nonpadding bank cell corresponds to exactly one live request.
Empty cells represent padded coefficients and stay zero. -/
structure SelectorLowBankOwnership {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (total bank length : ℕ) (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ) : Prop where
  source : ∀ b < length, ∀ j r, owner b = some (j,r) →
    j < total ∧ r < (jobs j).b.count ∧ value b = (jobs j).b.value r
  padding : ∀ b < length, owner b = none → value b = 0
  target : ∀ b < length, ∀ j < total, ∀ r < (jobs j).b.count,
    ((bank+b : ℕ) : ℤ) = (jobs j).scatter.base+(jobs j).request r ↔ owner b = some (j,r)

set_option maxHeartbeats 1800000 in
theorem SelectorLowBankOwnership.sum_eq {w total bank length : ℕ}
    {jobs : ℕ → SelectorTileScheduledJob w} {owner : ℕ → Option (ℕ × ℕ)} {value : ℕ → ℤ}
    (h : SelectorLowBankOwnership jobs total bank length owner value) (b : ℕ) (hb : b < length) :
    (∑ j ∈ Finset.range total, (jobs j).contribution ((bank+b : ℕ) : ℤ)) = value b := by
  cases ho : owner b with
  | none =>
    rw [h.padding b hb ho]
    apply Finset.sum_eq_zero
    intro j hj
    unfold SelectorTileScheduledJob.contribution
    apply Finset.sum_eq_zero
    intro r hr
    apply if_neg
    intro he
    have hf := (h.target b hb j (Finset.mem_range.mp hj) r (Finset.mem_range.mp hr)).mp he
    simp [ho] at hf
  | some p =>
    obtain ⟨j,r⟩ := p
    obtain ⟨hj,hr,hv⟩ := h.source b hb j r ho
    rw [Finset.sum_eq_single j]
    · unfold SelectorTileScheduledJob.contribution
      rw [Finset.sum_eq_single r]
      · rw [if_pos ((h.target b hb j hj r hr).mpr ho), hv, (jobs j).value r hr]
      · intro s hs hne
        apply if_neg
        intro he
        have hf := (h.target b hb j hj s (Finset.mem_range.mp hs)).mp he
        rw [ho] at hf
        exact hne ((Prod.mk.inj (Option.some.inj hf)).2.symm)
      · exact fun hn => (hn (Finset.mem_range.mpr hr)).elim
    · intro u hu hne
      unfold SelectorTileScheduledJob.contribution
      apply Finset.sum_eq_zero
      intro s hs
      apply if_neg
      intro he
      have hf := (h.target b hb u (Finset.mem_range.mp hu) s (Finset.mem_range.mp hs)).mp he
      rw [ho] at hf
      exact hne ((Prod.mk.inj (Option.some.inj hf)).1.symm)
    · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim

/-- A zeroed Light-side bank becomes exact signed coefficient words
after the raw compact dispatcher, including padding cells. -/
theorem selectorLowGroupedTileBankReadback {w : ℕ} {sz : Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (jobs : ℕ → SelectorTileScheduledJob w) (base total bank length t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ)
    (hOwn : SelectorLowBankOwnership jobs total bank length owner value)
    (before after : List Instr) (baseCell countCell : ℕ) (hw : 0 < w)
    (frame : Framed sz state q m)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < sz.lim.space) (hCountFit : countCell < sz.lim.space)
    (hb : state.mem baseCell = (base : ℤ)) (hc : state.mem countCell = (total : ℤ))
    (hBank : bank+length ≤ sz.lim.space)
    (hTrack : ∀ b < length, ((bank+b : ℕ) : ℤ) ∈ tracked)
    (hZero : ∀ b < length, state.mem (bank+b) = 0)
    (hWord : ∀ b < length, |value b| < (2 : ℤ)^(w-1))
    (prepared : ∀ j < total, (jobs j).LightPrepared sz.lim state.mem (base+11*j)) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        exec P t (before.length+1083) next ∧
      SelectorTileBatchDispatchCursor next base total total ∧
      (∀ b < length, (next ((bank+b : ℕ) : ℤ)).toInt = value b) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  obtain ⟨next,hRun,hCursor,hValues,hNeg⟩ :=
    selectorTileScheduledDispatch_fromLightHeap jobs base total t tracked layout before after
      baseCell countCell hw frame hBaseCell hCountCell hBaseFit hCountFit hb hc prepared
  refine ⟨next,hRun,hCursor,?_,hNeg⟩
  intro b hb'
  rw [hValues _ (hTrack b hb'),hOwn.sum_eq b hb',frame.rel.mem _ (by omega),hZero b hb']
  change (0#w + BitVec.ofInt w (value b)).toInt = value b
  rw [BitVec.zero_add]
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp (hWord b hb')).1.le (abs_lt.mp (hWord b hb')).2

/-- Resume in the same Light frame after the raw dispatcher, carrying
both the signed coefficient bank and disjoint tracked reader inputs. -/
theorem selectorLowGroupedTileBankReentry {w : ℕ} {sz : Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (jobs : ℕ → SelectorTileScheduledJob w) (base total bank length t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ)
    (hOwn : SelectorLowBankOwnership jobs total bank length owner value)
    (before after : List Instr) (baseCell countCell : ℕ) (hw : 0 < w)
    (frame : Framed sz state q m)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < sz.lim.space) (hCountFit : countCell < sz.lim.space)
    (hb : state.mem baseCell = (base : ℤ)) (hc : state.mem countCell = (total : ℤ))
    (hBank : bank+length ≤ sz.lim.space)
    (hTrack : ∀ b < length, ((bank+b : ℕ) : ℤ) ∈ tracked)
    (hZero : ∀ b < length, state.mem (bank+b) = 0)
    (hWord : ∀ b < length, |value b| < (2 : ℤ)^(w-1))
    (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z → z < sz.lim.space ∧ (z : ℤ) ∈ tracked ∧
      |state.mem z| < (2 : ℤ)^(w-1) ∧
      ∀ j < total, ∀ r < (jobs j).b.count, (z : ℤ) ≠ (jobs j).scatter.base+(jobs j).request r)
    (prepared : ∀ j < total, (jobs j).LightPrepared sz.lim state.mem (base+11*j)) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        exec P t (before.length+1083) next ∧
      SelectorTileBatchDispatchCursor next base total total ∧
      (∀ b < length, (next ((bank+b : ℕ) : ℤ)).toInt = value b) ∧
      (∀ z, keep z → (next (z : ℤ)).toInt = state.mem z) ∧
      (∀ z : ℤ, z < 0 → next z = m z) ∧
      Framed sz {state with mem := fun i => (next (i : ℤ)).toInt} q next := by
  obtain ⟨next,hRun,hCursor,hValues,hNeg⟩ :=
    selectorTileScheduledDispatch_fromLightHeap jobs base total t tracked layout before after
      baseCell countCell hw frame hBaseCell hCountCell hBaseFit hCountFit hb hc prepared
  refine ⟨next,hRun,hCursor,?_,?_,hNeg,?_⟩
  · intro b hb'
    rw [hValues _ (hTrack b hb'),hOwn.sum_eq b hb',frame.rel.mem _ (by omega),hZero b hb']
    change (0#w + BitVec.ofInt w (value b)).toInt = value b
    rw [BitVec.zero_add]
    exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp (hWord b hb')).1.le (abs_lt.mp (hWord b hb')).2
  · intro z hz
    obtain ⟨hSpace,hTrackZ,hWordZ,hNoTarget⟩ := hKeep z hz
    have hSum : (∑ j ∈ Finset.range total, (jobs j).contribution z) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact (jobs j).contribution_eq_zero _ (hNoTarget j (Finset.mem_range.mp hj))
    rw [hValues _ hTrackZ,hSum,frame.rel.mem _ hSpace]
    change (BitVec.ofInt w (state.mem z)+0#w).toInt = state.mem z
    rw [BitVec.add_zero]
    exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hWordZ).1.le (abs_lt.mp hWordZ).2
  · exact oracleRawFrame_reenter frame _ (fun z hz _ => hNeg z hz) (fun _ _ => BitVec.ofInt_toInt.symm)

end APSPResearch

end

/-! ### merged from `SelectorLowRawWorkspaceCleanup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open EndStatement Light Light.Compiler ThreeSumApsp.WordRam

/-- Clear a positive interval. Cells 0 and 1 are the cursor and the
negative number of words remaining. The compiler's permanent constants
supply zero, increment, and the unconditional branch. -/
def selectorLowRawClearRange (entry : ℕ) : List Instr :=
  [.bltz 1 (entry+2), .bltz cNEG (entry+6), .store 0 cZERO,
    .add 0 0 cONE, .add 1 1 cONE, .bltz cNEG entry]

@[simp] theorem selectorLowRawClearRange_length (entry : ℕ) :
    (selectorLowRawClearRange entry).length = 6 := rfl

private theorem selectorLowCleanup_lookup (before code after : List Instr) (i : ℕ)
    (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem selectorLowCleanup_store {w : ℕ} (P : List Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (l r : ℤ) (he : P.getD pc .reject = .store l r) :
    exec P (t+1) pc m =
      exec P t (pc+1) (Function.update m (m l).toInt (m r)) := by
  rw [exec,he]
  change exec P t (pc+1) (fun x => if x = (m l).toInt then m r else m x) = _
  congr 1
  funext x
  simp only [Function.update_apply]

private theorem selectorLowCleanup_add {w : ℕ} (P : List Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (a l r : ℤ) (he : P.getD pc .reject = .add a l r) :
    exec P (t+1) pc m =
      exec P t (pc+1) (Function.update m a (m l+m r)) := by
  rw [exec,he]
  change exec P t (pc+1) (fun x => if x = a then m l+m r else m x) = _
  congr 1
  funext x
  simp only [Function.update_apply]

private theorem selectorLowCleanup_sub {w : ℕ} (P : List Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (a l r : ℤ) (he : P.getD pc .reject = .sub a l r) :
    exec P (t+1) pc m =
      exec P t (pc+1) (Function.update m a (m l-m r)) := by
  rw [exec,he]
  change exec P t (pc+1) (fun x => if x = a then m l-m r else m x) = _
  congr 1
  funext x
  simp only [Function.update_apply]

private theorem selectorLowCleanup_branch {w : ℕ} (P : List Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (reg : ℤ) (target : ℕ)
    (he : P.getD pc .reject = .bltz reg target) :
    exec P (t+1) pc m = exec P t (if (m reg).toInt < 0 then target else pc+1) m := by
  rw [exec,he]

set_option maxHeartbeats 2200000 in
/-- Execute the native interval cleanup with exact fuel and a complete
memory frame, including all negative compiler cells. -/
theorem selectorLowRawClearRange_continue {w : ℕ}
    (before after : List Instr) (t count : ℕ) (p : ℤ) (m : ℤ → BitVec w)
    (hw : 0 < w) (hp : 2 ≤ p) (hTop : p+(count : ℤ) < (2 : ℤ)^(w-1))
    (hPtr : m 0 = BitVec.ofInt w p)
    (hCount : m 1 = BitVec.ofInt w (-(count : ℤ)))
    (hOne : m cONE = BitVec.ofInt w 1)
    (hZero : m cZERO = 0) (hNeg : (m cNEG).toInt < 0) :
    let P := before ++ selectorLowRawClearRange before.length ++ after
    ∃ out, exec P (t+(5*count+2)) before.length m = exec P t (before.length+6) out ∧
      (∀ x, p ≤ x → x < p+(count : ℤ) → out x = 0) ∧
      ∀ x, x ≠ 0 → x ≠ 1 → (x < p ∨ p+(count : ℤ) ≤ x) → out x = m x := by
  let e := before.length
  let P := before ++ selectorLowRawClearRange e ++ after
  have h0 : P.getD e .reject = .bltz 1 (e+2) := by
    simpa [P,e,selectorLowRawClearRange] using
      selectorLowCleanup_lookup before (selectorLowRawClearRange before.length) after 0 (by change 0 < 6; decide)
  have h1 : P.getD (e+1) .reject = .bltz cNEG (e+6) :=
    selectorLowCleanup_lookup before (selectorLowRawClearRange e) after 1 (by change 1 < 6; decide)
  have h2 : P.getD (e+2) .reject = .store 0 cZERO :=
    selectorLowCleanup_lookup before (selectorLowRawClearRange e) after 2 (by change 2 < 6; decide)
  have h3 : P.getD (e+3) .reject = .add 0 0 cONE :=
    selectorLowCleanup_lookup before (selectorLowRawClearRange e) after 3 (by change 3 < 6; decide)
  have h4 : P.getD (e+4) .reject = .add 1 1 cONE :=
    selectorLowCleanup_lookup before (selectorLowRawClearRange e) after 4 (by change 4 < 6; decide)
  have h5 : P.getD (e+5) .reject = .bltz cNEG e :=
    selectorLowCleanup_lookup before (selectorLowRawClearRange e) after 5 (by change 5 < 6; decide)
  change ∃ out, exec P (t+(5*count+2)) e m = exec P t (e+6) out ∧ _
  induction count generalizing p m with
  | zero =>
    refine ⟨m,?_,by intro; omega,fun _ _ _ _ => rfl⟩
    have hz : (m 1).toInt = 0 := by simp [hCount]
    rw [show t+(5*0+2) = t+1+1 by omega,selectorLowCleanup_branch _ _ _ _ _ _ h0]
    simp only [hz,lt_irrefl,ite_false]
    rw [selectorLowCleanup_branch _ _ _ _ _ _ h1,if_pos hNeg]
  | succ n ih =>
    have hd : (m 0).toInt = p := by
      rw [hPtr,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hc : (m 1).toInt < 0 := by
      rw [hCount,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    let afterStore := Function.update m p (0 : BitVec w)
    let afterCursor := Function.update afterStore 0 (BitVec.ofInt w (p+1))
    let next := Function.update afterCursor 1 (BitVec.ofInt w (-(n : ℤ)))
    have hf (x : ℤ) (h0x : x ≠ 0) (h1x : x ≠ 1) (hpx : x ≠ p) : next x = m x := by
      simp [next,afterCursor,afterStore,Function.update_of_ne,h0x,h1x,hpx]
    have hNextPtr : next 0 = BitVec.ofInt w (p+1) := by simp [next,afterCursor]
    have hNextCount : next 1 = BitVec.ofInt w (-(n : ℤ)) := by simp [next]
    have hNextOne : next cONE = BitVec.ofInt w 1 := by
      rw [hf _ (by decide) (by decide) (by unfold cONE; omega),hOne]
    have hNextZero : next cZERO = 0 := by
      rw [hf _ (by decide) (by decide) (by unfold cZERO; omega),hZero]
    have hNextNeg : (next cNEG).toInt < 0 := by
      rw [hf _ (by decide) (by decide) (by unfold cNEG; omega)]
      exact hNeg
    have hTopNext : p+1+(n : ℤ) < (2 : ℤ)^(w-1) := by omega
    obtain ⟨out,hrun,hclear,hframe⟩ := ih (p+1) next (by omega) hTopNext hNextPtr hNextCount
      hNextOne hNextZero hNextNeg
    refine ⟨out,?_,?_,?_⟩
    · let tail := t+(5*n+2)
      have hFuel : t+(5*(n+1)+2) = tail+1+1+1+1+1 := by dsimp [tail]; omega
      have ha : afterStore 0+afterStore cONE = BitVec.ofInt w (p+1) := by
        simp only [afterStore,Function.update_of_ne (by omega : (0 : ℤ) ≠ p),
          Function.update_of_ne (by unfold cONE; omega : cONE ≠ p),hPtr,hOne,BitVec.ofInt_add]
      have hb : afterCursor 1+afterCursor cONE = BitVec.ofInt w (-(n : ℤ)) := by
        have hs : -(↑(n+1) : ℤ)+1 = -(n : ℤ) := by omega
        simp only [afterCursor,afterStore,Function.update_of_ne (by decide : (1 : ℤ) ≠ 0),
          Function.update_of_ne (by decide : cONE ≠ 0),Function.update_of_ne (by omega : (1 : ℤ) ≠ p),
          Function.update_of_ne (by unfold cONE; omega : cONE ≠ p),hCount,hOne,← BitVec.ofInt_add,hs]
      rw [hFuel,selectorLowCleanup_branch _ _ _ _ _ _ h0,if_pos hc,selectorLowCleanup_store _ _ _ _ _ _ h2,hd,hZero]
      change exec P (tail+1+1+1) (e+3) afterStore = _
      rw [selectorLowCleanup_add _ _ _ _ _ _ _ h3,ha]
      change exec P (tail+1+1) (e+4) afterCursor = _
      rw [selectorLowCleanup_add _ _ _ _ _ _ _ h4,hb]
      change exec P (tail+1) (e+5) next = _
      rw [selectorLowCleanup_branch _ _ _ _ _ _ h5,if_pos hNextNeg]
      exact hrun
    · intro x hxl hxu
      by_cases he : x = p
      · subst x
        rw [hframe _ (by omega) (by omega) (Or.inl (by omega))]
        simp [next,afterCursor,afterStore,Function.update_of_ne (by omega : p ≠ 0),
          Function.update_of_ne (by omega : p ≠ 1)]
      · exact hclear _ (by omega) (by omega)
    · intro x h0x h1x hx
      exact (hframe _ h0x h1x (by omega)).trans (hf _ h0x h1x (by omega))

/-- Clear the fixed low mailbox after the suffix pass, including its cursor
and count registers. -/
def selectorLowRawClearRegisters (regs : List ℤ) : List Instr :=
  regs.map (fun z => .sub z z z)

theorem selectorLowRawClearRegisters_continue {w : ℕ}
    (regs : List ℤ) (before after : List Instr) (t : ℕ) (m : ℤ → BitVec w) :
    let P := before ++ selectorLowRawClearRegisters regs ++ after
    ∃ out, exec P (t+regs.length) before.length m = exec P t (before.length+regs.length) out ∧
      ∀ z, out z = if z ∈ regs then 0 else m z := by
  induction regs generalizing before m with
  | nil =>
    exact ⟨m,by simp,by simp⟩
  | cons a tail ih =>
    let pre := before ++ [.sub a a a]
    let P := before ++ selectorLowRawClearRegisters (a::tail) ++ after
    have hP : pre ++ selectorLowRawClearRegisters tail ++ after = P := by
      simp [pre,P,selectorLowRawClearRegisters,List.append_assoc]
    have hFirst : P.getD before.length .reject = .sub a a a := by
      simpa [P,selectorLowRawClearRegisters] using selectorLowCleanup_lookup before
        (selectorLowRawClearRegisters (a::tail)) after 0 (by simp [selectorLowRawClearRegisters])
    obtain ⟨out,hrun,hRead⟩ := ih pre (Function.update m a 0)
    rw [hP] at hrun
    refine ⟨out,?_,?_⟩
    · change exec P (t+(a::tail).length) before.length m =
        exec P t (before.length+(a::tail).length) out
      rw [show t+(a::tail).length = (t+tail.length)+1 by simp [Nat.add_assoc],
        selectorLowCleanup_sub _ _ _ _ _ _ _ hFirst,BitVec.sub_self]
      simpa [hP,pre,Nat.add_assoc,Nat.add_comm 1] using hrun
    · intro z
      rw [hRead]
      by_cases ha : z = a
      · subst z
        simp [Function.update_self]
      · simp [ha,Function.update_of_ne]

def selectorLowRawMailboxRegisters : List ℤ := (List.range 81).map Nat.cast

def selectorRawWorkspaceCleanup (mailbox entry : ℕ) (ptrCell countCell : ℤ) : List Instr :=
  [.add 0 ptrCell cZERO,.add 1 countCell cZERO] ++
    selectorLowRawClearRange (entry+2) ++ selectorLowRawClearRegisters ((List.range mailbox).map Nat.cast)

@[simp] theorem selectorRawWorkspaceCleanup_length (mailbox entry : ℕ) (ptrCell countCell : ℤ) :
    (selectorRawWorkspaceCleanup mailbox entry ptrCell countCell).length = mailbox+8 := by
  simp [selectorRawWorkspaceCleanup,selectorLowRawClearRegisters]
  omega

set_option maxHeartbeats 1600000 in
/-- Clear both the dead workspace suffix and the low dispatcher mailbox.
All reader inputs between the mailbox and the workspace survive bit-for-bit. -/
theorem selectorRawWorkspaceCleanup_continue {w : ℕ}
    (before after : List Instr) (t mailbox cut space : ℕ) (m : ℤ → BitVec w) (ptrCell countCell : ℤ)
    (hw : 0 < w) (hMailbox : 2 ≤ mailbox) (hCut : mailbox ≤ cut) (hOrder : cut ≤ space)
    (hTop : (space : ℤ) < (2 : ℤ)^(w-1)) (hCountCell : countCell ≠ 0)
    (hPtr : m ptrCell = BitVec.ofInt w cut)
    (hCount : m countCell = BitVec.ofInt w (-(↑(space-cut) : ℤ)))
    (hOne : m cONE = BitVec.ofInt w 1) (hZero : m cZERO = 0) (hNeg : (m cNEG).toInt < 0) :
    let P := before ++ selectorRawWorkspaceCleanup mailbox before.length ptrCell countCell ++ after
    ∃ out, exec P (t+(5*(space-cut)+mailbox+4)) before.length m = exec P t (before.length+(mailbox+8)) out ∧
      (∀ x : ℕ, x < mailbox ∨ cut ≤ x ∧ x < space → out (x : ℤ) = 0) ∧
      (∀ x : ℕ, mailbox ≤ x → x < cut → out (x : ℤ) = m x) ∧
      (∀ z : ℤ, z < 0 ∨ (space : ℤ) ≤ z → out z = m z) := by
  let I : List Instr := [.add 0 ptrCell cZERO,.add 1 countCell cZERO]
  let pre := before++I
  let clear := selectorLowRawClearRange pre.length
  let regs := selectorLowRawClearRegisters ((List.range mailbox).map Nat.cast)
  let P := before ++ selectorRawWorkspaceCleanup mailbox before.length ptrCell countCell ++ after
  have hPre : pre.length = before.length+2 := by simp [pre,I]
  have hp : pre++clear++(regs++after) = P := by simp [pre,clear,regs,P,hPre,selectorRawWorkspaceCleanup,I,List.append_assoc]
  have hp' : (pre++clear)++regs++after = P := by simpa [List.append_assoc] using hp
  let m0 := Function.update m 0 (BitVec.ofInt w cut)
  let mid := Function.update m0 1 (BitVec.ofInt w (-(↑(space-cut) : ℤ)))
  have hMid (x : ℤ) (h0 : x ≠ 0) (h1 : x ≠ 1) : mid x = m x := by
    simp [mid,m0,Function.update_of_ne,h0,h1]
  have hmid0 : mid 0 = BitVec.ofInt w cut := by simp [mid,m0]
  have hmid1 : mid 1 = BitVec.ofInt w (-(↑(space-cut) : ℤ)) := by simp [mid]
  have hmidOne : mid cONE = BitVec.ofInt w 1 := (hMid _ (by decide) (by decide)).trans hOne
  have hmidZero : mid cZERO = 0 := (hMid _ (by decide) (by decide)).trans hZero
  have hmidNeg : (mid cNEG).toInt < 0 := by rw [hMid _ (by decide) (by decide)]; exact hNeg
  have hDiff : (cut : ℤ)+↑(space-cut) = (space : ℤ) := by omega
  obtain ⟨cleared,hRun,hClear,hFrame⟩ :=
    selectorLowRawClearRange_continue pre (regs++after) (t+mailbox) (space-cut) cut mid hw
      (by omega) (by simpa [hDiff] using hTop) hmid0 hmid1 hmidOne hmidZero hmidNeg
  rw [hp] at hRun
  obtain ⟨out,hRegs,hOut⟩ := selectorLowRawClearRegisters_continue ((List.range mailbox).map (Nat.cast : ℕ → ℤ))
    (pre++clear) after t cleared
  rw [hp'] at hRegs
  have hLen : ((List.range mailbox).map (Nat.cast : ℕ → ℤ)).length = mailbox := by simp
  have hEntry : (pre++clear).length = pre.length+6 := by simp [clear]
  rw [hLen,hEntry] at hRegs
  have hExec : exec P (t+(5*(space-cut)+mailbox+4)) before.length m = exec P t (before.length+(mailbox+8)) out := by
    have h0 : P.getD before.length .reject = .add 0 ptrCell cZERO := by
      simpa [P,selectorRawWorkspaceCleanup,selectorLowRawClearRange] using selectorLowCleanup_lookup before
        (selectorRawWorkspaceCleanup mailbox before.length ptrCell countCell) after 0 (by simp)
    have h1 : P.getD (before.length+1) .reject = .add 1 countCell cZERO :=
      selectorLowCleanup_lookup before (selectorRawWorkspaceCleanup mailbox before.length ptrCell countCell) after 1 (by simp)
    let fuel := t+mailbox+(5*(space-cut)+2)
    have hf : t+(5*(space-cut)+mailbox+4) = fuel+1+1 := by dsimp [fuel]; omega
    have hCounter : m0 countCell+m0 cZERO = BitVec.ofInt w (-(↑(space-cut) : ℤ)) := by
      have hZ : m0 cZERO = 0 := (Function.update_of_ne (by decide : cZERO ≠ 0) _ _).trans hZero
      rw [hZ,show m0 countCell = m countCell from Function.update_of_ne hCountCell _ _,hCount]
      exact BitVec.add_zero _
    rw [hf,selectorLowCleanup_add _ _ _ _ _ _ _ h0,hPtr,hZero,
      show BitVec.ofInt w cut+(0 : BitVec w) = BitVec.ofInt w cut from BitVec.add_zero _]
    change exec P (fuel+1) (before.length+1) m0 = _
    rw [selectorLowCleanup_add _ _ _ _ _ _ _ h1,hCounter]
    change exec P fuel (before.length+1+1) mid = _
    have hh : before.length+1+1 = pre.length := by omega
    rw [hh,hRun]
    simpa [hPre,Nat.add_assoc,Nat.add_comm 8 mailbox] using hRegs
  refine ⟨out,hExec,?_,?_,?_⟩
  · intro x hx
    rcases hx with hLow | ⟨hStart,hEnd⟩
    · have hm : (x : ℤ) ∈ ((List.range mailbox).map (Nat.cast : ℕ → ℤ)) :=
        List.mem_map.mpr ⟨x,List.mem_range.mpr hLow,rfl⟩
      simp [hOut,hm]
    · have hm : (x : ℤ) ∉ ((List.range mailbox).map (Nat.cast : ℕ → ℤ)) := by
        intro hm
        obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
        have hy' := List.mem_range.mp hy
        omega
      rw [hOut,if_neg hm,hClear _ (by omega) (by omega)]
  · intro x hx hy
    have hm : (x : ℤ) ∉ ((List.range mailbox).map (Nat.cast : ℕ → ℤ)) := by
      intro hm
      obtain ⟨y,hy',he⟩ := List.mem_map.mp hm
      have hy'' := List.mem_range.mp hy'
      omega
    rw [hOut,if_neg hm,hFrame _ (by omega) (by omega) (by omega),hMid _ (by omega) (by omega)]
  · intro z hz
    have hm : z ∉ ((List.range mailbox).map (Nat.cast : ℕ → ℤ)) := by
      intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hy' := List.mem_range.mp hy
      rcases hz with hz | hz <;> omega
    rcases hz with hz | hz
    · rw [hOut,if_neg hm,hFrame _ (by omega) (by omega) (Or.inl (by omega)),
        hMid _ (by omega) (by omega)]
    · rw [hOut,if_neg hm,hFrame _ (by omega) (by omega) (Or.inr (by omega)),
        hMid _ (by omega) (by omega)]

def selectorLowRawCleanup (entry : ℕ) (ptrCell countCell : ℤ) : List Instr :=
  selectorRawWorkspaceCleanup 81 entry ptrCell countCell

@[simp] theorem selectorLowRawCleanup_length (entry : ℕ) (ptrCell countCell : ℤ) :
    (selectorLowRawCleanup entry ptrCell countCell).length = 89 := rfl

set_option maxHeartbeats 1600000 in
/-- Clear both the dead workspace suffix and the low dispatcher mailbox.
The bank and all reader inputs in `[81,cut)` survive bit-for-bit. -/
theorem selectorLowRawCleanup_continue {w : ℕ}
    (before after : List Instr) (t cut space : ℕ) (m : ℤ → BitVec w) (ptrCell countCell : ℤ)
    (hw : 0 < w) (hCut : 81 ≤ cut) (hOrder : cut ≤ space)
    (hTop : (space : ℤ) < (2 : ℤ)^(w-1)) (hCountCell : countCell ≠ 0)
    (hPtr : m ptrCell = BitVec.ofInt w cut)
    (hCount : m countCell = BitVec.ofInt w (-(↑(space-cut) : ℤ)))
    (hOne : m cONE = BitVec.ofInt w 1) (hZero : m cZERO = 0) (hNeg : (m cNEG).toInt < 0) :
    let P := before ++ selectorLowRawCleanup before.length ptrCell countCell ++ after
    ∃ out, exec P (t+(5*(space-cut)+85)) before.length m = exec P t (before.length+89) out ∧
      (∀ x : ℕ, x < 81 ∨ cut ≤ x ∧ x < space → out (x : ℤ) = 0) ∧
      (∀ x : ℕ, 81 ≤ x → x < cut → out (x : ℤ) = m x) ∧
      (∀ z : ℤ, z < 0 → out z = m z) := by
  obtain ⟨out,hExec,hZeroed,hKeep,hOutside⟩ :=
    selectorRawWorkspaceCleanup_continue before after t 81 cut space m ptrCell
      countCell hw (by decide) hCut hOrder hTop hCountCell hPtr hCount hOne hZero hNeg
  refine ⟨out,?_,hZeroed,hKeep,fun z hz => hOutside z (Or.inl hz)⟩
  simpa [selectorLowRawCleanup,selectorRawWorkspaceCleanup,selectorLowRawMailboxRegisters,
    Nat.add_assoc] using hExec

/-- Enter the compiled continuation after clearing a raw workspace interval.
Only the surviving heap cells need a bound at the raw return point. -/
theorem selectorRawWorkspaceCleanup_reenter {w : ℕ} (S : Setting w)
    (before after : List Instr) (t mailbox cut stop depth stack : ℕ)
    (ptrCell countCell : ℤ) (cmd : Light.Stmt) (state : Light.State)
    (initial raw : ℤ → BitVec w)
    (hCode : S.code =
      before ++ selectorRawWorkspaceCleanup mailbox before.length ptrCell countCell ++ after)
    (hFrame : Framed S.toSizes state stack initial)
    (hNegative : ∀ z : ℤ, z < 0 → raw z = initial z)
    (hAt : CodeAt S.code (before.length+(mailbox+8))
      (compileStmt S.toCodeLayout cmd (before.length+(mailbox+8))))
    (hBelow : before.length+(mailbox+8)+cmd.size S.F ≤ S.disp)
    (hWidth : cmd.width ≤ S.F)
    (hLoc : ∀ i, |state.loc i| ≤ S.lim.word)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-depth) ≤ S.Q)
    (hSurvive : ∀ i < S.lim.space, mailbox ≤ i → (i < cut ∨ stop ≤ i) →
      |(raw (i : ℤ)).toInt| ≤ S.lim.word)
    (hw : 0 < w) (hMailbox : 2 ≤ mailbox) (hCut : mailbox ≤ cut) (hOrder : cut ≤ stop)
    (hTop : (stop : ℤ) < (2 : ℤ)^(w-1)) (hCountCell : countCell ≠ 0)
    (hPtr : raw ptrCell = BitVec.ofInt w cut)
    (hCount : raw countCell = BitVec.ofInt w (-(↑(stop-cut) : ℤ)))
    (hOne : raw cONE = BitVec.ofInt w 1) (hZero : raw cZERO = 0)
    (hNeg : (raw cNEG).toInt < 0) :
    ∃ out, exec S.code (t+(5*(stop-cut)+mailbox+4)) before.length raw =
      exec S.code t (before.length+(mailbox+8)) out ∧
      Start S depth cmd {state with mem := selectorLowReentryHeap S.lim.space out}
        (before.length+(mailbox+8)) stack out ∧
      ∀ i : ℕ, mailbox ≤ i → (i < cut ∨ stop ≤ i) → out (i : ℤ) = raw i := by
  obtain ⟨out,hExec,hClear,hPrefix,hOutside⟩ :=
    selectorRawWorkspaceCleanup_continue before after t mailbox cut stop raw ptrCell countCell
      hw hMailbox hCut hOrder hTop hCountCell hPtr hCount hOne hZero hNeg
  have hKeep (i : ℕ) (hLo : mailbox ≤ i) (hi : i < cut ∨ stop ≤ i) :
      out (i : ℤ) = raw i := by
    rcases hi with hi | hi
    · exact hPrefix i hLo hi
    · exact hOutside i (Or.inr (by exact_mod_cast hi))
  refine ⟨out,by simpa only [hCode] using hExec,?_,hKeep⟩
  apply selectorLowRawBoundedStart S hFrame
    (fun z hz => (hOutside z (Or.inl hz)).trans (hNegative z hz))
    hAt hBelow hWidth hLoc _ hRoom
  intro i hi
  by_cases hDead : i < mailbox ∨ cut ≤ i ∧ i < stop
  · rw [hClear i hDead]
    have hWord := (abs_nonneg (state.loc 0)).trans (hLoc 0)
    simpa using hWord
  · have hlo : mailbox ≤ i := by omega
    have hLive : i < cut ∨ stop ≤ i := by omega
    rw [hKeep i hlo hLive]
    exact hSurvive i hi hlo hLive

end APSPResearch

end

/-! ### merged from `SelectorHighRawCleanup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open EndStatement Light Light.Compiler ThreeSumApsp.WordRam

/-- The relay leaves the next row address in cell 77. The preceding word
points to the current companion record, whose last two words hold the
arena start and the negated number of arena words. -/
def selectorHighLoadCleanupBounds : List Instr :=
  [.add 0 77 cNEG, .load 0 0, .add 1 0 (cPool 7), .add 0 0 (cPool 6),
    .load 1 1, .load 0 0]

theorem selectorHighLoadCleanupBounds_steps {w : ℕ} {code : List Instr}
    {pos record cut stop : ℕ} {row : ℤ} {m : ℤ → BitVec w}
    (hCode : CodeAt code pos selectorHighLoadCleanupBounds)
    (hRowLo : 81 ≤ row) (hRecordLo : 81 ≤ record)
    (hRowFit : InRange w ((row : ℤ)+10))
    (hPtrFit : InRange w ((record : ℤ)+6))
    (hCountFit : InRange w ((record : ℤ)+7))
    (hCursor : m 77 = BitVec.ofInt w ((row : ℤ)+11))
    (hLink : m ((row : ℤ)+10) = BitVec.ofInt w record)
    (hPtr : m ((record : ℤ)+6) = BitVec.ofInt w cut)
    (hCount : m ((record : ℤ)+7) = BitVec.ofInt w (-(↑(stop-cut) : ℤ)))
    (hNeg : m cNEG = BitVec.ofInt w (-1))
    (hSix : m (cPool 6) = BitVec.ofInt w 6)
    (hSeven : m (cPool 7) = BitVec.ofInt w 7) :
    ∃ out, Steps code 6 ⟨pos,m⟩ ⟨pos+6,out⟩ ∧
      out 0 = BitVec.ofInt w cut ∧ out 1 = BitVec.ofInt w (-(↑(stop-cut) : ℤ)) ∧
      ∀ z : ℤ, z ≠ 0 → z ≠ 1 → out z = m z := by
  let out := effects selectorHighLoadCleanupBounds m
  have hSteps := steps_straight selectorHighLoadCleanupBounds pos m hCode (by
    intro i hi
    simp [selectorHighLoadCleanupBounds] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
  have hIndex : m 77+m cNEG = BitVec.ofInt w ((row : ℤ)+10) := by
    rw [hCursor,hNeg,← BitVec.ofInt_add]
    congr 1
    omega
  have hZero' : (BitVec.ofInt w ((record : ℤ)+6)).toInt = (record : ℤ)+6 := toInt_wd hPtrFit
  have hOne' : (BitVec.ofInt w ((record : ℤ)+7)).toInt = (record : ℤ)+7 := toInt_wd hCountFit
  refine ⟨out,hSteps,?_,?_,?_⟩
  · simp only [out,selectorHighLoadCleanupBounds,effects,List.foldl_cons,List.foldl_nil,effect,
      Function.update_apply,ite_true,ite_false,if_neg,if_pos,
      hIndex,toInt_wd hRowFit,hLink,hSix,hSeven,← BitVec.ofInt_add,hZero',hOne',hPtr,hCount,
      show (0 : ℤ) ≠ 1 by decide,show (1 : ℤ) ≠ 0 by decide,
      show (cPool 6 : ℤ) ≠ 0 by decide,show (cPool 6 : ℤ) ≠ 1 by decide,
      show (cPool 7 : ℤ) ≠ 0 by decide,
      show (record : ℤ)+6 ≠ 0 by omega,show (record : ℤ)+6 ≠ 1 by omega,
      show (record : ℤ)+7 ≠ 0 by omega,show (record : ℤ)+7 ≠ 1 by omega,
      show (row : ℤ)+10 ≠ 0 by omega]
  · simp only [out,selectorHighLoadCleanupBounds,effects,List.foldl_cons,List.foldl_nil,effect,
      Function.update_apply,ite_true,ite_false,if_neg,if_pos,
      hIndex,toInt_wd hRowFit,hLink,hSix,hSeven,← BitVec.ofInt_add,hZero',hOne',hPtr,hCount,
      show (0 : ℤ) ≠ 1 by decide,show (1 : ℤ) ≠ 0 by decide,
      show (cPool 6 : ℤ) ≠ 0 by decide,show (cPool 6 : ℤ) ≠ 1 by decide,
      show (cPool 7 : ℤ) ≠ 0 by decide,
      show (record : ℤ)+6 ≠ 0 by omega,show (record : ℤ)+6 ≠ 1 by omega,
      show (record : ℤ)+7 ≠ 0 by omega,show (record : ℤ)+7 ≠ 1 by omega,
      show (row : ℤ)+10 ≠ 0 by omega]
  · intro z hz0 hz1
    simp [out,selectorHighLoadCleanupBounds,effects,effect,Function.update_of_ne,hz0,hz1]

/-- Read and reclaim the current tile's arena using its companion record.
The loader only changes the two registers consumed by the interval loop. -/
def selectorHighPackedArenaCleanup (entry : ℕ) : List Instr :=
  selectorHighLoadCleanupBounds ++ selectorRawWorkspaceCleanup 77 (entry+6) 0 1

@[simp] theorem selectorHighPackedArenaCleanup_length (entry : ℕ) :
    (selectorHighPackedArenaCleanup entry).length = 91 := by
  simp [selectorHighPackedArenaCleanup,selectorHighLoadCleanupBounds]

theorem selectorHighPackedArenaCleanup_continue {w : ℕ}
    (before after : List Instr) (m : ℤ → BitVec w) (t record cut stop : ℕ) (row : ℤ)
    (hRowLo : 81 ≤ row) (hRecordLo : 81 ≤ record)
    (hRowFit : InRange w ((row : ℤ)+10))
    (hPtrFit : InRange w ((record : ℤ)+6)) (hCountFit : InRange w ((record : ℤ)+7))
    (hCursor : m 77 = BitVec.ofInt w ((row : ℤ)+11))
    (hLink : m ((row : ℤ)+10) = BitVec.ofInt w record)
    (hPtr : m ((record : ℤ)+6) = BitVec.ofInt w cut)
    (hCount : m ((record : ℤ)+7) = BitVec.ofInt w (-(↑(stop-cut) : ℤ)))
    (hw : 0 < w) (hCut : 81 ≤ cut) (hOrder : cut ≤ stop)
    (hTop : (stop : ℤ) < (2 : ℤ)^(w-1))
    (hOne : m cONE = BitVec.ofInt w 1) (hZero : m cZERO = 0)
    (hNeg : m cNEG = BitVec.ofInt w (-1))
    (hSix : m (cPool 6) = BitVec.ofInt w 6) (hSeven : m (cPool 7) = BitVec.ofInt w 7) :
    let P := before ++ selectorHighPackedArenaCleanup before.length ++ after
    ∃ out, exec P (t+(5*(stop-cut)+87)) before.length m = exec P t (before.length+91) out ∧
      (∀ x : ℕ, x < 77 ∨ cut ≤ x ∧ x < stop → out (x : ℤ) = 0) ∧
      (∀ x : ℕ, 77 ≤ x → x < cut → out (x : ℤ) = m x) ∧
      (∀ z : ℤ, z < 0 ∨ (stop : ℤ) ≤ z → out z = m z) := by
  let P := before ++ selectorHighPackedArenaCleanup before.length ++ after
  let pre := before ++ selectorHighLoadCleanupBounds
  have hPre : pre.length = before.length+6 := by simp [pre,selectorHighLoadCleanupBounds]
  have hCode : CodeAt P before.length selectorHighLoadCleanupBounds := by
    unfold CodeAt
    simp only [P,selectorHighPackedArenaCleanup,List.append_assoc,List.drop_left]
    exact List.prefix_append ..
  obtain ⟨mid,hRead,hStart,hLength,hFrame⟩ :=
    selectorHighLoadCleanupBounds_steps hCode hRowLo hRecordLo hRowFit hPtrFit hCountFit
      hCursor hLink hPtr hCount hNeg hSix hSeven
  have hNextNeg : (mid cNEG).toInt < 0 := by
    rw [hFrame _ (by decide) (by decide),hNeg,BitVec.toInt_ofInt_eq_self hw]
    all_goals have hp : 0 < (2 : ℤ)^(w-1) := by positivity
              omega
  obtain ⟨out,hClear,hZeroed,hPrefix,hSuffix⟩ :=
    selectorRawWorkspaceCleanup_continue pre after t 77 cut stop mid 0 1 hw
      (by decide) (by omega) hOrder hTop (by decide) hStart hLength
      ((hFrame _ (by decide) (by decide)).trans hOne)
      ((hFrame _ (by decide) (by decide)).trans hZero) hNextNeg
  have hClear' : exec P (t+(5*(stop-cut)+81)) (before.length+6) mid =
      exec P t (before.length+91) out := by
    simpa [P,pre,hPre,selectorHighPackedArenaCleanup,List.append_assoc,Nat.add_assoc] using hClear
  have hContinue {n : ℕ} {a b : Cfg w} (h : Steps P n a b) (fuel : ℕ) :
      exec P (fuel+n) a.pc a.mem = exec P fuel b.pc b.mem := by
    induction n generalizing a with
    | zero => obtain rfl := h; rfl
    | succ n ih =>
      obtain ⟨next,hStep,hRest⟩ := h
      rw [Nat.add_succ,exec_succ_of_step hStep]
      exact ih hRest
  have hRun := hContinue hRead (t+(5*(stop-cut)+81))
  refine ⟨out,?_,hZeroed,?_,?_⟩
  · simpa [P,Nat.add_assoc] using hRun.trans hClear'
  · exact fun x hLow hHigh => (hPrefix x hLow hHigh).trans (hFrame x (by omega) (by omega))
  · intro z hz
    exact (hSuffix z hz).trans (hFrame z (by omega) (by omega))

/-- The six scatter words and eight companion words of each job occupy
disjoint ranges after the cursor cell. -/
theorem selectorHighCleanupCompanionLayout {base total space : ℕ}
    (hBase : 81 ≤ base) (hSpace : base+25*total+1 ≤ space) :
    let cursor := base+11*total
    let scatter := fun j => cursor+1+14*j
    let record := fun j => scatter j+6
    (∀ j < total, record j+8 ≤ space ∧ 81 ≤ scatter j) ∧
    (∀ i < total, ∀ j < total, Apart (scatter i) 6 (record j) 8) ∧
    (∀ i < total, ∀ j < total, i ≠ j → Apart (record i) 8 (record j) 8) ∧
    (∀ j < total, Outside (record j) 8 cursor ∧ Apart base (11*total) (record j) 8) := by
  intro cursor scatter record
  dsimp [cursor,scatter,record]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    omega
  · intro i hi j hj
    unfold Apart
    omega
  · intro i hi j hj hNe
    unfold Apart
    omega
  · intro j hj
    unfold Outside Apart
    omega

/-- The caller-resident row link and the two packed cleanup arguments. -/
structure SelectorHighCleanupReady {w : ℕ} (J : SelectorTileScheduledJob w)
    (m : ℤ → BitVec w) (row : ℤ) (record cut stop : ℕ) : Prop where
  rowLower : 81 ≤ row
  recordLower : 81 ≤ record
  rowFit : InRange w (row+10)
  ptrFit : InRange w ((record : ℤ)+6)
  countFit : InRange w ((record : ℤ)+7)
  linkCaller : J.b.RuntimeCallerCell J.p.start (row+10)
  ptrCaller : J.b.RuntimeCallerCell J.p.start ((record : ℤ)+6)
  countCaller : J.b.RuntimeCallerCell J.p.start ((record : ℤ)+7)
  link : m (row+10) = BitVec.ofInt w record
  ptr : m ((record : ℤ)+6) = BitVec.ofInt w cut
  count : m ((record : ℤ)+7) = BitVec.ofInt w (-(↑(stop-cut) : ℤ))

theorem SelectorHighCleanupReady.transport {w : ℕ} {J : SelectorTileScheduledJob w}
    {m next : ℤ → BitVec w} {row : ℤ} {record cut stop : ℕ}
    (h : SelectorHighCleanupReady J m row record cut stop)
    (hKeep : ∀ z : ℤ, 81 ≤ z → next z = m z) :
    SelectorHighCleanupReady J next row record cut stop :=
  { h with
    link := (hKeep _ (by have := h.rowLower; omega)).trans h.link
    ptr := (hKeep _ (by have := h.recordLower; omega)).trans h.ptr
    count := (hKeep _ (by have := h.recordLower; omega)).trans h.count }

/-- Read the selected entries, then reclaim the workspace described by
the current job's companion record. -/
theorem SelectorTileScheduledJob.runRelayedReadoutCleaned {w : ℕ}
    (J : SelectorTileScheduledJob w) (before after : List Instr)
    (original ready : ℤ → BitVec w) (row : ℤ) (t cut stop record : ℕ)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original ready row)
    (hCleanup : SelectorHighCleanupReady J original row record cut stop)
    (hCut : 81 ≤ cut) (hOrder : cut ≤ stop) (hArenaEnd : J.p.endAddress ≤ stop)
    (hw : 0 < w) (hTop : (stop : ℤ) < (2 : ℤ)^(w-1))
    (hOne : ready cONE = BitVec.ofInt w 1) (hZero : ready cZERO = 0)
    (hNeg : ready cNEG = BitVec.ofInt w (-1))
    (hSix : ready (cPool 6) = BitVec.ofInt w 6)
    (hSeven : ready (cPool 7) = BitVec.ofInt w 7)
    (hResults : 77 ≤ J.b.results) (hResultsEnd : J.b.results+J.b.count ≤ (cut : ℤ))
    (hIDsEnd : J.ids+J.b.count ≤ (cut : ℤ)) :
    let tile := selectorTileRuntimeBatch before.length
    let clean := selectorHighPackedArenaCleanup (before.length+1015)
    let P := before ++ tile ++ clean ++ after
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    ∃ out, exec P (t+(5*(stop-cut)+87)+tileFuel) before.length ready =
      exec P t (before.length+1106) out ∧
      (∀ j < J.b.count,
        out (J.ids+j) = BitVec.ofInt w (J.request j) ∧
        (out (J.b.results+j)).toInt = (J.A*J.B) (J.rows j) (J.cols j)) ∧
      (∀ x : ℕ, x < 77 ∨ cut ≤ x ∧ x < stop → out (x : ℤ) = 0) ∧
      (∀ x : ℕ, 81 ≤ x → (x < cut ∨ stop ≤ x) →
        J.b.RuntimeCallerCell J.p.start (x : ℤ) → out (x : ℤ) = original x) ∧
      (∀ z : ℤ, z < 0 → out z = ready z) ∧ SelectorTileBatchControlFrame ready out ∧
      (∀ j < J.b.count, J.b.requests+j < (cut : ℤ) →
        out (J.b.requests+j) = BitVec.ofInt w (J.b.source j)) ∧
      (∀ x : ℕ, stop ≤ x → J.d.Protected x → out (x : ℤ) = original x) := by
  intro tile clean P tileFuel
  let pre := before ++ tile
  have hPre : pre.length = before.length+1015 := by
    simp [pre,tile,selectorTileRuntimeBatch_length]
  obtain ⟨raw,hTile,hValues,hFrame,hNegative,hControl,hRequests,hSuffix⟩ :=
    J.runRelayedReadout before (clean ++ after) original ready row
      (t+(5*(stop-cut)+87)) hPrepared hRelay
  obtain ⟨out,hClean,hClear,hKeep,hOutside⟩ :=
    selectorHighPackedArenaCleanup_continue pre after raw t record cut stop row
      hCleanup.rowLower hCleanup.recordLower hCleanup.rowFit hCleanup.ptrFit hCleanup.countFit
      ((hControl _ (by decide) (by decide)).trans hRelay.cursor)
      ((hFrame _ (by have := hCleanup.rowLower; omega) hCleanup.linkCaller).trans hCleanup.link)
      ((hFrame _ (by have := hCleanup.recordLower; omega) hCleanup.ptrCaller).trans hCleanup.ptr)
      ((hFrame _ (by have := hCleanup.recordLower; omega) hCleanup.countCaller).trans hCleanup.count)
      hw hCut hOrder hTop ((hNegative _ (by decide)).trans hOne)
      ((hNegative _ (by decide)).trans hZero) ((hNegative _ (by decide)).trans hNeg)
      ((hNegative _ (by decide)).trans hSix) ((hNegative _ (by decide)).trans hSeven)
  have hClean' : exec P (t+(5*(stop-cut)+87)) (before.length+1015) raw =
      exec P t (before.length+1106) out := by
    simpa [P,pre,clean,hPre,Nat.add_assoc] using hClean
  have hTile' : exec P (t+(5*(stop-cut)+87)+tileFuel) before.length ready =
      exec P (t+(5*(stop-cut)+87)) (before.length+1015) raw := by
    simpa only [P,tile,tileFuel,List.append_assoc] using hTile
  have hKeepInt (z : ℤ) (hLo : 77 ≤ z) (hHi : z < (cut : ℤ)) : out z = raw z := by
    have h := hKeep z.toNat (by omega) (by omega)
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ z)] using h
  refine ⟨out,hTile'.trans hClean',?_,hClear,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hID := J.idsLower
    rw [hKeepInt (J.ids+j) (by omega) (by omega),
      hKeepInt (J.b.results+j) (by omega) (by omega)]
    exact hValues j hj
  · intro x hx hx' hCaller
    have h : out (x : ℤ) = raw x := by
      rcases hx' with hp | hp
      · exact hKeep x (by omega) hp
      · exact hOutside x (Or.inr (by exact_mod_cast hp))
    exact h.trans (hFrame x (by omega) hCaller)
  · intro z hz
    exact (hOutside z (Or.inl hz)).trans (hNegative z hz)
  · intro z hlo hhi
    exact (hKeepInt z hlo (by omega)).trans (hControl z hlo hhi)
  · intro j hj hEnd
    have hLo := J.b.requestLower
    have hState := J.state
    exact (hKeepInt _ (by omega) hEnd).trans (hRequests j hj)
  · intro x hx hDiv
    have hReq := J.reqEnd
    have hArena := J.p.start_le_endAddress
    exact (hOutside x (Or.inr (by exact_mod_cast hx))).trans
      (hSuffix x (Or.inr (hArenaEnd.trans hx)) hDiv (Or.inr (by omega)) (Or.inr (by omega)))

/-- The selector can return to an ordinary compiler frame when its arena is a
dead suffix of the live heap. The readout and cleanup establish all the word
bounds needed by the compiled continuation. -/
theorem SelectorTileScheduledJob.cleanedReadout_start {w : ℕ}
    (S : Setting w) (J : SelectorTileScheduledJob w)
    {depth pos stack stop : ℕ} {cmd : Stmt} {state : State}
    {original ready out : ℤ → BitVec w} {row : ℤ}
    (hStart : Start S depth cmd state pos stack ready)
    (hRelay : SelectorTileBatchRowReady original ready row)
    (hTailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x)
    (hStop : 81 ≤ stop)
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table)
    (hRequestWord : ∀ j < J.b.count, |J.request j| ≤ S.lim.word)
    (hProductWord : ∀ j < J.b.count, |(J.A*J.B) (J.rows j) (J.cols j)| ≤ S.lim.word)
    (hSourceWord : ∀ j < J.b.count, |J.b.source j| ≤ S.lim.word)
    (hValues : ∀ j < J.b.count,
      out (J.ids+j) = BitVec.ofInt w (J.request j) ∧
      (out (J.b.results+j)).toInt = (J.A*J.B) (J.rows j) (J.cols j))
    (hClear : ∀ x : ℕ, x < 77 ∨ J.p.start ≤ x ∧ x < stop → out (x : ℤ) = 0)
    (hKeep : ∀ x : ℕ, 81 ≤ x → (x < J.p.start ∨ stop ≤ x) →
      J.b.RuntimeCallerCell J.p.start (x : ℤ) → out (x : ℤ) = original x)
    (hNegative : ∀ z : ℤ, z < 0 → out z = ready z)
    (hControl : SelectorTileBatchControlFrame ready out)
    (hRequests : ∀ j < J.b.count, J.b.requests+j < (J.p.start : ℤ) →
      out (J.b.requests+j) = BitVec.ofInt w (J.b.source j))
    (hSuffix : ∀ x : ℕ, stop ≤ x → J.d.Protected x → out (x : ℤ) = original x) :
    Start S depth cmd {state with mem := selectorLowReentryHeap S.lim.space out} pos stack out := by
  apply selectorLowRawBoundedStart S hStart.toFramed hNegative
    hStart.codeAt hStart.below hStart.width hStart.bounded.1 _ hStart.room
  intro x hx
  have hUnchanged (he : out (x : ℤ) = ready x) : |(out (x : ℤ)).toInt| ≤ S.lim.word := by
    rw [he,hStart.rel.mem x hx,toInt_wd (S.fits.inRange (hStart.bounded.2 x))]
    exact hStart.bounded.2 x
  by_cases hTail : stop ≤ x
  · exact hUnchanged ((hSuffix x hTail (hTailDiv x hTail hx)).trans
      (hRelay.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))).symm)
  by_cases hDead : x < 77 ∨ J.p.start ≤ x
  · rw [hClear x (by omega)]
    have hWord := (abs_nonneg (state.loc 0)).trans (hStart.bounded.1 0)
    simpa using hWord
  by_cases hCtrl : x < 81
  · exact hUnchanged (hControl x (by omega) (by omega))
  by_cases hID : J.ids ≤ (x : ℤ) ∧ (x : ℤ) < J.ids+J.b.count
  · let j := ((x : ℤ)-J.ids).toNat
    have hj : j < J.b.count := by dsimp [j]; omega
    have he : (x : ℤ) = J.ids+j := by dsimp [j]; omega
    rw [he,(hValues j hj).1,toInt_wd (S.fits.inRange (hRequestWord j hj))]
    exact hRequestWord j hj
  by_cases hResult : J.b.results ≤ (x : ℤ) ∧ (x : ℤ) < J.b.results+J.b.count
  · let j := ((x : ℤ)-J.b.results).toNat
    have hj : j < J.b.count := by dsimp [j]; omega
    have he : (x : ℤ) = J.b.results+j := by dsimp [j]; omega
    rw [he,(hValues j hj).2]
    exact hProductWord j hj
  by_cases hReq : J.b.requests ≤ (x : ℤ) ∧ (x : ℤ) < J.b.requests+J.b.count
  · let j := ((x : ℤ)-J.b.requests).toNat
    have hj : j < J.b.count := by dsimp [j]; omega
    have he : (x : ℤ) = J.b.requests+j := by dsimp [j]; omega
    rw [he,hRequests j hj (by omega),toInt_wd (S.fits.inRange (hSourceWord j hj))]
    exact hSourceWord j hj
  have hDiv : J.d.Protected x := by
    refine ⟨by omega,?_⟩
    rcases hTable with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  apply hUnchanged
  exact (hKeep x (by omega) (Or.inl (by omega))
    ⟨by omega,by omega,hDiv,Or.inr (by omega),by omega,by omega⟩).trans
    (hRelay.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))).symm

/-- Link a scheduled tile to a compiled continuation in the same heap.
The arena starts at the cleanup cut and may contain live inputs before the
tile runs. Its suffix is reclaimed only after the selected entries are read. -/
theorem SelectorTileScheduledJob.runCleanedToStart {w : ℕ}
    (S : Setting w) (J : SelectorTileScheduledJob w) (before after : List Instr)
    (original ready : ℤ → BitVec w) (row : ℤ) (t stop record : ℕ)
    {depth stack : ℕ} {cmd : Stmt} {state : State}
    (hCode : S.code = before ++ selectorTileRuntimeBatch before.length ++
      selectorHighPackedArenaCleanup (before.length+1015) ++ after)
    (hStart : Start S depth cmd state (before.length+1106) stack ready)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original ready row)
    (hCleanup : SelectorHighCleanupReady J original row record J.p.start stop)
    (hPool : 7 ≤ S.disp)
    (hArenaEnd : J.p.endAddress ≤ stop)
    (hTailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x)
    (hTop : (stop : ℤ) < (2 : ℤ)^(w-1))
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table)
    (hResults : 77 ≤ J.b.results) (hIDsEnd : J.ids+J.b.count ≤ (J.p.start : ℤ))
    (hResultsEnd : J.b.results+J.b.count ≤ (J.p.start : ℤ))
    (hRequestWord : ∀ j < J.b.count, |J.request j| ≤ S.lim.word)
    (hProductWord : ∀ j < J.b.count, |(J.A*J.B) (J.rows j) (J.cols j)| ≤ S.lim.word)
    (hSourceWord : ∀ j < J.b.count, |J.b.source j| ≤ S.lim.word) :
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    ∃ out, exec S.code (t+(5*(stop-J.p.start)+87)+tileFuel) before.length ready =
      exec S.code t (before.length+1106) out ∧
      Start S depth cmd {state with mem := selectorLowReentryHeap S.lim.space out}
        (before.length+1106) stack out ∧
      (∀ j < J.b.count,
        out (J.ids+j) = BitVec.ofInt w (J.request j) ∧
        (out (J.b.results+j)).toInt = (J.A*J.B) (J.rows j) (J.cols j)) ∧
      (∀ x : ℕ, 81 ≤ x → x < J.p.start →
        J.b.RuntimeCallerCell J.p.start (x : ℤ) → out (x : ℤ) = original x) ∧
      SelectorTileBatchControlFrame ready out ∧
      (∀ x : ℕ, stop ≤ x → J.d.Protected x → out (x : ℤ) = original x) := by
  intro tileFuel
  have hw := J.d.word
  have hOrder := J.p.start_le_endAddress.trans hArenaEnd
  obtain ⟨out,hExec,hValues,hClear,hKeep,hNegative,hControl,hRequests,hSuffix⟩ :=
    J.runRelayedReadoutCleaned before after original ready row t J.p.start stop record
      hPrepared hRelay hCleanup J.arenaLower hOrder hArenaEnd hw hTop
      hStart.rel.one hStart.rel.zero hStart.rel.neg (hStart.rel.pool 6 (by omega))
      (hStart.rel.pool 7 hPool) hResults hResultsEnd hIDsEnd
  refine ⟨out,by simpa only [hCode,tileFuel] using hExec,?_,hValues,?_,hControl,hSuffix⟩
  · exact J.cleanedReadout_start S hStart hRelay hTailDiv (J.arenaLower.trans hOrder)
      hTable hRequestWord hProductWord hSourceWord hValues hClear hKeep hNegative hControl hRequests hSuffix
  · exact fun x hx hCut => hKeep x hx (Or.inl hCut)

/-- With fixed base dimensions, clearing one complete arena costs at most
a constant times the same depth-times-rank power used by the tile core. -/
theorem SelectorTileArena.highCleanupFuel_le (p : SelectorTileArena) (r : ℕ) (hr : 0 < r)
    (hl : p.leftWidth ≤ r) (hh : p.rightWidth ≤ r) (ho : p.outWidth ≤ r) (hq : p.rank ≤ r) :
    5*(p.endAddress-p.start)+87 ≤
      5*(53+3*r*r+4*r)+87+5*(21+90*(1+2*r))*((p.depth+1)*r^p.depth) := by
  have h := p.endAddress_le r hr hl hh ho hq
  rw [Nat.mul_assoc 5 (21+90*(1+2*r)) ((p.depth+1)*r^p.depth)]
  omega

end APSPResearch

end

/-! ### merged from `SelectorHighProductWitnessCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate

theorem selectorLocalInventoryPower {D weight : ℝ}
    (hD : 1 < D) (hweight : 0 < weight) :
    D^(Real.log weight/Real.log D) = weight := by
  have hDpos : 0 < D := zero_lt_one.trans hD
  have hlog : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  rw [Real.rpow_def_of_pos hDpos]
  have hmul : Real.log D*(Real.log weight/Real.log D) = Real.log weight := by
    field_simp
  rw [hmul, Real.exp_log hweight]

/-- Transfer an executable grouped cost from the exact padded local
scale to the two saved trial exponents. Startup can spend the
descendant inventory allowance, while reads keep their original rate. -/
theorem selectorHighProductGroupedCost_of_modulusBound_le
    {x : OracleInst} {cost : ℝ} (hp : 0 < x.p) (index : ℕ)
    (phase A startup reads δ ε Cs Us Ur C : ℝ)
    (hn : 1 ≤ x.n) (hBlock : x.s = fullFoldWitnessBlock x.n)
    (hPhase : 0 ≤ phase) (hA : 1 ≤ A) (hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hδcap : δ+ε ≤ 1/10^10)
    (hStartPos : 0 ≤ startup+δ) (hReadPos : 0 ≤ reads+δ)
    (hStart : startup ≤ savedHighProductStartupBudget) (hRead : reads ≤ savedHighSparseReadBudget) :
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(ε-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
    cost ≤ C*(Us*D^(startup+δ)+Ur*D^(reads+δ)) →
    cost ≤ C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  intro D hUs hUr hBound
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hUsScaled : Us*D^(-ε) ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(-savedHighProductPrimeGain) := by
    have h := mul_le_mul_of_nonneg_right hUs (Real.rpow_nonneg hDpos.le (-ε))
    rw [mul_assoc _ (D^(ε-savedHighProductPrimeGain)), ← Real.rpow_add hDpos,
      show ε-savedHighProductPrimeGain+ -ε = -savedHighProductPrimeGain by ring] at h
    exact h
  have hReadBudget : reads-ε ≤ savedHighSparseReadBudget := by
    change reads ≤ _ at hRead
    linarith only [hRead,hε]
  have hStartNonneg : 0 ≤ startup+(δ+ε) := by
    change 0 ≤ startup+δ at hStartPos
    linarith only [hStartPos,hε]
  have eStartup : (Us*D^(-ε))*D^(startup+(δ+ε)) = Us*D^(startup+δ) := by
    rw [mul_assoc, ← Real.rpow_add hDpos, show -ε+(startup+(δ+ε)) = startup+δ by ring]
  have eReads : reads-ε+(δ+ε) = reads+δ := by ring
  have hTrial := selectorHighProductTrialShape_of_modulusBound_le (index := index) hn hp hBlock phase A
    hPhase hA hP startup (reads-ε) (δ+ε) Cs (Us*D^(-ε)) Ur
    hCs hStartNonneg (by rw [eReads]; exact hReadPos) hStart hReadBudget hδcap hUsScaled hUr
  change (Us*D^(-ε))*D^(startup+(δ+ε))+Ur*D^(reads-ε+(δ+ε)) ≤ _ at hTrial
  rw [eStartup,eReads] at hTrial
  exact hBound.trans (mul_le_mul_of_nonneg_left hTrial hC)

/-- Price the grouped executable core with the trial modulus bounded separately. -/
theorem selectorHighProductCoreFuel_of_modulusBound_le {w : ℕ} {G : Type} {T : Type*}
    (i k j rank : ℕ) (a b W Z δ ε Cs : ℝ)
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
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
        ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
        C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
          2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  obtain ⟨C,hC,hGrouped⟩ := selectorHighProductCoreGroupedFuel_le (w := w) (G := G) (T := T)
    i k j rank a b W Z δ hk hZ hδ ha hb hW hs hr hLeft hRight hOut hRank
  refine ⟨C,hC,?_⟩
  intro x hp index phase A hn hpGT hBlock hPhase hA hP D
    groups tiles rows inner jobs maxInner B R U Us Ur hmaxPos hmaxCap hInner hJobs hJobsUpper
    hUsPos hUrPos hBases hRequests hUs hUr hStartPos hReadPos hStart hRead hTiles job leftFuel rightFuel hJob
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
    hDgt.le hmaxPos hmaxCap hInner hJobs hJobsUpper hB hR hTiles job leftFuel rightFuel hJob
  have eS : U+(bs+B)+Z*(W-b-1)+δ = bs+(U+B+Z*(W-b-1)+δ) := by ring
  have eR : U+(rs+R)+Z*(W-b-a)+δ = rs+(U+R+Z*(W-b-a)+δ) := by ring
  rw [eS,eR,Real.rpow_add hDpos bs,Real.rpow_add hDpos rs,hbs,hrs] at hBound
  exact selectorHighProductGroupedCost_of_modulusBound_le hp index phase A
    (U+B+Z*(W-b-1)) (U+R+Z*(W-b-a)) δ ε Cs Us Ur C hn hBlock hPhase hA hP
    hCs hC hε hδcap hStartPos hReadPos hStart hRead hUs hUr hBound

/-- Apply the grouped executable rank-core bound with an independent
rounding allowance for descendant inventory. Only startup spends this
allowance, and the combined startup allowance fits the saved reserve. -/
theorem selectorHighProductWitnessCoreFuel_withDescendantSlack_le {w : ℕ} {G : Type} {T : Type*}
    (cutoff gapBits i k j rank : ℕ) (a b W Z δ ε Cs : ℝ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (hCs : 0 ≤ Cs)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hε : 0 ≤ ε) (hδcap : δ+ε ≤ 1/10^10)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (index : ℕ),
      1 ≤ x.n → 1 < x.p → x.s = fullFoldWitnessBlock x.n →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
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
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
        ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
        C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
          2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  obtain ⟨C,hC,hCore⟩ := selectorHighProductCoreFuel_of_modulusBound_le (w := w) (G := G) (T := T)
    i k j rank a b W Z δ ε Cs hCs hk hZ hδ hε hδcap ha hb hW hs hr hLeft hRight hOut hRank
  refine ⟨C,hC,?_⟩
  intro x hp factors index hn hpGT hBlock hProd hLen hPool D phase A
  obtain ⟨_,hMod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcut hgap factors hLen hPool
  have hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase :=
    (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans hMod
  have hA : 1 ≤ A := by
    unfold A
    have hb : (1 : ℝ) ≤ 4*cutoff+144*gapBits := by
      have h := (show (2 : ℝ) ≤ cutoff by exact_mod_cast hcut)
      linarith only [h, Nat.cast_nonneg (α := ℝ) gapBits]
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb fullFoldWitnessPrimeRounds
  exact hCore x hp index phase A hn hpGT hBlock (by unfold phase fullFoldWitnessBlockExponent; positivity)
    hA hP

/-- Apply the grouped executable rank-core bound to a full witness trial.
The two weighted inventories describe the actual padded group sums: total
bases measured against the descendant startup inventory, and total routed
rows measured against the block-major read inventory. The tensor setup
coefficient is uniform across the trial dimension and its prime phase. -/
theorem selectorHighProductWitnessCoreFuel_le {w : ℕ} {G : Type} {T : Type*}
    (cutoff gapBits i k j rank : ℕ) (a b W Z δ Cs : ℝ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (hCs : 0 ≤ Cs)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hδcap : δ ≤ 1/10^10)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (index : ℕ),
      1 ≤ x.n → 1 < x.p → x.s = fullFoldWitnessBlock x.n →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
      ∀ (groups : Finset G) (tiles : G → Finset T) (rows inner : G → ℕ)
        (jobs maxInner : ℕ) (B R U Us Ur : ℝ),
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (∀ g ∈ groups, 0 < inner g ∧ inner g ≤ maxInner) →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^U →
      0 < Us → 0 < Ur →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ Us*D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ Ur*D^R →
      Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
        D^(-savedHighProductPrimeGain) →
      Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
      0 ≤ U+B+Z*(W-b-1)+δ → 0 ≤ U+R+Z*(W-b-a)+δ →
      U+B+Z*(W-b-1) ≤ savedHighProductStartupBudget →
      U+R+Z*(W-b-a) ≤ savedHighSparseReadBudget →
      (∀ g ∈ groups, (tiles g).card ≤
        (rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)) →
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
        ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
        C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
          2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  simpa only [add_zero, zero_sub] using
    (selectorHighProductWitnessCoreFuel_withDescendantSlack_le (w := w) (G := G) (T := T)
      cutoff gapBits i k j rank a b W Z δ 0 Cs hcut hgap hCs hk hZ hδ (by norm_num)
      (by simpa only [add_zero] using hδcap) ha hb hW hs hr hLeft hRight hOut hRank)

end APSPResearch

end

/-! ### merged from `SelectorHighProductHostBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- Bound the executable high product against the host's input-dependent prime floor. -/
theorem selectorHighProductHostCoreFuel_le {w : ℕ} {G : Type} {T : Type*}
    (threshold inflation degree i k j rank : ℕ) (a b W Z δ ε Cs : ℝ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation)
    (hCs : 0 ≤ Cs)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hε : 0 ≤ ε) (hδcap : δ+ε ≤ 1/10^10)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ) (factors : List ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n →
      1 ≤ x.U → 3*x.U ≤ n^degree → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
        (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds))) →
      let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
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
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
        ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
        K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
          K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) := by
  obtain ⟨C,hC,hCore⟩ := selectorHighProductCoreFuel_of_modulusBound_le (w := w) (G := G) (T := T)
    i k j rank a b W Z δ ε Cs hCs hk hZ hδ hε hδcap ha hb hW hs hr hLeft hRight hOut hRank
  let loss : ℝ := 1/10^15
  have hLoss : 0 < loss := by norm_num [loss]
  refine ⟨C*(2*Cs+128),by positivity,?_⟩
  filter_upwards [fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation
    hLoss,eventually_ge_atTop (1 : ℕ)] with n hMod hn
  intro x hp index factors hx hp' hs hU hDegree hProd hLen hPool phase D
    groups tiles rows inner jobs maxInner B R U Us Ur hMax hMaxCap hInner hJobs hJobsUpper
    hUsPos hUrPos hBases hRequests hUs hUr hStartPos hReadPos hStart hRead hTiles job leftFuel rightFuel hJob
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos := zero_lt_one.trans_le hnR
  let A := (n : ℝ)^loss
  have hA : 1 ≤ A := Real.one_le_rpow hnR hLoss.le
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase := by
    rw [hx,mul_comm A,show A = (n : ℝ)^loss from rfl,← Real.rpow_add hnPos]
    exact (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans
      (hMod (3*x.U) hDegree (by omega) factors hLen hPool).2
  have h := hCore x hp index phase A (by rwa [hx]) hp' (by rwa [hx]) hPhase hA hP
    groups tiles rows inner jobs maxInner B R U Us Ur hMax hMaxCap hInner hJobs hJobsUpper
    hUsPos hUrPos hBases hRequests hUs hUr hStartPos hReadPos hStart hRead hTiles job leftFuel rightFuel hJob
  rw [hx] at h
  refine h.trans ?_
  rw [mul_add]
  apply add_le_add
  · calc
      _ = (C*(2*Cs))*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+loss) := by
        rw [Real.rpow_add hnPos]; unfold A; ring
      _ ≤ _ := mul_le_mul (by nlinarith only [hC])
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [loss]))
        (by positivity) (by positivity)
  · calc
      _ = (C*128)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+2*loss) := by
        rw [Real.rpow_add hnPos]
        have hSquare : A^2 = (n : ℝ)^(2*loss) := by
          unfold A
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
          norm_num
        rw [mul_pow,hSquare]
        ring
      _ ≤ _ := mul_le_mul (by nlinarith only [hC,mul_nonneg hC hCs])
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [loss]))
        (by positivity) (by positivity)

/-- Turn the joint core bound into two natural-valued host ledger entries
without charging the same fuel twice. Rounding adds at most one to each bound. -/
theorem selectorHighProductHostCore_split {core : ℕ} {startup reads : ℝ}
    (hStartup : 0 ≤ startup) (hReads : 0 ≤ reads)
    (hCore : (core : ℝ) ≤ startup+reads) :
    ∃ startupFuel readFuel : ℕ, startupFuel+readFuel = core ∧
      (startupFuel : ℝ) ≤ startup+1 ∧ (readFuel : ℝ) ≤ reads+1 := by
  let S := ⌈startup⌉₊
  let R := ⌈reads⌉₊
  have hRounded : core ≤ S+R := by
    exact_mod_cast hCore.trans (add_le_add (Nat.le_ceil startup) (Nat.le_ceil reads))
  let s := min core S
  have hS : s ≤ S := min_le_right _ _
  have hs : s ≤ core := min_le_left _ _
  have hR : core-s ≤ R := by
    unfold s
    omega
  refine ⟨s,core-s,by omega,?_,?_⟩
  · exact (Nat.cast_le.mpr hS).trans (Nat.ceil_lt_add_one hStartup).le
  · exact (Nat.cast_le.mpr hR).trans (Nat.ceil_lt_add_one hReads).le

/-- The saved host rates absorb the conversion from the real joint bound
to natural fuel entries with a uniform increment of the coefficient. -/
theorem selectorHighProductHostCore_split_saved {n core : ℕ} {phase K : ℝ}
    (hn : 1 ≤ n) (hPhase : 0 ≤ phase) (hK : 0 ≤ K)
    (hCore : (core : ℝ) ≤
      K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
      K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12))) :
    ∃ startupFuel readFuel : ℕ, startupFuel+readFuel = core ∧
      (startupFuel : ℝ) ≤ (K+1)*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) ∧
      (readFuel : ℝ) ≤ (K+1)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hStartBudget : 0 ≤ savedHighProductStartupBudget := by
    unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  have hStart : 0 ≤ savedHighProductPerTrialStartupExponent phase := by
    refine le_trans ?_ (savedHighProductStartupExponent_le phase 0 0 hPhase hStartBudget (by norm_num))
    rw [add_zero]
    change 0 ≤ 3-fullFoldWitnessBlockExponent+phase-
      (fullFoldWitnessBlockExponent+phase)*savedHighProductPrimeGain+(fullFoldWitnessBlockExponent+phase)*0
    have hg := mul_le_mul_of_nonneg_left savedHighProductPrimeGain_le_one (add_nonneg hb hPhase)
    norm_num [fullFoldWitnessBlockExponent] at hg ⊢
    linarith only [hg]
  have hRead : 0 ≤ savedHighSparsePerTrialReadExponent phase := by
    refine le_trans ?_ (savedHighSparseRowsExponent_le_read phase hPhase)
    norm_num [fullFoldWitnessBlockExponent]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.one_le_rpow hnR (add_nonneg hStart (by norm_num : (0 : ℝ) ≤ 1/(2*10^12)))
  have hr := Real.one_le_rpow hnR (add_nonneg hRead (by norm_num : (0 : ℝ) ≤ 1/(2*10^12)))
  obtain ⟨s,r,hEq,hS,hR⟩ := selectorHighProductHostCore_split
    (mul_nonneg hK (zero_le_one.trans hs)) (mul_nonneg hK (zero_le_one.trans hr)) hCore
  refine ⟨s,r,hEq,hS.trans ?_,hR.trans ?_⟩
  · rw [add_mul,one_mul]
    exact add_le_add_right hs _
  · rw [add_mul,one_mul]
    exact add_le_add_right hr _

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryPreparedBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The raw row bank injects into the same cap-constrained rank space
used by the dictionary schedule. -/
theorem selectorHighDictionaryRawRows_le_cappedCount {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) :
    12^L ≤ ∑ code, alignedMaskBlockSize sites cap code := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let raw := selectorHighDictionaryRawOrder L firstNormal
  let enc := selectorHighDictionaryRawEncoding sites cap (selectorHighDictionaryHalfNormal L firstNormal)
  let f := rank ∘ enc ∘ raw
  have hf : Function.Injective f :=
    rank.injective.comp (enc.injective.comp raw.injective)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem selectorHighDictionaryLogBound {n V : ℕ} (hV : V ≤ 4^n) :
    Nat.log 2 (V+1) ≤ 2*n+1 := by
  have hPow : (2 : ℕ)^(2*n) = 4^n := by rw [pow_mul]; rfl
  have hPos : 0 < (2 : ℕ)^(2*n) := by positivity
  have hLt : V+1 < 2^(2*n+1+1) := by
    rw [pow_succ,pow_succ]
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hLt)

/-- Charge all prepared coordinate work to the capped ranks with cubic
overhead in the number of coordinates. This includes both limit slabs. -/
theorem selectorHighPreparedDictionaryScheduleTime_le {n count levels V bits : ℕ}
    (hLevels : levels ≤ n+2) (hV : V ≤ 4^n) (hBits : bits ≤ 2*n+1) :
    selectorHighDictionaryOrientedLimitTablesTime n +
        selectorHighDictionaryScheduleTime n count levels V bits + 60 ≤
      6000*(count+1)*(n+1)^3 := by
  have hLog := selectorHighDictionaryLogBound hV
  have hInner :
      n*(172*Nat.log 2 (V+1)+116*bits+1510)+70*levels+2455 ≤
        n*(172*(2*n+1)+116*(2*n+1)+1510)+70*(n+2)+2455 := by
    gcongr
  rw [selectorHighDictionaryOrientedLimitTablesTime,selectorHighDictionaryLimitTablesTime_eq,
    selectorHighDictionaryScheduleTime_eq]
  have hStep := Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left count hInner) 275)
  refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hStep 20) _) 60).trans ?_
  nlinarith [Nat.zero_le n,Nat.zero_le count,Nat.zero_le (n*n),
    Nat.zero_le (n*n*n),Nat.zero_le (count*n*n),Nat.zero_le (count*n*n*n),
    Nat.zero_le (count*n)]

open Filter in
/-- Price a batch of prepared dictionary sweeps from its total capped
rank count. The bound is uniform in the exponent of that count. -/
theorem selectorHighPreparedDictionaryBatchTime_le {Job : Type*}
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (jobs : Finset Job)
      (width count levels V bits : Job → ℕ) (C exponent : ℝ),
      (∀ j ∈ jobs, (width j : ℝ)+1 ≤ D*Real.log N) →
      (∀ j ∈ jobs, levels j ≤ width j+2 ∧ V j ≤ 4^width j ∧ bits j ≤ 2*width j+1) →
      (∑ j ∈ jobs, ((count j : ℝ)+1)) ≤ C*(N : ℝ)^exponent →
      (∑ j ∈ jobs, ((selectorHighDictionaryOrientedLimitTablesTime (width j) +
        selectorHighDictionaryScheduleTime (width j) (count j) (levels j) (V j) (bits j)+60 : ℕ) : ℝ)) ≤
        (6000*D^3*C)*(N : ℝ)^(exponent+δ) := by
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 3 hδ).eventuallyLE
  filter_upwards [hLog,eventually_ge_atTop (2 : ℕ)] with N hLog hN
  intro jobs width count levels V bits C exponent hWidth hParams hCount
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLog' : Real.log N ^ (3 : ℕ) ≤ (N : ℝ)^δ := by
    rw [← Real.rpow_natCast]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hNpos.le δ)] using hLog)
  have hWidthPow (j : Job) (hj : j ∈ jobs) :
      ((width j : ℝ)+1)^3 ≤ D^3*(N : ℝ)^δ := by
    calc
      _ ≤ (D*Real.log N)^3 := pow_le_pow_left₀ (by positivity) (hWidth j hj) _
      _ = D^3*Real.log N^3 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog' (by positivity)
  calc
    _ ≤ ∑ j ∈ jobs, (6000*D^3*(N : ℝ)^δ)*((count j : ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hl,hV,hb⟩ := hParams j hj
      have hFuel := selectorHighPreparedDictionaryScheduleTime_le (count := count j) hl hV hb
      refine (by exact_mod_cast hFuel : _ ≤ 6000*((count j : ℝ)+1)*((width j : ℝ)+1)^3).trans ?_
      calc
        _ ≤ 6000*((count j : ℝ)+1)*(D^3*(N : ℝ)^δ) :=
          mul_le_mul_of_nonneg_left (hWidthPow j hj) (by positivity)
        _ = _ := by ring
    _ = (6000*D^3*(N : ℝ)^δ)*(∑ j ∈ jobs, ((count j : ℝ)+1)) := by rw [Finset.mul_sum]
    _ ≤ (6000*D^3*(N : ℝ)^δ)*(C*(N : ℝ)^exponent) :=
      mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = _ := by rw [Real.rpow_add hNpos]; ring

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The exact composed fuel of the power, descriptor, raw-row,
rank-map, and seed-scatter calls. -/
def selectorHighDictionaryPoweredSeedTime (L V bits binLen capLen operandFuel : ℕ)
    (firstNormal : Bool) : ℕ :=
  selectorHighDictionaryRawPowersTime L binLen +
    (selectorHighDictionaryRawDescriptorsTime (12^L) +
      (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix firstNormal^L)
          (selectorHighDictionaryRawRadix (!firstNormal)^L)
          (selectorHighDictionaryRawRowTime L V bits) +
        selectorHighDictionarySeedMappedTime (L+L) capLen (12^L) operandFuel +115) +125) +160

/-- Either orientation fits the fuel of the orientation that enumerates
the radix-four half in the outer loop. -/
theorem selectorHighDictionaryPoweredSeedTime_le_normalFirst
    (L V bits binLen capLen operandFuel : ℕ) (firstNormal : Bool) :
    selectorHighDictionaryPoweredSeedTime L V bits binLen capLen operandFuel firstNormal ≤
      selectorHighDictionaryPoweredSeedTime L V bits binLen capLen operandFuel true := by
  cases firstNormal
  · unfold selectorHighDictionaryPoweredSeedTime
    rw [selectorHighDictionaryRawRowsTime_eq,selectorHighDictionaryRawRowsTime_eq]
    simp only [selectorHighDictionaryRawRadix, Bool.false_eq_true, ite_false, ite_true]
    have h := Nat.mul_le_mul_left 90 (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) L)
    omega
  · exact le_rfl

/-- With a local cubic reader budget, the full seed is charged per
capped rank at the same logarithmic degree as the prepared sweep. -/
theorem selectorHighDictionaryPoweredSeedTime_le
    {L V bits binLen capLen operandFuel K : ℕ} (firstNormal : Bool)
    (hV : V ≤ 4^(L+L)) (hBits : bits ≤ 2*(L+L)+1)
    (hBin : binLen ≤ K*(L+L+1)) (hCap : 12^L ≤ capLen)
    (hRead : operandFuel ≤ K*(L+L+1)^3) :
    selectorHighDictionaryPoweredSeedTime L V bits binLen capLen operandFuel firstNormal ≤
      (7000+selectorHighOperandRecordTime+18*K)*(capLen+1)*(L+L+1)^3 := by
  let D := L+L+1
  let raw := 12^L
  let first := selectorHighDictionaryRawRadix firstNormal^L
  have hD : 1 ≤ D := by unfold D; omega
  have hDL : L ≤ D := by unfold D; omega
  have hD2 : D ≤ D^2 := by simpa only [pow_two,mul_one] using Nat.mul_le_mul_left D hD
  have hD3 : D^2 ≤ D^3 := by rw [show D^3 = D^2*D from pow_succ D 2]; simpa only [mul_one] using Nat.mul_le_mul_left (D^2) hD
  have hFirst : first ≤ raw := by
    dsimp only [raw,first]
    rw [← selectorHighDictionaryRawCount_eq L firstNormal]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by cases firstNormal <;> decide) _)
  have hLog := selectorHighDictionaryLogBound hV
  have hDigit : selectorHighOwnerCatalogDigitBudget V bits ≤ 550*D := by
    unfold selectorHighOwnerCatalogDigitBudget exactQuotientTime D
    omega
  have hRow : selectorHighDictionaryRawRowTime L V bits+65 ≤ 1500*D^2 := by
    unfold selectorHighDictionaryRawRowTime selectorHighOwnerCatalogDecodeTime
    have hStep := Nat.mul_le_mul hDL (Nat.add_le_add_right hDigit 30)
    nlinarith only [hStep,hD,Nat.zero_le D,hD2]
  have hPower : selectorHighDictionaryRawPowersTime L binLen ≤ (140+17*K)*D := by
    unfold selectorHighDictionaryRawPowersTime powTableTime
    have hBin' : 17*binLen ≤ 17*(K*D) := Nat.mul_le_mul_left _ hBin
    nlinarith only [hDL,hD,hBin']
  have hRow' : selectorHighDictionaryRawRowTime L V bits+65 ≤ 1500*D^3 :=
    hRow.trans (Nat.mul_le_mul_left _ hD3)
  have hPower' : selectorHighDictionaryRawPowersTime L binLen ≤ (140+17*K)*D^3 :=
    hPower.trans (Nat.mul_le_mul_left _ (hD2.trans hD3))
  have hRead' : operandFuel ≤ K*D^3 := hRead
  have hTime : selectorHighDictionaryPoweredSeedTime L V bits binLen capLen operandFuel firstNormal ≤
      (140+17*K)*D^3+(capLen*(selectorHighOperandRecordTime+95)+25)+
      (capLen*(1500*D^3)+90*capLen+25)+
      (capLen*(50*(L+L)+90)+25+(13*capLen+6+capLen*(K*D^3+120)+60)+65)+115+125+160 := by
    unfold selectorHighDictionaryPoweredSeedTime selectorHighDictionaryRawDescriptorsTime
    rw [selectorHighDictionaryRawRowsTime_eq]
    unfold selectorHighDictionarySeedMappedTime selectorHighDictionarySeedMapTime
      selectorHighDictionarySeedScatterTime fillTime walshWeightedReadJobTime
    dsimp only [raw,first] at hFirst
    have hF := hFirst.trans hCap
    have hA := Nat.mul_le_mul hCap hRow'
    have hB := Nat.mul_le_mul_right (50*(L+L)+90) hCap
    have hC := Nat.mul_le_mul hCap (Nat.add_le_add_right hRead' 120)
    have hE := Nat.mul_le_mul_right (selectorHighOperandRecordTime+95) hCap
    have hF' := Nat.mul_le_mul_left 90 hF
    rw [show operandFuel+65+55 = operandFuel+120 by omega]
    omega
  change _ ≤ (7000+selectorHighOperandRecordTime+18*K)*(capLen+1)*D^3
  refine hTime.trans ?_
  have hDpositive : 1 ≤ D^3 := hD.trans (hD2.trans hD3)
  have hl : L+L ≤ D^3 := (show L+L ≤ D by unfold D; omega).trans (hD2.trans hD3)
  have hVolume : capLen ≤ capLen*D^3 := by simpa using Nat.mul_le_mul_left capLen hDpositive
  have hDim : capLen*(L+L) ≤ capLen*D^3 := Nat.mul_le_mul_left capLen hl
  have hRecord : capLen*selectorHighOperandRecordTime ≤
      capLen*selectorHighOperandRecordTime*D^3 := by
    simpa using Nat.mul_le_mul_left (capLen*selectorHighOperandRecordTime) hDpositive
  nlinarith only [hDpositive,hVolume,hDim,hRecord,Nat.zero_le (capLen*D^3),
    Nat.zero_le (capLen*K*D^3),Nat.zero_le (K*D^3),
    Nat.zero_le (selectorHighOperandRecordTime*D^3)]

/-- Use the concrete locator reader in the seed budget, with its levels
and rank-bit width measured against the local raw half length. -/
theorem selectorHighDictionaryConcreteSeedReaderTime_le
    {M k maskLevels bits maskScale bitScale : ℕ}
    (hMask : maskLevels ≤ maskScale*(M+k+1)) (hBits : bits ≤ bitScale*(M+k+1)) :
    walshConcreteLocatorWeightedTime M k maskLevels bits ≤
      (9500+140*maskScale+216*bitScale)*((M+k)+(M+k)+1)^3 := by
  let L := M+k
  have hLog : Nat.log 2 (2^L) = L := Nat.log_pow (by decide) _
  have hM : M ≤ 3*(Nat.log 2 (2^L)+1) := by rw [hLog]; unfold L; omega
  have hk : k ≤ 3*(Nat.log 2 (2^L)+1) := by rw [hLog]; unfold L; omega
  have hBudget := walshConcreteLocatorWeightedTime_logSq_le hM hk
    (maskScale := maskScale) (bitScale := bitScale) (by simpa only [hLog] using hMask)
    (by simpa only [hLog] using hBits)
  rw [hLog] at hBudget
  refine hBudget.trans (Nat.mul_le_mul_left _ ?_)
  have hD : L+1 ≤ L+L+1 := by omega
  have hSquare := Nat.pow_le_pow_left hD 2
  have hCube : (L+L+1)^2 ≤ (L+L+1)^3 := by
    rw [show (L+L+1)^3 = (L+L+1)^2*(L+L+1) from pow_succ _ 2]
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact hSquare.trans hCube

/-- Regional cap checking fits the existing cubic per-row allowance
for high dictionary seeds. -/
theorem selectorHighDictionaryRegionalSeedReaderTime_le
    {M k regions regionScale readTick readScale : ℕ}
    (hRegions : regions ≤ regionScale*(M+k+1))
    (hRead : readTick ≤ readScale*((M+k)+(M+k)+1)^3) :
    selectorLowRegionalCroppedOperandTime regions (M+k) readTick ≤
      (325*regionScale+120+readScale)*((M+k)+(M+k)+1)^3 := by
  let D := (M+k)+(M+k)+1
  have hCrop := selectorLowRegionalCrop_time_le (regions := regions) (len := M+k)
    (readTick := 0) (L := D) (rScale := regionScale) (lenScale := 1) (readScale := 0)
    (by dsimp [D]; omega)
    (hRegions.trans (Nat.mul_le_mul_left _ (by dsimp [D]; omega)))
    (by simp [D]; omega) (by simp)
  have hCube : D^2 ≤ D^3 := by
    rw [pow_succ D 2]
    exact Nat.le_mul_of_pos_right _ (by dsimp [D]; omega)
  have hOverhead : selectorLowRegionalCapsTime regions (M+k)+90 ≤ (325*regionScale+120)*D^3 :=
    (by simpa [selectorLowRegionalCroppedOperandTime, Nat.mul_comm regionScale 325] using hCrop
      : selectorLowRegionalCapsTime regions (M+k)+90 ≤ (325*regionScale+120)*D^2).trans
      (Nat.mul_le_mul_left _ hCube)
  unfold selectorLowRegionalCroppedOperandTime
  change selectorLowRegionalCapsTime regions (M+k)+readTick+90 ≤
    (325*regionScale+120+readScale)*D^3
  rw [Nat.add_mul]
  calc
    _ = (selectorLowRegionalCapsTime regions (M+k)+90)+readTick := by omega
    _ ≤ _ := Nat.add_le_add hOverhead hRead

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryWitnessBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- The real padded middle width determines the coordinate count of each
dictionary table. Its rounded dimensions still have logarithmic width. -/
theorem selectorHighDictionaryWitnessWidth_le {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 2 ≤ x.n) (hs : x.s ≤ x.n) (hP : x.p ≤ x.n^2) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
    (2*L+1 : ℝ) ≤ (140/Real.log 2)*Real.log x.n := by
  intro M L
  let E := Nat.log 2 x.n+1
  have hE : (E : ℝ) ≤ 2/Real.log 2*Real.log x.n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show x.n ≤ x.n^1 by simp)
    norm_num [E] at h ⊢
    exact h
  have hM : M ≤ 3*E := (walshUnitLocatorDim_le hp (by omega) hs hP).1
  have hMr : (M : ℝ) ≤ 3*(E : ℝ) := by exact_mod_cast hM
  have hCeil : (L : ℝ) < (10107/1000 : ℝ)*(M : ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hEpos : (1 : ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by unfold E; omega)
  calc
    _ ≤ 70*(E : ℝ) := by nlinarith only [hCeil,hMr,hEpos]
    _ ≤ 70*(2/Real.log 2*Real.log x.n) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by ring

/-- Every run reached by a raw operand is among the signed ordinals
charged by the two-orientation dictionary budget. -/
theorem selectorHighDictionaryGlobalRunOrdinal {M k : ℕ} (right : Bool)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    ∃ i : Fin (2*(M+k)+1), (i.val : ℤ)-(M+k : ℕ) = walshGlobalRun right normal opposite := by
  have hn : (alignedNormalRare normal).card ≤ M+k := by
    simpa using Finset.card_le_univ (alignedNormalRare normal)
  have ho : (alignedOppositeRare opposite).card ≤ M+k := by
    simpa using Finset.card_le_univ (alignedOppositeRare opposite)
  have hBounds : -((M+k : ℕ) : ℤ) ≤ walshGlobalRun right normal opposite ∧
      walshGlobalRun right normal opposite ≤ ((M+k : ℕ) : ℤ) := by
    cases right <;> simp only [walshGlobalRun, Bool.false_eq_true, ite_false, ite_true] <;> omega
  let ordinal := (walshGlobalRun right normal opposite+(M+k : ℕ)).toNat
  have hOrdinal : ordinal < 2*(M+k)+1 := by dsimp [ordinal]; omega
  exact ⟨⟨ordinal,hOrdinal⟩,by dsimp [ordinal]; omega⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
/-- Charge the full prepared dictionary work over all ordered physical
band pairs. The certified prime phase supplies the cap-count exponent. -/
theorem selectorHighZetaLinkAndPassTime_le {n count levels V bits : ℕ}
    (hLevels : levels ≤ n+2) (hV : V ≤ 4^n) (hBits : bits ≤ 2*n+1) :
    selectorHighZetaLinkScheduleTime n count levels V bits +
        selectorHighZetaScheduleTime count n ≤ 4000*(count+1)*(n+1)^3 := by
  have hLog := selectorHighDictionaryLogBound hV
  have hDigit : selectorHighOwnerCatalogDigitBudget V bits ≤ 500*(n+1) := by
    unfold selectorHighOwnerCatalogDigitBudget exactQuotientTime
    omega
  have hDecode : selectorHighZetaDecodeKeyTime n V bits ≤ 1300*(n+1)^2 := by
    unfold selectorHighZetaDecodeKeyTime selectorHighOwnerCatalogDecodeTime
    have h := Nat.mul_le_mul_left n (Nat.add_le_add_right hDigit 30)
    nlinarith
  have hLinks : selectorHighZetaRankedLinksTime n levels V bits + 52 ≤ 3300*(n+1)^2 := by
    unfold selectorHighZetaRankedLinksTime
    nlinarith
  unfold selectorHighZetaLinkScheduleTime selectorHighZetaRankedSweepTime
    selectorHighZetaScheduleTime selectorHighZetaPassTime
  have hSweep := Nat.mul_le_mul_left count hLinks
  calc
    _ ≤ n*(count*(3300*(n+1)^2)+20+65)+20+
        (n*(70*count+20+45)+20) :=
      Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.add_le_add_right hSweep 20) 65)) 20) _
    _ ≤ _ := by
      have h₁ : 0 ≤ n^3 := Nat.zero_le _
      have h₂ : 0 ≤ count*n^3 := Nat.zero_le _
      have h₃ : 0 ≤ count*n^2 := Nat.zero_le _
      have h₄ : 0 ≤ count*n := Nat.zero_le _
      nlinarith

theorem oracleLightLCMSeedEntryTime_le {H count w : ℕ} (hw : 1 ≤ w)
    (hH : H ≤ 6*w) :
    oracleLightLCMSeedEntryTime H count ≤ 5000000*(count+1)*w^4 := by
  have hSize : H+1 ≤ 7*w := by omega
  have hCube := Nat.pow_le_pow_left hSize 3
  have hWeight := Nat.mul_le_mul hSize (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hCube) 60)
  have hw4 : 0 < w^4 := by positivity
  have hwBound : w ≤ w^4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ ≤ (7*w)*(2000*(7*w)^3+60)+20+(70*count+20)+55 := by
      unfold oracleLightLCMSeedEntryTime oracleLightLCMWeightSweepTime selectorHighRedistributionSeedSweepTime
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hWeight 20) _) 55
    _ = 4802000*w^4+420*w+(70*count+95) := by ring
    _ ≤ 4802000*w^4+420*w^4+(70*count+95)*w^4 := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 420 hwBound) _)
        (Nat.le_mul_of_pos_right _ hw4)
    _ ≤ _ := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)

/-- The linked observation, seeded zeta, publication and bank loop fit the
per-copy work charged to the high dictionary phase. -/
theorem oracleLightHighSeededZetaBankTime_le {jobs width count levels V bits H : ℕ}
    (hJobs : 1 ≤ jobs) :
    oracleLightHighSeededZetaBankTime jobs
      (selectorHighZetaLinkScheduleTime width count levels V bits +
        (walshDenseSweepTime count 45 +
          (oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count width+40)+50)+38+
        selectorHighZetaColumnStoreTime count+124) ≤
    jobs*((walshDenseSweepTime count 45+106)+
      ((selectorHighZetaColumnStoreTime count+(244+oracleLightHighSeededZetaRecordTime 0+70))+
        (selectorHighZetaLinkScheduleTime width count levels V bits+selectorHighZetaScheduleTime count width))+
      oracleLightLCMSeedEntryTime H count) := by
  unfold oracleLightHighSeededZetaBankTime oracleLightHighSeededZetaRecordTime
  have hLoop : 20 ≤ jobs*20 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right 20 hJobs
  refine (Nat.add_le_add_left hLoop _).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem selectorHighDictionaryWitnessPhaseTime_le (K : ℕ) (P₀ : ℝ) (hP₀ : 0 ≤ P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ) (phase A : ℝ),
      x.n = n → x.s = fullFoldWitnessBlock n → x.p ≤ n^2 →
      0 ≤ phase → 1 ≤ A → (x.p : ℝ) ≤ A*(n : ℝ)^phase →
      A ≤ P₀*(n : ℝ)^(1/(4*10^12) : ℝ) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
      let cap := ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊
      let good := selectorPhysicalGoodCatalog M (L-M)
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => cap) code
      let W := selectorPhysicalBandWidth good
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) W
      W ≤ x.n*oracleUnitSide x.p →
      ∀ (levels V bits binLen operandFuel copies H : ℕ) (firstNormal : Bool),
      levels ≤ 2*L+2 → V ≤ 4^(2*L) → bits ≤ 2*(2*L)+1 →
      binLen ≤ K*(L+L+1) → operandFuel ≤ K*(L+L+1)^3 →
      copies ≤ 2*(2*L+1) → H ≤ 6*(Nat.log 2 n+1) →
      (walshNativeBlockCount x.n x.s : ℝ)*(bands : ℝ)^2*(copies : ℝ)*
        (selectorHighDictionaryOrientedLimitTablesTime (2*L) +
          selectorHighDictionaryScheduleTime (2*L) S levels V bits+60 +
          selectorHighDictionaryPoweredSeedTime L V bits binLen S operandFuel firstNormal+
          ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
            ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
              (selectorHighZetaLinkScheduleTime (2*L) S levels V bits+selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime H S) : ℕ) ≤
      C*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by
  let δ : ℝ := 1/(4*10^12)
  let T : ℝ := ((5018300+selectorHighOperandRecordTime+18*K : ℕ) : ℝ)
  have hT : 0 ≤ T := by unfold T; positivity
  let D₀ : ℝ := 140/Real.log 2
  have hδ : 0 < δ := by norm_num [δ]
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  obtain ⟨C,hC,hInv⟩ := selectorWitnessPhysicalInventory_le δ hδ
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 5 hδ).eventuallyLE
  refine ⟨4*T*D₀^5*(2*C)*P₀,by positivity,?_⟩
  filter_upwards [hInv,hLog,eventually_ge_atTop (2 : ℕ)] with n hInv hLog hn
  intro x hp index phase A hx hs hpN hPhase hA hP hPrimePrefactor M L cap good S W bands
    hFit levels V bits binLen operandFuel copies H firstNormal hLevels hV hBits hBin hReader hCopies hH
  have hNpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 1 ≤ n := by omega
  have hxN : 2 ≤ x.n := by omega
  have hpNx : x.p ≤ x.n^2 := by rwa [hx]
  have hsX : x.s ≤ x.n := by rw [hs,hx]; exact (fullFoldWitnessBlock_bounds hn').2.2.2
  have hWidth := selectorHighDictionaryWitnessWidth_le (index := index) hp hxN hsX hpNx
  change (2*(L : ℝ)+1) ≤ D₀*Real.log x.n at hWidth
  rw [hx] at hWidth
  let w := max (2*L+1) (Nat.log 2 n+1)
  have hGeomW : 2*L+1 ≤ w := le_max_left _ _
  have hLogW : Nat.log 2 n+1 ≤ w := le_max_right _ _
  have hw : 1 ≤ w := by omega
  have hwR : (w : ℝ) ≤ D₀*Real.log n := by
    unfold w
    rw [Nat.cast_max]
    apply max_le
    · exact_mod_cast hWidth
    · refine (equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)).trans ?_
      exact mul_le_mul_of_nonneg_right (by dsimp [D₀]; gcongr; norm_num) (Real.log_nonneg (by exact_mod_cast hn'))
  have hLog' : Real.log n ^ (5 : ℕ) ≤ (n : ℝ)^δ := by
    rw [← Real.rpow_natCast]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hNpos.le δ)] using hLog)
  have hWidthPow : (w : ℝ)^5 ≤ D₀^5*(n : ℝ)^δ := calc
    _ ≤ (D₀*Real.log n)^5 := pow_le_pow_left₀ (by positivity) hwR _
    _ = D₀^5*Real.log n^5 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hLog' (by positivity)
  have hSize : 1 ≤ S := by
    let sites := fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))
    let caps := fun _ : Unit => cap
    let raw : Fin (2*L) → Option (Bool × Bool) := fun _ => some (false,false)
    let leaf : {a // AlignedBaseWithinCaps sites caps a} := ⟨raw,by intro g; simp [raw,sites]⟩
    let rank := alignedCappedBaseOffsetRank sites caps (alignedBlockOffsets _) rfl
    have hRank := (rank leaf).isLt
    change (rank leaf).val < S at hRank
    omega
  let J := (walshNativeBlockCount x.n x.s : ℝ)
  let D := (2 : ℝ)^(2*M)
  let inv := J*(bands : ℝ)^2*(S : ℝ)
  have hDpos : 0 < D := by unfold D; positivity
  have hInventory : inv ≤ C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(δ-savedHighProductPrimeGain) :=
    hInv x hp index hx hs hFit
  have hScaled : inv / D^δ ≤
      C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*D^(-savedHighProductPrimeGain) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hDpos _)).2
    rw [mul_assoc (C*_ * (x.p : ℝ)), ← Real.rpow_add hDpos]
    rw [show -savedHighProductPrimeGain+δ = δ-savedHighProductPrimeGain by ring]
    exact hInventory
  have hStartup : 0 ≤ savedHighProductStartupBudget := by
    unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  have hRead : 0 ≤ savedHighSparseReadBudget := by
    unfold savedHighSparseReadBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  have hsPos : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn').2.2.1
  obtain ⟨hDlo,hDhi⟩ := selectorHighProductPackedScale_bounds (index := index) (by omega) hsPos hp
  change (x.s : ℝ)*x.p ≤ D at hDlo
  change D ≤ 4*(x.s : ℝ)*x.p at hDhi
  rw [hs] at hDlo hDhi
  have hRows : ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) ≤
      2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    rw [hs,hx]
    exact selectorWitnessBlockMajorRequests_le hn'
  have hScaled' : inv / D^δ ≤
      (2*C)*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*x.p*D^(-savedHighProductPrimeGain) := by
    refine hScaled.trans ?_
    calc
      _ ≤ C*(2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*x.p*D^(-savedHighProductPrimeGain) := by gcongr
      _ = _ := by ring
  have hTrial := selectorHighProductTrialShape_le hn' hp phase 0 0 δ D A (2*C) 0 (inv/D^δ) 0
    hP hA hPhase (by positivity) (by positivity)
    hStartup hRead (by norm_num [δ]) (by positivity) le_rfl hDlo hDhi hScaled' (by simp)
  have hTrial' : inv ≤ (2*C)*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase) := by
    simpa only [zero_add,zero_mul,add_zero,div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hDpos δ))] using hTrial
  have hCost := selectorHighPreparedDictionaryScheduleTime_le (count := S) hLevels hV hBits
  have hRaw : 12^L ≤ S := by
    classical
    let size (width : ℕ) := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin width))) (fun _ => cap) code
    change 12^L ≤ size (2*L)
    rw [two_mul]
    exact selectorHighDictionaryRawRows_le_cappedCount
      (fun _ : Unit => (Finset.univ : Finset (Fin (L+L)))) (fun _ => cap) firstNormal
  have hSeed := selectorHighDictionaryPoweredSeedTime_le firstNormal
    (by simpa only [two_mul] using hV) (by simpa only [two_mul] using hBits) hBin hRaw hReader
  rw [← two_mul L] at hSeed
  have hFuel :
      selectorHighDictionaryOrientedLimitTablesTime (2*L)+
        selectorHighDictionaryScheduleTime (2*L) S levels V bits+60+
        selectorHighDictionaryPoweredSeedTime L V bits binLen S operandFuel firstNormal+
        ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
            ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
              (selectorHighZetaLinkScheduleTime (2*L) S levels V bits+selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime H S) ≤
        (5018300+selectorHighOperandRecordTime+18*K)*(S+1)*w^4 := by
    have hWidth : 2*L+1 ≤ (2*L+1)^3 := by
      have hSquare : 2*L+1 ≤ (2*L+1)^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hCube : (2*L+1)^2 ≤ (2*L+1)^3 := by
        rw [show (2*L+1)^3 = (2*L+1)^2*(2*L+1) from pow_succ _ 2]
        exact Nat.le_mul_of_pos_right _ (by omega)
      exact hSquare.trans hCube
    have hPowOverhead : 2*Light.powTableTime (2*L)+62 ≤ 200*(S+1)*(2*L+1)^3 := calc
      _ ≤ 200*(2*L+1) := by unfold Light.powTableTime; omega
      _ ≤ 200*(2*L+1)^3 := Nat.mul_le_mul_left _ hWidth
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hObserveOverhead : walshDenseSweepTime S 45+106 ≤ 200*(S+1)*(2*L+1)^3 := calc
      _ ≤ 200*(S+1) := by unfold walshDenseSweepTime; omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    have hColumnOverhead : selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70) ≤ 900*(S+1)*(2*L+1)^3 := calc
      _ ≤ 900*(S+1) := by unfold selectorHighZetaColumnStoreTime oracleLightHighSeededZetaRecordTime; omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    have hZeta := selectorHighZetaLinkAndPassTime_le (count := S) hLevels hV hBits
    have hOverhead := Nat.add_le_add (Nat.add_le_add hPowOverhead hObserveOverhead)
      (Nat.add_le_add hColumnOverhead hZeta)
    have hOld := Nat.add_le_add (Nat.add_le_add hCost hSeed) hOverhead
    have hGrow : (2*L+1)^3 ≤ w^4 := by
      rw [pow_succ w 3]
      exact (Nat.pow_le_pow_left hGeomW 3).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hLCM := oracleLightLCMSeedEntryTime_le (count := S) hw
      (hH.trans (Nat.mul_le_mul_left _ hLogW))
    rw [← Nat.add_assoc]
    have hGrowPhase := Nat.mul_le_mul_left ((18300+selectorHighOperandRecordTime+18*K)*(S+1)) hGrow
    have hSum := hOld.trans_eq (by ring :
      _ = (18300+selectorHighOperandRecordTime+18*K)*(S+1)*(2*L+1)^3)
    refine (Nat.add_le_add (hSum.trans hGrowPhase) hLCM).trans_eq ?_
    ring
  have hCostR :
      ((selectorHighDictionaryOrientedLimitTablesTime (2*L)+
        selectorHighDictionaryScheduleTime (2*L) S levels V bits+60+
        selectorHighDictionaryPoweredSeedTime L V bits binLen S operandFuel firstNormal+
          ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
            ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
              (selectorHighZetaLinkScheduleTime (2*L) S levels V bits+selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime H S) : ℕ) : ℝ) ≤
        T*((S : ℝ)+1)*(w : ℝ)^4 := by
    unfold T
    exact_mod_cast hFuel
  have hS : (S : ℝ)+1 ≤ 2*S := by exact_mod_cast (show S+1 ≤ 2*S by omega)
  have hCopiesR : (copies : ℝ) ≤ 2*(w : ℝ) := by
    exact_mod_cast hCopies.trans (Nat.mul_le_mul_left 2 hGeomW)
  calc
    _ ≤ J*(bands : ℝ)^2*(2*(w : ℝ))*(T*(2*S)*(w : ℝ)^4) := by
      have hCost' := hCostR.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS hT) (by positivity))
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hCopiesR (by positivity))
        hCost' (Nat.cast_nonneg _) (by positivity)
    _ = 4*T*inv*(w : ℝ)^5 := by unfold inv; ring
    _ ≤ 4*T*inv*(D₀^5*(n : ℝ)^δ) :=
      mul_le_mul_of_nonneg_left hWidthPow (by unfold inv J; positivity)
    _ = (4*T*D₀^5)*(n : ℝ)^δ*inv := by ring
    _ ≤ (4*T*D₀^5)*(n : ℝ)^δ*((2*C)*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase)) :=
      mul_le_mul_of_nonneg_left hTrial' (by positivity)
    _ ≤ (4*T*D₀^5)*(n : ℝ)^δ*((2*C)*(P₀*(n : ℝ)^δ)*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrimePrefactor (by positivity)) (by positivity))
        (by positivity)
    _ = _ := by
      rw [show (1/(2*10^12) : ℝ) = δ+δ by norm_num [δ], Real.rpow_add hNpos, Real.rpow_add hNpos]
      ring

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
/-- The host's weight-dependent prime floor gives the same combined startup charge
for the rounded dictionary on every nonunit trial. -/
theorem selectorHighDictionaryHostPhaseTime_le (binScale maskScale bitScale extraScale threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ) (factors : List ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → 1 < x.p →
      1 ≤ x.U → 3*x.U ≤ n^degree → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U)
          (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
      let cap := ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊
      let good := selectorPhysicalGoodCatalog M (L-M)
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => cap) code
      let W := selectorPhysicalBandWidth good
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) W
      let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
      0 < W ∧ W ≤ x.n*oracleUnitSide x.p ∧
      ∀ (levels V bits binLen maskLevels rankBits copies H readerOverhead : ℕ) (firstNormal : Bool),
      levels ≤ 2*L+2 → V ≤ 4^(2*L) → bits ≤ 2*(2*L)+1 →
      binLen ≤ binScale*(L+L+1) → maskLevels ≤ maskScale*(L+1) → rankBits ≤ bitScale*(L+1) →
      copies ≤ 2*(2*L+1) → H ≤ 6*(Nat.log 2 n+1) →
      readerOverhead ≤ extraScale*(L+L+1)^3 →
      (walshNativeBlockCount x.n x.s : ℝ)*(bands : ℝ)^2*(copies : ℝ)*
        (selectorHighDictionaryOrientedLimitTablesTime (2*L) +
          selectorHighDictionaryScheduleTime (2*L) S levels V bits+60 +
          selectorHighDictionaryPoweredSeedTime L V bits binLen S
            (walshConcreteLocatorWeightedTime M (L-M) maskLevels rankBits+readerOverhead) firstNormal+
          ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
            ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
              (selectorHighZetaLinkScheduleTime (2*L) S levels V bits+selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime H S) : ℕ) ≤
      C*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by
  let readerScale := 9500+140*maskScale+216*bitScale
  let K := binScale+readerScale+extraScale
  let ε : ℝ := 1/10^15
  let B : ℝ := 2*(4 : ℝ)^1000
  have hε : 0 < ε := by norm_num [ε]
  have hB : 1 ≤ B := by
    have h : (1 : ℝ) ≤ 4^1000 := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2) h
  have hGrow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/(2*10^12) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨C,hC,hCost⟩ := selectorHighDictionaryWitnessPhaseTime_le K 1 zero_le_one
  refine ⟨C,hC,?_⟩
  filter_upwards [hCost,walshHostTrialModulus_bounds threshold inflation degree hThreshold hInflation
    hε (by norm_num [ε]),hGrow.eventually (eventually_ge_atTop (B^12)),
    eventually_ge_atTop (2 : ℕ)] with n hCost hMod hGrow hn
  intro x hp index factors hx hs hp' hU hDegree hProd hLen hPool M L cap good S W bands phase
  obtain ⟨_,hModR,hModN⟩ := hMod x.U hU hDegree factors hLen hPool
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let A := (n : ℝ)^ε
  have hA : 1 ≤ A := Real.one_le_rpow hnR hε.le
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hPhase : 0 ≤ phase := by unfold phase; positivity
  have hPhaseCap : phase ≤ fullFoldWitnessBlockExponent := by
    unfold phase
    calc
      _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (by positivity)
      _ = _ := by norm_num [fullFoldWitnessPrimeRounds,fullFoldWitnessBlockExponent]
  have hUpper : (x.p : ℝ) ≤ A*(n : ℝ)^phase := by
    rw [mul_comm A,show A = (n : ℝ)^ε from rfl,← Real.rpow_add hnPos]
    exact (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans hModR
  have hReserve : (B*A)^savedFullFoldBandRate ≤ (n : ℝ)^(1/10^12 : ℝ) := by
    have hBA : 1 ≤ B*A := one_le_mul_of_one_le_of_one_le hB hA
    have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
    calc
      _ ≤ (B*A)^12 := by
        simpa only [← Real.rpow_natCast,Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le hBA hT
      _ = B^12*(n : ℝ)^(ε*12) := by
        have hPow : A^12 = (n : ℝ)^(ε*12) := by
          rw [Real.rpow_mul hnPos.le]
          exact (Real.rpow_natCast A 12).symm
        rw [mul_pow,hPow]
      _ ≤ (n : ℝ)^(1/(2*10^12) : ℝ)*(n : ℝ)^(ε*12) := mul_le_mul_of_nonneg_right hGrow (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [ε])
  have hFit : W ≤ x.n*oracleUnitSide x.p :=
    selectorPhysicalBands_witnessFit_rounded (index := index) hp hp' (by omega)
      (by rwa [hx]) phase A hPhase hPhaseCap hA (by rwa [hx]) (by rwa [hx]) good
  have hPos : 0 < W := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M (L-M))
  refine ⟨hPos,hFit,?_⟩
  have hPower : A ≤ 1*(n : ℝ)^(1/(4*10^12) : ℝ) := by
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [ε])
  have hpN : x.p ≤ n^2 := (hProd.trans hModN).trans (by nlinarith)
  have hMLr : (M : ℝ) ≤ L := calc
    _ ≤ (10107/1000 : ℝ)*(M : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
    _ ≤ _ := Nat.le_ceil _
  have hML : M ≤ L := by exact_mod_cast hMLr
  have hL : M+(L-M) = L := Nat.add_sub_of_le hML
  intro levels V bits binLen maskLevels rankBits copies H readerOverhead firstNormal hLevels hV hBits hBin hMask hRank hCopies hH hExtra
  have hBin' : binLen ≤ K*(L+L+1) :=
    hBin.trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
  have hRead := selectorHighDictionaryConcreteSeedReaderTime_le (M := M) (k := L-M)
    (by simpa only [hL] using hMask) (by simpa only [hL] using hRank)
  rw [hL] at hRead
  have hRead' : walshConcreteLocatorWeightedTime M (L-M) maskLevels rankBits+readerOverhead ≤
      K*(L+L+1)^3 := by
    refine (Nat.add_le_add hRead hExtra).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by dsimp [K,readerScale]; omega)
  exact hCost x hp index phase A hx hs hpN hPhase hA hUpper hPower hFit
    levels V bits binLen _ copies H firstNormal hLevels hV hBits hBin' hRead' hCopies hH

/-- Runtime parameters for the physical dictionary phase of a host trial. -/
structure WalshHighDictionaryRuntime where
  index : ℕ
  levels : ℕ
  rankBound : ℕ
  rankBits : ℕ
  binaryLength : ℕ
  maskLevels : ℕ
  lookupBits : ℕ
  copies : ℕ
  privateCount : ℕ
  firstNormal : Bool
  readerOverhead : ℕ := 0

noncomputable def WalshHighDictionaryRuntime.fuel (cfg : WalshHighDictionaryRuntime)
    (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let M := (oracleUnitPackedLayout x cfg.index hp).middleBits
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  let cap := ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊
  let S := ∑ code, alignedMaskBlockSize
    (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => cap) code
  let W := selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M (L-M))
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) W
  walshNativeBlockCount x.n x.s*bands^2*cfg.copies*
    (selectorHighDictionaryOrientedLimitTablesTime (2*L)+
      selectorHighDictionaryScheduleTime (2*L) S cfg.levels cfg.rankBound cfg.rankBits+60+
      selectorHighDictionaryPoweredSeedTime L cfg.rankBound cfg.rankBits cfg.binaryLength S
        (walshConcreteLocatorWeightedTime M (L-M) cfg.maskLevels cfg.lookupBits+cfg.readerOverhead) cfg.firstNormal+
      ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
        ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
          (selectorHighZetaLinkScheduleTime (2*L) S cfg.levels cfg.rankBound cfg.rankBits+
            selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime cfg.privateCount S))

def WalshHighDictionaryRuntime.Fits (cfg : WalshHighDictionaryRuntime) (x : OracleInst)
    (hp : 0 < x.p) (binScale maskScale bitScale extraScale : ℕ) : Prop :=
  let M := (oracleUnitPackedLayout x cfg.index hp).middleBits
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  cfg.levels ≤ 2*L+2 ∧ cfg.rankBound ≤ 4^(2*L) ∧ cfg.rankBits ≤ 2*(2*L)+1 ∧
    cfg.binaryLength ≤ binScale*(L+L+1) ∧ cfg.maskLevels ≤ maskScale*(L+1) ∧
    cfg.lookupBits ≤ bitScale*(L+1) ∧ cfg.copies ≤ 2*(2*L+1) ∧
    cfg.privateCount ≤ 6*(Nat.log 2 x.n+1) ∧ cfg.readerOverhead ≤ extraScale*(L+L+1)^3

/-- Charge the exact regional-cap overhead for the dictionary seed reader. -/
theorem WalshHighDictionaryRuntime.fits_withRegionalCaps
    {cfg : WalshHighDictionaryRuntime} {x : OracleInst} {hp : 0 < x.p}
    {binScale maskScale bitScale extraScale regions regionScale : ℕ}
    (hFits : cfg.Fits x hp binScale maskScale bitScale extraScale) :
    let M := (oracleUnitPackedLayout x cfg.index hp).middleBits
    let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
    regions ≤ regionScale*(L+1) →
    ({ cfg with readerOverhead := selectorLowRegionalCapsTime regions L+90 } :
      WalshHighDictionaryRuntime).Fits x hp binScale maskScale bitScale (325*regionScale+120) := by
  intro M L hRegions
  obtain ⟨hLevels,hRank,hBits,hBin,hMask,hLookup,hCopies,hPrivate,_⟩ := hFits
  refine ⟨hLevels,hRank,hBits,hBin,hMask,hLookup,hCopies,hPrivate,?_⟩
  simpa [selectorLowRegionalCroppedOperandTime] using
    (selectorHighDictionaryRegionalSeedReaderTime_le (M := L) (k := 0)
      (readTick := 0) (readScale := 0) (by simpa using hRegions) (by simp))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem walshHighDictionaryRuntime_fuel_le (binScale maskScale bitScale extraScale threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (cfg : WalshHighDictionaryRuntime),
        x.n = n → x.s = fullFoldWitnessBlock n → 1 < x.p →
        1 ≤ x.U → 3*x.U ≤ n^degree → x.p ≤ factors.prod →
        factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
          (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
            fullFoldWitnessPrimeRounds))) →
        cfg.Fits x hp binScale maskScale bitScale extraScale →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (cfg.fuel x hp : ℝ) ≤ C*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by
  obtain ⟨C,hC,hTime⟩ := selectorHighDictionaryHostPhaseTime_le binScale maskScale bitScale extraScale
    threshold inflation degree hThreshold hInflation
  refine ⟨C,hC,?_⟩
  filter_upwards [hTime] with n hTime
  intro x hp factors cfg hx hs hp' hU hDegree hProd hLen hPool hFits
  obtain ⟨hLevels,hV,hBits,hBin,hMask,hLookup,hCopies,hH,hExtra⟩ := hFits
  have hTime := (hTime x hp cfg.index factors hx hs hp' hU hDegree hProd hLen hPool).2.2
    cfg.levels cfg.rankBound cfg.rankBits cfg.binaryLength cfg.maskLevels cfg.lookupBits
    cfg.copies cfg.privateCount cfg.readerOverhead cfg.firstNormal hLevels hV hBits hBin hMask hLookup hCopies
    (by simpa only [hx] using hH) hExtra
  simpa only [WalshHighDictionaryRuntime.fuel,Nat.cast_mul,Nat.cast_pow] using hTime

/-- Add the dictionary and redistribution fuel to the host's existing
startup slot while retaining the charges and configuration of every other phase. -/
noncomputable def WalshHostOracleWork.withHighDictionary
    {Job : Type*} {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC C : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (cfg : WalshHighDictionaryRuntime) (hC : 0 ≤ C)
    (hFuel : (cfg.fuel work.x work.modulus_pos : ℝ) ≤ C*(n : ℝ)^(
      savedHighProductPerTrialStartupExponent
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))+1/(2*10^12))) :
    WalshHostOracleWork Job degree slots n U factors (otherC+C) routeC where
  __ := work
  other term := work.other term + if term.val = 4 then cfg.fuel work.x work.modulus_pos else 0
  other_priced term h₂ h₇ h₈ := by
    classical
    rw [Nat.cast_add,add_mul]
    refine add_le_add (work.other_priced term h₂ h₇ h₈) ?_
    split_ifs with h
    · have hterm : term = ⟨4, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h
      subst term
      exact hFuel
    · exact_mod_cast (show (0 : ℝ) ≤ _ from mul_nonneg hC (Real.rpow_nonneg (by positivity) _))

set_option maxHeartbeats 1200000 in
theorem WalshHostOracleWork.withHighDictionary_fuel
    {Job : Type*} {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC C : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (cfg : WalshHighDictionaryRuntime) (hC : 0 ≤ C)
    (hFuel : (cfg.fuel work.x work.modulus_pos : ℝ) ≤ C*(n : ℝ)^(
      savedHighProductPerTrialStartupExponent
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))+1/(2*10^12))) :
    (work.withHighDictionary cfg hC hFuel).fuel = work.fuel+cfg.fuel work.x work.modulus_pos := by
  classical
  let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
  let startup : Fin (savedFullFoldPhaseSavings phase).length :=
    ⟨4, by simp [savedFullFoldPhaseSavings]⟩
  unfold WalshHostOracleWork.fuel
  rw [← show (∑ term : Fin (savedFullFoldPhaseSavings phase).length,
    if term = startup then cfg.fuel work.x work.modulus_pos else 0) =
      cfg.fuel work.x work.modulus_pos by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro term _
  have hterm : term = startup ↔ term.val = 4 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show term.val = startup.val from h)⟩
  by_cases h : term.val = 4
  · have ht : term = startup := hterm.mpr h
    subst term
    simp only [WalshHostOracleWork.withHighDictionary, startup]
    norm_num
  · simp only [WalshHostOracleWork.withHighDictionary, hterm, h, ite_false, Nat.add_zero]

/-- Discharge the host startup charge from the physical dictionary parameters.
The caller supplies the remaining work and a runtime bound for its concrete program. -/
theorem walshHostWorkBound_of_highDictionary {Job : Type*} {time : List ℕ → ℕ}
    (hWork : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots binScale maskScale bitScale extraScale : ℕ) (otherC routeC : ℝ),
        0 ≤ routeC ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U) s
          fullFoldWitnessPrimeRounds)
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ q ∈ factors, q ∈ foldedPrimePoolList floor) → factors.prod ≠ 1 →
          ∃ (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
            (cfg : WalshHighDictionaryRuntime),
            cfg.Fits work.x work.modulus_pos binScale maskScale bitScale extraScale ∧
            time [n,U,s,factors.prod] ≤ work.fuel+cfg.fuel work.x work.modulus_pos) :
    WalshHostWorkBound Job time (fun p => p ≠ 1) := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,binScale,maskScale,bitScale,extraScale,otherC,routeC,hRoute,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hBudget⟩ := walshHighDictionaryRuntime_fuel_le binScale maskScale bitScale extraScale
    threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+C,routeC,hRoute,?_⟩
  filter_upwards [hWork,hBudget] with n hWork hBudget
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,cfg,hFit,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  have hp' : 1 < work.x.p := by
    have hpNe : work.x.p ≠ 1 := by simpa only [work.modulus_eq] using hRun
    have := work.modulus_pos
    omega
  have hFuel := hBudget work.x work.modulus_pos factors cfg work.size_eq work.block_eq hp'
    (by simpa only [work.weight_eq] using hU) (by simpa only [work.weight_eq] using hDegree)
    work.modulus_eq.le hLen (by simpa only [work.weight_eq] using hPool) hFit
  exact ⟨work.withHighDictionary cfg hC hFuel, by rwa [WalshHostOracleWork.withHighDictionary_fuel]⟩

end APSPResearch

end

/-! ### merged from `SelectorHighProductCharge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Put the exact product fuel in the startup and read slots of the trial
ledger. The routing and quotient costs already in the read slot are retained. -/
theorem WalshHostOracleWork.addHighProductFuel
    {Job : Type*} {degree slots n U core : ℕ} {factors : List ℕ} {otherC routeC K : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (hn : 1 ≤ n) (hK : 0 ≤ K) :
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    (core : ℝ) ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
      K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) →
    ∃ charged : WalshHostOracleWork Job degree slots n U factors (otherC+(K+1)) routeC,
      charged.fuel = work.fuel+core := by
  classical
  intro phase hCore
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  obtain ⟨startupFuel,readFuel,hSplit,hStartup,hRead⟩ :=
    selectorHighProductHostCore_split_saved hn hPhase hK hCore
  let startup : Fin (savedFullFoldPhaseSavings phase).length := ⟨4, by simp [savedFullFoldPhaseSavings]⟩
  let reads : Fin (savedFullFoldPhaseSavings phase).length := ⟨5, by simp [savedFullFoldPhaseSavings]⟩
  let extra (term : Fin (savedFullFoldPhaseSavings phase).length) : ℕ :=
    (if term = startup then startupFuel else 0)+(if term = reads then readFuel else 0)
  let charged : WalshHostOracleWork Job degree slots n U factors (otherC+(K+1)) routeC := {
    __ := work
    other := fun term => work.other term+extra term
    other_priced := by
      intro term h₂ h₇ h₈
      rw [Nat.cast_add,add_mul]
      refine add_le_add (work.other_priced term h₂ h₇ h₈) ?_
      by_cases hStart : term = startup
      · subst term
        have hDistinct : startup ≠ reads := by
          intro he
          have hv := congrArg Fin.val he
          change (4 : ℕ) = 5 at hv
          omega
        rw [show extra startup = startupFuel by simp [extra,hDistinct]]
        exact hStartup
      · by_cases hReadTerm : term = reads
        · subst term
          rw [show extra reads = readFuel by simp [extra,hStart]]
          exact hRead
        · simp only [extra,if_neg hStart,if_neg hReadTerm,Nat.zero_add,Nat.cast_zero]
          positivity }
  refine ⟨charged,?_⟩
  have hExtra : (∑ term, extra term) = core := by
    simp only [extra,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact hSplit
  unfold WalshHostOracleWork.fuel
  rw [← hExtra,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro term _
  have hSpecial (hs : term.val = 2 ∨ term.val = 7 ∨ term.val = 8) : extra term = 0 := by
    have hS : term ≠ startup := by
      intro he
      have hv := congrArg Fin.val he
      change term.val = 4 at hv
      omega
    have hR : term ≠ reads := by
      intro he
      have hv := congrArg Fin.val he
      change term.val = 5 at hv
      omega
    simp [extra,hS,hR]
  dsimp only [charged]
  by_cases h₂ : term.val = 2
  · simp only [if_pos h₂,hSpecial (Or.inl h₂),Nat.add_zero]
  · rw [if_neg h₂,if_neg h₂]
    by_cases h₅ : term.val = 5
    · rw [if_pos h₅,if_pos h₅]
      ac_rfl
    · rw [if_neg h₅,if_neg h₅]
      by_cases h₇ : term.val = 7
      · rw [if_pos h₇,if_pos h₇,hSpecial (Or.inr (Or.inl h₇)),Nat.add_zero]
      · rw [if_neg h₇,if_neg h₇]
        by_cases h₈ : term.val = 8
        · rw [if_pos h₈,if_pos h₈,hSpecial (Or.inr (Or.inr h₈)),Nat.add_zero]
        · rw [if_neg h₈,if_neg h₈]

/-- Charge the fixed-ABI pipeline, group core, and squared-logarithmic
selected-coefficient decoding to the same two host ledger slots. -/
theorem selectorHighProductHostPipelineFuel_le
    (degree cap : ℕ) (rowC coreC : ℝ) (hRowC : 0 ≤ rowC) (hCoreC : 0 ≤ coreC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {w : ℕ} {G T : Type} (groups : Finset G) (tiles : G → Finset T)
        (job : G → T → SelectorTileScheduledJob w)
        (leftFuel rightFuel : G → T → ℕ)
        (metaArgs leftArgs rightArgs : G → T → List ℕ) (qBits : ℕ) (phase localRate : ℝ),
        0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
        qBits ≤ degree*(Nat.log 2 n+1)^2 →
        (∀ g ∈ groups, ∀ t ∈ tiles g, (job g t).d.bits ≤ qBits) →
        (∀ g ∈ groups, ∀ t ∈ tiles g,
          (metaArgs g t).length+(leftArgs g t).length+(rightArgs g t).length+6 ≤ cap) →
        ((∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).b.count : ℕ) : ℝ) ≤
          rowC*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
        let sp := (n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))
        let rp := (n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12))
        (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
          ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
          coreC*sp+coreC*rp →
        7+(∑ g ∈ groups, ∑ t ∈ tiles g,
          ((job g t).pipelineProductFuel (leftFuel g t) (rightFuel g t)
            (metaArgs g t) (leftArgs g t) (rightArgs g t) : ℝ)) ≤ C*sp+C*rp := by
  let Q := (16*(degree : ℝ)+52)*rowC*(2/Real.log 2)^2
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨((cap : ℝ)+1)*(coreC+Q)+7,by positivity,?_⟩
  filter_upwards [selectorHighProductSquaredReadFuel_saved degree rowC hRowC,
    eventually_ge_atTop (1 : ℕ)] with n hQuot hn
  intro w G T groups tiles job leftFuel rightFuel metaArgs leftArgs rightArgs qBits phase localRate
    hPhase hRate hWidth hBits hCap hRows sp rp hCore
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRead := hQuot qBits (∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).b.count)
    phase localRate hPhase hRate hWidth hRows
  have hRead' : (((16*qBits+52)*(∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).b.count) : ℕ) : ℝ) ≤
      Q*rp :=
    hRead.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)) hQ)
  have hProduct : (∑ g ∈ groups, ∑ t ∈ tiles g,
      ((job g t).productFuel (leftFuel g t) (rightFuel g t) : ℝ)) ≤
      (coreC+Q)*sp+(coreC+Q)*rp := by
    have hSplit := selectorHighProduct_split groups tiles job leftFuel rightFuel qBits hBits
    have hCast := (Nat.cast_le (α := ℝ)).mpr hSplit
    push_cast only [Nat.cast_sum,Nat.cast_add] at hCast hCore hRead'
    refine hCast.trans ((add_le_add hCore hRead').trans ?_)
    have h := mul_nonneg hQ (show 0 ≤ sp from Real.rpow_nonneg (by positivity) _)
    linarith only [h]
  have hPipe := selectorHighProductPipelineFuel_le groups tiles job leftFuel rightFuel metaArgs leftArgs rightArgs
    cap _ hCap hProduct
  have hRateNonneg : 0 ≤ savedHighSparsePerTrialReadExponent phase :=
    (by norm_num [fullFoldWitnessBlockExponent] : 0 ≤ 3-fullFoldWitnessBlockExponent).trans
      (savedHighSparseRowsExponent_le_read phase hPhase)
  have hRP : 1 ≤ rp := Real.one_le_rpow hnR (add_nonneg hRateNonneg (by norm_num))
  have hSP : 0 ≤ sp := Real.rpow_nonneg (by positivity) _
  linarith only [hPipe,hRP,hSP]

/-- Feed a joint high-product estimate into the actual prime-scheduled
host ledger. The existing work can already include dictionary fuel. -/
theorem walshHostWorkBound_of_highProduct {Job : Type*} {time : List ℕ → ℕ}
    (hWork : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots : ℕ) (otherC routeC K : ℝ),
        0 ≤ routeC ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U) s
          fullFoldWitnessPrimeRounds)
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ q ∈ factors, q ∈ foldedPrimePoolList floor) → factors.prod ≠ 1 →
          ∃ (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) (core : ℕ),
            let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
            (core : ℝ) ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
              K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) ∧
            time [n,U,s,factors.prod] ≤ work.fuel+core) :
    WalshHostWorkBound Job time (fun p => p ≠ 1) := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,K,hRoute,hK,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+(K+1),routeC,hRoute,?_⟩
  filter_upwards [hWork,eventually_ge_atTop (1 : ℕ)] with n hWork hn
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,core,hCore,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  obtain ⟨charged,hFuel⟩ := work.addHighProductFuel hn hK hCore
  exact ⟨charged, by rwa [hFuel]⟩

/-- The dictionary and the grouped product can be supplied together to the
host while sharing its startup slot. Both charges contribute to trial fuel. -/
theorem walshHostWorkBound_of_highDictionaryAndProduct {Job : Type*} {time : List ℕ → ℕ}
    (hWork : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots binScale maskScale bitScale extraScale : ℕ) (otherC routeC K : ℝ),
        0 ≤ routeC ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U) s
          fullFoldWitnessPrimeRounds)
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ q ∈ factors, q ∈ foldedPrimePoolList floor) → factors.prod ≠ 1 →
          ∃ (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
            (cfg : WalshHighDictionaryRuntime) (product : ℕ),
            let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
            cfg.Fits work.x work.modulus_pos binScale maskScale bitScale extraScale ∧
            (product : ℝ) ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
              K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) ∧
            time [n,U,s,factors.prod] ≤ work.fuel+cfg.fuel work.x work.modulus_pos+product) :
    WalshHostWorkBound Job time (fun p => p ≠ 1) := by
  apply walshHostWorkBound_of_highProduct
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,binScale,maskScale,bitScale,extraScale,otherC,routeC,K,hRoute,hK,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hBudget⟩ := walshHighDictionaryRuntime_fuel_le binScale maskScale bitScale extraScale
    threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+C,routeC,K,hRoute,hK,?_⟩
  filter_upwards [hWork,hBudget] with n hWork hBudget
  intro U hU hDegree s floor factors hLen hPool hRun
  obtain ⟨work,cfg,product,hFit,hProduct,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  have hp' : 1 < work.x.p := by
    have hpNe : work.x.p ≠ 1 := by simpa only [work.modulus_eq] using hRun
    have := work.modulus_pos
    omega
  have hFuel := hBudget work.x work.modulus_pos factors cfg work.size_eq work.block_eq hp'
    (by simpa only [work.weight_eq] using hU) (by simpa only [work.weight_eq] using hDegree)
    work.modulus_eq.le hLen (by simpa only [work.weight_eq] using hPool) hFit
  exact ⟨work.withHighDictionary cfg hC hFuel,product,hProduct,
    by rwa [WalshHostOracleWork.withHighDictionary_fuel]⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRaggedOwnership` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open ThreeSumApsp

/-- All compact rows are routed from the same stable sort. A source rank
is its dense input coordinate even when its destination is ragged. -/
theorem selectorLowRaggedStableTargets_injective {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (total requests width : ℕ)
    (lens : ℕ → ℕ) (bank : ℤ)
    (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) lens bank)
    (key bucket rank : ℕ → ℕ) (source : ℕ → ℕ → ℕ)
    (hRank : ∀ s < requests, ∀ u < requests, rank s = rank u → s = u)
    (hBucket : ∀ j < total, ∀ u < total, bucket j = bucket u → j = u)
    (hSource : ∀ j < total, ∀ r < (jobs j).b.count,
      let s := source j r
      s < requests ∧ key s = bucket j ∧
      sortPos key requests s = cntLt key (bucket j) requests+r ∧
      rank s = (2*((route j).copy r)+(if (route j).side r then 1 else 0))*width+(route j).degree r) :
    ∀ j < total, ∀ r < (jobs j).b.count, ∀ u < total, ∀ v < (jobs u).b.count,
      (jobs j).scatter.base+(jobs j).request r = (jobs u).scatter.base+(jobs u).request v →
      j = u ∧ r = v := by
  intro j hj r hr u hu v hv he
  have ht : selectorLowRaggedTarget lens ((route j).copy r) ((route j).side r) ((route j).degree r) =
      selectorLowRaggedTarget lens ((route u).copy v) ((route u).side v) ((route u).degree v) := by
    rw [(route j).base_eq,(route j).id_eq r hr,(route u).base_eq,(route u).id_eq v hv] at he
    exact_mod_cast add_left_cancel he
  obtain ⟨hc,hs,hd⟩ := selectorLowRaggedTarget_inj lens ((route j).live r hr) ((route u).live v hv) ht
  obtain ⟨hSrcJ,hKeyJ,hPosJ,hRankJ⟩ := hSource j hj r hr
  obtain ⟨hSrcU,hKeyU,hPosU,hRankU⟩ := hSource u hu v hv
  have hSrc : source j r = source u v := hRank _ hSrcJ _ hSrcU (by rw [hRankJ,hRankU,hc,hs,hd])
  have hjEq : j = u := hBucket j hj u hu (hKeyJ.symm.trans (hSrc ▸ hKeyU))
  subst u
  rw [hSrc] at hPosJ
  exact ⟨rfl,by omega⟩

open Classical in
/-- Construct the exact optional owners of a bank from injective
scatter destinations. Values at destinations with no incident route
are zero. -/
theorem selectorLowBankOwnership_ofUniqueTargets {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (total bank length : ℕ)
    (hUnique : ∀ j < total, ∀ r < (jobs j).b.count, ∀ u < total, ∀ v < (jobs u).b.count,
      (jobs j).scatter.base+(jobs j).request r = (jobs u).scatter.base+(jobs u).request v →
      j = u ∧ r = v) :
    ∃ (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ),
      SelectorLowBankOwnership jobs total bank length owner value := by
  let Hit (b : ℕ) (p : ℕ × ℕ) :=
    p.1 < total ∧ p.2 < (jobs p.1).b.count ∧
      ((bank+b : ℕ) : ℤ) = (jobs p.1).scatter.base+(jobs p.1).request p.2
  let owner (b : ℕ) : Option (ℕ × ℕ) :=
    if h : ∃ p, Hit b p then some (Classical.choose h) else none
  let value (b : ℕ) : ℤ :=
    match owner b with
    | some (j,r) => (jobs j).b.value r
    | none => 0
  have hHit (b : ℕ) (p : ℕ × ℕ) : owner b = some p ↔ Hit b p := by
    unfold owner
    split
    · rename_i h
      have hc := Classical.choose_spec h
      constructor
      · intro hp
        rw [← Option.some.inj hp]
        exact hc
      · intro hp
        have hEqual := hUnique _ hc.1 _ hc.2.1 _ hp.1 _ hp.2.1 (hc.2.2.symm.trans hp.2.2)
        exact congrArg some (Prod.ext hEqual.1 hEqual.2)
    · rename_i h
      simp only [reduceCtorEq,false_iff]
      exact fun hp => h ⟨p,hp⟩
  refine ⟨owner,value,?_⟩
  constructor
  · intro b hb j r ho
    obtain ⟨hj,hr,_⟩ := (hHit b (j,r)).mp ho
    exact ⟨hj,hr,by simp [value,ho]⟩
  · intro b _ ho
    simp [value,ho]
  · intro b _ j hj r hr
    exact ⟨fun he => (hHit b (j,r)).mpr ⟨hj,hr,he⟩,fun he => ((hHit b (j,r)).mp he).2.2⟩

/-- The actual ragged bank, with all live routed coefficients authenticated
by the stable-sort representatives, is a valid raw readback bank. -/
theorem selectorLowRaggedStableOwnership {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (total requests width bank copies : ℕ)
    (lens : ℕ → ℕ)
    (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) lens bank)
    (key bucket rank : ℕ → ℕ) (source : ℕ → ℕ → ℕ)
    (hRank : ∀ s < requests, ∀ u < requests, rank s = rank u → s = u)
    (hBucket : ∀ j < total, ∀ u < total, bucket j = bucket u → j = u)
    (hSource : ∀ j < total, ∀ r < (jobs j).b.count,
      let s := source j r
      s < requests ∧ key s = bucket j ∧
      sortPos key requests s = cntLt key (bucket j) requests+r ∧
      rank s = (2*((route j).copy r)+(if (route j).side r then 1 else 0))*width+(route j).degree r) :
    ∃ (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ),
      SelectorLowBankOwnership jobs total bank (selectorLowRaggedPrefix lens copies) owner value := by
  exact selectorLowBankOwnership_ofUniqueTargets jobs total bank _
    (selectorLowRaggedStableTargets_injective jobs total requests width lens bank route key bucket rank source hRank hBucket hSource)

/-- Every authenticated route writes its exact declared value into
the ragged bank under the ownership certificate. -/
theorem SelectorLowBankOwnership.value_at {w total bank length : ℕ}
    {jobs : ℕ → SelectorTileScheduledJob w} {owner : ℕ → Option (ℕ × ℕ)} {value : ℕ → ℤ}
    (h : SelectorLowBankOwnership jobs total bank length owner value)
    {b j r : ℕ} (hb : b < length) (hj : j < total) (hr : r < (jobs j).b.count)
    (ht : ((bank+b : ℕ) : ℤ) = (jobs j).scatter.base+(jobs j).request r) :
    value b = (jobs j).b.value r :=
  (h.source b hb j r ((h.target b hb j hj r hr).mp ht)).2.2

theorem SelectorLowBankOwnership.wordBound {w total bank length : ℕ}
    {jobs : ℕ → SelectorTileScheduledJob w} {owner : ℕ → Option (ℕ × ℕ)} {value : ℕ → ℤ}
    (h : SelectorLowBankOwnership jobs total bank length owner value) (B : ℤ) (hB : 0 ≤ B)
    (hWord : ∀ j < total, ∀ r < (jobs j).b.count, |(jobs j).b.value r| ≤ B) :
    ∀ b < length, |value b| ≤ B := by
  intro b hb
  cases ho : owner b with
  | none => simpa [h.padding b hb ho] using hB
  | some p =>
    obtain ⟨j,r⟩ := p
    obtain ⟨hj,hr,hv⟩ := h.source b hb j r ho
    rw [hv]
    exact hWord j hj r hr

/-- Identify the restored coefficient at a requested live strip position.
The covering witness is the actual job and sorted-row route for that position. -/
theorem SelectorLowBankOwnership.raggedCoefficient {w total bank copies : ℕ}
    {jobs : ℕ → SelectorTileScheduledJob w} {owner : ℕ → Option (ℕ × ℕ)} {value : ℕ → ℤ}
    (lens : ℕ → ℕ)
    (h : SelectorLowBankOwnership jobs total bank (selectorLowRaggedPrefix lens copies) owner value)
    (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) lens bank)
    {copy j r : ℕ} {side : Bool} {degree : ℕ}
    (hCopy : copy < copies) (hj : j < total) (hr : r < (jobs j).b.count)
    (hC : (route j).copy r = copy) (hS : (route j).side r = side)
    (hD : (route j).degree r = degree) :
    value (selectorLowRaggedTarget lens copy side degree) = (route j).coefficient r := by
  have hd := (route j).live r hr
  rw [hC,hD] at hd
  have hb := (selectorLowRaggedTarget_lt_end lens copy side hd).trans_le
    (selectorLowRaggedPrefix_mono lens (Nat.succ_le_of_lt hCopy))
  rw [← (route j).product_eq r hr]
  apply h.value_at hb hj hr
  simp only [Nat.cast_add,(route j).base_eq,(route j).id_eq r hr,hC,hS,hD]

/-- Every original source has a routed row, derived from occupied-bucket
coverage, exact counts, and the stable sort's injective positions. -/
theorem selectorLowStableBucket_cover {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (total requests : ℕ) (key bucket : ℕ → ℕ) (source : ℕ → ℕ → ℕ)
    (hBucket : ∀ b, 0 < cntEq key b requests → ∃ j < total, bucket j = b)
    (hCount : ∀ j < total, (jobs j).b.count = cntEq key (bucket j) requests)
    (hSource : ∀ j < total, ∀ r < (jobs j).b.count,
      source j r < requests ∧
        sortPos key requests (source j r) = cntLt key (bucket j) requests+r) :
    ∀ i < requests, ∃ j < total, ∃ r < (jobs j).b.count, source j r = i := by
  intro i hi
  have hlo : cntLt key (key i) requests ≤ sortPos key requests i := by
    unfold sortPos
    omega
  have hhi := sortPos_lt_cntLt_succ (kf := key) hi
  rw [cntLt_succ_left] at hhi
  obtain ⟨j,hj,hkey⟩ := hBucket (key i) (by omega)
  let r := sortPos key requests i-cntLt key (key i) requests
  have hr : r < (jobs j).b.count := by
    rw [hCount j hj,hkey]
    dsimp [r]
    omega
  obtain ⟨hs,hpos⟩ := hSource j hj r hr
  refine ⟨j,hj,r,hr,eq_of_sortPos_eq (kf := key) hs hi ?_⟩
  rw [hpos,hkey]
  dsimp [r]
  omega

/-- Decoding a width-strided live coefficient rank recovers both
side and degree even when the logical strip lengths differ. -/
theorem selectorLowDenseStripRank_injective {width c u i j : ℕ} {side other : Bool}
    (hi : i < width) (hj : j < width)
    (h : (2*c+(if side then 1 else 0))*width+i =
      (2*u+(if other then 1 else 0))*width+j) :
    c = u ∧ side = other ∧ i = j := by
  have hw : 0 < width := by omega
  have hd := congrArg (· /width) h
  simp only [Nat.mul_comm _ width,Nat.mul_add_div hw,Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hj,Nat.add_zero] at hd
  have hm := congrArg (· %width) h
  simp only [Nat.mul_comm _ width,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hm
  cases side <;> cases other <;> simp at hd ⊢ <;> omega

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRaggedRestore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Copy one live signed strip into its width-strided output interval.
The unused dense suffix is left alone. -/
def selectorLowRaggedRestoreStripBody : Stmt :=
  pass 3 (v 2) (v 1) (M (v 0 +' v 3)) ;;
  .set 0 (k 0)

theorem selectorLowRaggedRestoreStrip_meets {lim : Limits} {P : Program}
    {d entry src dst len : ℕ} {μ : ℕ → ℤ} (value : ℕ → ℤ)
    (he : P[entry]? = some selectorLowRaggedRestoreStripBody)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+len ≤ lim.space) (hDst : dst+len ≤ lim.space)
    (hApart : Apart src len dst len) (hRead : ∀ j < len, μ (src+j) = value j) :
    Meets lim P entry d [src,dst,len] μ (20*len+15) fun _ out =>
      (∀ j < len, out (dst+j) = value j) ∧ SameOutside μ out dst len := by
  apply Meets.of_body he
  unfold selectorLowRaggedRestoreStripBody
  refine Ends.next (20*len+6)
    (Ends.pass (c := 3) (x := 2) (y := 1) (n := len) (dst := dst) (e := M (v 0 +' v 3))
      value ?_ ?_ hw hDst rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    have hRead' : wrote μ dst value j (src+j) = value j :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hRead j hj)
    light_side [hRead']
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun _ hj => wrote_done (μ := μ) (dst := dst) (f := value) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := len) le_rfl⟩

/-- Restore both live sides of the same packed ragged copy. -/
def selectorLowRaggedRestorePairBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 0,v 1,v 2] 4 ;;
  .call pStrip [v 0 +' v 2,v 1 +' v 3,v 2] 0

set_option maxHeartbeats 1500000 in
theorem selectorLowRaggedRestorePair_meets {lim : Limits} {P : Program}
    {d entry pStrip src dst len width : ℕ} {μ : ℕ → ℤ} (value : Bool → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody) (hDepth : d < lim.depth)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+2*len ≤ lim.space) (hDst : dst+2*width ≤ lim.space)
    (hLen : len ≤ width)
    (hApart : Apart src (2*len) dst (2*width))
    (hRead : ∀ side : Bool, ∀ i < len, μ (src+(if side then len else 0)+i) = value side i) :
    Meets lim P entry d [src,dst,len,width] μ (40*len+100) fun _ out =>
      (∀ side : Bool, ∀ i < len, out (dst+(if side then width else 0)+i) = value side i) ∧
      SameOutside μ out dst (2*width) := by
  have hL : Apart src len dst len := by unfold Apart at *; omega
  have hR : Apart (src+len) len (dst+width) len := by unfold Apart at *; omega
  have hLeft := selectorLowRaggedRestoreStrip_meets (d := d+1) (value false) hStrip hw
    (by omega) (by omega) hL (fun j hj => by simpa using hRead false j hj)
  apply Meets.of_body he
  unfold selectorLowRaggedRestorePairBody
  light_call hLeft with ret mid hMid
  have hRead' (i : ℕ) (hi : i < len) : mid (src+len+i) = value true i := by
    have hs := hMid.2 (src+len+i) (by unfold Apart at hApart; unfold Outside; omega)
    exact hs.trans (by simpa using hRead true i hi)
  have hRight := selectorLowRaggedRestoreStrip_meets (d := d+1) (value true) hStrip hw
    (by omega) (by omega) hR hRead'
  refine Ends.callTo hRight ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro _ out hOut
  constructor
  · intro side i hi
    cases side
    · simpa using (hOut.2 (dst+i) (by unfold Outside; omega)).trans (hMid.1 i hi)
    · simpa using hOut.1 i hi
  · intro z hz
    unfold Outside at *
    exact (hOut.2 z (by omega)).trans (hMid.2 z (by omega))

/-- Restore all copy pairs by advancing one ragged source cursor.
ABI `[ragged,dense,copies,width,lengths]`. -/
def selectorLowRaggedRestoreBody (pPair : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .set 6 (v 0) ;;
  .while (v 5 <' v 2) (
    .set 7 (M (v 4 +' v 5)) ;;
    .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
    .set 6 (v 6 +' k 2 *' v 7) ;;
    .set 5 (v 5 +' k 1) ;;
    .set 7 (k 0) ;;
    .set 8 (k 0)) ;;
  .set 0 (k 0)

def selectorLowRaggedRestoreTime (copies width : ℕ) : ℕ := (40*width+250)*copies+85

set_option maxHeartbeats 2700000 in
theorem selectorLowRaggedRestore_meets {lim : Limits} {P : Program}
    {d entry pPair pStrip ragged dense copies width lengths : ℕ} {μ : ℕ → ℤ}
    (len : ℕ → ℕ) (value : ℕ → Bool → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowRaggedRestoreBody pPair))
    (hPair : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word)
    (hSource : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDest : dense+(2*width)*copies ≤ lim.space) (hTable : lengths+copies ≤ lim.space)
    (hSepSource : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepTable : Apart lengths copies dense ((2*width)*copies))
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (hRead : ∀ j < copies, ∀ side : Bool, ∀ i < len j,
      μ (ragged+selectorLowRaggedTarget len j side i) = value j side i) :
    Meets lim P entry d [ragged,dense,copies,width,lengths] μ (selectorLowRaggedRestoreTime copies width)
      (fun _ out => (∀ j < copies, ∀ side : Bool, ∀ i < len j,
        out (dense+(2*width)*j+(if side then width else 0)+i) = value j side i) ∧
        SameOutside μ out dense ((2*width)*copies)) := by
  let pref := selectorLowRaggedPrefix len
  let Inv (j : ℕ) (σ : State) :=
    σ.loc = frame [ragged,dense,copies,width,lengths,j,ragged+pref j] ∧
    (∀ a < j, ∀ side : Bool, ∀ i < len a,
      σ.mem (dense+(2*width)*a+(if side then width else 0)+i) = value a side i) ∧
    SameOutside μ σ.mem dense ((2*width)*copies)
  have hZero : pref 0 = 0 := by simp [pref,selectorLowRaggedPrefix]
  have hCur (j : ℕ) (hj : j ≤ copies) : ragged+pref j ≤ lim.space :=
    (Nat.add_le_add_left (selectorLowRaggedPrefix_mono len hj) ragged).trans hSource
  let cost := 40*width+230
  change Apart ragged (pref copies) dense ((2*width)*copies) at hSepSource
  apply Meets.of_body he
  unfold selectorLowRaggedRestoreBody selectorLowRaggedRestoreTime
  light_set (0 : ℤ)
  light_set (ragged : ℤ)
  have hLoop : Ends lim P d
      (.while (v 5 <' v 2) (
        .set 7 (M (v 4 +' v 5)) ;;
        .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
        .set 6 (v 6 +' k 2 *' v 7) ;;
        .set 5 (v 5 +' k 1) ;;
        .set 7 (k 0) ;;
        .set 8 (k 0)))
      ⟨frame [ragged,dense,copies,width,lengths,0,ragged],μ⟩ ((40*width+250)*copies+35) (Inv copies) := by
    refine (Ends.while (Q := Inv copies) Inv copies (fun _ => cost) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨by simp [hZero],by simp [SameOn.refl]⟩
    · intro j σ hj hInv
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hloc,hVals,hFrame⟩ := hInv
      change loc = frame [ragged,dense,copies,width,lengths,j,ragged+pref j] at hloc
      subst loc
      dsimp only at hVals hFrame
      let out := dense+(2*width)*j
      let cur := ragged+pref j
      have hSucc : pref (j+1) = pref j+2*len j := selectorLowRaggedPrefix_succ len j
      have hCurNext : cur+2*len j ≤ lim.space := by have h := hCur (j+1) (by omega); omega
      have hPr : pref j+2*len j ≤ pref copies := by
        have h := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
        change pref (j+1) ≤ pref copies at h
        omega
      have hLenJ := (hLen j hj).1
      have hOutEnd : out+2*width ≤ dense+(2*width)*copies := by
        have h := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at h
        dsimp [out]
        omega
      have hProduct : (2 : ℤ)*(width : ℤ)*j ≤ lim.word := by
        have ht : (2*width)*j ≤ lim.space := by dsimp [out] at hOutEnd; omega
        exact (by exact_mod_cast ht : (2 : ℤ)*(width : ℤ)*j ≤ (lim.space : ℤ)).trans hw
      have hProductNonneg : 0 ≤ (2 : ℤ)*(width : ℤ)*j := by positivity
      have hOutWord : (dense : ℤ)+2*(width : ℤ)*j ≤ lim.word := by
        have ht : out ≤ lim.space := by omega
        exact (by exact_mod_cast (show dense+(2*width)*j ≤ lim.space from ht) :
          (dense : ℤ)+2*(width : ℤ)*j ≤ (lim.space : ℤ)).trans hw
      have hReadLenNat : mem (lengths+j) = (len j : ℤ) :=
        (hFrame _ (by unfold Apart at hSepTable; unfold Outside; omega)).trans (hLen j hj).2
      have hReadLen : mem ((lengths : ℤ)+(j : ℤ)).toNat = (len j : ℤ) := by
        rw [show ((lengths : ℤ)+(j : ℤ)).toNat = lengths+j by omega]
        exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hLen j hj).2
      have hReadJ (side : Bool) (i : ℕ) (hi : i < len j) :
          mem (cur+(if side then len j else 0)+i) = value j side i := by
        have ht := selectorLowRaggedTarget_lt_end len j side hi
        change selectorLowRaggedTarget len j side i < pref (j+1) at ht
        have hb := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
        change pref (j+1) ≤ pref copies at hb
        have hAddress : cur+(if side then len j else 0)+i = ragged+selectorLowRaggedTarget len j side i := by
          simp only [cur,pref,selectorLowRaggedTarget]
          omega
        rw [hAddress]
        exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hRead j hj side i hi)
      have hApart : Apart cur (2*len j) out (2*width) := by
        unfold Apart at *
        dsimp [cur,out]
        omega
      have hp := selectorLowRaggedRestorePair_meets (d := d+1) (value j) hPair hStrip
        (by omega) hw hCurNext (hOutEnd.trans hDest) hLenJ hApart hReadJ
      refine ⟨by light_side,by light_side,?_⟩
      light_set (len j : ℤ) using hReadLen,hReadLenNat
      light_call hp using cur,out,Nat.cast_add,Nat.cast_mul with ret mid hPost
      light_set ((ragged+pref (j+1) : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hSucc
      light_set ((j+1 : ℕ) : ℤ) using Nat.cast_add
      light_set (0 : ℤ)
      refine Ends.setTo 0 ?_ (by light_side) (by light_time [cost])
      refine ⟨?_,?_,?_⟩
      · have h := frame_append_zeros ([ragged,dense,copies,width,lengths,
          (j : ℤ)+1,((ragged+pref (j+1) : ℕ) : ℤ)] : List ℤ) 2
        simpa [setLocal,Nat.cast_add] using h
      · intro a ha side i hi
        by_cases h : a = j
        · subst a
          exact hPost.1 side i hi
        · have hA : a < j := by omega
          have hh := (hLen a (by omega)).1
          have haEnd := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hA)
          rw [Nat.mul_succ] at haEnd
          exact (hPost.2 _ (by unfold Outside; dsimp [out]; split <;> omega)).trans
            (hVals a hA side i hi)
      · intro z hz
        exact (hPost.2 z (by unfold Outside at *; dsimp [out]; omega)).trans (hFrame z hz)
    · intro σ hInv
      have hloc := hInv.1
      change σ.loc = _ at hloc
      exact ⟨by light_side [hloc],by light_side [hloc],hInv⟩
    · simp [cost,Cond.cost,Expr.cost]
      have hMul := Nat.mul_le_mul_right copies (show 4+(40*width+230) ≤ 40*width+250 by omega)
      rw [Nat.mul_comm copies (4+(40*width+230))]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ hσ
  rcases σ with ⟨loc,mem⟩
  obtain ⟨hloc,hResults,hPreserved⟩ := hσ
  change loc = frame [ragged,dense,copies,width,lengths,copies,ragged+pref copies] at hloc
  subst loc
  exact Ends.setTo 0 ⟨hResults,hPreserved⟩ (by light_side) (by light_time)

/-- The runtime width-strided restore addresses exactly the canonical
period-one endpoint rank, including the request-major order. -/
theorem selectorLowRaggedRestore_fullFoldRead {requests copies width dense : ℕ}
    {out : ℕ → ℤ} (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hRestore : ∀ j < requests*copies, ∀ side : Bool, ∀ i < len (j/copies) (j%copies),
      out (dense+(2*width)*j+(if side then width else 0)+i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i 0 else 0) :
    ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width),
      i.val < len r.val c.val →
      out (dense+(selectorLowGlobalSourceRank requests copies width 1
        (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0 := by
  intro r c side i hi
  let j := r.val*copies+c.val
  have hc : 0 < copies := Nat.zero_lt_of_lt c.isLt
  have hj : j < requests*copies := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at hh
    dsimp [j]
    omega
  have hd : j/copies = r.val := by
    dsimp [j]
    rw [Nat.mul_comm r.val copies,Nat.mul_add_div hc,Nat.div_eq_of_lt c.isLt,Nat.add_zero]
  have hm : j%copies = c.val := by
    dsimp [j]
    rw [Nat.mul_comm r.val copies,Nat.mul_add_mod,Nat.mod_eq_of_lt c.isLt]
  have h := hRestore j hj side i.val (by simpa [hd,hm] using hi)
  rw [hd,hm,dif_pos c.isLt] at h
  rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val]
  cases side <;> simp [j] at h ⊢ <;> convert h using 2 <;> ring

end APSPResearch

end

/-! ### merged from `OracleLightSelectorLowRaggedRestoreInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightSelectorLowRaggedRestoreStrip_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowRaggedRestoreStripBody a b t)
    (hLive : oracleLightDenseSpan ready (a.loc 0) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorLowRaggedRestoreStripBody
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (a.loc 2) := by
  unfold selectorLowRaggedRestoreStripBody at h ⊢
  cases h with | seq hCopy hReturn =>
  change Exec lim P d (.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3)))) a _ _ at hCopy
  obtain ⟨final,hTrack,hSpan⟩ := oracleTrackedStoreFor_initialized (ready := ready) (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hCopy (by
      intro u live hLoc hIncl hi hI
      refine ⟨by constructor <;> trivial,⟨by constructor <;> trivial,?_⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hIncl (hLive _ hi hI)
      · rw [Set.singleton_subset_iff]
        simp [Expr.val,Op.eval,hLoc 1 (by decide)])
  cases hReturn with | set hSafe =>
  exact ⟨final,.seq hTrack (.set hSafe trivial),fun i hi hI => hSpan i hi hI (Set.mem_singleton _)⟩

theorem oracleLightSelectorLowRaggedRestorePair_initialized
    {lim : Limits} {P : Program} {d t pStrip : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (h : Exec lim P d (selectorLowRaggedRestorePairBody pStrip) a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : oracleLightDenseSpan ready (a.loc 0+a.loc 2) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRaggedRestorePairBody pStrip)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (a.loc 2) ∧
      oracleLightDenseSpan final (a.loc 1+a.loc 3) (a.loc 2) := by
  unfold selectorLowRaggedRestorePairBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafeL hGetL hDepthL hRunL =>
  rw [hs,Option.some.injEq] at hGetL
  cases hGetL
  obtain ⟨live,hTrackL,hSpanL⟩ := oracleLightSelectorLowRaggedRestoreStrip_initialized hRunL
    (by simpa [frame,Expr.val] using hL)
  cases hSecond with | call hSafeR hGetR hDepthR hRunR =>
  rw [hs,Option.some.injEq] at hGetR
  cases hGetR
  have hR' : oracleLightDenseSpan live (a.loc 0+a.loc 2) (a.loc 2) :=
    fun i hi hI => hTrackL.keeps (hR i hi hI)
  obtain ⟨final,hTrackR,hSpanR⟩ := oracleLightSelectorLowRaggedRestoreStrip_initialized hRunR
    (by simpa [frame,Expr.val,Op.eval] using hR')
  refine ⟨final,.seq (.call hSafeL ?_ hs hDepthL hTrackL) (.call hSafeR ?_ hs hDepthR hTrackR),?_,?_⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · have hSpanL' : oracleLightDenseSpan live (a.loc 1) (a.loc 2) := by
      simpa [frame,Expr.val] using hSpanL
    exact fun i hi hI => hTrackR.keeps (hSpanL' i hi hI)
  · simpa [frame,Expr.val,Op.eval] using hSpanR

private def lowRaggedRestoreLoop (pPair : ℕ) : Stmt :=
  .while (v 5 <' v 2) (
    .set 7 (M (v 4 +' v 5)) ;;
    .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
    .set 6 (v 6 +' k 2 *' v 7) ;;
    .set 5 (v 5 +' k 1) ;;
    .set 7 (k 0) ;;
    .set 8 (k 0))

set_option maxHeartbeats 1500000 in
private theorem lowRaggedRestoreLoop_initialized
    {lim : Limits} {P : Program} {d t pPair pStrip ragged dense copies width lengths : ℕ}
    {a b : State} {known ready : Set ℤ}
    (len : ℕ → ℕ)
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan known ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan known lengths copies)
    (hLen : ∀ j < copies, len j ≤ width)
    (h : Exec lim P d (lowRaggedRestoreLoop pPair) a b t)
    (hSub : known ⊆ ready)
    (hLoc1 : a.loc 1 = dense) (hLoc2 : a.loc 2 = copies) (hLoc3 : a.loc 3 = width)
    (hLoc4 : a.loc 4 = lengths) (j : ℕ) (hJ : a.loc 5 = j)
    (hCur : a.loc 6 = ((ragged+selectorLowRaggedPrefix len j : ℕ) : ℤ))
    (hTable : ∀ i < copies, a.mem (lengths+i) = (len i : ℤ)) :
    ∃ final, OracleNativeInitializedExec lim P d (lowRaggedRestoreLoop pPair)
      a b t ready final := by
  generalize hCode : lowRaggedRestoreLoop pPair = s at h
  unfold lowRaggedRestoreLoop at hCode
  induction h generalizing j ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hFalse (by trivial)⟩
  | @whileTrue dep before mid after c body fuel rest hSafe hTrue hStep hTail _ ih =>
    cases hCode
    have hj : j < copies := by
      have hj' : (j : ℤ) < copies := by simpa [Cond.Holds,Expr.val,hLoc2,hJ] using hTrue
      exact_mod_cast hj'
    let cur := ragged+selectorLowRaggedPrefix len j
    let dst := dense+(2*width)*j
    have hPref : selectorLowRaggedPrefix len j+2*len j ≤ selectorLowRaggedPrefix len copies := by
      rw [← selectorLowRaggedPrefix_succ]
      exact selectorLowRaggedPrefix_mono len (Nat.succ_le_of_lt hj)
    have hEndDst : dst+2*width ≤ dense+(2*width)*copies := by
      have hStep := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hStep
      dsimp [dst]
      omega
    cases hStep with | seq hLoad hRest =>
    cases hRest with | seq hCall hRest =>
    cases hRest with | seq hNext hRest =>
    cases hRest with | seq hInc hRest =>
    cases hRest with | seq hClearA hClearB =>
    cases hLoad with | set hLoad =>
    cases hCall with | call hSafeP hGetP hDepthP hRun =>
    rw [hp,Option.some.injEq] at hGetP
    cases hGetP
    have hCell : before.mem ((before.loc 4+before.loc 5).toNat) = (len j : ℤ) := by
      simpa only [hLoc4,hJ,← Nat.cast_add,Int.toNat_natCast] using hTable j hj
    have hArgs : [before.loc 6,before.loc 1+2*before.loc 3*before.loc 5,len j,before.loc 3] =
        [((cur : ℕ) : ℤ),dst,len j,width] := by
      simp [hCur,hLoc1,hLoc3,hJ,cur,dst,Nat.cast_mul,Nat.cast_add]
    have hRun' : ∃ next f, Exec lim P (dep+1) (selectorLowRaggedRestorePairBody pStrip)
        ⟨frame [cur,dst,len j,width],before.mem⟩ next f ∧
        SameOutside before.mem next.mem dst (2*width) := by
      have hSem := selectorLowRaggedRestorePair_meets (μ := before.mem) (d := dep+1)
        (src := cur) (dst := dst) (len := len j) (width := width)
        (fun side i => before.mem (cur+(if side then len j else 0)+i)) hp hs hDepth hSpace
        (by dsimp [cur]; omega) (by omega) (hLen j hj)
        (by unfold Apart at hSep ⊢; dsimp [cur]; omega) (by intros; rfl)
      obtain ⟨stmt,hStmt,next,fuel,hExec,_,hPost⟩ := hSem
      rw [hp,Option.some.injEq] at hStmt
      cases hStmt
      exact ⟨next,fuel,hExec,hPost.2⟩
    obtain ⟨next,f,hExec,hFrame⟩ := hRun'
    have hSame := oracleNativeExec_unique hRun
      (by simpa [Expr.val,Op.eval,hCell,hArgs] using hExec)
    rcases hSame with ⟨rfl,_⟩
    have hSrcSpan (offset : ℕ) (hOff : offset ≤ len j) :
        oracleLightDenseSpan ready ((cur : ℤ)+offset) (len j) := by
      intro i hi hI
      have hPref' : (selectorLowRaggedPrefix len j : ℤ)+2*len j ≤ selectorLowRaggedPrefix len copies := by
        exact_mod_cast hPref
      have hCellLive := hSub (hLive ((selectorLowRaggedPrefix len j : ℤ)+offset+i)
        (by positivity) (by omega))
      simpa [cur,Nat.cast_add,add_assoc] using hCellLive
    obtain ⟨live,hTrack,_,_⟩ := oracleLightSelectorLowRaggedRestorePair_initialized hs hRun
      (by simpa [frame,Expr.val,Op.eval,hCell,hArgs] using hSrcSpan 0 (by omega))
      (by simpa [frame,Expr.val,Op.eval,hCell,hArgs] using hSrcSpan (len j) le_rfl)
    cases hNext with | set hNext =>
    cases hInc with | set hInc =>
    cases hClearA with | set hClearA =>
    cases hClearB with | set hClearB =>
    obtain ⟨final,hTrackTail⟩ := ih (ready := live) hDepth (hSub.trans hTrack.keeps)
      (by simpa using hLoc1) (by simpa using hLoc2) (by simpa using hLoc3) (by simpa using hLoc4)
      (j+1) (by simp [Expr.val,Op.eval,hJ,Nat.cast_add])
      (by simp [Expr.val,Op.eval,hCell,hCur,selectorLowRaggedPrefix_succ,Nat.cast_add,Nat.cast_mul]; ring)
      (by
        intro i hi
        exact (hFrame _ (by unfold Apart at hSepLen; unfold Outside; omega)).trans (hTable i hi)) rfl
    refine ⟨final,.whileTrue hSafe hTrue (by trivial)
      (.seq (.set hLoad ⟨by trivial,?_⟩) (.seq (.call hSafeP ?_ hp hDepthP hTrack)
      (.seq (.set hNext (by trivial)) (.seq (.set hInc (by trivial)) (.seq (.set hClearA trivial)
        (.set hClearB trivial)))))) hTrackTail⟩
    · simpa [Expr.val,Op.eval,hLoc4,hJ] using hSub (hLiveLen j (by positivity) (by exact_mod_cast hj))
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The actual ragged restore reads only its live length table and the
two contiguous strips for each copy. -/
theorem oracleLightSelectorLowRaggedRestore_initialized
    {lim : Limits} {P : Program} {d t pPair pStrip ragged dense copies width lengths : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (len : ℕ → ℕ)
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan ready ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan ready lengths copies)
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (h : Exec lim P d (selectorLowRaggedRestoreBody pPair)
      ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreBody pPair)
      ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t ready final := by
  unfold selectorLowRaggedRestoreBody at h ⊢
  cases h with | seq hIndex hRest =>
  cases hRest with | seq hCursor hRest =>
  cases hRest with | seq hLoop hReturn =>
  cases hIndex with | set hIndex =>
  cases hCursor with | set hCursor =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack⟩ := lowRaggedRestoreLoop_initialized len hp hs hDepth hSpace hSrc hDst
    hSep hSepLen hLive hLiveLen (fun j hj => (hLen j hj).1) hLoop Set.Subset.rfl
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) 0
    (by simp [Expr.val]) (by simp [Expr.val,frame,selectorLowRaggedPrefix])
    (fun i hi => (hLen i hi).2)
  exact ⟨final,.seq (.set hIndex trivial) (.seq (.set hCursor trivial) (.seq hTrack (.set hReturn trivial)))⟩

/-- Initialize the whole dense destination before restoring the live
strips, so trailing padding cells are safe for any subsequent reader. -/
def selectorLowRaggedRestoreZeroBody (pFill pRestore : ℕ) : Stmt :=
  .call pFill [v 1,k 2 *' v 3 *' v 2,k 0] 9 ;;
  .call pRestore [v 0,v 1,v 2,v 3,v 4] 0

def selectorLowRaggedRestoreZeroTime (copies width : ℕ) : ℕ :=
  fillTime ((2*width)*copies)+selectorLowRaggedRestoreTime copies width+20

/-- The dense zero-fill is dominated by the already charged restore. -/
theorem selectorLowRaggedRestoreZeroTime_le (copies width : ℕ) :
    selectorLowRaggedRestoreZeroTime copies width ≤ 2*selectorLowRaggedRestoreTime copies width := by
  unfold selectorLowRaggedRestoreZeroTime selectorLowRaggedRestoreTime fillTime
  rw [Nat.mul_comm (2*width) copies]
  nlinarith

set_option maxHeartbeats 1500000 in
/-- Produce the actual width-strided bank from live ragged inputs and
record the whole dense region as initialized, with exact active cells. -/
theorem oracleLightSelectorLowRaggedRestoreZero_ends
    {lim : Limits} {P : Program} {d pFill pRestore pPair pStrip ragged dense copies width lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (len : ℕ → ℕ) (value : ℕ → Bool → ℕ → ℤ)
    (hf : P[pFill]? = some fillBody)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreBody pPair))
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space) (hTable : lengths+copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan ready ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan ready lengths copies)
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (hRead : ∀ j < copies, ∀ side : Bool, ∀ i < len j,
      μ (ragged+selectorLowRaggedTarget len j side i) = value j side i) :
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime copies width ∧
      OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
        ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dense ((2*width)*copies : ℕ) ∧
      (∀ j < copies, ∀ side : Bool, ∀ i < len j,
        out.mem (dense+(2*width)*j+(if side then width else 0)+i) = value j side i) ∧
      SameOutside μ out.mem dense ((2*width)*copies) := by
  let size := (2*width)*copies
  have hKeep (mem : ℕ → ℤ) (hFrame : SameOutside μ mem dense size) :
      ∀ j < copies, len j ≤ width ∧ mem (lengths+j) = (len j : ℤ) := by
    intro j hj
    exact ⟨(hLen j hj).1,(hFrame _ (by unfold Apart at hSepLen; unfold Outside size; omega)).trans (hLen j hj).2⟩
  have hRaggedKeep (mem : ℕ → ℤ) (hFrame : SameOutside μ mem dense size) :
      ∀ j < copies, ∀ side : Bool, ∀ i < len j,
        mem (ragged+selectorLowRaggedTarget len j side i) = value j side i := by
    intro j hj side i hi
    have hPref := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
    rw [selectorLowRaggedPrefix_succ] at hPref
    have hInside : selectorLowRaggedTarget len j side i < selectorLowRaggedPrefix len copies := by
      unfold selectorLowRaggedTarget
      cases side <;> simp <;> omega
    exact (hFrame _ (by unfold Apart at hSep; unfold Outside size; omega)).trans (hRead j hj side i hi)
  have hFill := fill_meets (d := d+1) (μ := μ) (dst := dense) (n := size) (x := 0) hf hSpace hDst
  obtain ⟨fBody,hFillCode,filled,tF,hExecF,hTimeF,hPostF⟩ := hFill
  rw [hf,Option.some.injEq] at hFillCode
  cases hFillCode
  obtain ⟨live,hTrackF,hFilled⟩ := oracleLightFill_initialized (r := ready) hExecF
  have hFilled' : oracleLightDenseSpan live dense size := by simpa [oracleLightDenseSpan,frame] using hFilled
  have hRestore := selectorLowRaggedRestore_meets (d := d+1) (μ := filled.mem) len value hr hp hs
    (by omega) hSpace hSmall hWidth hSrc hDst hTable hSep hSepLen
      (hKeep _ hPostF.2) (hRaggedKeep _ hPostF.2)
  obtain ⟨rBody,hRCode,restored,tR,hExecR,hTimeR,hPostR⟩ := hRestore
  rw [hr,Option.some.injEq] at hRCode
  cases hRCode
  obtain ⟨final,hTrackR⟩ := oracleLightSelectorLowRaggedRestore_initialized (ready := live)
    len hp hs (by omega) hSpace hSrc hDst hSep hSepLen
    (fun i hi hI => hTrackF.keeps (hLive i hi hI))
    (fun i hi hI => hTrackF.keeps (hLiveLen i hi hI))
    (hKeep _ hPostF.2) hExecR
  let start : State := ⟨frame [ragged,dense,copies,width,lengths],μ⟩
  let center : State := ⟨Function.update start.loc 9 (filled.loc 0),filled.mem⟩
  let out : State := ⟨Function.update center.loc 0 (restored.loc 0),restored.mem⟩
  have hDense : (dense : ℤ) ≤ lim.word := by omega
  have hRagged : (ragged : ℤ) ≤ lim.word := by omega
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  have hLengths : (lengths : ℤ) ≤ lim.word := by omega
  have hWidth' : (width : ℤ) ≤ lim.word := by omega
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSize' : 2*(width : ℤ)*copies ≤ lim.word := by simpa [size,Nat.cast_mul] using hSize
  have hSizePos : 0 ≤ 2*(width : ℤ)*copies := by positivity
  have hFillCall : OracleNativeInitializedExec lim P d (.call pFill [v 1,k 2 *' v 3 *' v 2,k 0] 9)
      start center (9+tF) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · exact hf
    · omega
    · simpa [start,frame,Expr.val,Op.eval,size,Nat.cast_mul] using hTrackF
  have hRestoreCall : OracleNativeInitializedExec lim P d (.call pRestore [v 0,v 1,v 2,v 3,v 4] 0)
      center out (7+tR) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hr
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackR
  refine ⟨out,(9+tF)+(7+tR),final,?_,.seq hFillCall hRestoreCall,
    fun i hi hI => hTrackR.keeps (hFilled' i hi hI),hPostR.1,?_⟩
  · unfold selectorLowRaggedRestoreZeroTime
    change tF ≤ fillTime size at hTimeF
    change (9+tF)+(7+tR) ≤ fillTime size + selectorLowRaggedRestoreTime copies width + 20
    omega
  · intro j hj
    exact (hPostR.2 _ hj).trans (hPostF.2 _ hj)

/-- Specialize the initialized restore to the canonical period-one bank
ordering consumed by the scalar low readout. -/
theorem oracleLightSelectorLowRaggedRestoreZero_ranked_ends
    {lim : Limits} {P : Program}
    {d pFill pRestore pPair pStrip ragged dense requests copies width lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hf : P[pFill]? = some fillBody)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreBody pPair))
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word) :
    let jobs := requests*copies
    let active (j : ℕ) := len (j/copies) (j%copies)
    let gather (j : ℕ) (side : Bool) (i : ℕ) :=
      if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i 0 else 0
    let size := jobs*(2*width)
    let packed := selectorLowRaggedPrefix active jobs
    ragged+packed ≤ lim.space → dense+size ≤ lim.space → lengths+jobs ≤ lim.space →
    Apart ragged packed dense size → Apart lengths jobs dense size →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, active j ≤ width ∧ μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) = gather j side i) →
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width ∧
      OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
        ⟨frame [ragged,dense,jobs,width,lengths],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dense size ∧
      (∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width), i.val < len r.val c.val →
        out.mem (dense+(selectorLowGlobalSourceRank requests copies width 1
          (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0) ∧
      SameOutside μ out.mem dense size := by
  intro jobs active gather size packed hSrc hDst hLenFit hSep hSepLen hSrcLive hLenLive hLen hRead
  have hSize : (2*width)*jobs = size := Nat.mul_comm ..
  obtain ⟨out,t,final,hTime,hTrace,hSpan,hOut,hKeep⟩ :=
    oracleLightSelectorLowRaggedRestoreZero_ends active gather hf hr hp hs hDepth hSpace hSmall hWidth
      hSrc (by rwa [hSize]) hLenFit (by rwa [hSize]) (by rwa [hSize]) hSrcLive hLenLive hLen hRead
  refine ⟨out,t,final,hTime,hTrace,by simpa only [hSize] using hSpan,?_,
    by simpa only [hSize] using hKeep⟩
  exact selectorLowRaggedRestore_fullFoldRead len read hOut

end APSPResearch

end

/-! ### merged from `OracleLightLowRaggedScatterRestore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler EndStatement ThreeSumApsp
open scoped BigOperators

/-- Stable owner coverage authenticates the actual compact-bank value of
each live coefficient at its request-major source rank. -/
theorem SelectorLowBankOwnership.raggedFullFoldRead
    {w total sources requests copies width ragged : ℕ}
    {jobs : ℕ → SelectorTileScheduledJob w}
    {owner : ℕ → Option (ℕ × ℕ)} {value : ℕ → ℤ}
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (key bucket rank : ℕ → ℕ) (source : ℕ → ℕ → ℕ) :
    let active (j : ℕ) := len (j/copies) (j%copies)
    let packed := selectorLowRaggedPrefix active (requests*copies)
    SelectorLowBankOwnership jobs total ragged packed owner value →
    ∀ (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) active ragged),
    (∀ j < requests*copies, active j ≤ width) →
    (∀ b, 0 < cntEq key b sources → ∃ j < total, bucket j = b) →
    (∀ j < total, (jobs j).b.count = cntEq key (bucket j) sources) →
    (∀ j < total, ∀ r < (jobs j).b.count,
      let s := source j r
      s < sources ∧ sortPos key sources s = cntLt key (bucket j) sources+r ∧
      rank s = (2*((route j).copy r)+(if (route j).side r then 1 else 0))*width+(route j).degree r) →
    (∀ j < total, ∀ r < (jobs j).b.count, (route j).copy r < requests*copies) →
    (∀ j < requests*copies, ∀ side : Bool, ∀ i < active j,
      ∃ s < sources, rank s = (2*j+(if side then 1 else 0))*width+i) →
    (∀ j < total, ∀ r < (jobs j).b.count,
      let c := (route j).copy r
      (route j).coefficient r =
        if hc : c%copies < copies then read (c/copies) ⟨c%copies,hc⟩
          ((route j).side r) ((route j).degree r) 0 else 0) →
    ∀ j < requests*copies, ∀ side : Bool, ∀ i < active j,
      value (selectorLowRaggedTarget active j side i) =
        if hc : j%copies < copies then read (j/copies) ⟨j%copies,hc⟩ side i 0 else 0 := by
  intro active packed hOwn route hLen hCover hCount hRoute hRouteCopy hSource hCoeff j hj side i hi
  obtain ⟨s,hs,hRank⟩ := hSource j hj side i hi
  obtain ⟨u,hu,r,hr,hSrc⟩ := selectorLowStableBucket_cover jobs total sources key bucket source
    hCover hCount (fun u hu r hr => ⟨(hRoute u hu r hr).1,(hRoute u hu r hr).2.1⟩) s hs
  have hCoord := (hRoute u hu r hr).2.2
  rw [hSrc,hRank] at hCoord
  obtain ⟨hC,hS,hD⟩ := selectorLowDenseStripRank_injective
    (((route u).live r hr).trans_le (hLen _ (hRouteCopy u hu r hr)))
    (hi.trans_le (hLen j hj)) hCoord.symm
  have hValue := hCoeff u hu r hr
  dsimp only at hValue
  rw [hC,hS,hD] at hValue
  exact (hOwn.raggedCoefficient active route hj hu hr hC hS hD).trans hValue

/-- Build the low-bank ownership certificate and recover the exact
ragged source values from the same stable-sort representatives. -/
theorem selectorLowRaggedStableOwnership_fullFoldRead
    {w total sources requests copies width ragged : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (key bucket rank : ℕ → ℕ) (source : ℕ → ℕ → ℕ) :
    let active (j : ℕ) := len (j/copies) (j%copies)
    let packed := selectorLowRaggedPrefix active (requests*copies)
    ∀ (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) active ragged),
    (∀ s < sources, ∀ u < sources, rank s = rank u → s = u) →
    (∀ j < total, ∀ u < total, bucket j = bucket u → j = u) →
    (∀ j < requests*copies, active j ≤ width) →
    (∀ b, 0 < cntEq key b sources → ∃ j < total, bucket j = b) →
    (∀ j < total, (jobs j).b.count = cntEq key (bucket j) sources) →
    (∀ j < total, ∀ r < (jobs j).b.count,
      let s := source j r
      s < sources ∧ key s = bucket j ∧ sortPos key sources s = cntLt key (bucket j) sources+r ∧
      rank s = (2*((route j).copy r)+(if (route j).side r then 1 else 0))*width+(route j).degree r) →
    (∀ j < total, ∀ r < (jobs j).b.count, (route j).copy r < requests*copies) →
    (∀ j < requests*copies, ∀ side : Bool, ∀ i < active j,
      ∃ s < sources, rank s = (2*j+(if side then 1 else 0))*width+i) →
    (∀ j < total, ∀ r < (jobs j).b.count,
      let c := (route j).copy r
      (route j).coefficient r =
        if hc : c%copies < copies then read (c/copies) ⟨c%copies,hc⟩
          ((route j).side r) ((route j).degree r) 0 else 0) →
    ∃ owner value, SelectorLowBankOwnership jobs total ragged packed owner value ∧
      ∀ j < requests*copies, ∀ side : Bool, ∀ i < active j,
        value (selectorLowRaggedTarget active j side i) =
          if hc : j%copies < copies then read (j/copies) ⟨j%copies,hc⟩ side i 0 else 0 := by
  intro active packed route hRank hBucket hLen hCover hCount hSource hCopy hLive hCoeff
  obtain ⟨owner,value,hOwn⟩ := selectorLowRaggedStableOwnership jobs total sources width ragged
    (requests*copies) active route key bucket rank source hRank hBucket hSource
  exact ⟨owner,value,hOwn,hOwn.raggedFullFoldRead len read key bucket rank source route
    hLen hCover hCount (fun j hj r hr => ⟨(hSource j hj r hr).1,(hSource j hj r hr).2.2⟩)
    hCopy hLive hCoeff⟩

set_option maxHeartbeats 1200000 in
/-- Run the raw grouped spill, preserve the length table by disjointness,
and invoke the actual zero-fill and ragged restore on its resulting
signed heap. The restored span is in the canonical low-readout order. -/
theorem selectorLowGroupedRaggedScatterRestore_ranked_ends
    {w : ℕ} {sz : Sizes w} {P : Program} {state : State} {q : ℕ} {memory : ℤ → BitVec w}
    {d pFill pRestore pPair pStrip base total requests copies width ragged dense lengths : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ)
    (before after : List Instr) (baseCell countCell reserve : ℕ) (hw : 0 < w)
    (frameRaw : Framed sz state q memory)
    (hLoc : state.loc = frame [ragged,dense,requests*copies,width,lengths])
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < sz.lim.space) (hCountFit : countCell < sz.lim.space)
    (hBase : state.mem baseCell = (base : ℤ)) (hCount : state.mem countCell = (total : ℤ))
    (hf : P[pFill]? = some fillBody)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreBody pPair))
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+2 < sz.lim.depth) (hSpace : (sz.lim.space : ℤ) ≤ sz.lim.word)
    (hSmall : (2 : ℤ) ≤ sz.lim.word) (hWidth : (2*(width : ℤ)) ≤ sz.lim.word) :
    let count := requests*copies
    let active (j : ℕ) := len (j/copies) (j%copies)
    let packed := selectorLowRaggedPrefix active count
    let size := count*(2*width)
    let budget := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    let code := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    SelectorLowBankOwnership jobs total ragged packed owner value →
    ∀ (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) active ragged),
    (∀ j < total, ∀ r < (jobs j).b.count, (route j).copy r < count) →
    ragged+packed ≤ sz.lim.space → dense+size ≤ sz.lim.space → lengths+count ≤ sz.lim.space →
    Apart ragged packed dense size → Apart lengths count dense size → Apart lengths count ragged packed →
    (∀ b < packed, ((ragged+b : ℕ) : ℤ) ∈ tracked) →
    (∀ b < packed, state.mem (ragged+b) = 0) →
    (∀ b < packed, |value b| < (2 : ℤ)^(w-1)) →
    (∀ j < count, ((lengths+j : ℕ) : ℤ) ∈ tracked) →
    (∀ j < count, active j ≤ width ∧ state.mem (lengths+j) = (active j : ℤ)) →
    (width : ℤ) < (2 : ℤ)^(w-1) →
    (∀ j < count, ∀ side : Bool, ∀ i < active j,
      value (selectorLowRaggedTarget active j side i) =
        if hc : j%copies < copies then read (j/copies) ⟨j%copies,hc⟩ side i 0 else 0) →
    (∀ j < total, (jobs j).LightPrepared sz.lim state.mem (base+11*j)) →
    ∃ (next : ℤ → BitVec w) (out : State) (t : ℕ) (final : Set ℤ),
      exec code (reserve+budget) before.length memory = exec code reserve (before.length+1083) next ∧
      Framed sz ⟨frame [ragged,dense,count,width,lengths],fun i => (next (i : ℤ)).toInt⟩ q next ∧
      t ≤ selectorLowRaggedRestoreZeroTime count width ∧
      OracleNativeInitializedExec sz.lim P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
        ⟨frame [ragged,dense,count,width,lengths],fun i => (next (i : ℤ)).toInt⟩ out t tracked final ∧
      oracleLightDenseSpan final dense size ∧
      (∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width), i.val < len r.val c.val →
        out.mem (dense+(selectorLowGlobalSourceRank requests copies width 1
          (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0) ∧
      SameOutside (fun i => (next (i : ℤ)).toInt) out.mem dense size := by
  intro count active packed size budget code hOwn route hRouteCopy hSrc hDst hLenFit hSep hSepLen
    hSepRaw hTrack hZero hWord hTrackLen hLen hSigned hValue hPrepared
  let keep (i : ℕ) := lengths ≤ i ∧ i < lengths+count
  have hKeep (i : ℕ) (hi : keep i) :
      i < sz.lim.space ∧ (i : ℤ) ∈ tracked ∧
        |state.mem i| < (2 : ℤ)^(w-1) ∧
        ∀ j < total, ∀ r < (jobs j).b.count, (i : ℤ) ≠ (jobs j).scatter.base+(jobs j).request r := by
    have hi' : i-lengths < count := by dsimp [keep] at hi; omega
    have hI : lengths+(i-lengths) = i := by dsimp [keep] at hi; omega
    obtain ⟨hBound,hValue⟩ := hLen _ hi'
    rw [hI] at hValue
    refine ⟨by dsimp [keep] at hi; omega,by simpa only [hI] using hTrackLen _ hi',?_,?_⟩
    · rw [hValue,abs_of_nonneg (by positivity)]
      exact (show (active (i-lengths) : ℤ) ≤ width by exact_mod_cast hBound).trans_lt hSigned
    · intro j hj r hr'
      have hTarget := (selectorLowRaggedTarget_lt_end active ((route j).copy r) ((route j).side r) ((route j).live r hr')).trans_le
        (selectorLowRaggedPrefix_mono active (Nat.succ_le_of_lt (hRouteCopy j hj r hr')))
      have hRoute := (route j).id_eq r hr'
      rw [(route j).base_eq,hRoute]
      intro hEqual
      dsimp [keep,packed] at hi hSepRaw ⊢
      unfold Apart at hSepRaw
      omega
  obtain ⟨next,hRaw,_,hBank,hLengths,_,hFrame⟩ := selectorLowGroupedTileBankReentry jobs base total ragged
    packed reserve tracked layout owner value hOwn before after baseCell countCell hw frameRaw
    hBaseCell hCountCell hBaseFit hCountFit hBase hCount hSrc hTrack hZero hWord keep hKeep hPrepared
  let heap (i : ℕ) := (next (i : ℤ)).toInt
  have hSpan (base size : ℕ) (hNat : ∀ j < size, ((base+j : ℕ) : ℤ) ∈ tracked) :
      oracleLightDenseSpan tracked base size := by
    intro i hi hI
    have hi' : i.toNat < size := by omega
    simpa only [Nat.cast_add,Int.toNat_of_nonneg hi] using hNat _ hi'
  have hLen' (j : ℕ) (hj : j < count) : active j ≤ width ∧ heap (lengths+j) = (active j : ℤ) :=
    ⟨(hLen j hj).1,(hLengths _ (by dsimp [keep]; omega)).trans (hLen j hj).2⟩
  have hRead (j : ℕ) (hj : j < count) (side : Bool) (i : ℕ) (hi : i < active j) :
      heap (ragged+selectorLowRaggedTarget active j side i) =
        if hc : j%copies < copies then read (j/copies) ⟨j%copies,hc⟩ side i 0 else 0 := by
    have hBound := (selectorLowRaggedTarget_lt_end active j side hi).trans_le
      (selectorLowRaggedPrefix_mono active (Nat.succ_le_of_lt hj))
    exact (hBank _ hBound).trans (hValue j hj side i hi)
  obtain ⟨out,t,final,hTime,hRun,hReady,hExact,hKeepOut⟩ :=
    oracleLightSelectorLowRaggedRestoreZero_ranked_ends (μ := heap) len read hf hr hp hs hDepth hSpace
      hSmall hWidth hSrc hDst hLenFit hSep hSepLen (hSpan _ _ hTrack) (hSpan _ _ hTrackLen) hLen' hRead
  have hRaw' : exec code (reserve+budget) before.length memory =
      exec code reserve (before.length+1083) next := by
    simpa only [budget,code,Nat.add_assoc] using hRaw
  exact ⟨next,out,t,final,hRaw',by simpa only [hLoc,count,Nat.cast_mul] using hFrame,hTime,hRun,hReady,hExact,hKeepOut⟩

/-- Attach the checked ranked restore to the actual reserved raw execution.
The compiled continuation carries the same bank guarantees and returns
the unused reserve to the following readout. -/
theorem selectorLowGroupedRaggedRestore_compiled
    {w : ℕ} (S : Setting w)
    {d stack entry pos rawFuel tail pFill pRestore requests copies width dense cost : ℕ}
    {state out : State} {initial mid : ℤ → BitVec w} {ready final : Set ℤ}
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hRaw : exec S.code ((tail+stepsPerStep S.disp*
      (selectorLowRaggedRestoreZeroTime (requests*copies) width))+rawFuel) entry initial =
      exec S.code (tail+stepsPerStep S.disp*
        (selectorLowRaggedRestoreZeroTime (requests*copies) width)) pos mid)
    (hStart : Start S d (selectorLowRaggedRestoreZeroBody pFill pRestore) state pos stack mid)
    (hTrace : OracleNativeInitializedExec S.lim S.P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
      state out cost ready final)
    (hCost : cost ≤ selectorLowRaggedRestoreZeroTime (requests*copies) width)
    (hSpan : oracleLightDenseSpan final dense ((requests*copies)*(2*width) : ℕ))
    (hExact : ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width), i.val < len r.val c.val →
      out.mem (dense+(selectorLowGlobalSourceRank requests copies width 1
        (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0)
    (hKeep : SameOutside state.mem out.mem dense ((requests*copies)*(2*width))) :
    let bound := stepsPerStep S.disp*(selectorLowRaggedRestoreZeroTime (requests*copies) width)
    ∃ (last : ℤ → BitVec w) (done : State) (slack : ℕ),
      slack ≤ bound ∧ done = out ∧ Framed S.toSizes done stack last ∧
      oracleLightDenseSpan final dense ((requests*copies)*(2*width) : ℕ) ∧
      (∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width), i.val < len r.val c.val →
        done.mem (dense+(selectorLowGlobalSourceRank requests copies width 1
          (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0) ∧
      SameOutside state.mem done.mem dense ((requests*copies)*(2*width)) ∧
      exec S.code ((tail+bound)+rawFuel) entry initial = exec S.code (tail+slack)
        (pos+(selectorLowRaggedRestoreZeroBody pFill pRestore).size S.F) last := by
  intro bound
  obtain ⟨last,done,slack,hSlack,hDone,hFrame,hExec⟩ := oracleCompiledContinuation_reserved
    (Q := fun b => b = out) S hRaw hStart ⟨out,cost,hTrace.exec,hCost,rfl⟩
  exact ⟨last,done,slack,hSlack,hDone,hFrame,hSpan,hDone ▸ hExact,hDone ▸ hKeep,hExec⟩

end APSPResearch

end

/-! ### merged from `OracleLightSelectorLowRankedReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Track the existing post-restore endpoint sweep, including every numerator store. -/
theorem oracleLightSelectorLowGlobalReadout_initialized
    {lim : Limits} {P : Program} {d t pRead : ℕ} {worker : Stmt}
    {σ out : State} {ready : Set ℤ}
    (he : P[pRead]? = some worker)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pRead) σ out t)
    (hRead : ∀ {a b : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live → 0 ≤ a.loc 3 → a.loc 3 < σ.loc 0 →
      a.loc 1 = σ.loc 1 →
      Exec lim P (d+1) worker ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pRead)
      σ out t ready final ∧ oracleLightDenseSpan final (σ.loc 2) (σ.loc 0) := by
  unfold selectorLowGlobalReadoutBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := ∀ j ≠ 3, j ≠ 4 → a.loc j = σ.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := σ.loc 2) (width := 1) (count := σ.loc 0)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hLoc hSub hi hI hLimit _ hRun
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hSafe hGet hDepth hSubRun =>
      rw [he,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨readied,hTrack⟩ := hRead (a := a) hSub hi hI (hLoc 1 (by decide) (by decide))
        (by simpa [Expr.val] using hSubRun)
      cases hStore with | store hAddrSafe hValSafe hAddr =>
      have hCall' := OracleNativeInitializedExec.call (r := live) (r' := readied) (x := 4) hSafe (by
        intro e he'
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
          rcases he' with rfl|rfl <;> rfl) _ _) he hDepth
        (by simpa [Expr.val] using hTrack)
      refine ⟨_,.seq hCall' (.store hAddrSafe hValSafe hAddr (by constructor <;> trivial) trivial),?_,?_,?_,?_⟩
      · intro i hi' hlt
        have : i = 0 := by omega
        subst i
        simp [Expr.val,Op.eval,Function.update_of_ne,hLoc 2 (by decide) (by decide)]
      · simp
      · simpa [Function.update_of_ne] using hLimit
      · intro j hj hr
        simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),
    by simpa only [one_mul] using hSpan⟩

/-- Index the existing endpoint sweep in exactly the order consumed by the
translated count finisher. Its worker returns the signed, unscaled low run. -/
theorem oracleLightSelectorLowGlobalReadout_ranked_ends
    {lim : Limits} {P : Program} {entry pRead d requests left right dim ctx dst tick : ℕ}
    {worker : Stmt} {μ : ℕ → ℤ} {ready : Set ℤ}
    (low : Fin requests → Fin left → Fin right → ℤ → ℤ)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pRead))
    (hw : P[pRead]? = some worker) :
    let runs := left*(right*(2*dim+1))
    let rank : Fin requests × Fin runs ≃ Fin (requests*runs) := finProdFinEquiv
    let value (a : Fin (requests*runs)) :=
      let (q, n) := rank.symm a
      let (i, j, r) := (selectorTranslatedRunRank left right (2*dim+1)).symm n
      low q i j ((r.val : ℤ)-dim)
    (∀ {a b : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live → 0 ≤ a.loc 3 →
      a.loc 3 < requests*runs → a.loc 1 = ctx →
      Exec lim P (d+1) worker ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel live final) →
    Meets lim P entry d [requests*runs,ctx,dst] μ tick (fun _ out =>
      ∀ a : Fin (requests*runs), out (dst+a.val) = value a) →
    ∃ out t final, t ≤ tick ∧
      OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pRead)
        ⟨frame [requests*runs,ctx,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (requests*runs : ℕ) ∧
      ∀ q i j r, out.mem (dst+q.val*runs+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
        low q i j ((r.val : ℤ)-dim) := by
  intro runs rank value hRead hSemantic
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := hSemantic
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTracked,hSpan⟩ := oracleLightSelectorLowGlobalReadout_initialized hw hExec (by
    intro a b fuel live hSub hPos hBound hCtx hRun
    exact hRead hSub hPos (by simpa [frame] using hBound) (by simpa [frame] using hCtx) hRun)
  refine ⟨out,t,final,hTime,hTracked,by simpa [frame] using hSpan,?_⟩
  intro q i j r
  let n := selectorTranslatedRunRank left right (2*dim+1) (i,j,r)
  have hRank : (rank (q,n)).val = q.val*runs+n.val := by
    change n.val+runs*q.val = _
    ring
  have hValue : value (rank (q,n)) = low q i j ((r.val : ℤ)-dim) := by
    simp [value,n]
  have hResult := hPost (rank (q,n))
  rw [hRank,hValue] at hResult
  simpa only [← Nat.add_assoc,n] using hResult

/-- The endpoint launcher reads only its live twelve-word argument record
before handing the decoded state to the cyclic contraction. -/
theorem oracleLightSelectorLowEndpointLoad_initialized_post
    {lim : Limits} {P : Program} {d t pRun : ℕ} {worker : Stmt}
    {a b : State} {ready : Set ℤ}
    (post : (ℕ → ℤ) → Prop)
    (he : P[pRun]? = some worker)
    (h : Exec lim P d (selectorLowEndpointLoadBody pRun) a b t)
    (hRecord : oracleLightDenseSpan ready (a.loc 0+12*a.loc 1) 12)
    (hRun : ∀ {out : State} {fuel : ℕ},
      let args := (List.range 12).map fun i => a.mem ((a.loc 0+12*a.loc 1+(i : ℕ)).toNat)
      Exec lim P (d+1) worker ⟨frame args,a.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame args,a.mem⟩ out fuel ready final ∧ post out.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointLoadBody pRun)
      a b t ready final ∧ post b.mem := by
  unfold selectorLowEndpointLoadBody at h ⊢
  let args := (List.range 12).map fun i => M (v 2 +' k i)
  change Exec lim P d (.set 2 (v 0 +' k 12 *' v 1) ;; .call pRun args 0) a b t at h
  cases h with | seq hSet hCall =>
  cases hSet with | set hSafeSet =>
  cases hCall with | call hSafe hGet hDepth hExec =>
  rw [he,Option.some.injEq] at hGet
  cases hGet
  have hActual : args.map (fun e => e.val
      {a with loc := Function.update a.loc 2 ((v 0 +' k 12 *' v 1).val a)}) =
      (List.range 12).map (fun i => a.mem ((a.loc 0+12*a.loc 1+(i : ℕ)).toNat)) := by
    simp [args,List.map_map,Expr.val,Op.eval,Function.comp_def]
  obtain ⟨final,hTrack,hPost⟩ := hRun (by simpa only [hActual] using hExec)
  refine ⟨final,.seq (.set hSafeSet (by trivial)) (.call hSafe ?_ he hDepth ?_),hPost⟩
  · intro e hin
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hin
    have hi' : (i : ℤ) < 12 := by exact_mod_cast List.mem_range.mp hi
    refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval] using hRecord i (by positivity) hi'
  · change OracleNativeInitializedExec lim P (d+1) worker ⟨frame (args.map _),a.mem⟩ _ _ ready final
    simpa only [hActual] using hTrack


/-- The endpoint launcher reads only its live twelve-word argument record
before handing the decoded state to the cyclic contraction. -/
theorem oracleLightSelectorLowEndpointLoad_initialized
    {lim : Limits} {P : Program} {d t pRun : ℕ} {worker : Stmt}
    {a b : State} {ready : Set ℤ}
    (he : P[pRun]? = some worker)
    (h : Exec lim P d (selectorLowEndpointLoadBody pRun) a b t)
    (hRecord : oracleLightDenseSpan ready (a.loc 0+12*a.loc 1) 12)
    (hRun : ∀ {out : State} {fuel : ℕ},
      let args := (List.range 12).map fun i => a.mem ((a.loc 0+12*a.loc 1+(i : ℕ)).toNat)
      Exec lim P (d+1) worker ⟨frame args,a.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame args,a.mem⟩ out fuel ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointLoadBody pRun)
      a b t ready final := by
  obtain ⟨final,hTrack,_⟩ := oracleLightSelectorLowEndpointLoad_initialized_post
    (fun _ => True) he h hRecord (fun hStep => by
      obtain ⟨fin,hTrace⟩ := hRun hStep
      exact ⟨fin,hTrace,trivial⟩)
  exact ⟨final,hTrack⟩

/-- Each endpoint record is selected by the same ordinal used to store its
result. The complete live record span supplies every load in the sweep. -/
theorem oracleLightSelectorLowGlobalReadout_fromRecords_initialized
    {lim : Limits} {P : Program} {d t pLoad pRun : ℕ} {worker : Stmt}
    {a b : State} {ready : Set ℤ}
    (he : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hw : P[pRun]? = some worker)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pLoad) a b t)
    (hRecords : oracleLightDenseSpan ready (a.loc 1) (12*a.loc 0))
    (hRun : ∀ {before after : State} {fuel : ℕ} {live : Set ℤ},
      ready ⊆ live → 0 ≤ before.loc 3 → before.loc 3 < a.loc 0 →
      let args := (List.range 12).map fun i =>
        before.mem ((a.loc 1+12*before.loc 3+(i : ℕ)).toNat)
      Exec lim P (d+2) worker ⟨frame args,before.mem⟩ after fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+2) worker
        ⟨frame args,before.mem⟩ after fuel live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pLoad)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 2) (a.loc 0) := by
  refine oracleLightSelectorLowGlobalReadout_initialized he h ?_
  intro before after fuel live hSub hPos hEnd hCtx hLoad
  apply oracleLightSelectorLowEndpointLoad_initialized hw hLoad
  · intro i hi hi'
    have hI : 0 ≤ 12*before.loc 3+i := by omega
    have hB : 12*before.loc 3+i < 12*a.loc 0 := by omega
    simpa [frame,hCtx,add_assoc] using hSub (hRecords _ hI hB)
  · intro out ticks args hExec
    simpa [args,frame,hCtx] using hRun (before := before) (after := out) hSub hPos hEnd
      (by simpa [args,frame,hCtx] using hExec)

/-- The endpoint executes the descriptor setup and then lends its live
descriptors to the real cyclic contraction. -/
theorem oracleLightSelectorLowEndpointSetupRead_initialized
    {lim : Limits} {P : Program} {d t pSetup pCore : ℕ} {setup core : Stmt}
    {a b : State} {ready : Set ℤ}
    (hs : P[pSetup]? = some setup) (hc : P[pCore]? = some core)
    (h : Exec lim P d (selectorLowEndpointSetupReadBody pSetup pCore) a b t)
    (hSetup : ∀ {mid : State} {fuel : ℕ},
      Exec lim P (d+1) setup
        ⟨frame [a.loc 0,a.loc 1+3,a.loc 2,a.loc 3,a.loc 4],a.mem⟩ mid fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame [a.loc 0,a.loc 1+3,a.loc 2,a.loc 3,a.loc 4],a.mem⟩ mid fuel ready live ∧
        oracleLightDenseSpan live (a.loc 1+3) (3*a.loc 0))
    (hCore : ∀ {mid out : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live →
      oracleLightDenseSpan live (a.loc 1+3) (3*a.loc 0) →
      let args := [a.loc 0,a.loc 1,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11]
      Exec lim P (d+1) core ⟨frame args,mid.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) core
        ⟨frame args,mid.mem⟩ out fuel live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointSetupReadBody pSetup pCore)
      a b t ready final := by
  unfold selectorLowEndpointSetupReadBody at h ⊢
  cases h with | seq hFirst hLast =>
  cases hFirst with | call hSafeS hGetS hDepthS hExecS =>
  rw [hs,Option.some.injEq] at hGetS
  cases hGetS
  obtain ⟨live,hTrackS,hSpan⟩ := hSetup (by simpa [Expr.val,Op.eval] using hExecS)
  cases hLast with | call hSafeC hGetC hDepthC hExecC =>
  rw [hc,Option.some.injEq] at hGetC
  cases hGetC
  obtain ⟨final,hTrackC⟩ := hCore hTrackS.keeps hSpan
    (by simpa [Expr.val,Function.update_of_ne] using hExecC)
  refine ⟨final,.seq (.call (r' := live) hSafeS ?_ hs hDepthS ?_) (.call (r := live) hSafeC ?_ hc hDepthC ?_)⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
  · simpa [Expr.val,Op.eval] using hTrackS
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
  · simpa [Expr.val,Function.update_of_ne] using hTrackC

/-- The endpoint record emitter uses register-only expressions. -/
theorem oracleLightSelectorLowEndpointRecord_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowEndpointRecordBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorLowEndpointRecordBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 12 := by
  obtain ⟨final,hTrack,hSpan⟩ :=
    oracleLightArenaEmit_initialized (r := ready) h (by decide)
  change oracleLightDenseSpan final (a.loc 0+0) 12 at hSpan
  exact ⟨final,hTrack,by simpa using hSpan⟩

/-- The actual record producer initializes the complete argument table
consumed by the endpoint sweep. -/
theorem oracleLightSelectorLowEndpointRecords_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRow]? = some selectorLowEndpointRecordBody)
    (h : Exec lim P d (selectorLowEndpointRecordsBody pRow) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointRecordsBody pRow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (12*a.loc 0) := by
  unfold selectorLowEndpointRecordsBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (u : State) := ∀ j ≠ 15, j ≠ 16 → u.loc j = a.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := a.loc 1) (width := 12) (count := a.loc 0)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro before after fuel live hLoc _ _ _ hLimit _ hCall
      cases hCall with | call hSafe hGet hDepth hRun =>
      rw [hr,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨next,hTrack,hSpan⟩ := oracleLightSelectorLowEndpointRecord_initialized (ready := live) hRun
      refine ⟨next,.call hSafe ?_ hr hDepth hTrack,?_,?_,?_,?_⟩
      · intro e he
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
      · simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide) (by decide)] using hSpan
      · simp
      · simpa using hLimit
      · intro j hj hh
        simpa only [Function.update_of_ne hj,Function.update_of_ne hh] using hLoc j hj hh)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),hSpan⟩

/-- Publish the per-copy left and right pointers and their active lengths
for the prepared cyclic contraction. -/
theorem oracleLightSelectorLowCyclicSourceDescriptors_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (h : Exec lim P d (selectorLowCyclicSourceDescriptorsBody pRow) a b t)
    (hLengths : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCyclicSourceDescriptorsBody pRow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (3*a.loc 0) := by
  unfold selectorLowCyclicSourceDescriptorsBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (u : State) := ∀ j ≠ 5, j ≠ 6 → u.loc j = a.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := a.loc 1) (width := 3) (count := a.loc 0)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro before after fuel live hLoc hSub hi hend hLimit _ hCall
      cases hCall with | call hSafe hGet hDepth hRun =>
      rw [hr,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨next,hTrack,hSpan⟩ := oracleLightArenaEmit_initialized (r := live) hRun (by decide)
      refine ⟨next,.call hSafe ?_ hr hDepth hTrack,?_,?_,?_,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl
        all_goals try trivial
        refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,hLoc 4 (by decide) (by decide)] using (hSub (hLengths _ hi hend))
      · change oracleLightDenseSpan next (_+0) 3 at hSpan
        simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide) (by decide)] using hSpan
      · simp
      · simpa using hLimit
      · intro j hj hh
        simpa only [Function.update_of_ne hj,Function.update_of_ne hh] using hLoc j hj hh)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),hSpan⟩

/-- The read-only endpoint sweep keeps its coefficient and argument
tables live and unchanged while writing the request-major output slab. -/
theorem oracleLightSelectorLowGlobalReadout_readOnly_initialized
    {lim : Limits} {P : Program} {d t pRead : ℕ} {worker : Stmt}
    {σ out : State} {ready : Set ℤ}
    (he : P[pRead]? = some worker)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pRead) σ out t)
    (keep : Set ℕ)
    (hApart : ∀ i : ℤ, 0 ≤ i → i < σ.loc 0 → (σ.loc 2+i).toNat ∉ keep)
    (hRead : ∀ {a b : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live →
      0 ≤ a.loc 3 → a.loc 3 < σ.loc 0 → a.loc 1 = σ.loc 1 →
      (∀ j ∈ keep, a.mem j = σ.mem j) →
      Exec lim P (d+1) worker ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel live final ∧ b.mem = a.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pRead)
      σ out t ready final ∧ oracleLightDenseSpan final (σ.loc 2) (σ.loc 0) ∧
      ∀ j ∈ keep, out.mem j = σ.mem j := by
  unfold selectorLowGlobalReadoutBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := (∀ j ≠ 3, j ≠ 4 → a.loc j = σ.loc j) ∧
    ∀ j ∈ keep, a.mem j = σ.mem j
  obtain ⟨final,hTracked,hSpan,hFinal⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := σ.loc 2) (width := 1) (count := σ.loc 0)
    inv hLoop rfl (by decide)
    ⟨by intro j hj _; simp [Function.update_of_ne hj], by intros; rfl⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hInv hSub hi hI hLimit _ hRun
      have hLoc := hInv.1
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hSafe hGet hDepth hSubRun =>
      rw [he,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨readied,hTrack,hMem⟩ := hRead (a := a) hSub hi hI (hLoc 1 (by decide) (by decide))
        hInv.2 (by simpa [Expr.val] using hSubRun)
      cases hStore with | store hAddrSafe hValSafe hAddr =>
      have hCall' := OracleNativeInitializedExec.call (r := live) (r' := readied) (x := 4) hSafe (by
        intro e he'
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
          rcases he' with rfl|rfl <;> rfl) _ _) he hDepth
        (by simpa [Expr.val] using hTrack)
      refine ⟨_,.seq hCall' (.store hAddrSafe hValSafe hAddr (by constructor <;> trivial) trivial),?_,?_,?_,?_⟩
      · intro i hi' hlt
        have : i = 0 := by omega
        subst i
        simp [Expr.val,Op.eval,Function.update_of_ne,hLoc 2 (by decide) (by decide)]
      · simp
      · simpa [Function.update_of_ne] using hLimit
      · refine ⟨?_,?_⟩
        · intro j hj hr
          simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr
        · intro j hj
          have hSep : j ≠ (σ.loc 2+a.loc 3).toNat := by
            intro heq
            exact hApart _ hi hI (heq ▸ hj)
          simp [Expr.val,Op.eval,hLoc 2 (by decide) (by decide),Function.update_of_ne hSep,hMem,hInv.2 j hj])
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),
    by simpa only [one_mul] using hSpan,hFinal.2⟩

end APSPResearch

end

/-! ### merged from `OracleLightSelectorLowMatchedScalarInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem lowReadOnlyLoop_initialized
    {lim : Limits} {P : Program} {d t idx limit : ℕ} {work : Stmt}
    {a b : State} {ready : Set ℤ} {count : ℤ}
    (inv : State → Prop) (h : Exec lim P d (oracleLightDenseCountedLoop idx limit work) a b t)
    (hInv : inv a) (hIdx : 0 ≤ a.loc idx) (hLimit : a.loc limit = count)
    (hStep : ∀ {before after : State} {fuel : ℕ}, inv before → 0 ≤ before.loc idx →
      before.loc idx < count → before.loc limit = count → Exec lim P d work before after fuel →
      OracleNativeInitializedExec lim P d work before after fuel ready ready ∧
      after.loc idx = before.loc idx ∧
      (Function.update after.loc idx (before.loc idx+1)) limit = count ∧
      inv {after with loc := Function.update after.loc idx (before.loc idx+1)}) :
    OracleNativeInitializedExec lim P d (oracleLightDenseCountedLoop idx limit work)
      a b t ready ready ∧ inv b := by
  generalize hc : oracleLightDenseCountedLoop idx limit work = code at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hc
    exact ⟨.whileFalse hs hf (by trivial),hInv⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs hf hRun _ _ ih =>
    cases hc
    cases hRun with | seq hWork hInc =>
    have hBound : before.loc idx < count := by simpa [Cond.Holds,Expr.val,hLimit] using hf
    obtain ⟨hTracked,hSame,hLimit',hNext⟩ := hStep hInv hIdx hBound hLimit hWork
    cases hInc with | set hSafe =>
    have hVal (s : State) (hEq : s.loc idx = before.loc idx) :
        (v idx +' k 1).val s = before.loc idx+1 := by simp [Expr.val,Op.eval,hEq]
    obtain ⟨hTail,hInvTail⟩ := ih (by simpa only [hVal _ hSame] using hNext)
      (by simp only [Function.update_self,hVal _ hSame]; omega)
      (by simpa only [hVal _ hSame] using hLimit') hStep rfl
    exact ⟨.whileTrue hs hf (by trivial) (.seq hTracked (.set hSafe (by trivial))) hTail,hInvTail⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hc

/-- Track both degree addresses in the original anti-diagonal dot product. -/
theorem oracleLightSelectorLowAntiDiagonalDot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowAntiDiagonalDotBody a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1-i ∈ ready) :
    OracleNativeInitializedExec lim P d (selectorLowAntiDiagonalDotBody) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowAntiDiagonalDotBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 3, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 3 0) 4 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 4 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
    intro before after fuel hLoc0 hi hend hLimit hStep
    have hLoc := hLoc0.1
    cases hStep with | set hSafe =>
    refine ⟨.set hSafe ⟨trivial,⟨⟨by trivial,?_⟩,⟨by trivial,?_⟩⟩⟩,?_ ,?_ ,?_⟩
    · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hL _ hi hend
    · simpa [Expr.val,Op.eval,hLoc 1 (by decide)] using hR _ hi hend
    · simp
    · simpa using hLimit
    · refine ⟨?_,hLoc0.2⟩
      intro j hj
      simpa only [Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 4 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- The scalar copy worker only reads the two active degree rows and their
residual weights. Every nested anti-diagonal stays within those spans. -/
theorem oracleLightSelectorLowMatchedScalarCopy_initialized
    {lim : Limits} {P : Program} {d t pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowMatchedScalarCopyBody pDot) a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : oracleLightDenseSpan ready (a.loc 1) (a.loc 2))
    (hW : oracleLightDenseSpan ready (a.loc 3) (a.loc 2)) :
    OracleNativeInitializedExec lim P d (selectorLowMatchedScalarCopyBody pDot) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowMatchedScalarCopyBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 4, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 4 0) 5 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
    intro before after fuel hLoc0 hi hend hLimit hStep
    have hLoc := hLoc0.1
    cases hStep with | seq hCall hSet =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hd,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨hTrack,hMem⟩ := oracleLightSelectorLowAntiDiagonalDot_initialized (ready := ready) hRun (by
      intro i hi' hj
      simp [frame,Expr.val,Op.eval] at hj
      simpa [frame,Expr.val,hLoc 0 (by decide)] using hL i hi' (by omega)) (by
      intro i hi' hj
      simp [frame,Expr.val,Op.eval] at hj
      have hCell := hR (before.loc 5-i) (by omega) (by omega)
      simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide),Int.add_sub_assoc] using hCell)
    cases hSet with | set hSafeSet =>
    refine ⟨.seq (.call hSafe ?_ hd hDepth hTrack) (.set hSafeSet ?_),?_,?_,?_⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · refine ⟨trivial,⟨⟨by trivial,?_⟩,trivial⟩⟩
      simpa [Expr.val,Op.eval,hLoc 3 (by decide)] using hW _ hi hend
    · simp
    · simpa using hLimit
    · refine ⟨?_,hMem.trans hLoc0.2⟩
      intro j hj
      simpa only [Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega),
        Function.update_of_ne (show j ≠ 6 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- At modulus one the restored bank already has the scalar batch's
layout. This contraction reads the live channel cards, both coefficient
rows, and residual weights without changing the heap. -/
theorem oracleLightSelectorLowMatchedScalarBatch_initialized
    {lim : Limits} {P : Program} {d t pCopy pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowMatchedScalarBatchBody pCopy) a b t)
    (card : ℤ → ℤ)
    (hCards : oracleLightDenseSpan ready (a.loc 4) (a.loc 2))
    (hCard : ∀ j, 0 ≤ j → j < a.loc 2 → a.mem (a.loc 4+j).toNat = card j)
    (hRows : ∀ j, 0 ≤ j → j < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 0+2*j*a.loc 1) (a.loc 1-card j) ∧
      oracleLightDenseSpan ready (a.loc 0+2*j*a.loc 1+a.loc 3) (a.loc 1-card j) ∧
      oracleLightDenseSpan ready (a.loc 5+card j) (a.loc 1-card j)) :
    OracleNativeInitializedExec lim P d (selectorLowMatchedScalarBatchBody pCopy)
      a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowMatchedScalarBatchBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 6, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 6 0) 7 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 6 by omega),Function.update_of_ne (show j ≠ 7 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
      intro before after fuel hInv hi hend hLimit hStep
      have hLoc (j : ℕ) (hj : j < 6) := hInv.1 j hj
      have hCell := hCard _ hi hend
      obtain ⟨hL,hR,hW⟩ := hRows _ hi hend
      cases hStep with | seq hAddr hTail =>
      cases hTail with | seq hSize hTail =>
      cases hTail with | seq hCall hAcc =>
      cases hAddr with | set hAddr =>
      cases hSize with | set hSize =>
      cases hCall with | call hSafe hGet hDepth hRun =>
      rw [hc,Option.some.injEq] at hGet
      cases hGet
      have hVal : before.mem (before.loc 4+before.loc 7).toNat = card (before.loc 7) := by
        simpa only [hInv.2,hLoc 4 (by decide)] using hCell
      obtain ⟨hTrack,hMemory⟩ := oracleLightSelectorLowMatchedScalarCopy_initialized hd hRun
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 0 (by decide),hLoc 1 (by decide)] using hL)
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 0 (by decide),hLoc 1 (by decide),hLoc 3 (by decide)] using hR)
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 1 (by decide),hLoc 5 (by decide)] using hW)
      cases hAcc with | set hSafeAcc =>
      refine ⟨.seq (.set hAddr (by trivial)) (.seq (.set hSize ?_)
        (.seq (.call hSafe ?_ hc hDepth hTrack) (.set hSafeAcc (by trivial)))),?_,?_,?_⟩
      · refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,hLoc 4 (by decide)] using hCards _ hi hend
      · intro x hx
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl <;> rfl) _ _
      · simp
      · simpa using hLimit
      · refine ⟨?_,hMemory.trans hInv.2⟩
        intro j hj
        simpa only [Function.update_of_ne (show j ≠ 6 by omega),Function.update_of_ne (show j ≠ 7 by omega),
          Function.update_of_ne (show j ≠ 8 by omega),Function.update_of_ne (show j ≠ 9 by omega),
          Function.update_of_ne (show j ≠ 10 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- Consume the established twelve-word endpoint ABI. At modulus one its
restored source pointer directly addresses the scalar contraction rows. -/
def selectorLowFullFoldScalarEndpointBody (pBatch : ℕ) : Stmt :=
  .call pBatch [v 2,v 7,v 0,v 7,v 9,v 10] 0

theorem selectorLowFullFoldScalarEndpoint_meets
    {lim : Limits} {P : Program} {d entry pBatch copies width sizes weights src ctx span lengths
      rows block jobs q tick : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [src,width,copies,sizes,weights], (x : ℤ) ≤ lim.word)
    (hRun : Meets lim P pBatch (d+1) [src,width,copies,width,sizes,weights] μ tick post) :
    Meets lim P entry d [copies,ctx,src,span,lengths,rows,block,width,jobs,sizes,weights,q]
      μ (tick+10) post := by
  have hSrc := hArgs src (by simp)
  have hWidth := hArgs width (by simp)
  have hCopies := hArgs copies (by simp)
  have hSize := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  apply Meets.of_body he
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side) hDepth (by light_time)

theorem oracleLightSelectorLowFullFoldScalarEndpoint_initialized
    {lim : Limits} {P : Program} {d t pBatch pCopy pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowFullFoldScalarEndpointBody pBatch) a b t)
    (card : ℤ → ℤ)
    (hCards : oracleLightDenseSpan ready (a.loc 9) (a.loc 0))
    (hCard : ∀ j, 0 ≤ j → j < a.loc 0 → a.mem (a.loc 9+j).toNat = card j)
    (hRows : ∀ j, 0 ≤ j → j < a.loc 0 →
      oracleLightDenseSpan ready (a.loc 2+2*j*a.loc 7) (a.loc 7-card j) ∧
      oracleLightDenseSpan ready (a.loc 2+2*j*a.loc 7+a.loc 7) (a.loc 7-card j) ∧
      oracleLightDenseSpan ready (a.loc 10+card j) (a.loc 7-card j)) :
    OracleNativeInitializedExec lim P d (selectorLowFullFoldScalarEndpointBody pBatch)
      a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowFullFoldScalarEndpointBody at h ⊢
  cases h with | call hSafe hGet hDepth hRun =>
  rw [hb,Option.some.injEq] at hGet
  cases hGet
  obtain ⟨hTrack,hMem⟩ := oracleLightSelectorLowMatchedScalarBatch_initialized hc hd hRun card
    (by simpa [frame,Expr.val] using hCards)
    (by simpa [frame,Expr.val] using hCard)
    (by simpa [frame,Expr.val] using hRows)
  refine ⟨.call hSafe ?_ hb hDepth hTrack,hMem⟩
  intro e he
  exact oracleNativeRegisterExpr_reads (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _

/-- Run the verified scalar contraction from the live restored endpoint
bank, shared channel cards, and shared weight table. -/
theorem oracleLightSelectorLowMatchedScalarBatch_ends
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies sizes weights tick : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ} {value : ℤ}
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (card : ℕ → ℕ)
    (hCards : oracleLightDenseSpan ready sizes copies)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hBank : oracleLightDenseSpan ready rows (2*copies*cutoff : ℕ))
    (hWeights : oracleLightDenseSpan ready weights cutoff)
    (hSem : Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ tick
      (fun ret out => ret = value ∧ out = μ)) :
    ∃ out t, t ≤ tick ∧
      OracleNativeInitializedExec lim P d (selectorLowMatchedScalarBatchBody pCopy)
        ⟨frame [rows,cutoff,copies,cutoff,sizes,weights],μ⟩ out t ready ready ∧
      out.loc 0 = value ∧ out.mem = μ := by
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hBody
  cases hBody
  have hCards' : ∀ j : ℤ, 0 ≤ j → j < copies →
      μ ((sizes : ℤ)+j).toNat = (card j.toNat : ℤ) := by
    intro j hj hEnd
    have hJ : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    have hBound : j.toNat < copies := by exact_mod_cast (hJ ▸ hEnd : (j.toNat : ℤ) < copies)
    have hAddr : ((sizes : ℤ)+j).toNat = sizes+j.toNat := by omega
    rw [hAddr]
    exact (hCard _ hBound).2
  have hRows' (j : ℤ) (hj : 0 ≤ j) (hEnd : j < copies) :
      oracleLightDenseSpan ready ((rows : ℤ)+2*j*cutoff) (cutoff-card j.toNat) ∧
      oracleLightDenseSpan ready ((rows : ℤ)+2*j*cutoff+cutoff) (cutoff-card j.toNat) ∧
      oracleLightDenseSpan ready ((weights : ℤ)+card j.toNat) (cutoff-card j.toNat) := by
    have hMul := mul_le_mul_of_nonneg_right (show 2*j+2 ≤ 2*(copies : ℤ) by omega)
      (by positivity : 0 ≤ (cutoff : ℤ))
    rw [add_mul] at hMul
    have hBase : 0 ≤ 2*j*(cutoff : ℤ) := by positivity
    have hRow (offset : ℤ) (hOff : 0 ≤ offset) (hMax : offset ≤ cutoff) :
        oracleLightDenseSpan ready ((rows : ℤ)+2*j*cutoff+offset) (cutoff-card j.toNat) := by
      intro i hi hI
      have hCell := hBank (2*j*(cutoff : ℤ)+offset+i) (by omega) (by
        push_cast
        omega)
      simpa only [add_assoc] using hCell
    refine ⟨by simpa using hRow 0 (by decide) (by positivity),
      hRow cutoff (by positivity) le_rfl,?_⟩
    intro i hi hI
    have hCell := hWeights ((card j.toNat : ℤ)+i) (by positivity) (by omega)
    simpa only [add_assoc] using hCell
  obtain ⟨hTrack,_⟩ := oracleLightSelectorLowMatchedScalarBatch_initialized hc hd hExec
    (fun j => card j.toNat) (by simpa [frame] using hCards)
    (by simpa [frame] using hCards') (by simpa [frame] using hRows')
  exact ⟨out,t,hTime,hTrack,hPost⟩

end APSPResearch

end

/-! ### merged from `SelectorLowFullFoldBankReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators

/-- The canonical full-fold bank stores one scalar row for each side.
Reading the row in the order used by the contraction gives the requested
coefficient for each channel and translated factor pair. -/
theorem selectorLowFullFoldBank_read
    {M k endpoints copies shiftsL shiftsR src : ℕ}
    {μ : ℕ → ℤ}
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k) :
    let width := selectorLowFullFoldCutoff M
    let len (c : Fin copies) := width-(rank.symm c).1.val.card
    let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width),
      i.val < len c →
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) = coeff e c side i.val) →
    ∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ), i < len c →
      μ (src+e.val*(copies*(2*width))+(2*c.val+(if side then 1 else 0))*width+i) =
        coeff e c side i := by
  intro width len coeff hBank e c side i hi
  have hRead := selectorLowGlobalSourceRank_batchRead μ (fun _ => len)
    (fun e c side i (_ : ZMod 1) => coeff e c side i) (fun _ _ => Nat.sub_le ..)
    (fun e c side i u hi => by
      have hu : u = 0 := Subsingleton.elim _ _
      subst u
      exact hBank e c side i hi)
    e c side i hi (0 : ZMod 1)
  simpa using hRead

/-- Applied to the actual bank addresses, the full-fold contraction
returns the low numerator summed over translated pairs for one signed run. -/
theorem selectorLowFullFoldBank_numerator
    {M k endpoints copies shiftsL shiftsR src : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k) :
    let width := selectorLowFullFoldCutoff M
    let len (c : Fin copies) := width-(rank.symm c).1.val.card
    let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    let read (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) (_ : ZMod 1) :=
      μ (src+e.val*(copies*(2*width))+(2*c.val+(if side then 1 else 0))*width+i)
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width),
      i.val < len c →
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) = coeff e c side i.val) →
    ∀ e : Fin endpoints,
      (∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M)) width
        (width-len c) 0 (read e c)) =
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width := by
  intro width len coeff read hBank e
  have hWidth : width ≤ Fintype.card (LowRunSite M) := by
    simpa [LowRunSite,Fintype.card_sum,two_mul] using (selectorLowFullFoldCutoff_legal hM).2.2.1
  let lengths (i : ℕ) := if hi : i < copies then len ⟨i,hi⟩ else 0
  have hLen (c : Fin copies) : lengths c.val = len c := by simp [lengths,c.isLt]
  have hExact (w : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ) (hi : i < lengths (rank w).val) :
      let f := factors e w.2.1 w.2.2
      read e (rank w) side i 0 =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i := by
    rw [hLen] at hi
    have h := selectorLowFullFoldBank_read rank factors hBank e (rank w) side i hi
    simpa [read,coeff] using h
  simpa only [hLen] using selectorLowFullFoldOutput_eq (factors e) width hWidth
    rank lengths 0 (read e) (fun c => hLen c) hExact

/-- Run the existing prepared cyclic contraction at modulus one, using
the actual restored bank for each channel and shift-pair coefficient. -/
theorem selectorLowFullFoldBank_readout_meets
    {lim : Limits} {P : Program}
    {entry pSizes pSizeLoad pStrip pBatch pLoad pSweep pPrepare pComplement pPair
      pDegreeCopy pContract pCopy pDot d M k endpoints copies shiftsL shiftsR src ctx rows sizes weights : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (e : Fin endpoints) (B W : ℤ)
    (he : P[entry]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let width := selectorLowFullFoldCutoff M
    let len (j : ℕ) := if hj : j < copies then width-(rank.symm ⟨j,hj⟩).1.val.card else 0
    let addr (side : Bool) (j : ℕ) :=
      src+e.val*(copies*(2*width))+(2*j+(if side then 1 else 0))*width
    let coeff (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    (∀ x ∈ [copies,ctx,rows,2*width,width,copies,sizes,weights,1], (x : ℤ) ≤ lim.word) →
    rows+(2*width)*copies ≤ lim.space → sizes+copies ≤ lim.space →
    ctx+3+3*copies ≤ lim.space → weights+width ≤ lim.space →
    Apart ctx (3+3*copies) rows ((2*width)*copies) →
    Apart ctx (3+3*copies) sizes copies → Apart sizes copies rows ((2*width)*copies) →
    Apart weights width rows ((2*width)*copies) → Apart weights width sizes copies →
    μ ctx = 0 → μ (ctx+1) = 1 → μ (ctx+2) = (width : ℤ) →
    (∀ j < copies, μ (ctx+3+3*j) = (addr false j : ℤ) ∧
      μ (ctx+3+3*j+1) = (addr true j : ℤ) ∧ μ (ctx+3+3*j+2) = (len j : ℤ)) →
    (∀ j < copies, ∀ side, addr side j+1+len j ≤ lim.space ∧
      Apart (addr side j) (1+len j) rows ((2*width)*copies) ∧
      Apart (addr side j) (1+len j) sizes copies) →
    (∀ (e' : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width),
      i.val < len c.val →
      let w := rank.symm c
      let f := factors e' w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e',c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ i < width, μ (weights+i) = lowRunResidualWeight (Fintype.card (LowRunSite M)) i width) →
    (∀ (c : Fin copies) side i, i < len c.val → |coeff c side i| ≤ B) →
    (∀ i < width, |μ (weights+i)| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    Meets lim P entry d [copies,ctx,rows,2*width,width,copies,sizes,weights,1] μ
      (selectorLowWitnessReadoutTime copies 1 width)
      (fun ret out => ret = (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width) ∧
        ∀ a, Outside rows ((2*width)*copies) a → Outside sizes copies a → out a = μ a) := by
  intro width len addr coeff hArgs hRows hSizes hCtx hWeights hCR hCS hSR hWR hWS hE hQ hWidth
    hDescriptors hInputs hBank hWeightsData hCoeff hWeight hDotWord hCopyWord hBatchWord
  let read (c : Fin copies) (side : Bool) (i : ℕ) (_ : ZMod 1) := μ (addr side c.val+i)
  have hLen (c : Fin copies) : len c.val = width-(rank.symm c).1.val.card := by simp [len,c.isLt]
  have hBank' (e' : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width)
      (hi : i.val < width-(rank.symm c).1.val.card) :
      let w := rank.symm c
      let f := factors e' w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e',c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val :=
    hBank e' c side i (by rwa [hLen])
  have hLenBounds (j : ℕ) (hj : j < copies) : 0 < len j ∧ len j ≤ width := by
    rw [hLen ⟨j,hj⟩]
    exact ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp (rank.symm ⟨j,hj⟩).1.property).2, Nat.sub_le ..⟩
  have hInputs' (j : ℕ) (hj : j < copies) :
      addr false j+1+len j ≤ lim.space ∧ addr true j+1+len j ≤ lim.space ∧
      Apart (addr false j) (1+len j) rows ((2*width)*copies) ∧
      Apart (addr true j) (1+len j) rows ((2*width)*copies) ∧
      Apart (addr false j) (1+len j) sizes copies ∧ Apart (addr true j) (1+len j) sizes copies :=
    ⟨(hInputs j hj false).1,(hInputs j hj true).1,(hInputs j hj false).2.1,
      (hInputs j hj true).2.1,(hInputs j hj false).2.2,(hInputs j hj true).2.2⟩
  have hRead (c : Fin copies) (u : ZMod 1) (side : Bool) (i : ℕ) :
      μ ((if side then addr true c.val else addr false c.val)+u.val+1*i) = read c side i u := by
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    cases side <;> simp [read]
  have hBound (c : Fin copies) (u : ZMod 1) (side : Bool) (i : ℕ) (hi : i < len c.val) :
      |read c side i u| ≤ B := by
    have h := selectorLowFullFoldBank_read rank factors hBank' e c side i (by simpa only [hLen] using hi)
    exact (show read c side i u = coeff c side i from h) ▸ hCoeff c side i hi
  have hRun := selectorLowCyclicReadout_prepared_meets
    (rows := rows) (sizes := sizes) (weights := weights) (sites := Fintype.card (LowRunSite M)) (q := 1) (0 : ZMod 1) (addr false) (addr true) len read B W
    he hSizeCode hSizeLoad hStrip hBatch hLoad hSweep hPrep hm hp hdc hContract hCopy hDot hDepth
    (by simpa using hArgs) hSpace hTwo (by simpa using hRows) (by simpa using hSizes) hCtx hWeights
    (by simpa using hCR) (by simpa using hCS) (by simpa using hSR) (by simpa using hWR) (by simpa using hWS)
    (by simpa using hE) hQ hWidth hDescriptors hLenBounds (by simpa using hInputs')
    (fun c u side i _ => hRead c u side i) hWeightsData hB hW hBW hWW hBound hWeight
    hDotWord hCopyWord (by simpa using hBatchWord)
  have hNumerator := selectorLowFullFoldBank_numerator hM rank factors hBank' e
  simp only [Nat.one_mul,Nat.cast_one,mul_one] at hRun
  simp only [selectorLowWitnessReadoutTime,Nat.mul_one,Nat.one_mul]
  refine hRun.mono le_rfl ?_
  intro ret out hPost
  exact ⟨hPost.1.trans (by simpa only [hLen] using hNumerator),hPost.2⟩

/-- At modulus one the native scalar batch can contract the restored
bank in place. It reuses the shared channel-card and weight tables. -/
theorem selectorLowFullFoldBank_scalarBatch_meets
    {lim : Limits} {P : Program} {entry pCopy pDot d M k endpoints copies shiftsL shiftsR src sizes weights : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (e : Fin endpoints) (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let width := selectorLowFullFoldCutoff M
    let rows := src+e.val*(copies*(2*width))
    rows+2*copies*width ≤ lim.space → sizes+copies ≤ lim.space → weights+width ≤ lim.space →
    (∀ c : Fin copies, card c.val = (rank.symm c).1.val.card) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    (∀ i < width, μ (weights+i) = lowRunResidualWeight (Fintype.card (LowRunSite M)) i width) →
    (∀ (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ j < copies, ∀ i < width-card j,
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧ |μ (weights+card j+i)| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    Meets lim P entry d [rows,width,copies,width,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies width) (fun ret out =>
        ret = (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width) ∧ out = μ) := by
  intro width rows hRows hSizes hWeights hCard hCardMem hWeightsMem hBank hRead hD hC hBatch
  have hWidth : width ≤ Fintype.card (LowRunSite M) := by
    simpa [LowRunSite,Fintype.card_sum,two_mul] using (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hCardLt (j : ℕ) (hj : j < copies) : card j < width :=
    hCard ⟨j,hj⟩ ▸ (Finset.mem_filter.mp (rank.symm ⟨j,hj⟩).1.property).2
  refine (selectorLowMatchedScalarBatch_uniform_meets card B W he hCopy hDot hDepth hSpace hRows
    hSizes hWeights (fun j hj => ⟨hCardLt j hj,hCardMem j hj⟩) hB hW hBW hWW hRead hD hC hBatch).mono le_rfl ?_
  intro ret out hPost
  refine ⟨hPost.1.trans (selectorLowMatchedScalarBatch_numerator_eq (factors e) hWidth rank card
    hCard hWeightsMem ?_),hPost.2⟩
  intro w side i hi
  let degree : Fin width := ⟨i,lt_of_lt_of_le hi (Nat.sub_le ..)⟩
  have hLt : degree.val < width-card (rank w).val := by
    rw [hCard,Equiv.symm_apply_apply]
    exact hi
  have hVal := hBank (rank w) side degree hLt
  simp only [Equiv.symm_apply_apply] at hVal
  rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val] at hVal
  have hAddr : src+e.val*(copies*(2*(width*1)))+
        ((2*(rank w).val+(if side then (1 : Fin 2) else 0).val)*(width*1)+(0 : Fin 1).val+1*degree.val) =
      selectorLowScalarMatchedRow rows width (rank w).val side+i := by
    cases side <;> simp [selectorLowScalarMatchedRow,rows,degree] <;> ring
  rw [← hAddr]
  simpa only [Nat.add_assoc] using hVal

end APSPResearch

end

/-! ### merged from `OracleLightFullFoldScalarReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators

/-- For modulus one the actual record loader passes each restored endpoint
slice directly to the read-only contraction. Its output block is in the
original ordinal order used by the scheduler. -/
theorem oracleLightFullFoldScalarReadout_meets
    {lim : Limits} {P : Program}
    {entry pLoad pRun pBatch pCopy pDot d M k endpoints copies shiftsL shiftsR src table sizes weights dst : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let width := selectorLowFullFoldCutoff M
    let chunk := copies*(2*width)
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    src+endpoints*chunk ≤ lim.space → sizes+copies ≤ lim.space → weights+width ≤ lim.space →
    (copies : ℤ) ≤ lim.word →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (∀ e < endpoints, Seg μ (table+12*e) (words e)) →
    (∀ c : Fin copies, card c.val = (rank.symm c).1.val.card) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    (∀ i < width, μ (weights+i) = lowRunResidualWeight (Fintype.card (LowRunSite M)) i width) →
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ (e : Fin endpoints), ∀ j < copies, ∀ i < width-card j,
      let rows := src+e.val*chunk
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧ |μ (weights+card j+i)| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    Meets lim P entry d [endpoints,table,dst] μ
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)
      (fun _ out => (∀ e : Fin endpoints, out (dst+e.val) = value e) ∧
        SameOutside μ out dst endpoints) := by
  intro width chunk value words hDst hTable hSrc hSizes hWeights hCopies hSepT hSepB hSepC hSepW
    hValue hRecords hRankCard hCard hWeightsData hBank hRead hDotWord hCopyWord hBatchWord
  let val (e : ℕ) := if h : e < endpoints then value ⟨e,h⟩ else 0
  let ready (mem : ℕ → ℤ) := SameOutside μ mem dst endpoints
  have keep {mem : ℕ → ℤ} (hm : ready mem) {base count i : ℕ}
      (hSep : Apart dst endpoints base count) (hi : i < count) :
      mem (base+i) = μ (base+i) :=
    hm _ (by unfold Apart at hSep; unfold Outside; omega)
  have hStore : ∀ mem, ready mem → ∀ e < endpoints,
      ready (Function.update mem (dst+e) (val e)) := by
    intro mem hm e he' j hj
    rw [Function.update_of_ne (show j ≠ dst+e by unfold Outside at hj; omega)]
    exact hm j hj
  refine (selectorLowGlobalReadout_records_meets val words ready he hl (by omega) hDst hTable hSpace
    (fun e h => by simpa [val,h] using hValue ⟨e,h⟩) (fun _ _ => rfl) hStore
    (by intros; rfl) ?_ ?_).mono (by
      rw [show selectorLowMatchedScalarBatchTime copies width+10+150 =
        selectorLowMatchedScalarBatchTime copies width+160 by omega]) ?_
  · intro mem hm e h
    apply (hRecords e h).congr
    intro i hi
    change i < 12 at hi
    simpa [Nat.add_assoc] using keep hm hSepT (show 12*e+i < 12*endpoints by omega)
  · intro n hn mem hm
    let e : Fin endpoints := ⟨n,hn⟩
    let rows := src+e.val*chunk
    have hSub : e.val*chunk+chunk ≤ endpoints*chunk := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt e.isLt)
    have hRowBound : rows+2*copies*width ≤ lim.space := by
      have hChunk : 2*copies*width = chunk := by dsimp [chunk]; ring
      dsimp only [rows]
      omega
    have hReadKeep (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j) (side : Bool) :
        mem (selectorLowScalarMatchedRow rows width j side+i) =
        μ (selectorLowScalarMatchedRow rows width j side+i) := by
      have hM := Nat.mul_le_mul_right width (show 2*j+2 ≤ 2*copies by omega)
      rw [Nat.add_mul] at hM
      have hLocal : 2*j*width+(if side then width else 0)+i < chunk := by
        have hi' : i < width := lt_of_lt_of_le hi (Nat.sub_le ..)
        have hEq : 2*copies*width = chunk := by dsimp [chunk]; ring
        cases side <;> simp <;> omega
      simpa [selectorLowScalarMatchedRow,rows,Nat.add_assoc] using
        keep hm hSepB (show e.val*chunk+(2*j*width+(if side then width else 0)+i) <
          endpoints*chunk by omega)
    have hG (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j) :
        mem (weights+card j+i) = μ (weights+card j+i) := by
      simpa [Nat.add_assoc] using keep hm hSepW (show card j+i < width by omega)
    have hBankKeep (c : Fin copies) (side : Bool) (i : Fin width) :
        mem (src+(selectorLowGlobalSourceRank endpoints copies width 1
          (e,c,if side then 1 else 0,i,0)).val) =
        μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
          (e,c,if side then 1 else 0,i,0)).val) := by
      apply keep hm hSepB
      simpa [chunk,Nat.mul_one,Nat.mul_assoc] using
        (selectorLowGlobalSourceRank endpoints copies width 1 (e,c,if side then 1 else 0,i,0)).isLt
    have hInner := selectorLowFullFoldBank_scalarBatch_meets (μ := mem) hM rank factors e card B W
      hb hc hd (by omega : (d+3)+1 < lim.depth) hSpace hB hW hBW hWW
      hRowBound hSizes hWeights hRankCard
      (fun j hj => (keep hm hSepC hj).trans (hCard j hj))
      (fun i hi => (keep hm hSepW hi).trans (hWeightsData i hi))
      (fun c side i hi => (hBankKeep c side i).trans (hBank e c side i hi))
      (fun j hj i hi => by rw [hReadKeep j hj i hi false,hReadKeep j hj i hi true,hG j hj i hi]; exact hRead e j hj i hi)
      hDotWord hCopyWord hBatchWord
    have hWidth : (width : ℤ) ≤ lim.word := by omega
    have hArgs : ∀ x ∈ [rows,width,copies,sizes,weights], (x : ℤ) ≤ lim.word := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
    simp only [words,selectorLowEndpointRecordWords]
    rw [Nat.mul_comm chunk n]
    apply selectorLowFullFoldScalarEndpoint_meets hr (by omega) hArgs
    refine hInner.mono le_rfl ?_
    intro ret out hPost
    exact ⟨by simpa [val,hn,e] using hPost.1,hPost.2 ▸ hm,
      fun j _ => congrFun hPost.2 (dst+j)⟩
  · intro _ out hOut
    exact ⟨fun e => by simpa [val,e.isLt] using hOut.2 e.val e.isLt,hOut.1⟩

/-- The output sweep consumes only its verified input tables. Store
addresses are disjoint from every live coefficient, card, weight,
and endpoint-record cell. -/
theorem oracleLightFullFoldScalarReadout_initialized
    {lim : Limits} {P : Program}
    {pLoad pRun pBatch pCopy pDot d t endpoints copies width src table sizes weights dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pLoad) ⟨frame [endpoints,table,dst],μ⟩ out t)
    (card : ℕ → ℕ) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready table (12*endpoints : ℕ) →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ e < endpoints, Seg μ (table+12*e) (words e)) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pLoad)
      ⟨frame [endpoints,table,dst],μ⟩ out t ready final ∧ oracleLightDenseSpan final dst endpoints ∧
      SameOutside μ out.mem dst endpoints := by
  intro chunk words hSepT _ hSepC _ hLiveT hLiveB hLiveC hLiveW hRecords hCard
  let keep := {j : ℕ | Outside dst endpoints j}
  have hApart (i : ℤ) (hi : 0 ≤ i) (hEnd : i < (((frame [endpoints,table,dst]) 0))) :
      (((frame [endpoints,table,dst]) 2)+i).toNat ∉ keep := by
    change i < (endpoints : ℤ) at hEnd
    change ¬ Outside dst endpoints ((dst : ℤ)+i).toNat
    have hAddr : ((dst : ℤ)+i).toNat = dst+i.toNat := by omega
    have hEnd' : i.toNat < endpoints := by omega
    rw [hAddr]
    unfold Outside
    omega
  obtain ⟨final,hTrace,hSpan,hKeep⟩ :=
    oracleLightSelectorLowGlobalReadout_readOnly_initialized hl h keep hApart (by
      intro a b fuel live hSubset hi hEnd hCtx hKept hLoad
      have hCtx' : a.loc 1 = table := by simpa [frame] using hCtx
      have hEnd' : a.loc 3 < endpoints := by simpa [frame] using hEnd
      let e := (a.loc 3).toNat
      have hE : (e : ℤ) = a.loc 3 := Int.toNat_of_nonneg hi
      have he : e < endpoints := by omega
      let start : State := ⟨frame [a.loc 1,a.loc 3],a.mem⟩
      have hSeg : oracleLightDenseSpan live (start.loc 0+12*start.loc 1) 12 := by
        intro i hI hStop
        simpa [start,frame,hCtx',add_assoc,Nat.cast_mul] using
          hSubset (hLiveT (12*a.loc 3+i) (by omega) (by push_cast; omega))
      apply oracleLightSelectorLowEndpointLoad_initialized_post (fun mem => mem = a.mem) hr hLoad hSeg
      intro after ticks args hRun
      have hArgs : args = words e := by
        apply List.ext_getElem
        · simp [args,words,selectorLowEndpointRecordWords]
        · intro j hj hj'
          have hJ : j < 12 := by simpa [args] using hj
          have hAddr : ((a.loc 1+12*a.loc 3)+(j : ℤ)).toNat = table+12*e+j := by omega
          have hEndWord : 12*e+j < 12*endpoints := by omega
          have hOutside : table+12*e+j ∈ keep := by
            change Outside dst endpoints (table+12*e+j)
            unfold Outside
            unfold Apart at hSepT
            omega
          have hMem := hKept _ hOutside
          simpa [args,start,frame,hAddr] using hMem.trans ((hRecords e he).get hj')
      rw [hArgs] at hRun ⊢
      let rows := src+e*chunk
      let state : State := ⟨frame (words e),a.mem⟩
      have hLoc0 : state.loc 0 = copies := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc2 : state.loc 2 = rows := by
        simp [state,words,selectorLowEndpointRecordWords,frame,rows,mul_comm]
      have hLoc7 : state.loc 7 = width := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc9 : state.loc 9 = sizes := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc10 : state.loc 10 = weights := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hRowBound : e*chunk+chunk ≤ endpoints*chunk := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt he)
      have hRowBound' : (e : ℤ)*chunk+chunk ≤ (endpoints : ℤ)*chunk := by exact_mod_cast hRowBound
      have hCard' (j : ℤ) (hj : 0 ≤ j) (hj' : j < copies) :
          a.mem ((sizes : ℤ)+j).toNat = (card j.toNat : ℤ) := by
        have hJ : j.toNat < copies := by omega
        have hAddr : ((sizes : ℤ)+j).toNat = sizes+j.toNat := by omega
        rw [hAddr]
        have hOutside : sizes+j.toNat ∈ keep := by
          change Outside dst endpoints (sizes+j.toNat)
          unfold Outside
          unfold Apart at hSepC
          omega
        exact (hKept _ hOutside).trans (hCard _ hJ)
      have hRows (j : ℤ) (hj : 0 ≤ j) (hj' : j < copies) :
          oracleLightDenseSpan live ((rows : ℤ)+2*j*width) (width-card j.toNat) ∧
          oracleLightDenseSpan live ((rows : ℤ)+2*j*width+width) (width-card j.toNat) ∧
          oracleLightDenseSpan live ((weights : ℤ)+card j.toNat) (width-card j.toNat) := by
        have hMul := mul_le_mul_of_nonneg_right (show 2*j+2 ≤ 2*(copies : ℤ) by omega)
          (by positivity : 0 ≤ (width : ℤ))
        rw [add_mul] at hMul
        have hChunk : (chunk : ℤ) = 2*(copies : ℤ)*width := by dsimp [chunk]; ring
        have hBase : 0 ≤ (e : ℤ)*chunk := by positivity
        have hLocal : 0 ≤ 2*j*(width : ℤ) := by positivity
        have hRow (offset : ℤ) (hOff : 0 ≤ offset) (hMax : offset ≤ width) :
            oracleLightDenseSpan live ((rows : ℤ)+2*j*width+offset) (width-card j.toNat) := by
          intro i hI hStop
          have hTotal : (e : ℤ)*chunk+(2*j*width+offset+i) < (endpoints : ℤ)*chunk := by omega
          have hCell := hSubset (hLiveB ((e : ℤ)*chunk+(2*j*width+offset+i))
            (by omega) (by exact_mod_cast hTotal))
          simpa [rows,Nat.cast_add,Nat.cast_mul,add_assoc] using hCell
        refine ⟨by simpa using hRow 0 (by decide) (by positivity),hRow width (by positivity) le_rfl,?_⟩
        intro i hI hStop
        have hCell := hSubset (hLiveW ((card j.toNat : ℤ)+i) (by positivity) (by omega))
        simpa only [add_assoc] using hCell
      obtain ⟨hWork,hMem⟩ := oracleLightSelectorLowFullFoldScalarEndpoint_initialized
        (a := state) hb hc hd hRun (fun j => card j.toNat)
        (by rw [hLoc9,hLoc0]; exact fun i hi hj => hSubset (hLiveC i hi hj))
        (by intro j hj hJ
            rw [hLoc9]
            exact hCard' j hj (hLoc0 ▸ hJ))
        (by simpa [hLoc2,hLoc7,hLoc10,hLoc0] using hRows)
      exact ⟨live,hWork,hMem⟩)
  exact ⟨final,hTrace,by simpa [frame] using hSpan,hKeep⟩

/-- Extract the concrete initialized low slab in the singleton-translation
ABI of the count finisher. The endpoint worker proofs are discharged by
the scalar implementation and its shared restored tables. -/
theorem oracleLightFullFoldScalarReadout_ranked_ends
    {lim : Limits} {P : Program}
    {entry pLoad pRun pBatch pCopy pDot d requests dim copies width src table sizes weights dst tick : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ} (low : Fin requests → ℤ → ℤ)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (card : ℕ → ℕ) :
    let runs := 2*dim+1
    let endpoints := requests*runs
    let chunk := copies*(2*width)
    let rank : Fin requests × Fin runs ≃ Fin endpoints := finProdFinEquiv
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready table (12*endpoints : ℕ) →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ e < endpoints, Seg μ (table+12*e) (words e)) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    Meets lim P entry d [endpoints,table,dst] μ tick (fun _ mem =>
      ∀ e : Fin endpoints, mem (dst+e.val) = low (rank.symm e).1 (((rank.symm e).2.val : ℤ)-dim)) →
    ∃ out t final, t ≤ tick ∧
      OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pLoad)
        ⟨frame [endpoints,table,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints ∧ SameOutside μ out.mem dst endpoints ∧
      ∀ (q : Fin requests) (i j : Fin 1) (r : Fin runs),
        out.mem (dst+q.val*runs+(selectorTranslatedRunRank 1 1 runs (i,j,r)).val) =
          low q ((r.val : ℤ)-dim) := by
  intro runs endpoints chunk rank words hSepT hSepB hSepC hSepW hLiveT hLiveB hLiveC hLiveW
    hRecords hCard hSem
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrace,hSpan,hKeep⟩ :=
    oracleLightFullFoldScalarReadout_initialized hl hr hb hc hd hExec card hSepT hSepB hSepC hSepW
      hLiveT hLiveB hLiveC hLiveW hRecords hCard
  refine ⟨out,t,final,hTime,hTrace,hSpan,hKeep,?_⟩
  intro q i j r
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
  have hOrdinal : (rank (q,r)).val = q.val*runs+r.val := by
    change r.val+runs*q.val = _
    ring
  simpa [hOrdinal,selectorTranslatedRunRank_val,hi,hj,Nat.add_assoc] using hPost (rank (q,r))

/-- Produce the scalar endpoint argument records with the existing native
record generator, then run the readout against the restored bank. -/
def oracleLightFullFoldScalarReadoutPrepareBody (pRecords pReadout : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,k 0,v 3,v 2 *' (k 2 *' v 4),v 4,k 0,k 0,k 0,v 4,k 0,v 5,v 6,k 1] 8 ;;
  .call pReadout [v 0,v 1,v 7] 0

theorem oracleLightFullFoldScalarReadoutPrepare_meets
    {lim : Limits} {P : Program}
    {entry pRecords pRow pReadout d endpoints table copies src width sizes weights dst tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hDepth : d+1 < lim.depth)
    (hTable : table+12*endpoints ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hTwice : 2*(width : ℤ) ≤ lim.word)
    (hLengths : copies*endpoints ≤ lim.space) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    src+chunk*endpoints ≤ lim.space →
    (∀ x ∈ [copies,src,chunk,width,sizes,weights,dst,1], (x : ℤ) ≤ lim.word) →
    (∀ mem, (∀ e < endpoints, Seg mem (table+12*e) (words e)) →
      SameOutside μ mem table (12*endpoints) →
      Meets lim P pReadout (d+1) [endpoints,table,dst] mem tick post) →
    Meets lim P entry d [endpoints,table,copies,src,width,sizes,weights,dst] μ
      (endpoints*(selectorLowEndpointRecordTime+100)+20+tick+90) post := by
  intro chunk words hBank hArgs hReadout
  have hZero : (0 : ℤ) ≤ lim.word := le_trans (by decide : (0 : ℤ) ≤ 1) (hArgs 1 (by simp))
  have hC := hArgs copies (by simp)
  have hDst := hArgs dst (by simp)
  have hSrc := hArgs src (by simp)
  have hWidth := hArgs width (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hChunk := hArgs chunk (by simp)
  have hCount : (endpoints : ℤ) ≤ lim.word := by omega
  have hT : (table : ℤ) ≤ lim.word := by omega
  have hChunk' : (copies : ℤ)*(2*width) ≤ lim.word := by
    simpa [chunk,Nat.cast_mul] using hChunk
  have hChunkNonneg : 0 ≤ (copies : ℤ)*(2*width) := by positivity
  have hProduce := selectorLowEndpointRecords_meets (μ := μ) (d := d+1)
    (copies := copies) (ctx := 0) (span := width) (lengths := 0) (rows := 0) (block := 0) (width := width)
    (jobs := 0) (sizes := sizes) (weights := weights) (q := 1)
    hRecords hRow (by omega) hTable hBank (by simpa using hLengths) hSpace
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact hZero | exact hC | exact hSrc | exact hChunk | exact hWidth |
          exact hSizes | exact hWeights | exact hArgs 1 (by simp))
  apply Meets.of_body he
  unfold oracleLightFullFoldScalarReadoutPrepareBody
  refine Ends.callToThen hProduce ?_ (by light_side [chunk,Nat.cast_mul]) (by omega) (by light_time)
  intro _ mem hPost
  exact Ends.callTo (hReadout mem hPost.1 hPost.2) (fun _ _ h => h) (by light_side) (by omega) (by light_time)

theorem oracleLightFullFoldScalarReadoutPrepare_initialized
    {lim : Limits} {P : Program} {d t pRecords pRow pReadout pLoad : ℕ}
    {a b : State} {ready : Set ℤ}
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hLow : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (h : Exec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout) a b t)
    (hRun : ∀ {before after : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live →
      oracleLightDenseSpan live (a.loc 1) (12*a.loc 0) →
      Exec lim P (d+1) (selectorLowGlobalReadoutBody pLoad)
        ⟨frame [a.loc 0,a.loc 1,a.loc 7],before.mem⟩ after fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorLowGlobalReadoutBody pLoad)
        ⟨frame [a.loc 0,a.loc 1,a.loc 7],before.mem⟩ after fuel live final ∧
        oracleLightDenseSpan final (a.loc 7) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 7) (a.loc 0) := by
  unfold oracleLightFullFoldScalarReadoutPrepareBody at h ⊢
  cases h with | seq hFirst hLast =>
  cases hFirst with | call hSafeT hGetT hDepthT hExecT =>
  rw [hRecords,Option.some.injEq] at hGetT
  cases hGetT
  obtain ⟨live,hTrackT,hSpanT⟩ := oracleLightSelectorLowEndpointRecords_initialized
    (ready := ready) hRow hExecT
  cases hLast with | call hSafeL hGetL hDepthL hExecL =>
  rw [hLow,Option.some.injEq] at hGetL
  cases hGetL
  obtain ⟨final,hTrackL,hSpanL⟩ := hRun hTrackT.keeps
    (by simpa [frame,Expr.val] using hSpanT)
    (by simpa [Expr.val,Function.update_of_ne] using hExecL)
  refine ⟨final,.seq (.call hSafeT ?_ hRecords hDepthT hTrackT)
    (.call hSafeL ?_ hLow hDepthL ?_), hSpanL⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · simpa [Expr.val,Function.update_of_ne] using hTrackL

/-- The record writer's actual state supplies the authenticated records
used by the scalar reader. Its frame protects the shared channel cards,
and its initialized execution carries the existing bank and weight spans
into the reader. -/
theorem oracleLightFullFoldScalarReadoutPrepare_fromRecordContract_initialized
    {lim : Limits} {P : Program}
    {d t pRecords pRow pReadout pLoad pRun pBatch pCopy pDot
      endpoints table copies src width sizes weights dst recordTick : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hLow : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t)
    (card : ℕ → ℕ) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    (Meets lim P pRecords (d+1) [endpoints,table,copies,0,src,chunk,width,0,0,0,width,0,sizes,weights,1]
      μ recordTick (fun _ mem => (∀ e < endpoints, Seg mem (table+12*e) (words e)) ∧
        SameOutside μ mem table (12*endpoints))) →
    Apart table (12*endpoints) sizes copies →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints := by
  intro chunk words hSem hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  obtain ⟨body,hBody,record,recordFuel,hRecordExec,_,hExact⟩ := hSem
  rw [hRecords,Option.some.injEq] at hBody
  cases hBody
  unfold oracleLightFullFoldScalarReadoutPrepareBody at h ⊢
  cases h with | seq hFirst hLast =>
  cases hFirst with | call hSafeT hGetT hDepthT hExecT =>
  rw [hRecords,Option.some.injEq] at hGetT
  cases hGetT
  have hMatches := oracleNativeExec_unique hExecT
    (by simpa [frame,Expr.val,Op.eval,chunk,Nat.cast_mul] using hRecordExec)
  obtain ⟨live,hTrackT,hSpanT⟩ := oracleLightSelectorLowEndpointRecords_initialized
    (ready := ready) hRow hExecT
  have hSpanT' : oracleLightDenseSpan live table (12*endpoints : ℕ) := by
    simpa [frame,Expr.val,Nat.cast_mul] using hSpanT
  have hKeep := hTrackT.keeps
  cases hLast with | call hSafeL hGetL hDepthL hExecL =>
  rw [hLow,Option.some.injEq] at hGetL
  cases hGetL
  rcases hMatches with ⟨rfl,_⟩
  obtain ⟨final,hTrackL,hSpanL,_⟩ :=
    oracleLightFullFoldScalarReadout_initialized (width := width) (copies := copies)
      (src := src) (ready := live) hl hr hb hc hd
      (by simpa [frame,Expr.val,Function.update_of_ne] using hExecL) card
      hSepT hSepB hSepC hSepW hSpanT'
      (fun i hi hI => hKeep (hBank i hi hI))
      (fun i hi hI => hKeep (hSizes i hi hI))
      (fun i hi hI => hKeep (hWeights i hi hI))
      hExact.1 (fun i hi => (hExact.2 _ (by unfold Apart at hTC; unfold Outside; omega)).trans (hCard i hi))
  refine ⟨final,.seq (.call hSafeT ?_ hRecords hDepthT hTrackT) (.call hSafeL ?_ hLow hDepthL ?_),hSpanL⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrackL

/-- Construct the endpoint records and contract the restored bank in the
same initialized trace, using the existing cardinal geometry for the
record writer. -/
theorem oracleLightFullFoldScalarReadoutPrepare_concrete_initialized
    {lim : Limits} {P : Program}
    {d t pRecords pRow pReadout pLoad pRun pBatch pCopy pDot endpoints table copies src width sizes weights dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hLow : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t)
    (card : ℕ → ℕ)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTable : table+12*endpoints ≤ lim.space) (hLengths : copies*endpoints ≤ lim.space) :
    let chunk := copies*(2*width)
    src+chunk*endpoints ≤ lim.space →
    (∀ x ∈ [copies,src,chunk,width,sizes,weights,1], (x : ℤ) ≤ lim.word) →
    Apart table (12*endpoints) sizes copies →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints := by
  intro chunk hSrc hArgs hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  apply oracleLightFullFoldScalarReadoutPrepare_fromRecordContract_initialized
    (recordTick := endpoints*(selectorLowEndpointRecordTime+100)+20) hRecords hRow hLow hl hr hb hc hd
    h card ?_ hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  refine selectorLowEndpointRecords_meets (copies := copies) (lengths := 0) hRecords hRow (by omega) hTable hSrc
    (by simpa using hLengths) hSpace ?_
  intro x hx
  have hZero : (0 : ℤ) ≤ lim.word := le_trans (by decide : (0 : ℤ) ≤ 1) (hArgs 1 (by simp))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact hZero | exact hArgs chunk (by simp) | exact hArgs _ (by simp)

end APSPResearch

end

/-! ### merged from `SelectorLowCopyLengths` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Decode one row of live strip lengths from the authenticated sizes of
the channel sets. Translation ordinals only affect the copy rank. -/
def selectorLowCopyLengthRowBody : Stmt :=
  pass 4 (v 2) (v 1) (v 3 -' M (v 0 +' v 4)) ;;
  .set 0 (k 0)

def selectorLowCopyLengthRowTime (copies : ℕ) : ℕ := 25*copies+20

theorem selectorLowCopyLengthRow_meets {lim : Limits} {P : Program}
    {d entry src dst copies cutoff : ℕ} {μ : ℕ → ℤ}
    (card : ℕ → ℕ)
    (he : P[entry]? = some selectorLowCopyLengthRowBody)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hCut : (cutoff : ℤ) ≤ lim.word)
    (hSource : src+copies ≤ lim.space) (hDest : dst+copies ≤ lim.space)
    (hApart : Apart src copies dst copies)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (src+j) = (card j : ℤ)) :
    Meets lim P entry d [src,dst,copies,cutoff] μ (selectorLowCopyLengthRowTime copies)
      (fun _ out =>
        (∀ j < copies, 0 < cutoff-card j ∧ cutoff-card j ≤ cutoff ∧
          out (dst+j) = ((cutoff-card j : ℕ) : ℤ)) ∧ SameOutside μ out dst copies) := by
  let value (j : ℕ) : ℤ := ↑(cutoff-card j : ℕ)
  apply Meets.of_body he
  unfold selectorLowCopyLengthRowBody selectorLowCopyLengthRowTime
  refine Ends.next (25*copies+10)
    (Ends.pass (c := 4) (x := 2) (y := 1) (n := copies) (dst := dst)
      (e := v 3 -' M (v 0 +' v 4)) value ?_ ?_ hWord hDest rfl rfl (hT := by light_time))
      (by omega)
  · intro j hj
    obtain ⟨hCardBound,hRead⟩ := hCard j hj
    have hRead' : wrote μ dst value j (src+j) = (card j : ℤ) :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans hRead
    have hValue : value j = (cutoff : ℤ)-(card j : ℤ) := by dsimp [value]; omega
    light_side [hRead',hValue]
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun j hj => ⟨by have := (hCard j hj).1; omega, Nat.sub_le ..,
      wrote_done (μ := μ) (dst := dst) (f := value) hj⟩,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := copies) le_rfl⟩

/-- The length stored by the row routine is exactly the length consumed by
the full-fold semantic endpoint, including its positivity constraint. -/
theorem selectorLowCopyLengthRow_fullFold_meets {lim : Limits} {P : Program}
    {d entry src dst copies cutoff M shiftsL shiftsR : ℕ} {μ : ℕ → ℤ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (he : P[entry]? = some selectorLowCopyLengthRowBody)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hCut : (cutoff : ℤ) ≤ lim.word)
    (hSource : src+copies ≤ lim.space) (hDest : dst+copies ≤ lim.space)
    (hApart : Apart src copies dst copies)
    (hCard : ∀ j : Fin copies, μ (src+j.val) = ((rank.symm j).1.val.card : ℤ)) :
    Meets lim P entry d [src,dst,copies,cutoff] μ (selectorLowCopyLengthRowTime copies)
      (fun _ out =>
        (∀ j : Fin copies, 0 < cutoff-(rank.symm j).1.val.card ∧ cutoff-(rank.symm j).1.val.card ≤ cutoff ∧
          out (dst+j.val) = ((cutoff-(rank.symm j).1.val.card : ℕ) : ℤ)) ∧
        SameOutside μ out dst copies) := by
  let card j := if hj : j < copies then (rank.symm ⟨j,hj⟩).1.val.card else 0
  have hCards (j : ℕ) (hj : j < copies) : card j < cutoff ∧ μ (src+j) = (card j : ℤ) := by
    have hBound := (rank.symm ⟨j,hj⟩).1.property
    simp only [lowRunChannels,Finset.mem_filter] at hBound
    simp only [card,dif_pos hj]
    exact ⟨hBound.2,hCard ⟨j,hj⟩⟩
  refine (selectorLowCopyLengthRow_meets card he hWord hCut hSource hDest hApart hCards).mono le_rfl ?_
  intro _ out ⟨hOut,hFrame⟩
  exact ⟨fun j => by simpa only [card,dif_pos j.isLt,Fin.eta] using hOut j.val j.isLt,hFrame⟩

/-- A length batch reuses the same authenticated copy cardinalities for
each request and writes one contiguous schedule row. -/
def selectorLowCopyLengthRequestBody (pRow : ℕ) : Stmt :=
  .call pRow [M (v 0),v 2,M (v 0 +' k 1),M (v 0 +' k 2)] 0

theorem selectorLowCopyLengthBatch_meets {lim : Limits} {P : Program}
    {d entry pRequest pRow ctx cards schedule requests copies cutoff M shiftsL shiftsR : ℕ} {μ : ℕ → ℤ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (he : P[entry]? = some (selectorLowCyclicCopyBatchBody pRequest))
    (hRequest : P[pRequest]? = some (selectorLowCopyLengthRequestBody pRow))
    (hRow : P[pRow]? = some selectorLowCopyLengthRowBody)
    (hDepth : d+1 < lim.depth) (hWord : (lim.space : ℤ) ≤ lim.word)
    (hCut : (cutoff : ℤ) ≤ lim.word) (hCount : (requests : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hSource : cards+copies ≤ lim.space)
    (hDest : schedule+copies*requests ≤ lim.space)
    (hSep : Apart cards copies schedule (copies*requests))
    (hCtxSep : Apart ctx 3 schedule (copies*requests))
    (hData : Seg μ ctx [cards,copies,cutoff])
    (hCard : ∀ j : Fin copies, μ (cards+j.val) = ((rank.symm j).1.val.card : ℤ)) :
    Meets lim P entry d [requests,ctx,schedule,copies] μ
      (requests*(selectorLowCopyLengthRowTime copies+80)+20) (fun _ out =>
        (∀ j < requests, ∀ c : Fin copies,
          0 < cutoff-(rank.symm c).1.val.card ∧ cutoff-(rank.symm c).1.val.card ≤ cutoff ∧
          out (schedule+(j*copies+c.val)) = ((cutoff-(rank.symm c).1.val.card : ℕ) : ℤ)) ∧
        SameOutside μ out schedule (copies*requests)) := by
  let value (c : ℕ) : ℤ := if hc : c < copies then ↑(cutoff-(rank.symm ⟨c,hc⟩).1.val.card : ℕ) else 0
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  refine (selectorLowCyclicCopyBatch_meets (tick := selectorLowCopyLengthRowTime copies+25)
    (fun _ c => c < copies) (fun _ c => value c) he (by omega) hCopies hDest (by omega) hCount
    hWord (fun _ _ _ h => h) ?_).mono le_rfl ?_
  · intro j hj mem hKeep
    have hOff := Nat.mul_le_mul_left copies (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hOff
    have hDst : schedule+copies*j+copies ≤ lim.space := by omega
    have hRowSep : Apart cards copies (schedule+copies*j) copies := by unfold Apart at *; omega
    have hData' : Seg mem ctx [cards,copies,cutoff] := hData.congr (fun i hi =>
      hKeep _ (by
        have hi' : i < 3 := hi
        unfold Apart at hCtxSep
        unfold Outside
        omega))
    have hCard' (c : Fin copies) : mem (cards+c.val) = ((rank.symm c).1.val.card : ℤ) := by
      have hc := c.isLt
      rw [hKeep _ (by unfold Apart at hSep; unfold Outside; omega),hCard c]
    have hRun := selectorLowCopyLengthRow_fullFold_meets (d := d+2) rank hRow hWord hCut hSource hDst hRowSep hCard'
    have h0 : mem ctx = (cards : ℤ) := by simpa using hData'.get (i := 0) (by simp)
    have h1 : mem (ctx+1) = (copies : ℤ) := hData'.get (i := 1) (by simp)
    have h2 : mem (ctx+2) = (cutoff : ℤ) := hData'.get (i := 2) (by simp)
    have hA1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
    have hA2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
    apply Meets.of_body hRequest
    unfold selectorLowCopyLengthRequestBody
    refine Ends.callTo hRun ?_ (by light_side [h0,h1,h2,hA1,hA2,Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)
    intro _ out ⟨hOut,hFrame⟩
    exact ⟨fun c hc => by simpa only [value,dif_pos hc] using (hOut ⟨c,hc⟩).2.2,hFrame⟩
  · intro _ out ⟨hOut,hFrame⟩
    refine ⟨?_,hFrame⟩
    intro j hj c
    have hBound := (rank.symm c).1.property
    simp only [lowRunChannels,Finset.mem_filter] at hBound
    refine ⟨Nat.sub_pos_of_lt hBound.2,Nat.sub_le ..,?_⟩
    have hv := hOut j hj c.val c.isLt
    simpa only [value,dif_pos c.isLt,Fin.eta,Nat.mul_comm copies j,Nat.add_assoc] using hv

/-- Logical strip length for a ranked channel and translation copy. -/
def selectorLowCanonicalCopyLength {M cutoff copies shiftsL shiftsR : ℕ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (copy : ℕ) : ℕ :=
  if h : copy < copies then cutoff-(rank.symm ⟨copy,h⟩).1.val.card else 0

theorem selectorLowCanonicalCopyLength_fin {M cutoff copies shiftsL shiftsR : ℕ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (c : Fin copies) :
    selectorLowCanonicalCopyLength rank c.val = cutoff-(rank.symm c).1.val.card := by
  simp [selectorLowCanonicalCopyLength,c.isLt]

/-- The same produced words satisfy both the request-major endpoint
contract and the flattened native ragged schedule contract. -/
theorem selectorLowCopyLengthBatch_handoff {M cutoff copies shiftsL shiftsR requests schedule : ℕ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (out : ℕ → ℤ)
    (hOut : ∀ j < requests, ∀ c : Fin copies,
      0 < cutoff-(rank.symm c).1.val.card ∧ cutoff-(rank.symm c).1.val.card ≤ cutoff ∧
      out (schedule+(j*copies+c.val)) = ((cutoff-(rank.symm c).1.val.card : ℕ) : ℤ)) :
    (∀ j < requests, ∀ c < copies, 0 < selectorLowCanonicalCopyLength rank c ∧
      selectorLowCanonicalCopyLength rank c ≤ cutoff ∧
      out (schedule+(j*copies+c)) = (selectorLowCanonicalCopyLength rank c : ℤ)) ∧
    (∀ b < requests*copies, out (schedule+b) = (selectorLowCanonicalCopyLength rank (b%copies) : ℤ)) := by
  have hRows (j : ℕ) (hj : j < requests) (c : ℕ) (hc : c < copies) :
      0 < selectorLowCanonicalCopyLength rank c ∧ selectorLowCanonicalCopyLength rank c ≤ cutoff ∧
      out (schedule+(j*copies+c)) = (selectorLowCanonicalCopyLength rank c : ℤ) := by
    have h := hOut j hj ⟨c,hc⟩
    simpa only [selectorLowCanonicalCopyLength,dif_pos hc] using h
  refine ⟨hRows,?_⟩
  intro b hb
  have hp : 0 < copies := by by_contra! h; simp [Nat.le_zero.mp h] at hb
  have hrs := hRows (b/copies) ((Nat.div_lt_iff_lt_mul hp).mpr hb) (b%copies) (Nat.mod_lt _ hp)
  have he : b/copies*copies+b%copies = b := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  simpa only [he] using hrs.2.2

/-- Use the endpoint ABI when populating its logical length schedule. -/
def selectorLowCopyLengthPrefix (pBatch lengthCtx : ℕ) : Stmt :=
  .call pBatch [v 0,k lengthCtx,v 19,v 2] 22 ;;
  .set 22 (k 0)

theorem selectorLowCopyLengthPrefix_ends {lim : Limits} {P : Program}
    {d pBatch lengthCtx schedule requests copies cutoff M shiftsL shiftsR : ℕ} {μ : ℕ → ℤ}
    (args : List ℤ) (hArgs : args.length = 22)
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (hRequestsArg : frame args 0 = (requests : ℤ))
    (hScheduleArg : frame args 19 = (schedule : ℤ))
    (hCopiesArg : frame args 2 = (copies : ℤ))
    (hDepth : d < lim.depth) (hCtx : (lengthCtx : ℤ) ≤ lim.word)
    (hRun : Meets lim P pBatch (d+1) [requests,lengthCtx,schedule,copies] μ
      (requests*(selectorLowCopyLengthRowTime copies+80)+20) (fun _ out =>
        (∀ j < requests, ∀ c : Fin copies,
          0 < cutoff-(rank.symm c).1.val.card ∧ cutoff-(rank.symm c).1.val.card ≤ cutoff ∧
          out (schedule+(j*copies+c.val)) = ((cutoff-(rank.symm c).1.val.card : ℕ) : ℤ)) ∧
        SameOutside μ out schedule (copies*requests))) :
    Ends lim P d (selectorLowCopyLengthPrefix pBatch lengthCtx) ⟨frame args,μ⟩
      (requests*(selectorLowCopyLengthRowTime copies+80)+35) (fun out =>
        out.loc = frame args ∧
        (∀ j < requests, ∀ c < copies, 0 < selectorLowCanonicalCopyLength rank c ∧
          selectorLowCanonicalCopyLength rank c ≤ cutoff ∧
          out.mem (schedule+(j*copies+c)) = (selectorLowCanonicalCopyLength rank c : ℤ)) ∧
        (∀ b < requests*copies,
          out.mem (schedule+b) = (selectorLowCanonicalCopyLength rank (b%copies) : ℤ)) ∧
        SameOutside μ out.mem schedule (copies*requests)) := by
  change args[0]?.getD 0 = (requests : ℤ) at hRequestsArg
  change args[19]?.getD 0 = (schedule : ℤ) at hScheduleArg
  change args[2]?.getD 0 = (copies : ℤ) at hCopiesArg
  unfold selectorLowCopyLengthPrefix
  refine Ends.callToThen hRun ?_ (by light_side [hRequestsArg,hScheduleArg,hCopiesArg]) hDepth (by light_time)
  intro ret heap ⟨hLengths,hFrame⟩
  exact Ends.setTo 0 (by
    obtain ⟨hRow,hFlat⟩ := selectorLowCopyLengthBatch_handoff rank heap hLengths
    refine ⟨?_,hRow,hFlat,hFrame⟩
    simp only [← update_frame_setLocal]
    change Function.update (Function.update (frame args) 22 ret) 22 0 = frame args
    funext i
    by_cases hi : i = 22
    · subst i
      simp [frame,hArgs]
    · simp [Function.update_of_ne hi]) (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowChannelCardinality` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Sec2
open scoped BigOperators
open Classical

def selectorLowGradedSiteRank (M : ℕ) : LowRunSite M ≃ Fin (Fintype.card (LowRunSite M)) :=
  finSumFinEquiv.trans (finCongr (by simp [LowRunSite]))

/-- Group the canonical finite channel catalog by the number of selected
sites. Within a group, use the fixed-size subset visitor's order. -/
noncomputable def selectorLowGradedChannel (M cutoff : ℕ) :
    (Σ j : Fin cutoff, Fin ((Fintype.card (LowRunSite M)).choose j.val)) ≃ ↥(lowRunChannels M cutoff) := by
  let sites : Fin (Fintype.card (LowRunSite M)) ≃
      ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  let e (j : Fin cutoff) := selectorSubsetPackedRoute sites j.val
  refine (Equiv.sigmaCongrRight e).trans ?_
  refine
    { toFun := fun x => ⟨x.2.val,?_⟩
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hx := (Finset.mem_powersetCard.mp x.2.property).2
    simp [lowRunChannels,hx,x.1.isLt]
  · have hx : x.val.card < cutoff := (Finset.mem_filter.mp x.property).2
    exact ⟨⟨x.val.card,hx⟩,⟨x.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩⟩
  · rintro ⟨j,s⟩
    have h : (⟨s.val.card,(Finset.mem_filter.mp
        (show s.val ∈ lowRunChannels M cutoff by
          have hs := (Finset.mem_powersetCard.mp s.property).2
          simp [lowRunChannels,hs,j.isLt])).2⟩ : Fin cutoff) = j :=
      Fin.ext ((Finset.mem_powersetCard.mp s.property).2)
    exact Sigma.subtype_ext h rfl
  · intro x
    exact Subtype.ext rfl

@[simp] theorem selectorLowGradedChannel_card {M cutoff : ℕ}
    (s : Σ j : Fin cutoff, Fin ((Fintype.card (LowRunSite M)).choose j.val)) :
    (selectorLowGradedChannel M cutoff s).val.card = s.1.val := by
  exact (Finset.mem_powersetCard.mp
    ((selectorSubsetPackedRoute
      ((selectorLowGradedSiteRank M).symm.trans
        (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm) s.1.val s.2).property)).2

/-- Each size is repeated for every subset in its group and for every
ordered translation pair of that subset. -/
def selectorLowChannelCardPrefix (sites shifts cutoff : ℕ) : ℕ :=
  (∑ k ∈ Finset.range cutoff, sites.choose k)*shifts

theorem selectorLowChannelCardPrefix_succ (sites shifts k : ℕ) :
    selectorLowChannelCardPrefix sites shifts (k+1) =
      selectorLowChannelCardPrefix sites shifts k+sites.choose k*shifts := by
  simp [selectorLowChannelCardPrefix,Finset.sum_range_succ,Nat.add_mul]

theorem selectorLowChannelCardPrefix_mono (sites shifts : ℕ) :
    Monotone (selectorLowChannelCardPrefix sites shifts) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [selectorLowChannelCardPrefix_succ]
  exact Nat.le_add_right .. 

/-- Physical copy rank with channel groups outermost and translation
pairs innermost. -/
noncomputable def selectorLowGradedCopyRank (M cutoff shiftsL shiftsR : ℕ) :
    (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃
      Fin (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff) := by
  let n := Fintype.card (LowRunSite M)
  let graded : (↥(lowRunChannels M cutoff)) ≃ Fin (∑ k ∈ Finset.range cutoff, n.choose k) :=
    (selectorLowGradedChannel M cutoff).symm.trans
      (finSigmaFinEquiv.trans (finCongr (Fin.sum_univ_eq_sum_range (fun k => n.choose k) cutoff)))
  exact (Equiv.prodCongr graded finProdFinEquiv).trans finProdFinEquiv

theorem selectorLowGradedCopyRank_group {M cutoff shiftsL shiftsR : ℕ}
    (g : Fin cutoff) (k : Fin ((Fintype.card (LowRunSite M)).choose g.val))
    (l : Fin shiftsL) (r : Fin shiftsR) :
    let idx := (selectorLowGradedCopyRank M cutoff shiftsL shiftsR
      (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val
    selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val ≤ idx ∧
    idx < selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) (g.val+1) := by
  intro idx
  let n := Fintype.card (LowRunSite M)
  let W := shiftsL*shiftsR
  let offset := ∑ j ∈ Finset.range g.val, n.choose j
  let v := (finProdFinEquiv (l,r)).val
  have hv : v < W := (finProdFinEquiv (l,r)).isLt
  have hRank : idx = (offset+k.val)*W+v := by
    change v+W*(finSigmaFinEquiv ((selectorLowGradedChannel M cutoff).symm
      (selectorLowGradedChannel M cutoff ⟨g,k⟩))).val = (offset+k.val)*W+v
    rw [Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
    change v+W*((∑ j : Fin g.val, n.choose j.val)+k.val) = (offset+k.val)*W+v
    rw [Fin.sum_univ_eq_sum_range]
    dsimp [offset]
    ring
  rw [hRank,selectorLowChannelCardPrefix_succ]
  change offset*W ≤ (offset+k.val)*W+v ∧
    (offset+k.val)*W+v < offset*W+n.choose g.val*W
  rw [Nat.add_mul]
  constructor
  · omega
  · have hk : (k.val+1)*W ≤ n.choose g.val*W :=
      Nat.mul_le_mul_right W (Nat.succ_le_of_lt k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at hk
    omega

/-- Emit one constant block for each channel size. The count of channels
in the block is the binomial coefficient of the same subset visitor. -/
def selectorLowChannelCardinalityBody (pBinom pFill : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 6 (v 2)
    (.call pBinom [v 1,v 6,v 4] 7 ;;
      .set 8 (v 7 *' v 3) ;;
      .call pFill [v 0 +' v 5,v 8,v 6] 9 ;;
      .set 5 (v 5 +' v 8)) ;;
  .set 0 (k 0)

def selectorLowChannelCardinalityTime (sites shifts cutoff : ℕ) : ℕ :=
  cutoff*(30*(sites+1)^2+13*selectorLowChannelCardPrefix sites shifts cutoff+130)+25

set_option maxHeartbeats 2500000 in
theorem selectorLowChannelCardinality_meets {lim : Limits} {P : Program}
    {d entry pBinom pFill dst sites cutoff shifts pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hBinom : P[pBinom]? = some binomBody) (hFill : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ sites+1)
    (hOut : dst+selectorLowChannelCardPrefix sites shifts cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space)
    (_hShift : (shifts : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix sites shifts cutoff) pas (sites+2))
    (hPow : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,sites,cutoff,shifts,pas] μ (selectorLowChannelCardinalityTime sites shifts cutoff)
      (fun _ out =>
        (∀ k < cutoff, ∀ r < sites.choose k*shifts,
          out (dst+selectorLowChannelCardPrefix sites shifts k+r) = (k : ℤ)) ∧
        SameOutside2 μ out dst (selectorLowChannelCardPrefix sites shifts cutoff) pas (sites+2)) := by
  let pref := selectorLowChannelCardPrefix sites shifts
  change dst+pref cutoff ≤ lim.space at hOut
  change Apart dst (pref cutoff) pas (sites+2) at hApart
  let extra := 30*(sites+1)^2+13*pref cutoff+120
  let inv (k : ℕ) (σ : State) :=
    ∃ q words ret : ℤ, σ.loc = frame [dst,sites,cutoff,shifts,pas,pref k,k,q,words,ret] ∧
      (∀ j < k, ∀ r < sites.choose j*shifts, σ.mem (dst+pref j+r) = (j : ℤ)) ∧
      SameOutside2 μ σ.mem dst (pref cutoff) pas (sites+2)
  have hSpace := std.space_le
  have hConst := std.const_le
  have hCutWord : (cutoff : ℤ) ≤ lim.word := by omega
  have hPref (j : ℕ) (hj : j ≤ cutoff) : pref j ≤ pref cutoff :=
    selectorLowChannelCardPrefix_mono sites shifts hj
  apply Meets.of_body he
  unfold selectorLowChannelCardinalityBody selectorLowChannelCardinalityTime
  light_set (0 : ℤ)
  refine Ends.next (cutoff*(extra+10)+10) (Ends.for inv cutoff extra ?_ ?_ ?_ ?_ hCutWord ?_) ?_
  · refine ⟨0,0,0,?_,by simp,SameOutside2.refl⟩
    have h :
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0,0,0,0,0] =
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0] :=
      frame_append_zeros [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0] 4
    simpa [pref,selectorLowChannelCardPrefix,setLocal,← update_frame_setLocal] using
      (show Function.update
        (frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0]) 6 0 =
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0,0,0,0,0] from by
          rw [h]
          funext i
          by_cases hi : i = 6
          · subst i; rfl
          · simp [Function.update_of_ne hi])
  · intro k σ hk _ hInv
    rcases σ with ⟨loc,mem⟩
    obtain ⟨oldQ,oldWords,oldRet,hloc,hPrev,hMem⟩ := hInv
    change loc = frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,↑(pref k),↑k,oldQ,oldWords,oldRet] at hloc
    subst loc
    let count := sites.choose k*shifts
    have hStep : pref (k+1) = pref k+count := selectorLowChannelCardPrefix_succ sites shifts k
    have hEnd := hPref (k+1) (by omega)
    have hBound : dst+pref k+count ≤ lim.space := by omega
    have hWord : (count : ℤ) ≤ lim.word := by omega
    have hAddr : ((dst+pref k : ℕ) : ℤ) ≤ lim.word := by omega
    have hNextWord : (pref (k+1) : ℤ) ≤ lim.word := by omega
    have hCast : (count : ℤ) = (sites.choose k : ℤ)*(shifts : ℤ) := by simp [count]
    have hStepZ : (pref (k+1) : ℤ) = (pref k : ℤ)+(count : ℤ) := by exact_mod_cast hStep
    have hBinomRun : Meets lim P pBinom (d+1) [sites,k,pas] mem (30*(sites+1)^2)
        (fun ret out => ret = (sites.choose k : ℤ) ∧ SameOutside mem out pas (sites+2)) :=
      Meets.of_body hBinom (binom_spec (μ := mem) (L := sites) (m := k)
        (pas := pas) (d := d+1) std hPas (by omega) hPow)
    light_call hBinomRun with q bin hBin
    have hQ : q = (sites.choose k : ℤ) := hBin.1
    light_set (count : ℤ) using hQ,hCast
    have hFillRun := fill_meets (d := d+1) (μ := bin) (x := (k : ℤ)) hFill hSpace hBound
    have hCost : fillTime count ≤ 13*pref cutoff+6 := by simp [fillTime]; omega
    light_call hFillRun using hCost,Nat.cast_add with ret out hFillOut
    light_set (pref (k+1) : ℤ) using hStepZ
    refine ⟨by simp [setLocal,frame],q,count,ret,?_ ,?_ ,?_⟩
    · simp [setLocal,update_frame_setLocal]
    · intro j hj r hr
      by_cases heq : j = k
      · subst j
        have h := hFillOut.1.get (i := r) (by simpa using hr)
        simpa using h
      · have hj' : j < k := by omega
        have hPrevEnd := hPref k (by omega)
        have hPrior := (selectorLowChannelCardPrefix_mono sites shifts (show j+1 ≤ k by omega))
        change pref (j+1) ≤ pref k at hPrior
        rw [show pref (j+1) = pref j+sites.choose j*shifts from
          selectorLowChannelCardPrefix_succ sites shifts j] at hPrior
        have hDstOutside : Outside (dst+pref k) count (dst+pref j+r) := by
          unfold Outside
          omega
        have hPasOutside : Outside pas (sites+2) (dst+pref j+r) := by
          unfold Outside Apart at *
          omega
        exact (hFillOut.2 _ hDstOutside).trans ((hBin.2 _ hPasOutside).trans (hPrev j hj' r hr))
    · intro z ⟨hz,hPasZ⟩
      have hOutZ : Outside (dst+pref k) count z := by unfold Outside at *; omega
      exact (hFillOut.2 z hOutZ).trans ((hBin.2 z hPasZ).trans (hMem z ⟨hz,hPasZ⟩))
  · rintro ⟨loc,mem⟩ _ ⟨q,words,ret,hLoc,hData,hFrame⟩
    change loc = frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,↑(pref cutoff),↑cutoff,q,words,ret] at hLoc
    subst loc
    refine Ends.setTo 0 ?_ (by light_side) (by dsimp only [extra,pref]; light_time)
    exact ⟨hData,hFrame⟩
  · intro k σ hk _ hInv
    obtain ⟨q,words,ret,hLoc,hData,hFrame⟩ := hInv
    light_side [hLoc]
  · light_time
  · dsimp only [extra,pref]
    light_time

/-- Convert the emitted size groups into precisely the copy-ranked
channel-cardinality contract consumed by the native length batch. -/
theorem selectorLowGradedCopyCards {M cutoff shiftsL shiftsR dst : ℕ} (mem : ℕ → ℤ)
    (hRows : ∀ k < cutoff, ∀ r < (Fintype.card (LowRunSite M)).choose k*(shiftsL*shiftsR),
      mem (dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) k+r) = (k : ℤ)) :
    ∀ c, mem (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ) := by
  intro c
  let rank := selectorLowGradedCopyRank M cutoff shiftsL shiftsR
  let channel := (rank.symm c).1
  let l := (rank.symm c).2.1
  let r := (rank.symm c).2.2
  obtain ⟨⟨g,k⟩,hChannel⟩ := (selectorLowGradedChannel M cutoff).surjective channel
  have hIndex := rank.apply_symm_apply c
  change rank (channel,l,r) = c at hIndex
  rw [← hChannel] at hIndex
  have hGroup := selectorLowGradedCopyRank_group (M := M) g k l r
  change selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val ≤
      (rank (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val ∧ _ at hGroup
  rw [hIndex,selectorLowChannelCardPrefix_succ] at hGroup
  let base := selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val
  let off := c.val-base
  have hOff : off < (Fintype.card (LowRunSite M)).choose g.val*(shiftsL*shiftsR) := by
    change base ≤ c.val ∧ c.val < base+(Fintype.card (LowRunSite M)).choose g.val*(shiftsL*shiftsR) at hGroup
    dsimp only [off]
    omega
  have hAddr : base+off = c.val := Nat.add_sub_of_le hGroup.1
  have hValue := hRows g.val g.isLt off hOff
  rw [Nat.add_assoc] at hValue
  change mem (dst+(base+off)) = (g.val : ℤ) at hValue
  rw [hAddr] at hValue
  change mem (dst+c.val) = (channel.val.card : ℤ)
  rw [← hChannel,selectorLowGradedChannel_card]
  exact hValue

/-- The native cardinality writer authenticates every word at the exact
copy ordinal shared by the graded finite channel catalog. -/
theorem selectorLowGradedCopyCardinality_meets {lim : Limits} {P : Program}
    {d entry pBinom pFill dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hBinom : P[pBinom]? = some binomBody) (hFill : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1)
    (hOut : dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff ≤ lim.space)
    (hPas : pas+(Fintype.card (LowRunSite M)+2) ≤ lim.space)
    (hShift : ((shiftsL*shiftsR : ℕ) : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      pas (Fintype.card (LowRunSite M)+2))
    (hPow : ((2^Fintype.card (LowRunSite M) : ℕ) : ℤ) ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    Meets lim P entry d [dst,sites,cutoff,translations,pas] μ
      (selectorLowChannelCardinalityTime sites translations cutoff) (fun _ out =>
        (∀ c : Fin copies,
          out (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
        SameOutside2 μ out dst copies pas (sites+2)) := by
  intro sites translations copies
  exact (selectorLowChannelCardinality_meets he hBinom hFill std hDepth hCut hOut hPas hShift hApart hPow).mono
    le_rfl (fun _ out h => ⟨selectorLowGradedCopyCards out h.1,h.2⟩)

end APSPResearch

end

/-! ### merged from `OracleLightSelectorLowReadoutTablesInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Sec2 Light.Sec2.Binom

private theorem lowBinomFirstLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    {base levels size : ℤ}
    (h : Exec lim P d (.while (v Place <' v Levels +' k 1) (
      .store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1))) a b t)
    (hBase : a.loc Addr = base) (hLevels : a.loc Levels = levels)
    (hSize : a.loc Size = size) (hPos : 0 ≤ a.loc Place)
    (hPrefix : oracleLightDenseSpan ready base (a.loc Place)) :
    ∃ live, OracleNativeInitializedExec lim P d (.while (v Place <' v Levels +' k 1) (
      .store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1))) a b t ready live ∧
      oracleLightDenseSpan live base (levels+1) ∧ b.loc Addr = base ∧ b.loc Levels = levels ∧ b.loc Size = size := by
  generalize hCode : Stmt.while (v Place <' v Levels +' k 1)
    (.store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1)) = s at h
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    have hEnd : levels+1 ≤ before.loc Place := by simpa [Cond.Holds,Expr.val,Op.eval,hLevels] using hf
    exact ⟨ready,.whileFalse hs hf (by trivial),fun i hi hi' => hPrefix i hi (by omega),hBase,hLevels,hSize⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    cases hStep with | seq hStore hInc =>
    cases hStore with | store hAddr hZero hFits =>
    cases hInc with | set hSafe =>
    have hCell : (v Addr +' v Place).val before = base+before.loc Place := by
      simp [Expr.val,Op.eval,hBase]
    obtain ⟨live,hTrace,hSpan,hAddr',hLevels',hSize'⟩ := ih
      (ready := insert ((v Addr +' v Place).val before) ready)
      (by simpa [Function.update_of_ne] using hBase) (by simpa [Function.update_of_ne] using hLevels)
      (by simpa [Function.update_of_ne] using hSize) (by simp [Expr.val,Op.eval]; omega) (by
        intro i hi he
        change i < _ at he
        simp [Expr.val,Op.eval,Function.update_self] at he
        by_cases hEq : i = before.loc Place
        · exact Set.mem_insert_iff.mpr (Or.inl (by simpa only [hEq] using hCell.symm))
        · exact Set.mem_insert_of_mem _ (hPrefix i hi (by omega))) rfl
    exact ⟨live,.whileTrue hs ht (by trivial) (.seq (.store hAddr hZero hFits
      (by constructor <;> trivial) trivial) (.set hSafe (by trivial))) hTrace,hSpan,hAddr',hLevels',hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem lowBinomFirst_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d binomFirst a b t) :
    ∃ live, OracleNativeInitializedExec lim P d binomFirst a b t ready live ∧
      oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1) ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  unfold binomFirst at h ⊢
  cases h with | seq hStore hRest =>
  cases hStore with | store hAddr hOne hFits =>
  cases hRest with | seq hIndex hLoop =>
  cases hIndex with | set hStart =>
  obtain ⟨live,hTrack,hSpan,hBase,hLevels,hSize⟩ := lowBinomFirstLoop_initialized
    (ready := insert (a.loc Addr) ready) (base := a.loc Addr) (levels := a.loc Levels)
    (size := a.loc Size) hLoop (by simp) (by simp) (by simp)
    (by simp [Expr.val]) (by
      intro i hi hEnd
      simp [Expr.val] at hEnd
      have hZero : i = 0 := by omega
      subst i
      simp)
  exact ⟨live,.seq (.store hAddr hOne hFits trivial trivial)
    (.seq (.set hStart trivial) hTrack),hSpan,hBase,hLevels,hSize⟩

private theorem lowBinomInner_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {live : Set ℤ}
    (h : Exec lim P d binomInner a b t)
    (hPlace : a.loc Place ≤ a.loc Levels)
    (hSpan : oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1)) :
    OracleNativeInitializedExec lim P d binomInner a b t live live ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  unfold binomInner at h ⊢
  generalize hCode : Stmt.while (k 0 <' v Place) binomPlace = s at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl,rfl,rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hPos : 0 < before.loc Place := by simpa [Cond.Holds,Expr.val] using ht
    have hHere := hSpan (before.loc Place) (by omega) (by omega)
    have hPrev := hSpan (before.loc Place-1) (by omega) (by omega)
    unfold binomPlace at hStep
    cases hStep with | seq hStore hSet =>
    cases hStore with | store hAddr hVal hFits =>
    cases hSet with | set hSafe =>
    obtain ⟨hTrack,hBase',hLevels',hSize'⟩ := ih (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hSpan) rfl
    have hStore' := OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hVal hFits
      (by constructor <;> trivial) (by
        refine ⟨⟨by trivial,?_⟩,⟨by constructor <;> trivial,?_⟩⟩
        · simpa [Expr.val,Op.eval] using hHere
        · simpa [Expr.val,Op.eval,Int.add_sub_assoc] using hPrev)
    rw [Set.insert_eq_of_mem (by simpa [Expr.val,Op.eval] using hHere)] at hStore'
    exact ⟨.whileTrue hs ht (by trivial) (.seq hStore' (.set hSafe (by trivial))) hTrack,
      by simpa [Function.update_of_ne] using hBase',by simpa [Function.update_of_ne] using hLevels',
      by simpa [Function.update_of_ne] using hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem lowBinomRows_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {live : Set ℤ}
    (h : Exec lim P d (.while (v Row <' v Levels) binomRow) a b t)
    (hSpan : oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1)) :
    OracleNativeInitializedExec lim P d (.while (v Row <' v Levels) binomRow) a b t live live ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  generalize hCode : Stmt.while (v Row <' v Levels) binomRow = s at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl,rfl,rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    unfold binomRow at hStep
    cases hStep with | seq hPlace hRest =>
    cases hRest with | seq hInner hInc =>
    cases hPlace with | set hPlace =>
    obtain ⟨hTrack,hBase,hLevels,hSize⟩ := lowBinomInner_initialized hInner
      (by simp [Expr.val]) (by simpa using hSpan)
    cases hInc with | set hSafe =>
    obtain ⟨hTrack',hBase',hLevels',hSize'⟩ := ih
      (by simpa [hBase,hLevels] using hSpan) rfl
    exact ⟨.whileTrue hs ht (by trivial) (.seq (.set hPlace trivial)
      (.seq hTrack (.set hSafe (by trivial)))) hTrack',
      by simpa [hBase] using hBase',by simpa [hLevels] using hLevels',by simpa [hSize] using hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The imported Pascal routine initializes row zero before reading the
triangle in place. This proof supplies the native memory trace used by
the channel-card and residual-weight producers. -/
theorem oracleLightBinom_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d binomBody a b t)
    (hS : 0 ≤ a.loc Size) (hSL : a.loc Size ≤ a.loc Levels) :
    ∃ live, OracleNativeInitializedExec lim P d binomBody a b t ready live ∧
      oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1) := by
  unfold binomBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hRest with | seq hRows hReturn =>
  obtain ⟨live,hTrackF,hSpan,hBase,hLevels,hSize⟩ := lowBinomFirst_initialized (ready := ready) hFirst
  obtain ⟨hTrackR,hBase',hLevels',hSize'⟩ := lowBinomRows_initialized hRows
    (by simpa [hBase,hLevels] using hSpan)
  cases hReturn with | set hSafe =>
  refine ⟨live,.seq hTrackF (.seq hTrackR (.set hSafe ⟨by trivial,?_⟩)),hSpan⟩
  simpa [Expr.val,Op.eval,hBase',hSize',hBase,hSize] using hSpan (a.loc Size) hS (by omega)

private def lowResidualWeightsWork (pBinom : ℕ) : Stmt :=
  .call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
  .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
  .set 4 (k 0 -' v 4)

private theorem lowResidualWeightsLoop_initialized
    {lim : Limits} {P : Program} {d t pBinom : ℕ} {a b : State} {ready : Set ℤ}
    {base sites cutoff : ℤ}
    (hb : P[pBinom]? = some binomBody)
    (h : Exec lim P d (oracleLightDenseCountedLoop 5 2 (lowResidualWeightsWork pBinom)) a b t)
    (hBase : a.loc 0 = base) (hSites : a.loc 1 = sites) (hCut : a.loc 2 = cutoff)
    (hLegal : cutoff ≤ sites) (hPos : 0 ≤ a.loc 5) (hMax : a.loc 5 ≤ cutoff)
    (hSuffix : oracleLightDenseSpan ready (base+(cutoff-a.loc 5)) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightDenseCountedLoop 5 2 (lowResidualWeightsWork pBinom)) a b t ready final ∧
      oracleLightDenseSpan final base cutoff := by
  unfold oracleLightDenseCountedLoop at h ⊢
  generalize hCode : Stmt.while (v 5 <' v 2)
    (lowResidualWeightsWork pBinom ;; .set 5 (v 5 +' k 1)) = s at h
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    have hDone : before.loc 5 = cutoff := by
      have hEnd : cutoff ≤ before.loc 5 := by simpa [Cond.Holds,Expr.val,hCut] using hf
      omega
    exact ⟨ready,.whileFalse hs hf (by trivial),by simpa [hDone] using hSuffix⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hBound : before.loc 5 < cutoff := by simpa [Cond.Holds,Expr.val,hCut] using ht
    cases hStep with | seq hWork hInc =>
    unfold lowResidualWeightsWork at hWork
    cases hWork with | seq hCall hRest =>
    cases hRest with | seq hStore hSign =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hb,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨live,hTrace,_⟩ := oracleLightBinom_initialized (ready := ready) hRun
      (by simpa [frame,Expr.val] using hPos)
      (by simp [frame,Expr.val,Op.eval,hSites,hCut]; omega)
    cases hStore with | store hAddr hVal hFit =>
    cases hSign with | set hSign =>
    cases hInc with | set hInc =>
    let addr := base+(cutoff-1-before.loc 5)
    have hAddrVal : addr = (v 0 +' (v 2 -' k 1 -' v 5)).val before := by
      simp [addr,Expr.val,Op.eval,hBase,hCut]
    obtain ⟨final,hTrack,hSpan⟩ := ih (ready := insert addr live)
      (by simpa using hBase) (by simpa using hSites) (by simpa using hCut)
      (by simp [Expr.val,Op.eval]; omega) (by simp [Expr.val,Op.eval]; omega) (by
        intro i hi hI
        simp [Expr.val,Op.eval] at hI ⊢
        by_cases hZ : i = 0
        · exact Set.mem_insert_iff.mpr (Or.inl (by dsimp [addr]; omega))
        · have hCell := hTrace.keeps (hSuffix (i-1) (by omega) (by omega))
          apply Set.mem_insert_of_mem
          convert hCell using 1
          omega) rfl
    refine ⟨final,.whileTrue hs ht (by trivial) (.seq (.seq (.call hSafe ?_ hb hDepth hTrace)
      (.seq (.store hAddr hVal hFit (by repeat' constructor) (by trivial))
        (.set hSign (by trivial)))) (.set hInc (by trivial))) ?_,hSpan⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · rw [hAddrVal] at hTrack
      simpa [Expr.val,Op.eval] using hTrack
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track the actual alternating residual-weight producer. The native
Pascal subroutine initializes its own workspace on each call. -/
theorem oracleLightSelectorLowResidualWeights_initialized
    {lim : Limits} {P : Program} {d t pBinom : ℕ} {a b : State} {ready : Set ℤ}
    (hb : P[pBinom]? = some binomBody)
    (h : Exec lim P d (selectorLowResidualWeightsBody pBinom) a b t)
    (hCutoff : 0 ≤ a.loc 2 ∧ a.loc 2 ≤ a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowResidualWeightsBody pBinom)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 2) := by
  unfold selectorLowResidualWeightsBody at h ⊢
  cases h with | seq hSign hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hSign with | set hSign =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack,hSpan⟩ := lowResidualWeightsLoop_initialized (ready := ready) hb hLoop
    (show _ = a.loc 0 by simp) (show _ = a.loc 1 by simp) (show _ = a.loc 2 by simp)
    hCutoff.2 (by simp [Expr.val]) (by simpa [Expr.val] using hCutoff.1) (by
      intro i hi hI
      simp [Expr.val] at hI
      omega)
  exact ⟨final,.seq (.set hSign (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hTrack) (.set hReturn (by trivial))),hSpan⟩

/-- The initialized trace returns the exact residual weights and its
two-region frame permits reusing the restored coefficient bank. -/
theorem oracleLightSelectorLowResidualWeights_ends
    {lim : Limits} {P : Program}
    {d entry pBinom weights sites cutoff pas : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody) (std : Std lim) (hDepth : d < lim.depth)
    (hCut : cutoff ≤ sites) (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space) (hSep : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    ∃ out t final, t ≤ selectorLowResidualWeightsTime sites cutoff ∧
      OracleNativeInitializedExec lim P d (selectorLowResidualWeightsBody pBinom)
        ⟨frame [weights,sites,cutoff,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final weights cutoff ∧
      (∀ j < cutoff, out.mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
      SameOutside2 μ out.mem weights cutoff pas (sites+2) := by
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := selectorLowResidualWeights_meets he hb std hDepth
    hCut hWeights hPas hSep hWord (μ := μ)
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightSelectorLowResidualWeights_initialized
    (ready := ready) hb hExec (by simp [frame,hCut])
  exact ⟨out,t,final,hTime,hTrack,by simpa [frame] using hSpan,hPost⟩

private def lowChannelCardWork (pBinom pFill : ℕ) : Stmt :=
  .call pBinom [v 1,v 6,v 4] 7 ;;
  .set 8 (v 7 *' v 3) ;;
  .call pFill [v 0 +' v 5,v 8,v 6] 9 ;;
  .set 5 (v 5 +' v 8)

private theorem lowChannelCardLoop_initialized
    {lim : Limits} {P : Program} {d t pBinom pFill sites shifts cutoff pas : ℕ}
    {a b : State} {ready : Set ℤ} {base : ℤ}
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hPas : pas+(sites+2) ≤ lim.space) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCut : cutoff ≤ sites+1)
    (h : Exec lim P d (oracleLightDenseCountedLoop 6 2 (lowChannelCardWork pBinom pFill)) a b t)
    (hBase : a.loc 0 = base) (hSites : a.loc 1 = sites) (hCutoff : a.loc 2 = cutoff)
    (hShifts : a.loc 3 = shifts) (hPasLoc : a.loc 4 = pas)
    (i : ℕ) (hI : a.loc 6 = i) (hi : i ≤ cutoff)
    (hOffset : a.loc 5 = selectorLowChannelCardPrefix sites shifts i)
    (hPrefix : oracleLightDenseSpan ready base (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightDenseCountedLoop 6 2 (lowChannelCardWork pBinom pFill)) a b t ready final ∧
      oracleLightDenseSpan final base (selectorLowChannelCardPrefix sites shifts cutoff) := by
  unfold oracleLightDenseCountedLoop at h ⊢
  generalize hCode : Stmt.while (v 6 <' v 2)
    (lowChannelCardWork pBinom pFill ;; .set 6 (v 6 +' k 1)) = s at h
  induction h generalizing i ready with
  | @whileFalse dep before c body hs hn =>
    cases hCode
    have hDone : i = cutoff := by
      have hEnd : (cutoff : ℤ) ≤ i := by simpa [Cond.Holds,Expr.val,hI,hCutoff] using hn
      omega
    exact ⟨ready,.whileFalse hs hn (by trivial),by simpa [hOffset,hDone] using hPrefix⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hBound : i < cutoff := by
      have ht' : (i : ℤ) < cutoff := by simpa [Cond.Holds,Expr.val,hI,hCutoff] using ht
      exact_mod_cast ht'
    have hiSites : i ≤ sites := by omega
    cases hStep with | seq hWork hInc =>
    unfold lowChannelCardWork at hWork
    cases hWork with | seq hCall hRest =>
    cases hRest with | seq hLen hRest =>
    cases hRest with | seq hFill hAdd =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hb,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨binomOut,binomFuel,hSpec,_,hPost⟩ := binom_spec
      (μ := before.mem) (L := sites) (m := i) (pas := pas) (d := dep+1) std hPas hiSites hWord
    have hEq := oracleNativeExec_unique hRun
      (by simpa [Expr.val,hSites,hI,hPasLoc] using hSpec)
    rcases hEq with ⟨rfl,_⟩
    have hVal := hPost.1
    obtain ⟨live,hBinom,_⟩ := oracleLightBinom_initialized (ready := ready) hRun
      (by simp [frame,Expr.val,hI])
      (by simpa [frame,Expr.val,hI,hSites] using (show (i : ℤ) ≤ sites by exact_mod_cast hiSites))
    cases hLen with | set hLen =>
    cases hFill with | call hFillSafe hFillGet hFillDepth hFillRun =>
    rw [hf,Option.some.injEq] at hFillGet
    cases hFillGet
    obtain ⟨readied,hFillTrack,hFillSpan⟩ := oracleLightFill_initialized (r := live) hFillRun
    have hFillSpan' : oracleLightDenseSpan readied (base+before.loc 5) (sites.choose i*shifts : ℕ) := by
      simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,hBase,hShifts,hVal,Nat.cast_mul] using hFillSpan
    cases hAdd with | set hAdd =>
    cases hInc with | set hInc =>
    have hProg : (selectorLowChannelCardPrefix sites shifts (i+1) : ℤ) =
        before.loc 5+(sites.choose i*shifts : ℕ) := by
      rw [selectorLowChannelCardPrefix_succ,Nat.cast_add,hOffset]
    obtain ⟨final,hTrack,hSpan⟩ := ih (ready := readied)
      (by simpa using hBase) (by simpa using hSites) (by simpa using hCutoff)
      (by simpa using hShifts) (by simpa using hPasLoc) (i+1)
      (by simp [Expr.val,Op.eval,hI]) (by omega)
      (by simpa [Expr.val,Op.eval,hShifts,hVal,Nat.cast_mul] using hProg.symm) (by
        intro z hz hEnd
        simp [Expr.val,Op.eval,hShifts,hVal] at hEnd
        by_cases hp : z < before.loc 5
        · exact hFillTrack.keeps (hBinom.keeps (hPrefix z hz hp))
        · have hCell := hFillSpan' (z-before.loc 5) (by omega) (by push_cast; omega)
          convert hCell using 1
          omega) rfl
    refine ⟨final,.whileTrue hs ht (by trivial) (.seq (.seq (.call hSafe ?_ hb hDepth hBinom)
      (.seq (.set hLen (by trivial)) (.seq (.call hFillSafe ?_ hf hFillDepth hFillTrack)
        (.set hAdd (by trivial))))) (.set hInc (by trivial))) hTrack,hSpan⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track the shared channel-card table, written in the graded channel
order with every translation pair of a channel adjacent. -/
theorem oracleLightSelectorLowChannelCardinality_initialized
    {lim : Limits} {P : Program} {d t pBinom pFill dst sites shifts cutoff pas : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hPas : pas+(sites+2) ≤ lim.space)
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) (hCut : cutoff ≤ sites+1)
    (h : Exec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
      ⟨frame [dst,sites,cutoff,shifts,pas],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
      ⟨frame [dst,sites,cutoff,shifts,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (selectorLowChannelCardPrefix sites shifts cutoff) := by
  unfold selectorLowChannelCardinalityBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack,hSpan⟩ := lowChannelCardLoop_initialized (ready := ready) (shifts := shifts) (cutoff := cutoff) hb hf std hPas hWord hCut hLoop
    (base := dst) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) 0 (by simp [Expr.val]) (by omega)
    (by simp [Expr.val,selectorLowChannelCardPrefix])
    (by intro i hi hI; simp [Expr.val] at hI; omega)
  exact ⟨final,.seq (.set hZero (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hTrack) (.set hReturn (by trivial))),hSpan⟩

/-- The shared graded card table supplies the exact scalar batch card
at every physical copy ordinal, with an initialized native trace. -/
theorem oracleLightSelectorLowGradedCopyCardinality_ends
    {lim : Limits} {P : Program}
    {d entry pBinom pFill dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    dst+copies ≤ lim.space → pas+(sites+2) ≤ lim.space →
    (translations : ℤ) ≤ lim.word → Apart dst copies pas (sites+2) →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations cutoff ∧
      OracleNativeInitializedExec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
        ⟨frame [dst,sites,cutoff,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst copies ∧
      (∀ c : Fin copies, out.mem (dst+c.val) =
        (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
      SameOutside2 μ out.mem dst copies pas (sites+2) := by
  intro sites translations copies hOut hPas hShift hApart hWord
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ :=
    selectorLowGradedCopyCardinality_meets (μ := μ) (M := M) (shiftsL := shiftsL) (shiftsR := shiftsR)
      he hb hf std hDepth hCut hOut hPas hShift hApart hWord
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightSelectorLowChannelCardinality_initialized
    (ready := ready) hb hf std hPas hWord hCut hExec
  exact ⟨out,t,final,hTime,hTrack,hSpan,hPost⟩

/-- Build both readout tables once, reusing the same Pascal workspace.
Arguments are the card and weight bases, sites, cutoff, translation-pair
count, and Pascal base. -/
def oracleLightSelectorLowReadoutTablesBody (pCards pWeights : ℕ) : Stmt :=
  .call pCards [v 0,v 2,v 3,v 4,v 5] 6 ;;
  .call pWeights [v 1,v 2,v 3,v 5] 0

theorem oracleLightSelectorLowReadoutTables_ends
    {lim : Limits} {P : Program}
    {d pCards pWeights pBinom pFill sizes weights M cutoff shiftsL shiftsR pas : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hc : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hw : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d+1 < lim.depth) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    cutoff ≤ sites → sizes+copies ≤ lim.space → weights+cutoff ≤ lim.space →
    pas+(sites+2) ≤ lim.space → (translations : ℤ) ≤ lim.word →
    Apart sizes copies pas (sites+2) → Apart weights cutoff pas (sites+2) →
    Apart sizes copies weights cutoff → ((2^sites : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations cutoff +
        selectorLowResidualWeightsTime sites cutoff + 13 ∧
      OracleNativeInitializedExec lim P d (oracleLightSelectorLowReadoutTablesBody pCards pWeights)
        ⟨frame [sizes,weights,sites,cutoff,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final sizes copies ∧ oracleLightDenseSpan final weights cutoff ∧
      (∀ c : Fin copies, out.mem (sizes+c.val) =
        (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
      (∀ j < cutoff, out.mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
      (∀ j, Outside sizes copies j → Outside weights cutoff j → Outside pas (sites+2) j →
        out.mem j = μ j) := by
  intro sites translations copies hCut hSizes hWeights hPas hShift hCP hWP hCW hPow
  obtain ⟨cardOut,tC,live,hTimeC,hTrackC,hSpanC,hValC,hFrameC⟩ :=
    oracleLightSelectorLowGradedCopyCardinality_ends (ready := ready) (μ := μ) (M := M)
      (shiftsL := shiftsL) (shiftsR := shiftsR) hc hb hf std (by omega : d+1 < lim.depth)
      (by omega : cutoff ≤ Fintype.card (LowRunSite M)+1) hSizes hPas hShift hCP hPow
  obtain ⟨weightOut,tW,final,hTimeW,hTrackW,hSpanW,hValW,hFrameW⟩ :=
    oracleLightSelectorLowResidualWeights_ends (μ := cardOut.mem) (ready := live)
      hw hb std (by omega : d+1 < lim.depth) hCut hWeights hPas hWP hPow
  let start : State := ⟨frame [sizes,weights,sites,cutoff,translations,pas],μ⟩
  let center : State := ⟨Function.update start.loc 6 (cardOut.loc 0),cardOut.mem⟩
  let out : State := ⟨Function.update center.loc 0 (weightOut.loc 0),weightOut.mem⟩
  have hSpace := std.space_le
  have hSites : (sites : ℤ) ≤ lim.word := by omega
  have hCutoff : (cutoff : ℤ) ≤ lim.word := by omega
  have hSizesWord : (sizes : ℤ) ≤ lim.word := by omega
  have hWeightsWord : (weights : ℤ) ≤ lim.word := by omega
  have hPasWord : (pas : ℤ) ≤ lim.word := by omega
  have hFirst : OracleNativeInitializedExec lim P d (.call pCards [v 0,v 2,v 3,v 4,v 5] 6)
      start center (7+tC) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hc
    · omega
    · simpa [start,frame,Expr.val,sites,translations] using hTrackC
  have hSecond : OracleNativeInitializedExec lim P d (.call pWeights [v 1,v 2,v 3,v 5] 0)
      center out (6+tW) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hw
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackW
  change tC ≤ selectorLowChannelCardinalityTime sites translations cutoff at hTimeC
  refine ⟨out,(7+tC)+(6+tW),final,by omega,.seq hFirst hSecond,
    fun i hi hEnd => hTrackW.keeps (hSpanC i hi hEnd),hSpanW,?_,hValW,?_⟩
  · intro c
    have hC := c.isLt
    exact (hFrameW (sizes+c.val) ⟨by unfold Apart at hCW; unfold Outside; omega,
      by unfold Apart at hCP; unfold Outside; omega⟩).trans (hValC c)
  · intro j hSize hWeight hScratch
    exact (hFrameW _ ⟨hWeight,hScratch⟩).trans (hFrameC _ ⟨hSize,hScratch⟩)

end APSPResearch

end

/-! ### merged from `OracleLightFullFoldLowPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial

/-- Run the shared graded-card and residual-weight producer once, then
build endpoint records and contract the restored full-fold bank. -/
def oracleLightFullFoldLowReadoutBody (pTables pPrepare : ℕ) : Stmt :=
  .call pTables [v 5,v 6,v 8,v 4,v 9,v 10] 11 ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

set_option maxHeartbeats 1200000 in
theorem oracleLightFullFoldLowReadout_ends
    {lim : Limits} {P : Program}
    {d pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pReadout pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR src table sizes weights pas dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hM : 0 < M)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B W : ℤ)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+6 < lim.depth)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
    let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    src+bankLen ≤ lim.space → dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    sizes+copies ≤ lim.space → weights+width ≤ lim.space → pas+(sites+2) ≤ lim.space →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart sizes copies weights width → Apart sizes copies pas (sites+2) →
    Apart weights width pas (sites+2) →
    Apart src bankLen sizes copies → Apart src bankLen weights width →
    Apart src bankLen pas (sites+2) → Apart src bankLen table (12*endpoints) →
    Apart table (12*endpoints) sizes copies → Apart table (12*endpoints) weights width →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src bankLen →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src bankLen →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ (e : Fin endpoints), ∀ j < copies, ∀ i < width-card j,
      let rows := src+e.val*chunk
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧
      |lowRunResidualWeight sites (card j+i) width| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations width +
        selectorLowResidualWeightsTime sites width+prepTime+31 ∧
      OracleNativeInitializedExec lim P d (oracleLightFullFoldLowReadoutBody pTables pPrepare)
        ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst,sites,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints ∧
      (∀ e : Fin endpoints, out.mem (dst+e.val) = value e) ∧
      (∀ i < bankLen, out.mem (src+i) = μ (src+i)) ∧
      ∀ z, Outside dst endpoints z → Outside table (12*endpoints) z → Outside sizes copies z →
        Outside weights width z → Outside pas (sites+2) z → out.mem z = μ z := by
  intro sites width translations copies chunk bankLen rank card value prepTime hSrc hDst hTable
    hSizes hWeight hPas hPow hShift hChunk hTwice hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT
    hDB hDC hDW hBankLive hValue hBank hRead hDotWord hCopyWord hBatchWord
  have hWidth : width ≤ sites := by
    simpa [sites,LowRunSite,Fintype.card_sum,two_mul] using (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hWidthPos : 0 < width := (selectorLowFullFoldCutoff_legal hM).1
  have hSpace := std.space_le
  have hSrc' : src+chunk*endpoints ≤ lim.space := by simpa [bankLen,Nat.mul_comm] using hSrc
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  have hLength : copies*endpoints ≤ lim.space := by
    have hLe : copies ≤ chunk := by
      dsimp [chunk]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_comm copies endpoints]
    exact (Nat.mul_le_mul_left endpoints hLe).trans (by simpa [bankLen,Nat.mul_comm] using
      (Nat.le_trans (Nat.le_add_left bankLen src) hSrc))
  have hArgs : ∀ x ∈ [copies,src,chunk,width,sizes,weights,dst,1], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hRankCard (c : Fin copies) : card c.val = (rank.symm c).1.val.card := by
    simp [card,c.isLt]
  obtain ⟨mid,tT,live,hTimeT,hTrackT,hLiveC,hLiveW,hValC,hValW,hFrameT⟩ :=
    oracleLightSelectorLowReadoutTables_ends (μ := μ) (ready := ready) (d := d+1)
      (M := M) (shiftsL := shiftsL) (shiftsR := shiftsR) hCards hWeights hBinom hFill std
      (by omega) hWidth hSizes hWeight hPas hShift hCP hWP hCW hPow
  have hCardM (i : ℕ) (hi : i < copies) : mid.mem (sizes+i) = (card i : ℤ) := by
    simpa only [hRankCard ⟨i,hi⟩] using hValC ⟨i,hi⟩
  have hBankM (i : ℕ) (hi : i < bankLen) : mid.mem (src+i) = μ (src+i) := by
    apply hFrameT (src+i)
    · change Outside sizes copies (src+i)
      unfold Apart at hBC; unfold Outside; omega
    · unfold Apart at hBW'; unfold Outside; omega
    · change Outside pas (sites+2) (src+i)
      unfold Apart at hBP; unfold Outside; omega
  have hPrep : Meets lim P pPrepare (d+1) [endpoints,table,copies,src,width,sizes,weights,dst] mid.mem
      prepTime (fun _ mem => (∀ e : Fin endpoints, mem (dst+e.val) = value e) ∧
        (∀ i < bankLen, mem (src+i) = μ (src+i)) ∧
        ∀ z, Outside dst endpoints z → Outside table (12*endpoints) z → Outside sizes copies z →
          Outside weights width z → Outside pas (sites+2) z → mem z = μ z) := by
    apply oracleLightFullFoldScalarReadoutPrepare_meets hp hRecords hRow (by omega) hTable hSpace
      hTwo hTwice hLength hSrc' hArgs
    intro mem hRec hFrameR
    have hCard' (i : ℕ) (hi : i < copies) : mem (sizes+i) = (card i : ℤ) :=
      (hFrameR _ (by unfold Apart at hTC; unfold Outside; omega)).trans (hCardM i hi)
    have hWeight' (i : ℕ) (hi : i < width) : mem (weights+i) = lowRunResidualWeight sites i width :=
      (hFrameR _ (by unfold Apart at hTW; unfold Outside; omega)).trans (hValW i hi)
    have hBank' (i : ℕ) (hi : i < bankLen) : mem (src+i) = μ (src+i) :=
      (hFrameR _ (by unfold Apart at hBT; unfold Outside; omega)).trans (hBankM i hi)
    have hKeep (e : Fin endpoints) (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j)
        (side : Bool) :
        mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j side+i) =
          μ (selectorLowScalarMatchedRow (src+e.val*chunk) width j side+i) := by
      have hE : e.val*chunk+chunk ≤ bankLen := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt e.isLt)
      have hUpper := Nat.mul_le_mul_right width (show 2*j+2 ≤ 2*copies by omega)
      rw [Nat.add_mul] at hUpper
      have hCh : 2*copies*width = chunk := by dsimp [chunk]; ring
      have hI : i < width := lt_of_lt_of_le hi (Nat.sub_le ..)
      have hShifted : e.val*chunk + (2*j*width+(if side then width else 0)+i) < bankLen := by
        cases side <;> simp <;> omega
      simpa [selectorLowScalarMatchedRow,Nat.add_assoc] using hBank' _ hShifted
    have hReadout := oracleLightFullFoldScalarReadout_meets (μ := mem) hM rank factors card B W
      he hl hr hb hc hd (by omega : (d+2)+4 < lim.depth) hSpace hB hW hBW hWW
      hDst hTable hSrc hSizes hWeight hCopies hDT hDB hDC hDW hValue hRec hRankCard hCard' hWeight'
      (fun e c side i hi => (hBank' _ (by
        simpa [bankLen,chunk,Nat.mul_one,Nat.mul_assoc] using
          (selectorLowGlobalSourceRank endpoints copies width 1 (e,c,if side then 1 else 0,i,0)).isLt)).trans
          (hBank e c side i hi))
      (fun e j hj i hi => by
        change
          |mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j false+i)| ≤ B ∧
          |mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j true+i)| ≤ B ∧
          |mem (weights+card j+i)| ≤ W
        rw [hKeep e j hj i hi false,hKeep e j hj i hi true,Nat.add_assoc weights (card j) i,hWeight' (card j+i) (by omega)]
        exact hRead e j hj i hi)
      hDotWord hCopyWord hBatchWord
    refine hReadout.mono le_rfl ?_
    intro _ out hPost
    refine ⟨hPost.1,?_,?_⟩
    · intro i hi
      exact (hPost.2 _ (by unfold Apart at hDB; unfold Outside; omega)).trans (hBank' i hi)
    · intro z hz hTable hCards hWeights hScratch
      exact (hPost.2 z hz).trans ((hFrameR z hTable).trans (hFrameT z hCards hWeights hScratch))
  obtain ⟨prepBody,hPrepCode,done,tP,hExecP,hTimeP,hPostP⟩ := hPrep
  rw [hp,Option.some.injEq] at hPrepCode
  cases hPrepCode
  have hRecordArgs : ∀ x ∈ [copies,src,chunk,width,sizes,weights,1], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hLiveBank : oracleLightDenseSpan live src bankLen :=
    fun i hi hI => hTrackT.keeps (hBankLive i hi hI)
  have hLiveCards : oracleLightDenseSpan live sizes copies := hLiveC
  have hLiveWeights : oracleLightDenseSpan live weights width := hLiveW
  obtain ⟨final,hTrackP,hSpanP⟩ := oracleLightFullFoldScalarReadoutPrepare_concrete_initialized
    (ready := live) (endpoints := endpoints) (table := table) (copies := copies) (src := src)
    (width := width) (sizes := sizes) (weights := weights) (dst := dst)
    hRecords hRow he hl hr hb hc hd hExecP card (by omega) hSpace hTable hLength
    hSrc' hRecordArgs hTC hDT hDB hDC hDW hLiveBank hLiveCards hLiveWeights hCardM
  let start : State := ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst,sites,translations,pas],μ⟩
  let center : State := ⟨Function.update start.loc 11 (mid.loc 0),mid.mem⟩
  let out : State := ⟨Function.update center.loc 0 (done.loc 0),done.mem⟩
  have hSiteWord : (sites : ℤ) ≤ lim.word := by omega
  have hPasWord : (pas : ℤ) ≤ lim.word := by omega
  have hSizesWord : (sizes : ℤ) ≤ lim.word := by omega
  have hWeightsWord : (weights : ℤ) ≤ lim.word := by omega
  have hWidthWord : (width : ℤ) ≤ lim.word := by omega
  have hEndpointWord : (endpoints : ℤ) ≤ lim.word := by omega
  have hTableWord : (table : ℤ) ≤ lim.word := by omega
  have hSrcWord : (src : ℤ) ≤ lim.word := by omega
  have hDstWord : (dst : ℤ) ≤ lim.word := by omega
  have hFirst : OracleNativeInitializedExec lim P d (.call pTables [v 5,v 6,v 8,v 4,v 9,v 10] 11)
      start center (8+tT) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact ht
    · omega
    · simpa [start,frame,Expr.val,sites,translations] using hTrackT
  have hSecond : OracleNativeInitializedExec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0)
      center out (10+tP) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hp
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackP
  change tT ≤ selectorLowChannelCardinalityTime sites translations width +
    selectorLowResidualWeightsTime sites width+13 at hTimeT
  exact ⟨out,(8+tT)+(10+tP),final,by omega,.seq hFirst hSecond,hSpanP,hPostP⟩

end APSPResearch

end

-- ported by pkg/scripts/port.py

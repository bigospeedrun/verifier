import Submission.M39
import Submission.M4
import Submission.M64
import Submission.M74
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M81

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightHighSlabAccumulate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam
open scoped Matrix

/-- Accumulate the high slab in place by running one shift-pair pass
for each mixed-radix ordinal. -/
def oracleLightHighNativeShiftSweepBody (pPass : ℕ) : Stmt :=
  .for 3 (v 1) (.call pPass [v 0,v 3,v 2] 4)

/-- Read the record base and tile count for the current ordinal and
pass them, together with the shared slab address, to the tile consumer. -/
def oracleLightHighNativeShiftRecordBody (pTiles : ℕ) : Stmt :=
  .set 3 (v 0 +' k 2 *' v 1) ;;
  .call pTiles [M (v 3),M (v 3 +' k 1),v 2] 0

theorem oracleLightHighNativeShiftRecord_initialized
    {lim : Limits} {P : Program} {d t pTiles ctx q hi base count : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {body : Stmt}
    (Post : State → ℕ → Set ℤ → Prop)
    (hTiles : P[pTiles]? = some body)
    (hBase : μ (ctx+2*q) = (base : ℤ))
    (hCount : μ (ctx+2*q+1) = (count : ℤ))
    (hSpan : OracleWalshInitializedRange live (ctx+2*q) 2)
    (hRun : Exec lim P d (oracleLightHighNativeShiftRecordBody pTiles)
      ⟨frame [ctx,q,hi],μ⟩ out t)
    (hTrack : ∀ after work, Exec lim P (d+1) body ⟨frame [base,count,hi],μ⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [base,count,hi],μ⟩ after work live next ∧ Post after work next) :
    ∃ next after work, OracleNativeInitializedExec lim P d
      (oracleLightHighNativeShiftRecordBody pTiles) ⟨frame [ctx,q,hi],μ⟩ out t live next ∧
      OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [base,count,hi],μ⟩ after work live next ∧
      out.mem = after.mem ∧ t = 15+work ∧ Post after work next := by
  have hAddr : ((ctx : ℤ)+2*q).toNat = ctx+2*q := by omega
  have hNextAddr : ((ctx : ℤ)+2*q+1).toNat = ctx+2*q+1 := by omega
  unfold oracleLightHighNativeShiftRecordBody at hRun ⊢
  cases hRun with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ after _ _ _ _ work hArgs hCode hDepth hBody =>
  rw [hTiles,Option.some.injEq] at hCode
  cases hCode
  have hBody' : Exec lim P (d+1) body ⟨frame [base,count,hi],μ⟩ after work := by
    simpa [Expr.val,Op.eval,Function.update_of_ne,hAddr,hNextAddr,hBase,hCount] using hBody
  obtain ⟨next,hTrace,hPost⟩ := hTrack after work hBody'
  refine ⟨next,after,work,.seq (.set hSet (by trivial))
    (.call (σ' := after) hArgs ?_ hTiles hDepth ?_),hTrace,rfl,?_,hPost⟩
  · have h0 := hSpan 0 (by decide) (by decide)
    have h1 := hSpan 1 (by decide) (by decide)
    simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,
      Nat.cast_mul] using And.intro h0 h1
  · simpa [Expr.val,Op.eval,Function.update_of_ne,hAddr,hNextAddr,hBase,hCount] using hTrace
  · change 6+(9+work) = 15+work
    omega

/-- Charge each native pass together with its guard, call, and index increment. -/
theorem oracleLightHighNativeShiftSweep_time
    {lim : Limits} {P : Program} {d t pPass ctx passes hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {body : Stmt}
    (Ready : ℕ → (ℕ → ℤ) → Prop) (fuel : ℕ → ℕ)
    (hPass : P[pPass]? = some body) (hReady : Ready 0 μ)
    (hRun : Exec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ mem after work, Ready j mem →
      Exec lim P (d+1) body ⟨frame [ctx,j,hi],mem⟩ after work →
      work ≤ fuel j ∧ Ready (j+1) after.mem) :
    t ≤ 6 + ∑ j ∈ Finset.range passes, (13 + fuel j) := by
  let F (j : ℕ) := ∑ b ∈ Finset.range j, (13 + fuel b)
  have loop {dep cost : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b cost) (hd : dep = d)
      (hc : code = .while (v 3 <' v 1)
        (.call pPass [v 0,v 3,v 2] 4 ;; .set 3 (v 3 +' k 1)))
      (j : ℕ) (hj : j ≤ passes)
      (h0 : a.loc 0 = (ctx : ℤ)) (h1 : a.loc 1 = (passes : ℤ))
      (h2 : a.loc 2 = (hi : ℤ)) (h3 : a.loc 3 = (j : ℤ))
      (hReady : Ready j a.mem) : cost + F j ≤ 4 + F passes := by
    clear hRun
    induction he generalizing j with
    | @whileFalse dep a c step hs hcFalse =>
      cases hc
      have hn : ¬ (j : ℤ) < passes := by simpa [Cond.Holds,Expr.val,h1,h3] using hcFalse
      have hEq : j = passes := by omega
      subst j
      rfl
    | @whileTrue dep a mid b c step t₁ t₂ hs hcTrue hRound _ _ ih =>
      cases hc
      have hlt : j < passes := by
        exact_mod_cast (show (j : ℤ) < passes by simpa [Cond.Holds,Expr.val,h1,h3] using hcTrue)
      cases hRound with | seq hCall hInc =>
      cases hCall with | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hBody =>
      rw [hPass,Option.some.injEq] at hCode
      subst_vars
      obtain ⟨hCost,hNext⟩ := hStep j hlt a.mem after subWork hReady
        (by simpa [Expr.val,h0,h2,h3] using hBody)
      cases hInc with | set hSafe =>
      have hRest := ih rfl rfl (j+1) (by omega)
        (by simpa [Function.update_of_ne] using h0)
        (by simpa [Function.update_of_ne] using h1)
        (by simpa [Function.update_of_ne] using h2)
        (by simp [Expr.val,Op.eval,Function.update_of_ne,h3]) hNext
      have hAdd : F (j+1) = F j + (13 + fuel j) := Finset.sum_range_succ _ _
      change 4 + (5+subWork+4) + t₂ + F j ≤ 4 + F passes
      omega
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hc
  unfold oracleLightHighNativeShiftSweepBody at hRun
  cases hRun with | seq hInit hLoop =>
  cases hInit with | set hSet =>
  have h := loop hLoop rfl rfl 0 (Nat.zero_le _) rfl rfl rfl rfl hReady
  have hF : F 0 = 0 := by simp [F]
  change 2 + _ ≤ 6 + F passes
  omega

theorem oracleLightHighNativeShiftSweep_initialized
    {lim : Limits} {P : Program} {d t pPass ctx passes hi width : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {body : Stmt}
    (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hPass : P[pPass]? = some body)
    (hReady : Ready 0 μ r)
    (hLive : OracleWalshInitializedRange r hi width)
    (hRun : Exec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ (mem : ℕ → ℤ) after work live,
      Ready j mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+1) body ⟨frame [ctx,j,hi],mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [ctx,j,hi],mem⟩ after work live ready ∧ Ready (j+1) after.mem ready ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z → after.mem z = mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],μ⟩ out t r ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+(∑ j ∈ Finset.range passes, value j z)) ∧
      (∀ z, keep z → out.mem z = μ z) := by
  let Inv (j : ℕ) (s : State) (live : Set ℤ) :=
    s.loc 0 = (ctx : ℤ) ∧ s.loc 1 = (passes : ℤ) ∧ s.loc 2 = (hi : ℤ) ∧ s.loc 3 = (j : ℤ) ∧
    Ready j s.mem live ∧ OracleWalshInitializedRange live hi width ∧
    (∀ z < width, s.mem (hi+z) = μ (hi+z)+(∑ b ∈ Finset.range j, value b z)) ∧
    (∀ z, keep z → s.mem z = μ z)
  unfold oracleLightHighNativeShiftSweepBody at hRun ⊢
  suffices h : ∃ ready, OracleNativeInitializedExec lim P d
      (.for 3 (v 1) (.call pPass [v 0,v 3,v 2] 4)) ⟨frame [ctx,passes,hi],μ⟩ out t r ready ∧
      Inv passes out ready by
    obtain ⟨ready,hTrack,_,_,_,_,hFinal,hSpan,hValue,hKeep⟩ := h
    exact ⟨ready,hTrack,hFinal,hSpan,hValue,hKeep⟩
  refine oracleNativeFor_initialized (m := passes) _ _ Inv hRun ?_ ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,hReady,hLive,by simp,fun _ _ => rfl⟩
  · intro j state live h
    exact ⟨h.2.2.2.1,h.2.1,trivial⟩
  · intro j hj a b work live hInv hCall
    obtain ⟨h0,h1,h2,h3,hReady,hSpan,hValues,hKeep⟩ := hInv
    cases hCall with | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hCall =>
    rw [hPass,Option.some.injEq] at hCode
    subst_vars
    obtain ⟨ready,hTrace,hNext,hDelta,hPreserve⟩ :=
      hStep j hj a.mem after subWork live hReady hSpan
        (by simpa [Expr.val,h0,h2,h3] using hCall)
    refine ⟨ready,.call (σ' := after) hArgs (by simp [OracleNativeExpressionReads])
      hPass hDepth (by simpa [Expr.val,h0,h2,h3] using hTrace),?_,?_,?_,?_,hNext,
      hSpan.mono hTrace.keeps,?_,?_⟩
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simp [Expr.val,Op.eval,Function.update_of_ne,h3]
    · intro z hz
      rw [hDelta z hz,hValues z hz,Finset.sum_range_succ,add_assoc]
    · intro z hz
      exact (hPreserve z hz).trans (hKeep z hz)

/-- Visit the sorted tile IDs in a shift's contiguous slice. -/
def oracleLightHighNativeTileSliceBody (pTile : ℕ) : Stmt :=
  .for 3 (v 1) (.call pTile [M (v 0 +' v 3),v 2] 4)

theorem oracleLightHighNativeTileSlice_initialized
    {lim : Limits} {P : Program} {d t pPass base passes hi width : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {body : Stmt}
    (tile : ℕ → ℕ) (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hPass : P[pPass]? = some body)
    (hReady : Ready 0 μ r)
    (hLive : OracleWalshInitializedRange r hi width)
    (hIDs : ∀ j < passes, μ (base+j) = (tile j : ℤ))
    (hIDsLive : OracleWalshInitializedRange r base passes)
    (hRun : Exec lim P d (oracleLightHighNativeTileSliceBody pPass)
      ⟨frame [base,passes,hi],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ (mem : ℕ → ℤ) after work live,
      Ready j mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+1) body ⟨frame [tile j,hi],mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [tile j,hi],mem⟩ after work live ready ∧ Ready (j+1) after.mem ready ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z ∨ (base ≤ z ∧ z < base+passes) → after.mem z = mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeTileSliceBody pPass)
      ⟨frame [base,passes,hi],μ⟩ out t r ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+(∑ j ∈ Finset.range passes, value j z)) ∧
      (∀ z, keep z → out.mem z = μ z) := by
  let Inv (j : ℕ) (s : State) (live : Set ℤ) :=
    s.loc 0 = (base : ℤ) ∧ s.loc 1 = (passes : ℤ) ∧ s.loc 2 = (hi : ℤ) ∧ s.loc 3 = (j : ℤ) ∧
    Ready j s.mem live ∧ OracleWalshInitializedRange live hi width ∧
    (∀ z < width, s.mem (hi+z) = μ (hi+z)+(∑ b ∈ Finset.range j, value b z)) ∧
    (∀ z, keep z ∨ (base ≤ z ∧ z < base+passes) → s.mem z = μ z) ∧ r ⊆ live
  unfold oracleLightHighNativeTileSliceBody at hRun ⊢
  suffices h : ∃ ready, OracleNativeInitializedExec lim P d
      (.for 3 (v 1) (.call pPass [M (v 0 +' v 3),v 2] 4)) ⟨frame [base,passes,hi],μ⟩ out t r ready ∧
      Inv passes out ready by
    obtain ⟨ready,hTrack,_,_,_,_,hFinal,hSpan,hValue,hKeep,_⟩ := h
    exact ⟨ready,hTrack,hFinal,hSpan,hValue,fun z hz => hKeep z (Or.inl hz)⟩
  refine oracleNativeFor_initialized (m := passes) _ _ Inv hRun ?_ ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,hReady,hLive,by simp,fun _ _ => rfl,Set.Subset.rfl⟩
  · intro j state live h
    exact ⟨h.2.2.2.1,h.2.1,trivial⟩
  · intro j hj a b work live hInv hCall
    obtain ⟨h0,h1,h2,h3,hReady,hSpan,hValues,hKeep,hLive⟩ := hInv
    cases hCall with | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hCall =>
    rw [hPass,Option.some.injEq] at hCode
    subst_vars
    have hAddr : ((base : ℤ)+j).toNat = base+j := by omega
    have hID : a.mem (base+j) = (tile j : ℤ) :=
      (hKeep _ (Or.inr (by omega))).trans (hIDs j hj)
    have hRead := hLive (hIDsLive j (by positivity) (by exact_mod_cast hj))
    obtain ⟨ready,hTrace,hNext,hDelta,hPreserve⟩ :=
      hStep j hj a.mem after subWork live hReady hSpan
        (by simpa [Expr.val,Op.eval,h0,h2,h3,hAddr,hID] using hCall)
    refine ⟨ready,.call (σ' := after) hArgs (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h0,h3] using hRead)
      hPass hDepth (by simpa [Expr.val,Op.eval,h0,h2,h3,hAddr,hID] using hTrace),?_,?_,?_,?_,hNext,
      hSpan.mono hTrace.keeps,?_,?_,hLive.trans hTrace.keeps⟩
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simp [Expr.val,Op.eval,Function.update_of_ne,h3]
    · intro z hz
      rw [hDelta z hz,hValues z hz,Finset.sum_range_succ,add_assoc]
    · intro z hz
      exact (hPreserve z hz).trans (hKeep z hz)

/-- Charge each tile call together with its guard, call, and index increment. -/
theorem oracleLightHighNativeTileSlice_time
    {lim : Limits} {P : Program} {d t pPass base passes hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {body : Stmt}
    (tile : ℕ → ℕ) (Ready : ℕ → (ℕ → ℤ) → Prop) (fuel : ℕ → ℕ)
    (hPass : P[pPass]? = some body) (hReady : Ready 0 μ)
    (hIDs : ∀ j < passes, ∀ mem, Ready j mem → mem (base+j) = (tile j : ℤ))
    (hRun : Exec lim P d (oracleLightHighNativeTileSliceBody pPass)
      ⟨frame [base,passes,hi],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ mem after work, Ready j mem →
      Exec lim P (d+1) body ⟨frame [tile j,hi],mem⟩ after work →
      work ≤ fuel j ∧ Ready (j+1) after.mem) :
    t ≤ 6 + ∑ j ∈ Finset.range passes, (15 + fuel j) := by
  let F (j : ℕ) := ∑ b ∈ Finset.range j, (15 + fuel b)
  have loop {dep cost : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b cost) (hd : dep = d)
      (hc : code = .while (v 3 <' v 1)
        (.call pPass [M (v 0 +' v 3),v 2] 4 ;; .set 3 (v 3 +' k 1)))
      (j : ℕ) (hj : j ≤ passes)
      (h0 : a.loc 0 = (base : ℤ)) (h1 : a.loc 1 = (passes : ℤ))
      (h2 : a.loc 2 = (hi : ℤ)) (h3 : a.loc 3 = (j : ℤ))
      (hReady : Ready j a.mem) : cost + F j ≤ 4 + F passes := by
    clear hRun
    induction he generalizing j with
    | @whileFalse dep a c step hs hcFalse =>
      cases hc
      have hn : ¬ (j : ℤ) < passes := by simpa [Cond.Holds,Expr.val,h1,h3] using hcFalse
      have hEq : j = passes := by omega
      subst j
      rfl
    | @whileTrue dep a mid b c step t₁ t₂ hs hcTrue hRound _ _ ih =>
      cases hc
      have hlt : j < passes := by
        exact_mod_cast (show (j : ℤ) < passes by simpa [Cond.Holds,Expr.val,h1,h3] using hcTrue)
      cases hRound with | seq hCall hInc =>
      cases hCall with | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hBody =>
      rw [hPass,Option.some.injEq] at hCode
      subst_vars
      have hAddr : ((base : ℤ)+j).toNat = base+j := by omega
      have hID := hIDs j hlt a.mem hReady
      obtain ⟨hCost,hNext⟩ := hStep j hlt a.mem after subWork hReady
        (by simpa [Expr.val,Op.eval,h0,h2,h3,hAddr,hID] using hBody)
      cases hInc with | set hSafe =>
      have hRest := ih rfl rfl (j+1) (by omega)
        (by simpa [Function.update_of_ne] using h0)
        (by simpa [Function.update_of_ne] using h1)
        (by simpa [Function.update_of_ne] using h2)
        (by simp [Expr.val,Op.eval,Function.update_of_ne,h3]) hNext
      have hAdd : F (j+1) = F j + (15 + fuel j) := Finset.sum_range_succ _ _
      change 4 + (7+subWork+4) + t₂ + F j ≤ 4 + F passes
      omega
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hc
  unfold oracleLightHighNativeTileSliceBody at hRun
  cases hRun with | seq hInit hLoop =>
  cases hInit with | set hSet =>
  have h := loop hLoop rfl rfl 0 (Nat.zero_le _) rfl rfl rfl rfl hReady
  have hF : F 0 = 0 := by simp [F]
  change 2 + _ ≤ 6 + F passes
  omega

/-- A sweep over published records inherits each tile consumer's
accumulation postcondition and pays the record dispatch once per ordinal. -/
theorem oracleLightHighNativeRecordSweep_initialized
    {lim : Limits} {P : Program} {d t pPass pTiles ctx passes hi width : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {body : Stmt}
    (base count cost : ℕ → ℕ) (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hPass : P[pPass]? = some (oracleLightHighNativeShiftRecordBody pTiles))
    (hTiles : P[pTiles]? = some body)
    (hReady : Ready 0 μ r) (hLive : OracleWalshInitializedRange r hi width)
    (hRun : Exec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],μ⟩ out t)
    (hRecord : ∀ j < passes, ∀ mem live, Ready j mem live →
      mem (ctx+2*j) = (base j : ℤ) ∧ mem (ctx+2*j+1) = (count j : ℤ) ∧
        OracleWalshInitializedRange live (ctx+2*j) 2)
    (hConsume : ∀ j < passes, ∀ mem after work live,
      Ready j mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+2) body ⟨frame [base j,count j,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+2) body
        ⟨frame [base j,count j,hi],mem⟩ after work live next ∧ Ready (j+1) after.mem next ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z → after.mem z = mem z) ∧ work ≤ cost j) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],μ⟩ out t r ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+(∑ j ∈ Finset.range passes, value j z)) ∧
      (∀ z, keep z → out.mem z = μ z) ∧
      t ≤ 6+∑ j ∈ Finset.range passes, (28+cost j) := by
  have hStep : ∀ j < passes, ∀ mem after work live,
      Ready j mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+1) (oracleLightHighNativeShiftRecordBody pTiles)
        ⟨frame [ctx,j,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) (oracleLightHighNativeShiftRecordBody pTiles)
        ⟨frame [ctx,j,hi],mem⟩ after work live next ∧ Ready (j+1) after.mem next ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z → after.mem z = mem z) ∧ work ≤ 15+cost j := by
    intro j hj mem after work live hReady hLive hExec
    obtain ⟨hBase,hCount,hSpan⟩ := hRecord j hj mem live hReady
    let Post (s : State) (t : ℕ) (next : Set ℤ) :=
      Ready (j+1) s.mem next ∧
      (∀ z < width, s.mem (hi+z) = mem (hi+z)+value j z) ∧
      (∀ z, keep z → s.mem z = mem z) ∧ t ≤ cost j
    obtain ⟨next,s,t,hTrace,_,hMem,hTime,hNext,hValue,hKeep,hCost⟩ :=
      oracleLightHighNativeShiftRecord_initialized Post hTiles hBase hCount hSpan hExec
        (fun s t h => hConsume j hj mem s t live hReady hLive h)
    rw [hMem]
    exact ⟨next,by simpa only [hMem] using hTrace,hNext,hValue,hKeep,by omega⟩
  obtain ⟨ready,hTrack,hFinal,hSpan,hValue,hKeep⟩ :=
    oracleLightHighNativeShiftSweep_initialized value keep Ready hPass hReady hLive hRun (by
      intro j hj mem after work live hReady hLive hExec
      obtain ⟨next,hTrace,hNext,hValue,hKeep,_⟩ := hStep j hj mem after work live hReady hLive hExec
      exact ⟨next,hTrace,hNext,hValue,hKeep⟩)
  let Inv j mem := ∃ live, Ready j mem live ∧ OracleWalshInitializedRange live hi width
  have hInitial : Inv 0 μ := ⟨r,hReady,hLive⟩
  have hTime := oracleLightHighNativeShiftSweep_time Inv (fun j => 15+cost j)
    hPass hInitial hRun (by
      rintro j hj mem after work ⟨live,hReady,hLive⟩ hExec
      obtain ⟨next,hTrace,hNext,_,_,hCost⟩ := hStep j hj mem after work live hReady hLive hExec
      exact ⟨hCost,next,hNext,hLive.mono hTrace.keeps⟩)
  exact ⟨ready,hTrack,hFinal,hSpan,hValue,hKeep,by simpa only [← Nat.add_assoc] using hTime⟩

/-- Accumulate a sparse stream of (slab offset, contribution) rows.
Each row visits one accumulator cell, including when offsets repeat. -/
def selectorHighNativeSparseScatterStep : Stmt :=
  .set 4 (M (v 0 +' k 2 *' v 3)) ;;
  .store (v 2 +' v 4) (M (v 2 +' v 4) +' M (v 0 +' k 2 *' v 3 +' k 1))

def selectorHighNativeSparseScatterBody : Stmt :=
  .for 3 (v 1) selectorHighNativeSparseScatterStep

private theorem selectorHighNativeSparseScatterStep_initialized
    {lim : Limits} {P : Program} {d t rows count hi width j : ℕ}
    {a out : State} {r : Set ℤ} (offset : Fin count → Fin width) (value : Fin count → ℤ)
    (hj : j < count)
    (hRows : a.loc 0 = (rows : ℤ)) (hHi : a.loc 2 = (hi : ℤ)) (hIndex : a.loc 3 = (j : ℤ))
    (hData : a.mem (rows+2*j) = ((offset ⟨j,hj⟩).val : ℤ) ∧
      a.mem (rows+2*j+1) = value ⟨j,hj⟩)
    (hRowsLive : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hSlabLive : OracleWalshInitializedRange r hi width)
    (h : Exec lim P d selectorHighNativeSparseScatterStep a out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorHighNativeSparseScatterStep a out t r ready ∧
      (∀ i < 4, out.loc i = a.loc i) ∧
      out.mem = Function.update a.mem (hi+(offset ⟨j,hj⟩).val)
        (a.mem (hi+(offset ⟨j,hj⟩).val)+value ⟨j,hj⟩) := by
  let o := (offset ⟨j,hj⟩).val
  have hRead0 : ((rows : ℤ)+2*j).toNat = rows+2*j := by omega
  have hRead1 : ((rows : ℤ)+2*j+1).toNat = rows+2*j+1 := by omega
  have hWrite : ((hi : ℤ)+o).toNat = hi+o := by omega
  unfold selectorHighNativeSparseScatterStep at h ⊢
  cases h with | seq hSet hStore =>
  cases hSet with | set hs =>
  cases hStore with | store ha hv hf =>
  refine ⟨_,.seq (.set hs ?_) (.store ha hv hf ?_ ?_),?_,?_⟩
  · change (True ∧ True ∧ True) ∧ _ 
    refine ⟨by trivial,?_⟩
    change a.loc 0+2*a.loc 3 ∈ r
    rw [hRows,hIndex]
    exact hRowsLive (2*(j : ℤ)) (by positivity) (by push_cast; omega)
  · trivial
  · have hVal : (M (v 0 +' k 2 *' v 3)).val a = (o : ℤ) := by
      change a.mem (a.loc 0+2*a.loc 3).toNat = _
      rw [hRows,hIndex,hRead0]
      exact hData.1
    change ((True ∧ True) ∧ _) ∧ (((True ∧ True ∧ True) ∧ True) ∧ _)
    refine ⟨⟨by trivial,?_⟩,⟨by trivial,?_⟩⟩
    · simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),Function.update_self]
      change a.loc 2 + (M (v 0 +' k 2 *' v 3)).val a ∈ r
      rw [hHi,hVal]
      exact hSlabLive o (by positivity) (by exact_mod_cast (offset ⟨j,hj⟩).isLt)
    · simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),hRows,hIndex]
      exact hRowsLive (2*(j : ℤ)+1) (by positivity) (by push_cast; omega)
  · intro i hi
    exact Function.update_of_ne (show i ≠ 4 by omega) _ _
  · simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_self,hRows,hHi,hIndex]
    change Function.update a.mem ((hi : ℤ)+a.mem ((rows : ℤ)+2*j).toNat).toNat
      (a.mem ((hi : ℤ)+a.mem ((rows : ℤ)+2*j).toNat).toNat +
        a.mem ((rows : ℤ)+2*j+1).toNat) = _
    rw [hRead0,hRead1,hData.1,hData.2]
    exact congrArg (fun addr => Function.update a.mem addr (a.mem addr+value ⟨j,hj⟩)) hWrite

/-- A bound for the accumulator at every row prefix is sufficient for
the sparse pass to execute in signed words. -/
theorem selectorHighNativeSparseScatter_meets
    {lim : Limits} {P : Program} {d entry rows count hi width : ℕ} {μ : ℕ → ℤ}
    (offset : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorHighNativeSparseScatterBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*count ≤ lim.space) (hSlab : hi+width ≤ lim.space)
    (hApart : Apart rows (2*count) hi width)
    (hOffset : ∀ j < count, offset j < width)
    (hData : ∀ j < count, μ (rows+2*j) = (offset j : ℤ) ∧ μ (rows+2*j+1) = value j)
    (hValue : ∀ j < count, |value j| ≤ lim.word)
    (hPartial : ∀ j ≤ count, ∀ z < width,
      |μ (hi+z)+∑ b ∈ Finset.range j, (if offset b = z then value b else 0)| ≤ lim.word) :
    Meets lim P entry d [rows,count,hi] μ (60*count+10) (fun _ out =>
      SameOutside μ out hi width ∧ ∀ z < width, out (hi+z) =
        μ (hi+z)+∑ b ∈ Finset.range count, (if offset b = z then value b else 0)) := by
  let prefixValue (j z : ℕ) := μ (hi+z)+∑ b ∈ Finset.range j, (if offset b = z then value b else 0)
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    SameOutside μ mem hi width ∧ ∀ z < width, mem (hi+z) = prefixValue j z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighNativeSparseScatterBody
  refine Ends.forScratch [4] Inv count 45 ⟨fun _ _ => rfl,by simp [prefixValue]⟩
    ?_ ?_ ?_ (by simp [selectorHighNativeSparseScatterStep]) (by simp) hCount (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hFrame,hCells⟩
    unfold selectorHighNativeSparseScatterStep
    have ho := hOffset j hj
    have hRowsOutside (z : ℕ) (hz : z < 2*count) : Outside hi width (rows+z) := by
      unfold Outside
      unfold Apart at hApart
      omega
    have hIDAddr : ((rows : ℤ)+2*j).toNat = rows+2*j := by omega
    have hValueAddr : ((rows : ℤ)+2*j+1).toNat = rows+2*j+1 := by omega
    have hSlabAddr : ((hi : ℤ)+offset j).toNat = hi+offset j := by omega
    have hID := (hFrame _ (hRowsOutside (2*j) (by omega))).trans (hData j hj).1
    have hRead := (hFrame _ (hRowsOutside (2*j+1) (by omega))).trans (hData j hj).2
    have hCurrent := hCells (offset j) ho
    have hValueWord := hValue j hj
    have hCurrentWord : |mem (hi+offset j)| ≤ lim.word :=
      hCurrent.symm ▸ hPartial j hj.le (offset j) ho
    have hNext : prefixValue (j+1) (offset j) = mem (hi+offset j)+value j := by
      simp [prefixValue,Finset.sum_range_succ,hCurrent,add_assoc]
    have hNextWord : |mem (hi+offset j)+value j| ≤ lim.word :=
      hNext ▸ hPartial (j+1) (by omega) (offset j) ho
    have hMid : (2 : ℤ)*j ≤ lim.word := by omega
    light_set (offset j : ℤ) using hIDAddr,hID
    refine Ends.storeTo (hi+offset j) (mem (hi+offset j)+value j) ?_ ?_ (by light_time)
    swap
    · refine ⟨by light_side [Nat.cast_add],?_,by omega⟩
      simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval]
      simp [frame,setLocal,refreshLocals,Limits.Addr,hSlabAddr,hValueAddr,abs_le]
      have hReadLeft : mem (rows+2*j+1) = value j := by simpa only [Nat.add_assoc] using hRead
      rw [hReadLeft]
      have hNextPrefixWord : |prefixValue (j+1) (offset j)| ≤ lim.word :=
        hPartial (j+1) (by omega) (offset j) ho
      obtain ⟨hPrefixLow,hPrefixHigh⟩ := abs_le.mp hNextPrefixWord
      obtain ⟨hNextLow,hNextHigh⟩ := abs_le.mp hNextWord
      omega
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      exact (Function.update_of_ne (show z ≠ hi+offset j by omega) _ _).trans (hFrame z hz)
    · intro z hz
      change Function.update mem (hi+offset j) (mem (hi+offset j)+value j) (hi+z) = _
      by_cases heq : z = offset j
      · subst z
        rw [Function.update_self,hNext]
      · rw [Function.update_of_ne (by omega),hCells z hz]
        simp [prefixValue,Finset.sum_range_succ,Ne.symm heq]
  · intro _ _ h
    exact h
  · intros
    light_side

/-- The sparse native pass sums contributions by offset and preserves
all cells outside the high slab. -/
theorem selectorHighNativeSparseScatter_initialized
    {lim : Limits} {P : Program} {d t rows count hi width : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (offset : Fin count → Fin width) (value : Fin count → ℤ)
    (hApart : Apart rows (2*count) hi width)
    (hData : ∀ j : Fin count, μ (rows+2*j.val) = ((offset j).val : ℤ) ∧
      μ (rows+2*j.val+1) = value j)
    (hRowsLive : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hSlabLive : OracleWalshInitializedRange r hi width)
    (h : Exec lim P d selectorHighNativeSparseScatterBody ⟨frame [rows,count,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorHighNativeSparseScatterBody
      ⟨frame [rows,count,hi],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready hi width ∧ SameOutside μ out.mem hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+
        ∑ j : Fin count, if (offset j).val = z then value j else 0) := by
  let delta (j z : ℕ) : ℤ :=
    if hj : j < count then if (offset ⟨j,hj⟩).val = z then value ⟨j,hj⟩ else 0 else 0
  let Inv (j : ℕ) (a : State) (live : Set ℤ) :=
    a.loc 0 = (rows : ℤ) ∧ a.loc 1 = (count : ℤ) ∧ a.loc 2 = (hi : ℤ) ∧ a.loc 3 = (j : ℤ) ∧
    r ⊆ live ∧ SameOutside μ a.mem hi width ∧
    ∀ z < width, a.mem (hi+z) = μ (hi+z)+∑ b ∈ Finset.range j, delta b z
  unfold selectorHighNativeSparseScatterBody at h ⊢
  suffices hs : ∃ ready, OracleNativeInitializedExec lim P d
      (.for 3 (v 1) selectorHighNativeSparseScatterStep) ⟨frame [rows,count,hi],μ⟩ out t r ready ∧
      Inv count out ready by
    obtain ⟨ready,hTrack,_,_,_,_,hLive,hFrame,hValue⟩ := hs
    refine ⟨ready,hTrack,hSlabLive.mono hLive,hFrame,?_⟩
    intro z hz
    rw [hValue z hz,← Fin.sum_univ_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by simp [delta,j.isLt])
  refine oracleNativeFor_initialized (m := count) _ _ Inv h ?_ ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,Set.Subset.rfl,fun _ _ => rfl,by simp⟩
  · intro j a live hInv
    exact ⟨hInv.2.2.2.1,hInv.2.1,trivial⟩
  · intro j hj a b work live hInv hRun
    obtain ⟨h0,h1,h2,h3,hLive,hFrame,hValue⟩ := hInv
    have hRowOutside (q : ℕ) (hq : q < 2*count) : Outside hi width (rows+q) := by
      unfold Apart at hApart
      unfold Outside
      omega
    have hData' : a.mem (rows+2*j) = ((offset ⟨j,hj⟩).val : ℤ) ∧
        a.mem (rows+2*j+1) = value ⟨j,hj⟩ := by
      have h₀ := hFrame _ (hRowOutside (2*j) (by omega))
      have h₁ := hFrame _ (hRowOutside (2*j+1) (by omega))
      exact ⟨h₀.trans (hData ⟨j,hj⟩).1,h₁.trans (hData ⟨j,hj⟩).2⟩
    obtain ⟨ready,hTrack,hRegs,hMem⟩ := selectorHighNativeSparseScatterStep_initialized
      offset value hj h0 h2 h3 hData' (hRowsLive.mono hLive) (hSlabLive.mono hLive) hRun
    refine ⟨ready,hTrack,?_,?_,?_,?_,hLive.trans hTrack.keeps,?_,?_⟩
    · simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),hRegs 0 (by decide),h0]
    · simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),hRegs 1 (by decide),h1]
    · simp only [Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),hRegs 2 (by decide),h2]
    · simp [Expr.val,Op.eval,hRegs 3 (by decide),h3]
    · intro z hz
      have hne : z ≠ hi+(offset ⟨j,hj⟩).val := by
        unfold Outside at hz
        have := (offset ⟨j,hj⟩).isLt
        omega
      rw [hMem,Function.update_of_ne hne,hFrame z hz]
    · intro z hz
      rw [Finset.sum_range_succ,hMem]
      by_cases he : (offset ⟨j,hj⟩).val = z
      · rw [he,Function.update_self,hValue z hz]
        simp [delta,hj,he,add_assoc]
      · rw [Function.update_of_ne (show hi+z ≠ hi+(offset ⟨j,hj⟩).val by omega),hValue z hz]
        simp [delta,hj,he]

/-- The sparse scatter charge is linear in the emitted incidences. -/
theorem selectorHighNativeSparseScatter_time_le
    {lim : Limits} {P : Program} {d t rows count hi : ℕ}
    {μ : ℕ → ℤ} {out : State}
    (h : Exec lim P d selectorHighNativeSparseScatterBody ⟨frame [rows,count,hi],μ⟩ out t) :
    t ≤ 60*count+10 := by
  have loop {dep work : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b work)
      (hCode : code = .while (v 3 <' v 1)
        (selectorHighNativeSparseScatterStep ;; .set 3 (v 3 +' k 1)))
      (j : ℕ) (hj : j ≤ count) (hIndex : a.loc 3 = (j : ℤ)) (hCount : a.loc 1 = (count : ℤ)) :
      work ≤ 60*(count-j)+5 := by
    clear h
    induction he generalizing j with
    | @whileFalse dep a c body hs hc =>
      cases hCode
      norm_num [Cond.cost,Expr.cost]
    | @whileTrue dep a mid b c body k₁ k₂ hs hc hStep _ _ ih =>
      cases hCode
      have hj' : j < count := by
        change a.loc 3 < a.loc 1 at hc
        omega
      cases hStep with | seq hBody hInc =>
      unfold selectorHighNativeSparseScatterStep at hBody
      cases hBody with | seq hLoad hStore =>
      cases hLoad
      cases hStore
      cases hInc
      have hNext := ih rfl (j+1) (by omega)
        (by simp [Expr.val,Op.eval,Function.update_of_ne,hIndex])
        (by simpa [Function.update_of_ne] using hCount)
      norm_num [Cond.cost,Expr.cost] at *
      omega
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorHighNativeSparseScatterBody at h
  cases h with | seq init rest =>
  cases init
  have hRest := loop rest rfl 0 (by omega) rfl rfl
  norm_num [Expr.cost] at *
  omega

/-- Scatter the rows of one owner-route incidence stream into its
request-major slab. The stream order can match any linked product schedule. -/
theorem selectorHighNativeSparseScatter_ownerRoute_initialized
    {lim : Limits} {P : Program} {d t rows count hi width groups : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (hApart : Apart rows (2*count) hi width)
    (hData : ∀ j : Fin count,
      let row := ownerRouteIncidencePairEquiv route (order j)
      μ (rows+2*j.val) = (row.1.val : ℤ) ∧ μ (rows+2*j.val+1) = rowValue row.1 row.2)
    (hRowsLive : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hSlabLive : OracleWalshInitializedRange r hi width)
    (h : Exec lim P d selectorHighNativeSparseScatterBody ⟨frame [rows,count,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorHighNativeSparseScatterBody
      ⟨frame [rows,count,hi],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready hi width ∧ SameOutside μ out.mem hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) := by
  classical
  let e := order.trans (ownerRouteIncidencePairEquiv route)
  obtain ⟨ready,hTrace,hLive,hFrame,hValues⟩ :=
    selectorHighNativeSparseScatter_initialized (fun j => (e j).1)
      (fun j => rowValue (e j).1 (e j).2) hApart hData hRowsLive hSlabLive h
  refine ⟨ready,hTrace,hLive,hFrame,?_⟩
  intro z
  rw [hValues z.val z.isLt]
  congr 1
  calc
    _ = ∑ x : (Σ q : Fin width, ↥(route q)),
        if x.1.val = z.val then rowValue x.1 x.2 else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ q : Fin width, ∑ g : ↥(route q),
        if q.val = z.val then rowValue q g else 0 := Fintype.sum_sigma _
    _ = _ := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro q _ hq
        have hne : q.val ≠ z.val := fun he => hq (Fin.ext he)
        simp [hne]
      · simp

/-- Publish the routed IDs and decoded product values in the sparse scatter's row layout. -/
def selectorHighNativeContributionPackStep : Stmt :=
  .store (v 0 +' k 2 *' v 4) (M (v 1 +' v 4)) ;;
  .store (v 0 +' k 2 *' v 4 +' k 1) (M (v 2 +' v 4))

def selectorHighNativeContributionPackBody : Stmt :=
  .for 4 (v 3) selectorHighNativeContributionPackStep

/-- Word and address bounds suffice to execute the contribution packer. -/
theorem selectorHighNativeContributionPack_meets
    {lim : Limits} {P : Program} {d entry rows ids products count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighNativeContributionPackBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*count ≤ lim.space) (hIDs : ids+count ≤ lim.space)
    (hProducts : products+count ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hIDWords : ∀ j < count, |μ (ids+j)| ≤ lim.word)
    (hProductWords : ∀ j < count, |μ (products+j)| ≤ lim.word) :
    Meets lim P entry d [rows,ids,products,count] μ (60*count+10)
      (fun _ out => SameOutside μ out rows (2*count) ∧
        ∀ j < count, out (rows+2*j) = μ (ids+j) ∧ out (rows+2*j+1) = μ (products+j)) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) := SameOutside μ mem rows (2*count) ∧
    ∀ j < n, mem (rows+2*j) = μ (ids+j) ∧ mem (rows+2*j+1) = μ (products+j)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighNativeContributionPackBody
  refine Ends.forScratch [] Inv count 45 ⟨fun _ _ => rfl,by intro j hj; omega⟩ ?_ ?_ ?_ (by simp [selectorHighNativeContributionPackStep])
    (by simp) hCount (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hFrame,hPrior⟩
    unfold selectorHighNativeContributionPackStep
    have hIDAddr : ((ids : ℤ)+j).toNat = ids+j := by omega
    have hProductAddr : ((products : ℤ)+j).toNat = products+j := by omega
    have hid := hFrame (ids+j) (by unfold Apart at hIDsApart; unfold Outside; omega)
    have hprod := hFrame (products+j) (by unfold Apart at hProductsApart; unfold Outside; omega)
    have hProdNe : products+j ≠ rows+2*j := by unfold Apart at hProductsApart; omega
    have hMid : (2 : ℤ)*j ≤ lim.word := by omega
    have hWord₀ := hIDWords j hj
    have hWord₁ := hProductWords j hj
    light_store (rows+2*j) (μ (ids+j)) using Nat.cast_add,Nat.cast_mul,hIDAddr,hid
    light_store (rows+2*j+1) (μ (products+j)) using Nat.cast_add,Nat.cast_mul,hProductAddr,hProdNe,hprod
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      change Function.update (Function.update mem (rows+2*j) (μ (ids+j)))
        (rows+2*j+1) (μ (products+j)) z = μ z
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame z hz
    · intro z hz
      change Function.update (Function.update mem (rows+2*j) (μ (ids+j)))
        (rows+2*j+1) (μ (products+j)) (rows+2*z) = _ ∧
        Function.update (Function.update mem (rows+2*j) (μ (ids+j)))
        (rows+2*j+1) (μ (products+j)) (rows+2*z+1) = _
      by_cases heq : z = j
      · subst z
        rw [Function.update_of_ne (by omega),Function.update_self,Function.update_self]
        exact ⟨rfl,rfl⟩
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact hPrior z (by omega)
  · intro _ _ h
    exact h
  · intros
    light_side

theorem selectorHighNativeContributionPack_initialized
    {lim : Limits} {P : Program} {d t rows ids products count : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hIDs : OracleWalshInitializedRange r ids count)
    (hProducts : OracleWalshInitializedRange r products count)
    (h : Exec lim P d selectorHighNativeContributionPackBody
      ⟨frame [rows,ids,products,count],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorHighNativeContributionPackBody
      ⟨frame [rows,ids,products,count],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready rows ((2*count : ℕ) : ℤ) ∧
      (∀ j < count, out.mem (rows+2*j) = μ (ids+j) ∧
        out.mem (rows+2*j+1) = μ (products+j)) ∧ SameOutside μ out.mem rows (2*count) := by
  let Inv (j : ℕ) (s : State) (live : Set ℤ) :=
    s.loc 0 = (rows : ℤ) ∧ s.loc 1 = (ids : ℤ) ∧ s.loc 2 = (products : ℤ) ∧
    s.loc 3 = (count : ℤ) ∧ s.loc 4 = (j : ℤ) ∧ r ⊆ live ∧
    OracleWalshInitializedRange live rows ((2*j : ℕ) : ℤ) ∧
    (∀ i < j, s.mem (rows+2*i) = μ (ids+i) ∧ s.mem (rows+2*i+1) = μ (products+i)) ∧
    SameOutside μ s.mem rows (2*count)
  unfold selectorHighNativeContributionPackBody at h ⊢
  suffices hs : ∃ ready, OracleNativeInitializedExec lim P d
      (.for 4 (v 3) selectorHighNativeContributionPackStep)
      ⟨frame [rows,ids,products,count],μ⟩ out t r ready ∧ Inv count out ready by
    obtain ⟨ready,hTrace,_,_,_,_,_,_,hLive,hRows,hFrame⟩ := hs
    exact ⟨ready,hTrace,hLive,hRows,hFrame⟩
  refine oracleNativeFor_initialized (m := count) _ _ Inv h ?_ ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,Set.Subset.rfl,by intro i hi hj; simp at hj; omega,
      by intro i hi; omega,fun _ _ => rfl⟩
  · intro j s live hInv
    exact ⟨hInv.2.2.2.2.1,hInv.2.2.2.1,trivial⟩
  · intro j hj a b work live hInv hStep
    obtain ⟨h0,h1,h2,h3,h4,hSubset,hLive,hRows,hFrame⟩ := hInv
    unfold selectorHighNativeContributionPackStep at hStep
    cases hStep with | seq hStore hTail =>
    cases hStore with | store ha hv hf =>
    cases hTail with | store ha' hv' hf' =>
    have hReadID : (ids : ℤ)+j ∈ live :=
      hSubset (hIDs j (by positivity) (by exact_mod_cast hj))
    have hReadProduct : (products : ℤ)+j ∈ live :=
      hSubset (hProducts j (by positivity) (by exact_mod_cast hj))
    let live' := insert ((rows : ℤ)+2*j+1) (insert ((rows : ℤ)+2*j) live)
    have hKeeps : live ⊆ live' := fun z hz => Or.inr (Or.inr hz)
    have hIDApart : Outside rows (2*count) (ids+j) := by
      unfold Apart at hIDsApart
      unfold Outside
      omega
    have hProductApart : Outside rows (2*count) (products+j) := by
      unfold Apart at hProductsApart
      unfold Outside
      omega
    have hIDAddr : ((ids : ℤ)+j).toNat = ids+j := by omega
    have hProdAddr : ((products : ℤ)+j).toNat = products+j := by omega
    have hAddr₀ : ((rows : ℤ)+2*j).toNat = rows+2*j := by omega
    have hAddr₁ : ((rows : ℤ)+2*j+1).toNat = rows+2*j+1 := by omega
    have hStore₀ := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
      ha hv hf (by trivial) (by exact ⟨by trivial,by simpa only [Expr.val,Op.eval,h1,h4] using hReadID⟩)
    have hStore₁ := OracleNativeInitializedExec.store (P := P) (d := d)
      (r := insert ((v 0 +' k 2 *' v 4).val a) live)
      ha' hv' hf' (by trivial)
      (by exact ⟨by trivial,Or.inr (by simpa only [Expr.val,Op.eval,h2,h4] using hReadProduct)⟩)
    have hTrace := hStore₀.seq hStore₁
    refine ⟨live',?_,?_,?_,?_,?_,?_,hSubset.trans hKeeps,?_,?_,?_⟩
    · have hTwo : ((2 : ℕ) : ℤ) = 2 := rfl
      have hOne : ((1 : ℕ) : ℤ) = 1 := rfl
      simpa only [selectorHighNativeContributionPackStep,live',Expr.val,Op.eval,h0,h4,hTwo,hOne] using hTrace
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simpa [Function.update_of_ne] using h3
    · simp [Expr.val,Op.eval,h4]
    · intro i hi hb
      have hj1 : i < 2*((j : ℤ)+1) := by push_cast at hb; omega
      by_cases hprev : i < 2*(j : ℤ)
      · exact hKeeps (hLive i hi (by push_cast; exact hprev))
      · have hi' : i = 2*(j : ℤ) ∨ i = 2*(j : ℤ)+1 := by omega
        rcases hi' with h | h
        · rw [h]; exact Or.inr (Or.inl rfl)
        · rw [h,← add_assoc]; exact Or.inl rfl
    · intro i hi
      simp only [Expr.val,Op.eval,h0,h1,h2,h4]
      change Function.update (Function.update a.mem ((rows : ℤ)+2*j).toNat
        (a.mem ((ids : ℤ)+j).toNat)) ((rows : ℤ)+2*j+1).toNat
        (Function.update a.mem ((rows : ℤ)+2*j).toNat (a.mem ((ids : ℤ)+j).toNat)
          ((products : ℤ)+j).toNat) (rows+2*i) = _ ∧
        Function.update (Function.update a.mem ((rows : ℤ)+2*j).toNat
        (a.mem ((ids : ℤ)+j).toNat)) ((rows : ℤ)+2*j+1).toNat
        (Function.update a.mem ((rows : ℤ)+2*j).toNat (a.mem ((ids : ℤ)+j).toNat)
          ((products : ℤ)+j).toNat) (rows+2*i+1) = _
      have hProdNe : products+j ≠ rows+2*j := by unfold Outside at hProductApart; omega
      rw [hIDAddr,hProdAddr,hAddr₀,hAddr₁,Function.update_of_ne hProdNe]
      by_cases he : i = j
      · subst i
        rw [Function.update_of_ne (by omega),Function.update_self,Function.update_self]
        exact ⟨hFrame _ hIDApart,hFrame _ hProductApart⟩
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact hRows i (by omega)
    · intro z hz
      unfold Outside at hz
      simp only [Expr.val,Op.eval,h0,h1,h2,h4]
      change Function.update (Function.update a.mem ((rows : ℤ)+2*j).toNat _)
        ((rows : ℤ)+2*j+1).toNat _ z = _
      rw [hAddr₀,hAddr₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame z hz

/-- Packing uses a constant number of RAM operations per routed incidence. -/
theorem selectorHighNativeContributionPack_time_le
    {lim : Limits} {P : Program} {d t rows ids products count : ℕ}
    {μ : ℕ → ℤ} {out : State}
    (h : Exec lim P d selectorHighNativeContributionPackBody ⟨frame [rows,ids,products,count],μ⟩ out t) :
    t ≤ 60*count+10 := by
  have loop {dep work : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b work)
      (hCode : code = .while (v 4 <' v 3)
        (selectorHighNativeContributionPackStep ;; .set 4 (v 4 +' k 1)))
      (j : ℕ) (hj : j ≤ count) (hIndex : a.loc 4 = (j : ℤ)) (hCount : a.loc 3 = (count : ℤ)) :
      work ≤ 60*(count-j)+5 := by
    clear h
    induction he generalizing j with
    | @whileFalse dep a c body hs hc =>
      cases hCode
      norm_num [Cond.cost,Expr.cost]
    | @whileTrue dep a mid b c body k₁ k₂ hs hc hStep _ _ ih =>
      cases hCode
      have hj' : j < count := by
        change a.loc 4 < a.loc 3 at hc
        omega
      cases hStep with | seq hBody hInc =>
      unfold selectorHighNativeContributionPackStep at hBody
      cases hBody with | seq hLoad hStore =>
      cases hLoad
      cases hStore
      cases hInc
      have hNext := ih rfl (j+1) (by omega)
        (by simp [Expr.val,Op.eval,hIndex])
        (by simpa [Function.update_of_ne] using hCount)
      norm_num [Cond.cost,Expr.cost] at *
      omega
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorHighNativeContributionPackBody at h
  cases h with | seq init rest =>
  cases init
  have hRest := loop rest rfl 0 (by omega) rfl rfl
  norm_num [Expr.cost] at *
  omega

/-- Pack routed IDs and selected product values, then scatter them into the high slab. -/
def selectorHighNativePackScatterBody (pPack pScatter : ℕ) : Stmt :=
  .call pPack [v 0,v 1,v 2,v 3] 5 ;;
  .call pScatter [v 0,v 3,v 4] 0

theorem selectorHighNativePackScatter_meets
    {lim : Limits} {P : Program} {d entry pPack pScatter rows ids products count hi width : ℕ}
    {μ : ℕ → ℤ} (offset : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighNativePackScatterBody pPack pScatter))
    (hPack : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*count ≤ lim.space) (hIDs : ids+count ≤ lim.space)
    (hProducts : products+count ≤ lim.space) (hSlab : hi+width ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hOffset : ∀ j < count, offset j < width)
    (hData : ∀ j < count, μ (ids+j) = (offset j : ℤ) ∧ μ (products+j) = value j)
    (hValue : ∀ j < count, |value j| ≤ lim.word)
    (hPartial : ∀ j ≤ count, ∀ z < width,
      |μ (hi+z)+∑ b ∈ Finset.range j, (if offset b = z then value b else 0)| ≤ lim.word) :
    Meets lim P entry d [rows,ids,products,count,hi] μ (120*count+31) (fun _ out =>
      (∀ z < width, out (hi+z) = μ (hi+z)+
        ∑ b ∈ Finset.range count, (if offset b = z then value b else 0)) ∧
      ∀ z, Outside rows (2*count) z → Outside hi width z → out z = μ z) := by
  have hIDWords (j : ℕ) (hj : j < count) : |μ (ids+j)| ≤ lim.word := by
    rw [(hData j hj).1,abs_of_nonneg (by positivity)]
    have := hOffset j hj
    omega
  have hProductWords (j : ℕ) (hj : j < count) : |μ (products+j)| ≤ lim.word :=
    (congrArg abs (hData j hj).2).trans_le (hValue j hj)
  have hFirst := selectorHighNativeContributionPack_meets (d := d+1) (μ := μ)
    hPack hSpace hRows hIDs hProducts hIDsApart hProductsApart hIDWords hProductWords
  apply Meets.of_body he
  unfold selectorHighNativePackScatterBody
  refine Ends.callToThen hFirst ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hFrame,hPacked⟩
  have hMidSlab (z : ℕ) (hz : z < width) : mid (hi+z) = μ (hi+z) := by
    apply hFrame
    unfold Apart at hSlabApart
    unfold Outside
    omega
  have hPacked' (j : ℕ) (hj : j < count) :
      mid (rows+2*j) = (offset j : ℤ) ∧ mid (rows+2*j+1) = value j :=
    ⟨(hPacked j hj).1.trans (hData j hj).1,(hPacked j hj).2.trans (hData j hj).2⟩
  have hSecond := selectorHighNativeSparseScatter_meets (d := d+1) (μ := mid)
    offset value hScatter hSpace hRows hSlab hSlabApart hOffset hPacked' hValue
    (fun j hj z hz => by rw [hMidSlab z hz]; exact hPartial j hj z hz)
  refine Ends.callTo hSecond ?_ (by light_side) hDepth (by light_time)
  intro _ out ⟨hFrame',hVals⟩
  exact ⟨fun z hz => by change out (hi+z) = _; rw [hVals z hz,hMidSlab z hz],
    fun z hr hs => (hFrame' z hs).trans (hFrame z hr)⟩

theorem selectorHighNativePackScatter_ownerRoute_initialized
    {lim : Limits} {P : Program} {d t pPack pScatter rows ids products count hi width groups : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (hPack : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hIDs : OracleWalshInitializedRange r ids count)
    (hProducts : OracleWalshInitializedRange r products count)
    (hSlab : OracleWalshInitializedRange r hi width)
    (hData : ∀ j : Fin count,
      let row := ownerRouteIncidencePairEquiv route (order j)
      μ (ids+j.val) = (row.1.val : ℤ) ∧ μ (products+j.val) = rowValue row.1 row.2)
    (h : Exec lim P d (selectorHighNativePackScatterBody pPack pScatter)
      ⟨frame [rows,ids,products,count,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighNativePackScatterBody pPack pScatter)
      ⟨frame [rows,ids,products,count,hi],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
      (∀ z, Outside rows (2*count) z → Outside hi width z → out.mem z = μ z) ∧
      t ≤ 120*count+31 := by
  unfold selectorHighNativePackScatterBody at h ⊢
  cases h with | seq first second =>
  cases first with | @call _ _ mid _ _ _ _ work hArgs he hd first =>
  rw [hPack,Option.some.injEq] at he
  subst_vars
  have hPackTime := selectorHighNativeContributionPack_time_le first
  obtain ⟨live,hPacking,hRows,hPairs,hPackedFrame⟩ :=
    selectorHighNativeContributionPack_initialized (r := r) hIDsApart hProductsApart hIDs hProducts first
  cases second with | @call _ _ after _ _ _ _ work' hArgs' he hd' second =>
  rw [hScatter,Option.some.injEq] at he
  subst_vars
  have hRun : Exec lim P (d+1) selectorHighNativeSparseScatterBody
      ⟨frame [rows,count,hi],mid.mem⟩ after work' := by
    simpa [frame,Expr.val,Function.update_of_ne] using second
  have hScatterTime := selectorHighNativeSparseScatter_time_le hRun
  have hPairData (j : Fin count) :
      let row := ownerRouteIncidencePairEquiv route (order j)
      mid.mem (rows+2*j.val) = (row.1.val : ℤ) ∧
        mid.mem (rows+2*j.val+1) = rowValue row.1 row.2 :=
    ⟨(hPairs j.val j.isLt).1.trans (hData j).1,(hPairs j.val j.isLt).2.trans (hData j).2⟩
  obtain ⟨ready,hScattering,hLive,hScatterFrame,hValues⟩ :=
    selectorHighNativeSparseScatter_ownerRoute_initialized route order rowValue hSlabApart hPairData
      hRows (hSlab.mono hPacking.keeps) hRun
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hPack hd hPacking)
    (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hScatter hd'
      (by simpa [frame,Expr.val,Function.update_of_ne] using hScattering)),hLive,?_,?_,?_⟩
  · intro z
    have hz : Outside rows (2*count) (hi+z.val) := by
      unfold Apart at hSlabApart
      unfold Outside
      have := z.isLt
      omega
    rw [hValues z,hPackedFrame _ hz]
  · intro z hRows hHi
    exact (hScatterFrame z hHi).trans (hPackedFrame z hRows)
  · norm_num [Expr.cost]
    omega

/-- Resume compiled code after a fixed prefix of nonterminating machine steps. -/
private theorem selectorHighSteps_continue {w n : ℕ} {code : List EndStatement.Instr}
    {a b : ThreeSumApsp.WordRam.Cfg w} (h : ThreeSumApsp.WordRam.Steps code n a b) (tail : ℕ) :
    EndStatement.exec code (tail+n) a.pc a.mem = EndStatement.exec code tail b.pc b.mem := by
  induction n generalizing a with
  | zero => obtain rfl := h; rfl
  | succ n ih =>
    obtain ⟨mid,hStep,hRest⟩ := h
    rw [Nat.add_succ,ThreeSumApsp.WordRam.exec_succ_of_step hStep]
    exact ih hRest

/-- The selected-output snapshot supplies the native pack/scatter input.
The verified native suffix runs in the same compiled memory and adds
each routed group sum to the original slab cell. -/
theorem selectorHighCompiledPackScatter_ownerRoute
    {w : ℕ} (S : Setting w) {d t pos stack pPack pScatter rows ids products count hi width groups : ℕ}
    {μ : ℕ → ℤ} {out : State} {m : ℤ → BitVec w} {r ready : Set ℤ}
    {allowed : ℕ → Bool}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (hStart : Start S d (selectorHighNativePackScatterBody pPack pScatter)
      ⟨frame [rows,ids,products,count,hi],μ⟩ pos stack m)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : r ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePackScatterBody pPack pScatter) = true)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart ids count rows (2*count)) (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hIDs : OracleWalshInitializedRange r ids count)
    (hProducts : OracleWalshInitializedRange r products count) (hSlab : OracleWalshInitializedRange r hi width)
    (hIDsFit : ids+count ≤ S.lim.space) (hProductsFit : products+count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hData : ∀ j : Fin count,
      let row := ownerRouteIncidencePairEquiv route (order j)
      (m ((ids+j.val : ℕ) : ℤ)).toInt = (row.1.val : ℤ) ∧
      (m ((products+j.val : ℕ) : ℤ)).toInt = rowValue row.1 row.2)
    (hRun : Exec S.lim S.P d (selectorHighNativePackScatterBody pPack pScatter)
      ⟨frame [rows,ids,products,count,hi],μ⟩ out t) :
    ∃ next n final, n ≤ stepsPerStep S.disp*(120*count+31) ∧
      (∀ tail, EndStatement.exec S.code (tail+n) pos m =
        EndStatement.exec S.code tail (pos+(selectorHighNativePackScatterBody pPack pScatter).size S.F) next) ∧
      OracleWordInitializationTrace S.code n ⟨pos,m⟩ ready final ∧
      OracleWalshInitializedRange final hi width ∧
      ∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = m ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g) := by
  have hRead (a : ℕ) (ha : a < S.lim.space) : (m (a : ℤ)).toInt = μ a := by
    rw [hStart.rel.mem a ha]
    exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hStart.bounded.2 a))
  have hWords (j : Fin count) :
      let row := ownerRouteIncidencePairEquiv route (order j)
      μ (ids+j.val) = (row.1.val : ℤ) ∧ μ (products+j.val) = rowValue row.1 row.2 := by
    have hj := j.isLt
    exact ⟨(hRead _ (by omega)).symm.trans (hData j).1,
      (hRead _ (by omega)).symm.trans (hData j).2⟩
  obtain ⟨live,hTrace,hLive,hValues,_,hTime⟩ :=
    selectorHighNativePackScatter_ownerRoute_initialized route order rowValue hPack hScatter
      hIDsApart hProductsApart hSlabApart hIDs hProducts hSlab hWords hRun
  obtain ⟨next,n,final,F,hMachine,_,hFinal⟩ :=
    oracleCompilerTracked_sim S hTrace hProc hCalls pos stack m ready hStart hFrame hZero hNeg hReady
  refine ⟨next,n,final,F.le.trans (Nat.mul_le_mul_left _ hTime),
    selectorHighSteps_continue F.run,hMachine,hLive.mono hFinal,?_⟩
  intro z
  have hz := z.isLt
  rw [F.rel.mem _ (by omega),hStart.rel.mem _ (by omega),hValues z]
  exact BitVec.ofInt_add _ _

/-- The absolute mass for one destination controls every prefix of
the sparse incidence stream, independently of its emission order. -/
theorem selectorHighSparsePrefix_abs_le
    (offset : ℕ → ℕ) (value : ℕ → ℤ) (initial : ℤ)
    {count j z : ℕ} (hj : j ≤ count) :
    |initial+∑ b ∈ Finset.range j, (if offset b = z then value b else 0)| ≤
      |initial|+∑ b ∈ Finset.range count, (if offset b = z then |value b| else 0) := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [apply_ite abs,abs_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
  intro b _ _
  split <;> positivity

/-- Reindex the absolute mass of a sparse owner stream by its destination. -/
theorem selectorHighOwnerRoute_absSum
    {count width groups : ℕ} (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (offset : ℕ → ℕ) (value : ℕ → ℤ)
    (hOffset : ∀ b : Fin count,
      offset b.val = (ownerRouteIncidencePairEquiv route (order b)).1.val)
    (hValue : ∀ b : Fin count,
      let owner := ownerRouteIncidencePairEquiv route (order b)
      value b.val = rowValue owner.1 owner.2)
    (z : Fin width) :
    (∑ b ∈ Finset.range count, (if offset b = z.val then |value b| else 0)) =
      ∑ g : ↥(route z), |rowValue z g| := by
  classical
  let e := order.trans (ownerRouteIncidencePairEquiv route)
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ x : (Σ q : Fin width, ↥(route q)),
        if x.1.val = z.val then |rowValue x.1 x.2| else 0 :=
      Fintype.sum_equiv e _ _ (fun b => by
        rw [hOffset b,hValue b]
        rfl)
    _ = ∑ q : Fin width, ∑ g : ↥(route q),
        if q.val = z.val then |rowValue q g| else 0 := Fintype.sum_sigma _
    _ = _ := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro q _ hq
        have hne : q.val ≠ z.val := fun he => hq (Fin.ext he)
        simp [hne]
      · simp

/-- The mass at one owner destination bounds every native scatter prefix. -/
theorem selectorHighOwnerRoute_prefixWord
    {count width groups : ℕ} (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (offset : ℕ → ℕ) (value : ℕ → ℤ)
    (hOffset : ∀ b : Fin count,
      offset b.val = (ownerRouteIncidencePairEquiv route (order b)).1.val)
    (hValue : ∀ b : Fin count,
      let owner := ownerRouteIncidencePairEquiv route (order b)
      value b.val = rowValue owner.1 owner.2)
    (initial : Fin width → ℤ) (word : ℤ)
    (hMass : ∀ z, |initial z|+∑ g : ↥(route z), |rowValue z g| ≤ word)
    (j : ℕ) (hj : j ≤ count) (z : Fin width) :
    |initial z+∑ b ∈ Finset.range j, (if offset b = z.val then value b else 0)| ≤ word := by
  refine (selectorHighSparsePrefix_abs_le offset value (initial z) hj).trans ?_
  rw [selectorHighOwnerRoute_absSum route order rowValue offset value hOffset hValue z]
  exact hMass z

open Classical in
/-- Owner compression cannot increase total absolute contribution at a
request. Apply the same selector to absolute base values, then use the
exact owner readout to count each incident base once. -/
theorem selectorHighOwnerCoefficient_absMass
    {B G Q Tag Job : Type*} {K : G → Type*}
    [Fintype B] [Fintype G] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) :
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j|) ≤
      ∑ b, if incident q b then |value b (request q) j| else 0 := by
  let magnitude := fun b c job => |value b c job|
  rw [← alignedOwnerCoefficientProduct_readout copied key route request select magnitude
    incident owner hcopy hselect hroute q j]
  apply Finset.sum_le_sum
  intro g _
  simp only [alignedOwnerCoefficientProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  by_cases hk : select q g.val k
  · simp only [if_pos hk,one_mul,alignedCompressedOwnerValue,magnitude]
    exact Finset.abs_sum_le_sum_abs _ _
  · simp [hk]

open Classical in
/-- Redistribution does not increase total absolute mass. The same
nonnegative LCM weights applied to absolute labels dominate every table entry. -/
theorem selectorHighRankMajor_redistributedAbsMass
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (observe : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let H := Fintype.card (alignedBasePrivateSites query)
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites query).card a t observe
    (∑ i : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      |(alignedCappedZetaTable sites cap seed).get (rank (alignedAnchorCappedBase sites cap query a hc i))|) ≤
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv query).symm u).val| := by
  intro H rank seed
  let anchor := alignedAnchorCappedBase sites cap query a hc
  let absSeed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H)
    (ordinaryLeafSites query).card a t (fun u => |observe u|)
  have hEntry (i : AlignedHighBoxKey (alignedBasePrivateSites query) a) :
      |(alignedCappedZetaTable sites cap seed).get (rank (anchor i))| ≤
        (alignedCappedZetaTable sites cap absSeed).get (rank (anchor i)) := by
    dsimp only [seed,absSeed]
    unfold rank anchor
    rw [alignedCappedZetaTable_correct,alignedCappedZetaTable_correct,Equiv.symm_apply_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    unfold alignedSharedScaledRedistributionSeed
    dsimp only
    split_ifs
    · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    · simp
  calc
    _ ≤ ∑ i, (alignedCappedZetaTable sites cap absSeed).get (rank (anchor i)) :=
      Finset.sum_le_sum fun i _ => hEntry i
    _ = _ := alignedSharedRedistribution_lcmKeySum sites cap query a t hat (fun u => |observe u|) hc

open Classical in
/-- For an anchored owner query, bound the owner rows by the absolute mass of its anchor entries. -/
theorem selectorHighOwnerCoefficient_absMass_le_anchors
    {B G Q Tag Job : Type*} {K : G → Type*} {A : Q → Type*}
    [∀ q, Fintype (A q)] [Fintype B] [Fintype G] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (anchor : ∀ q, A q ↪ B) (owner : Q → B → G)
    (hcopy : ∀ q b, b ∈ Set.range (anchor q) → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ b ∈ Set.range (anchor q) ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) :
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j|) ≤ ∑ a, |value (anchor q a) (request q) j| := by
  have hMass := selectorHighOwnerCoefficient_absMass copied key route request select value
    (fun q b => b ∈ Set.range (anchor q)) owner hcopy hselect hroute q j
  apply hMass.trans
  apply le_of_eq
  symm
  apply Fintype.sum_of_injective (anchor q) (anchor q).injective
  · intro b hb
    exact if_neg hb
  · intro a
    exact (if_pos (show (anchor q) a ∈ Set.range (anchor q) from ⟨a,rfl⟩)).symm

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- The published signed rank-major bank supplies the owner-row absolute
bound, with the actual redistribution rather than unweighted labels. -/
theorem selectorHighRankMajor_ownerAbsMass
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Query → I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (raw : Tag → Job → (I → Option (Bool × Bool)) → ℤ)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job)
    (hc : ∀ u (i : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm i).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group)
    (hCopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b)
    (hSelect : ∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g))
    (hRoute : ∀ u g k, select u g k → g ∈ route u) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites (query q))
    let observe := raw (request q) col
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites (query q)).card a t observe
    let value := fun b tag j => mem (base tag+jobs*(rank b).val+jobIndex j)
    (∀ i : Fin count, mem (base (request q)+jobs*i.val+jobIndex col) = (alignedCappedZetaTable sites cap seed).get i) →
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv (query q)).symm u).val| := by
  intro count rank H observe seed value hTable
  let anchor (u : Query) := alignedAnchorCappedBase sites cap (query u) a (hc u)
  have hOwner := selectorHighOwnerCoefficient_absMass_le_anchors copied key route request select
    value anchor owner hCopy hSelect hRoute q col
  refine hOwner.trans ?_
  have hBank :
      (∑ i : AlignedHighBoxKey (alignedBasePrivateSites (query q)) a,
        |value (anchor q i) (request q) col|) =
      ∑ i : AlignedHighBoxKey (alignedBasePrivateSites (query q)) a,
        |(alignedCappedZetaTable sites cap seed).get (rank (anchor q i))| := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg abs (hTable (rank (anchor q i)))
  rw [hBank]
  exact selectorHighRankMajor_redistributedAbsMass sites cap (query q) a t hat observe (hc q)

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- The regional rank-major bank obeys the absolute dictionary bound
with its actual raw operands and common LCM scale. -/
theorem selectorHighRankMajor_regionalAbsMass
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {M k : ℕ} {Region : Type*} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (QL QR : Query → WalshBandBlock M k) (normalL normalR aL aR : Query → Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (regionSites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (hat : a ≤ t)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) (sourceGates : Bool := false) :
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u) (normalL u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QL u))ᵀ *ᵥ walshVectorEquiv k (aR u))))
      (highWalshQueryHalf (QR u) (normalR u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QR u))ᵀ *ᵥ walshVectorEquiv k (aL u)))) ∘
        position.symm
    let operands := if sourceGates then
      walshRegionalSourceGatedOperands good Γ Ξ left right
        shiftsL shiftsR regions regionSites capL capR i j run
      else selectorHighCachedRegionalRawOperands good Γ Ξ left right (QL q) (QR q)
        shiftsL shiftsR regions regionSites capL capR i j run true
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a t observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      (Nat.lcmUpto (2*M) : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv (query q)).symm u).val| := by
  intro query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  let signsL := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QL q))ᵀ *ᵥ walshVectorEquiv k (aR q))
  let signsR := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QR q))ᵀ *ᵥ walshVectorEquiv k (aL q))
  have hCounts : Fintype.card (alignedBasePrivateSites (query q)) = 2*M ∧
      (ordinaryLeafSites (query q)).card = 2*k :=
    highWalshQuery_sharedCounts position (QL q) (QR q) (normalL q) (normalR q) signsL signsR
  have hMass := selectorHighRankMajor_ownerAbsMass sites cap query a t hat (fun _ _ => observe)
    mem base jobs jobIndex q col hc copied key route request select owner hCopy hSelect hRoute
    (by intro b; rw [hCounts.1,hCounts.2]; exact hTable b)
  simpa only [hCounts.1] using hMass

open Classical in
/-- Identify the absolute mass of scheduled owner rows with a bound on
a dictionary of distinct base terms. The embedding accounts for every
incident base once and permits the dictionary to contain extra terms. -/
theorem selectorHighOwnerCoefficient_absMass_le_dictionary
    {B G Q Tag Job Label : Type*} {K : G → Type*}
    [Fintype B] [Fintype G] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) (labels : Finset Label) (term : Label → ℤ)
    (embed : ↥(Finset.univ.filter (incident q)) ↪ Label)
    (hLabels : ∀ b, embed b ∈ labels)
    (hValue : ∀ b, value b.val (request q) j = term (embed b)) :
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j|) ≤ ∑ l ∈ labels, |term l| := by
  apply (selectorHighOwnerCoefficient_absMass copied key route request select value incident owner
    hcopy hselect hroute q j).trans
  let active := Finset.univ.filter (incident q)
  change (∑ b ∈ Finset.univ, if incident q b then |value b (request q) j| else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ b ∈ active, |value b (request q) j|) ≤ _
  calc
    _ = ∑ b ∈ active.attach, |value b.val (request q) j| := (Finset.sum_attach _ _).symm
    _ = ∑ b ∈ active.attach, |term (embed b)| :=
      Finset.sum_congr rfl (fun b _ => congrArg abs (hValue b))
    _ = ∑ l ∈ active.attach.map embed, |term l| := (Finset.sum_map active.attach embed (fun l => |term l|)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => by obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp h; exact hLabels b)
      (fun _ _ _ => abs_nonneg _)

/-- Run the shift's contribution producer and consume its emitted row count. -/
def selectorHighNativeOwnerPassBody (pProduce pScatter : ℕ) : Stmt :=
  .call pProduce [v 0,v 1,v 2] 3 ;;
  .call pScatter [v 0,v 3,v 2] 0

/-- Publish the current tile's selector-output arrays for the owner pass. -/
def selectorHighNativeOwnerDescriptorBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (v 2) ;;
  .store (v 0 +' k 2) (v 3)

theorem selectorHighNativeOwnerDescriptor_exec
    {lim : Limits} {P : Program} {d entry desc ids products count : ℕ} {μ : ℕ → ℤ}
    {live : Set ℤ}
    (he : P[entry]? = some selectorHighNativeOwnerDescriptorBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDesc : desc+3 ≤ lim.space)
    (_hIDs : ids ≤ lim.space) (_hProducts : products ≤ lim.space) (_hCount : count ≤ lim.space) :
    ∃ out t ready, OracleNativeInitializedExec lim P d selectorHighNativeOwnerDescriptorBody
      ⟨frame [desc,ids,products,count],μ⟩ out t live ready ∧ t ≤ 30 ∧
      OracleWalshInitializedRange ready desc 3 ∧ SameOutside μ out.mem desc 3 ∧
      out.mem desc = (ids : ℤ) ∧ out.mem (desc+1) = (products : ℤ) ∧
      out.mem (desc+2) = (count : ℤ) := by
  have h₁ : ((desc : ℤ)+1).toNat = desc+1 := by omega
  have h₂ : ((desc : ℤ)+2).toNat = desc+2 := by omega
  have hMeets : Meets lim P entry d [desc,ids,products,count] μ 30 (fun _ out =>
      SameOutside μ out desc 3 ∧ out desc = (ids : ℤ) ∧
      out (desc+1) = (products : ℤ) ∧ out (desc+2) = (count : ℤ)) := by
    apply Meets.of_body he
    unfold selectorHighNativeOwnerDescriptorBody
    light_store desc (ids : ℤ)
    light_store (desc+1) (products : ℤ) using h₁
    light_store (desc+2) (count : ℤ) using h₂
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      simp [Function.update_of_ne (show z ≠ desc+2 by omega),
        Function.update_of_ne (show z ≠ desc+1 by omega),
        Function.update_of_ne (show z ≠ desc by omega)]
    · simp
  obtain ⟨body,hCode,out,t,hExec,hTime,hOut⟩ := hMeets
  rw [he,Option.some.injEq] at hCode
  subst body
  refine ⟨out,t,insert ((desc : ℤ)+2) (insert ((desc : ℤ)+1) (insert (desc : ℤ) live)),?_,hTime,?_,hOut⟩
  · unfold selectorHighNativeOwnerDescriptorBody at hExec ⊢
    cases hExec with | seq hA hRest =>
    cases hRest with | seq hB hC =>
    cases hA with | store ha va fa =>
    cases hB with | store hb vb fb =>
    cases hC with | store hc vc fc =>
    exact .seq (.store ha va fa trivial trivial)
      (.seq (.store hb vb fb (by trivial) trivial) (.store hc vc fc (by trivial) trivial))
  · intro j hj hJ
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp

/-- Adapt a tile's separate ID and product arrays to the owner-pass row ABI.
The descriptor contains the ID base, product base and row count in that order. -/
def selectorHighNativePackedOwnerProducerBody (pPack : ℕ) : Stmt :=
  .set 4 (M (v 1 +' k 2)) ;;
  .call pPack [v 0,M (v 1),M (v 1 +' k 1),v 4] 3 ;;
  .set 0 (v 4)

theorem selectorHighNativePackedOwnerProducer_meets
    {lim : Limits} {P : Program} {d entry pPack rows desc hi ids products count : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hp : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDesc : desc+3 ≤ lim.space)
    (hRows : rows+2*count ≤ lim.space) (hIDs : ids+count ≤ lim.space)
    (hProducts : products+count ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hIDBase : μ desc = (ids : ℤ)) (hProductBase : μ (desc+1) = (products : ℤ))
    (hCount : μ (desc+2) = (count : ℤ))
    (hIDWords : ∀ j < count, |μ (ids+j)| ≤ lim.word)
    (hProductWords : ∀ j < count, |μ (products+j)| ≤ lim.word) :
    Meets lim P entry d [rows,desc,hi] μ (60*count+50)
      (fun ret out => ret = (count : ℤ) ∧ SameOutside μ out rows (2*count) ∧
        ∀ j < count, out (rows+2*j) = μ (ids+j) ∧ out (rows+2*j+1) = μ (products+j)) := by
  have hPack := selectorHighNativeContributionPack_meets (d := d+1) hp hSpace hRows hIDs
    hProducts hIDsApart hProductsApart hIDWords hProductWords
  have hCountWord : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighNativePackedOwnerProducerBody
  have hReadCount : μ ((desc : ℤ)+2).toNat = (count : ℤ) := by
    rw [show ((desc : ℤ)+2).toNat = desc+2 by omega, hCount]
  light_set (count : ℤ) using hReadCount
  refine Ends.callToThen hPack ?_ ?_ hDepth (by light_time)
  · intro ret mem hMem
    light_set (count : ℤ)
    exact ⟨rfl,hMem⟩
  · constructor
    · intro e h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [Limits.Addr,abs_le] <;> omega
    · simp [hIDBase,hProductBase]

theorem selectorHighNativePackedOwnerProducer_initialized
    {lim : Limits} {P : Program} {d t pPack rows desc hi ids products count : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hp : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hDesc : OracleWalshInitializedRange live desc 3)
    (hIDs : OracleWalshInitializedRange live ids count)
    (hProducts : OracleWalshInitializedRange live products count)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hIDBase : μ desc = (ids : ℤ)) (hProductBase : μ (desc+1) = (products : ℤ))
    (hCount : μ (desc+2) = (count : ℤ))
    (h : Exec lim P d (selectorHighNativePackedOwnerProducerBody pPack)
      ⟨frame [rows,desc,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighNativePackedOwnerProducerBody pPack)
      ⟨frame [rows,desc,hi],μ⟩ out t live ready ∧
      out.loc 0 = (count : ℤ) ∧ OracleWalshInitializedRange ready rows ((2*count : ℕ) : ℤ) ∧
      SameOutside μ out.mem rows (2*count) ∧
      (∀ j < count, out.mem (rows+2*j) = μ (ids+j) ∧
        out.mem (rows+2*j+1) = μ (products+j)) ∧ t ≤ 60*count+50 := by
  have hReadCount : μ ((desc : ℤ)+2).toNat = (count : ℤ) := by
    rw [show ((desc : ℤ)+2).toNat = desc+2 by omega, hCount]
  unfold selectorHighNativePackedOwnerProducerBody at h ⊢
  cases h with | seq hSet hRest =>
  cases hSet with | set hs =>
  cases hRest with | seq hCall hRet =>
  cases hCall with | @call _ _ mid _ _ _ _ work hArgs hCode hd hCall =>
  rw [hp,Option.some.injEq] at hCode
  subst_vars
  have hPack : Exec lim P (d+1) selectorHighNativeContributionPackBody
      ⟨frame [rows,ids,products,count],μ⟩ mid work := by
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hIDBase,hProductBase,hReadCount] using hCall
  obtain ⟨ready,hTrack,hRows,hData,hFrame⟩ :=
    selectorHighNativeContributionPack_initialized hIDsApart hProductsApart hIDs hProducts hPack
  have hWork := selectorHighNativeContributionPack_time_le hPack
  cases hRet with | set hr =>
  refine ⟨ready,.seq (.set hs ?_) (.seq (.call (σ' := mid) hArgs ?_ hp hd ?_) (.set hr trivial)),
    ?_,hRows,hFrame,hData,?_⟩
  · change (True ∧ True) ∧ (desc : ℤ)+2 ∈ live
    exact ⟨by trivial,hDesc 2 (by decide) (by decide)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl | rfl | rfl | rfl
    · trivial
    · change True ∧ (desc : ℤ) ∈ live
      exact ⟨trivial,by simpa using hDesc 0 (by decide) (by decide)⟩
    · change (True ∧ True) ∧ (desc : ℤ)+1 ∈ live
      exact ⟨by trivial,hDesc 1 (by decide) (by decide)⟩
    · trivial
  · simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hIDBase,hProductBase,hReadCount] using hTrack
  · simp [Expr.val,Op.eval,frame,Function.update_of_ne,hReadCount]
  · norm_num [Expr.cost]
    omega

/-- The native owner pass runs whenever its producer publishes the routed rows
and their absolute mass fits together with the incoming accumulator. -/
theorem selectorHighNativeOwnerPass_meets
    {lim : Limits} {P : Program}
    {d entry pProduce pScatter rows shift count hi width groups producerFuel : ℕ} {μ : ℕ → ℤ}
    (offset : ℕ → ℕ) (value : ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*count ≤ lim.space) (hSlab : hi+width ≤ lim.space)
    (hApart : Apart rows (2*count) hi width)
    (hOutside : ∀ z, keep z → Outside hi width z)
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (hOffset : ∀ b : Fin count,
      offset b.val = (ownerRouteIncidencePairEquiv route (order b)).1.val)
    (hRow : ∀ b : Fin count,
      let owner := ownerRouteIncidencePairEquiv route (order b)
      value b.val = rowValue owner.1 owner.2)
    (hValue : ∀ j < count, |value j| ≤ lim.word)
    (hMass : ∀ z : Fin width,
      |μ (hi+z.val)|+∑ g : ↥(route z), |rowValue z g| ≤ lim.word)
    (hProducer : Meets lim P pProduce (d+1) [rows,shift,hi] μ producerFuel (fun ret mid =>
      ret = (count : ℤ) ∧
      (∀ j < count, mid (rows+2*j) = (offset j : ℤ) ∧ mid (rows+2*j+1) = value j) ∧
      (∀ z < width, mid (hi+z) = μ (hi+z)) ∧
      (∀ z, keep z → mid z = μ z))) :
    Meets lim P entry d [rows,shift,hi] μ (producerFuel+60*count+26) (fun _ out =>
      (∀ z < width, out (hi+z) = μ (hi+z)+
        ∑ b ∈ Finset.range count, (if offset b = z then value b else 0)) ∧
      ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorHighNativeOwnerPassBody
  refine Ends.callToThen hProducer ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hCount,hData,hFrame,hKeep⟩
  subst ret
  have hSecond := selectorHighNativeSparseScatter_meets (d := d+1) (μ := mid)
    offset value hScatter hSpace hRows hSlab hApart
    (fun j hj => (hOffset ⟨j,hj⟩).trans_lt (ownerRouteIncidencePairEquiv route (order ⟨j,hj⟩)).1.isLt)
    hData hValue (fun j hj z hz => by
      rw [hFrame z hz]
      exact selectorHighOwnerRoute_prefixWord route order rowValue offset value hOffset hRow
        (fun z => μ (hi+z.val)) lim.word hMass j hj ⟨z,hz⟩)
  refine Ends.callTo hSecond ?_ (by light_side) hDepth (by light_time)
  intro _ out ⟨hRest,hCells⟩
  exact ⟨fun z hz => (hCells z hz).trans (by rw [hFrame z hz]),
    fun z hz => (hRest z (hOutside z hz)).trans (hKeep z hz)⟩

theorem selectorHighNativeOwnerPass_initialized
    {lim : Limits} {P : Program} {d t pProduce pScatter rows shift count hi width groups producerFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {producer : Stmt}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ)
    (keep : ℕ → Prop) (keepOutside : ∀ z, keep z → Outside hi width z)
    (hApart : Apart rows (2*count) hi width)
    (hProduce : P[pProduce]? = some producer)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hSlab : OracleWalshInitializedRange r hi width)
    (h : Exec lim P d (selectorHighNativeOwnerPassBody pProduce pScatter)
      ⟨frame [rows,shift,hi],μ⟩ out t)
    (hRows : ∀ (mid : State) work,
      Exec lim P (d+1) producer ⟨frame [rows,shift,hi],μ⟩ mid work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) producer
        ⟨frame [rows,shift,hi],μ⟩ mid work r live ∧ mid.loc 0 = (count : ℤ) ∧
        OracleWalshInitializedRange live rows ((2*count : ℕ) : ℤ) ∧
        (∀ j : Fin count, let row := ownerRouteIncidencePairEquiv route (order j)
          mid.mem (rows+2*j.val) = (row.1.val : ℤ) ∧
          mid.mem (rows+2*j.val+1) = rowValue row.1 row.2) ∧
        (∀ z : Fin width, mid.mem (hi+z.val) = μ (hi+z.val)) ∧
        (∀ z, keep z → mid.mem z = μ z) ∧ work ≤ producerFuel) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighNativeOwnerPassBody pProduce pScatter)
      ⟨frame [rows,shift,hi],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
      (∀ z, keep z → out.mem z = μ z) ∧
      t ≤ producerFuel+60*count+20 := by
  unfold selectorHighNativeOwnerPassBody at h ⊢
  cases h with | seq first second =>
  cases first with | @call _ _ mid _ _ _ _ work hArgs he hd first =>
  rw [hProduce,Option.some.injEq] at he
  subst_vars
  obtain ⟨live,hProd,hCount,hRowsLive,hData,hFrame,hKeep,hProducerTime⟩ := hRows mid work first
  cases second with | @call _ _ after _ _ _ _ work' hArgs' he hd' second =>
  rw [hScatter,Option.some.injEq] at he
  subst_vars
  have hRun : Exec lim P (d+1) selectorHighNativeSparseScatterBody
      ⟨frame [rows,count,hi],mid.mem⟩ after work' := by
    simpa [frame,Expr.val,Function.update_of_ne,hCount] using second
  have hScatterTime := selectorHighNativeSparseScatter_time_le hRun
  obtain ⟨ready,hTrack,hLive,hOutside,hValues⟩ :=
    selectorHighNativeSparseScatter_ownerRoute_initialized route order rowValue hApart hData
      hRowsLive (hSlab.mono hProd.keeps) hRun
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hProduce hd hProd)
    (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hScatter hd'
      (by simpa [frame,Expr.val,Function.update_of_ne,hCount] using hTrack)),hLive,?_,?_,?_⟩
  · intro z
    rw [hValues z,hFrame z]
  · intro z hz
    exact (hOutside z (keepOutside z hz)).trans (hKeep z hz)
  · norm_num [Expr.cost]
    omega

/-- Execute one native tile from its initialized descriptor and selector outputs. -/
theorem selectorHighNativePackedOwnerPass_exec
    {lim : Limits} {P : Program}
    {d entry pProduce pPack pScatter rows desc ids products count hi width groups : ℕ}
    {μ : ℕ → ℤ} {live : Set ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hEntry : P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescFit : desc+3 ≤ lim.space) (hRowsFit : rows+2*count ≤ lim.space)
    (hIDsFit : ids+count ≤ lim.space) (hProductsFit : products+count ≤ lim.space)
    (hSlabFit : hi+width ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hKeepRows : ∀ z, keep z → Outside rows (2*count) z)
    (hKeepSlab : ∀ z, keep z → Outside hi width z)
    (hDesc : OracleWalshInitializedRange live desc 3)
    (hIDs : OracleWalshInitializedRange live ids count)
    (hProducts : OracleWalshInitializedRange live products count)
    (hSlab : OracleWalshInitializedRange live hi width)
    (hIDBase : μ desc = (ids : ℤ)) (hProductBase : μ (desc+1) = (products : ℤ))
    (hCount : μ (desc+2) = (count : ℤ))
    (hData : ∀ b : Fin count, let owner := ownerRouteIncidencePairEquiv route (order b)
      μ (ids+b.val) = (owner.1.val : ℤ) ∧ μ (products+b.val) = rowValue owner.1 owner.2)
    (hMass : ∀ z : Fin width, |μ (hi+z.val)|+∑ g : ↥(route z), |rowValue z g| ≤ lim.word) :
    ∃ out t ready, OracleNativeInitializedExec lim P d
      (selectorHighNativeOwnerPassBody pProduce pScatter)
      ⟨frame [rows,desc,hi],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
      (∀ z, keep z → out.mem z = μ z) ∧ t ≤ 120*count+70 := by
  let offset (b : ℕ) := if hb : b < count then
    (ownerRouteIncidencePairEquiv route (order ⟨b,hb⟩)).1.val else 0
  let value (b : ℕ) := μ (products+b)
  have hIndex (b : Fin count) : offset b.val =
      (ownerRouteIncidencePairEquiv route (order b)).1.val := by simp [offset,b.isLt]
  have hValue (b : Fin count) : let owner := ownerRouteIncidencePairEquiv route (order b)
      value b.val = rowValue owner.1 owner.2 := (hData b).2
  have hNow (b : ℕ) (hb : b < count) : |value b| ≤ lim.word := by
    let owner := ownerRouteIncidencePairEquiv route (order ⟨b,hb⟩)
    rw [show value b = rowValue owner.1 owner.2 from hValue ⟨b,hb⟩]
    have hOne := Finset.single_le_sum (f := fun g : ↥(route owner.1) => |rowValue owner.1 g|)
      (fun g _ => abs_nonneg _) (Finset.mem_univ owner.2)
    linarith [hMass owner.1,abs_nonneg (μ (hi+owner.1.val))]
  have hIDWords (b : ℕ) (hb : b < count) : |μ (ids+b)| ≤ lim.word := by
    rw [(hData ⟨b,hb⟩).1,abs_of_nonneg (by positivity)]
    have := (ownerRouteIncidencePairEquiv route (order ⟨b,hb⟩)).1.isLt
    omega
  have hSlabOutside (z : ℕ) (hz : z < width) : Outside rows (2*count) (hi+z) := by
    unfold Outside
    unfold Apart at hSlabApart
    omega
  have hProducer := selectorHighNativePackedOwnerProducer_meets (d := d+1) (μ := μ) (hi := hi)
    hProduce hPack hDepth hSpace hDescFit hRowsFit hIDsFit hProductsFit hIDsApart hProductsApart
    hIDBase hProductBase hCount hIDWords hNow
  have hProducerRoute : Meets lim P pProduce (d+1) [rows,desc,hi] μ (60*count+50)
      (fun ret mid => ret = (count : ℤ) ∧
        (∀ b < count, mid (rows+2*b) = (offset b : ℤ) ∧ mid (rows+2*b+1) = value b) ∧
        (∀ z < width, mid (hi+z) = μ (hi+z)) ∧ (∀ z, keep z → mid z = μ z)) := by
    obtain ⟨body,hCode,mid,work,hRun,hTime,hRet,hFrame,hRows⟩ := hProducer
    exact ⟨body,hCode,mid,work,hRun,hTime,hRet,
      (fun b hb => ⟨(hRows b hb).1.trans ((hData ⟨b,hb⟩).1.trans (by rw [hIndex ⟨b,hb⟩])),
        (hRows b hb).2⟩),
      (fun z hz => hFrame _ (hSlabOutside z hz)),fun z hz => hFrame _ (hKeepRows z hz)⟩
  obtain ⟨body,hCode,out,t,hRun,_,_⟩ := selectorHighNativeOwnerPass_meets offset value keep
    hEntry hScatter (by omega) hSpace hRowsFit hSlabFit hSlabApart hKeepSlab
    route order rowValue hIndex hValue hNow hMass hProducerRoute
  rw [hEntry,Option.some.injEq] at hCode
  subst body
  obtain ⟨ready,hTrack,hReady,hValues,hKeep,hTime⟩ :=
    selectorHighNativeOwnerPass_initialized (producerFuel := 60*count+50)
      route order rowValue keep hKeepSlab hSlabApart hProduce hScatter hSlab hRun
      (fun mid work hExec => by
        obtain ⟨ready,hTrack,hRet,hRows,hFrame,hData',hTime⟩ :=
          selectorHighNativePackedOwnerProducer_initialized hPack hDesc hIDs hProducts
            hIDsApart hProductsApart hIDBase hProductBase hCount hExec
        exact ⟨ready,hTrack,hRet,hRows,
          (fun b => ⟨(hData' b.val b.isLt).1.trans (hData b).1,
            (hData' b.val b.isLt).2.trans (hData b).2⟩),
          (fun z => hFrame _ (hSlabOutside z.val z.isLt)),
          (fun z hz => hFrame _ (hKeepRows z hz)),hTime⟩)
  exact ⟨out,t,ready,hTrack,hReady,hValues,hKeep,by omega⟩

/-- Look up a tile's five prepared arguments. The cell before the slab
stores the base of the immutable argument table. -/
def selectorHighNativeIndexedPreparedTileBody (pPrepared : ℕ) : Stmt :=
  .set 2 (M (v 1 -' k 1) +' k 5 *' v 0) ;;
  .call pPrepared [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),
    M (v 2 +' k 3),M (v 2 +' k 4),v 1] 0

theorem selectorHighNativeIndexedPreparedTile_initialized
    {lim : Limits} {P : Program} {d t pPrepared tile hi bank rows desc ids products count : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {body : Stmt}
    (Post : State → ℕ → Set ℤ → Prop)
    (hPrepared : P[pPrepared]? = some body) (hHi : 0 < hi)
    (hHeader : μ (hi-1) = (bank : ℤ)) (hHeaderLive : (hi : ℤ)-1 ∈ live)
    (hRowLive : OracleWalshInitializedRange live (bank+5*tile) 5)
    (hRows : μ (bank+5*tile) = (rows : ℤ))
    (hDesc : μ (bank+5*tile+1) = (desc : ℤ))
    (hIDs : μ (bank+5*tile+2) = (ids : ℤ))
    (hProducts : μ (bank+5*tile+3) = (products : ℤ))
    (hCount : μ (bank+5*tile+4) = (count : ℤ))
    (hRun : Exec lim P d (selectorHighNativeIndexedPreparedTileBody pPrepared)
      ⟨frame [tile,hi],μ⟩ out t)
    (hTrack : ∀ after work,
      Exec lim P (d+1) body ⟨frame [rows,desc,ids,products,count,hi],μ⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [rows,desc,ids,products,count,hi],μ⟩ after work live next ∧ Post after work next) :
    ∃ next after work, OracleNativeInitializedExec lim P d
      (selectorHighNativeIndexedPreparedTileBody pPrepared) ⟨frame [tile,hi],μ⟩ out t live next ∧
      out.mem = after.mem ∧ t = 30+work ∧ Post after work next := by
  have hHeaderAddr : ((hi : ℤ)-1).toNat = hi-1 := by omega
  have hAddr (i : ℤ) (hNonneg : 0 ≤ i) : ((bank : ℤ)+5*tile+i).toNat = bank+5*tile+i.toNat := by omega
  have hAddr0 : ((bank : ℤ)+5*tile).toNat = bank+5*tile := by omega
  unfold selectorHighNativeIndexedPreparedTileBody at hRun ⊢
  cases hRun with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ after _ _ _ _ work hArgs hCode hDepth hBody =>
  rw [hPrepared,Option.some.injEq] at hCode
  cases hCode
  have hBody' : Exec lim P (d+1) body ⟨frame [rows,desc,ids,products,count,hi],μ⟩ after work := by
    simpa [Expr.val,Op.eval,Function.update_of_ne,hHeaderAddr,hHeader,hAddr 1 (by decide),hAddr 2 (by decide),hAddr 3 (by decide),hAddr 4 (by decide),hAddr0,
      hRows,hDesc,hIDs,hProducts,hCount] using hBody
  obtain ⟨next,hTrace,hPost⟩ := hTrack after work hBody'
  refine ⟨next,after,work,.seq (.set hSet ?_)
    (.call (σ' := after) hArgs ?_ hPrepared hDepth ?_),rfl,?_,hPost⟩
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hHeaderLive
  · have h0 := hRowLive 0 (by decide) (by decide)
    have h1 := hRowLive 1 (by decide) (by decide)
    have h2 := hRowLive 2 (by decide) (by decide)
    have h3 := hRowLive 3 (by decide) (by decide)
    have h4 := hRowLive 4 (by decide) (by decide)
    simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,
      hHeaderAddr,hHeader,Nat.cast_add,Nat.cast_mul] using And.intro h0 ⟨h1,h2,h3,h4⟩
  · simpa [Expr.val,Op.eval,Function.update_of_ne,hHeaderAddr,hHeader,hAddr 1 (by decide),hAddr 2 (by decide),hAddr 3 (by decide),hAddr 4 (by decide),hAddr0,
      hRows,hDesc,hIDs,hProducts,hCount] using hTrace
  · change 9+(21+work) = 30+work
    omega

/-- Publish the descriptor and execute the owner pass for a prepared tile. -/
def selectorHighNativePreparedTileBody (pDesc pOwner : ℕ) : Stmt :=
  .call pDesc [v 1,v 2,v 3,v 4] 6 ;;
  .call pOwner [v 0,v 1,v 5] 0

theorem selectorHighNativePreparedTile_exec
    {lim : Limits} {P : Program}
    {d pDesc entry pProduce pPack pScatter rows desc ids products count hi width groups : ℕ}
    {μ : ℕ → ℤ} {live : Set ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hDescCode : P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescFit : desc+3 ≤ lim.space) (hRowsFit : rows+2*count ≤ lim.space)
    (hIDsFit : ids+count ≤ lim.space) (hProductsFit : products+count ≤ lim.space)
    (hSlabFit : hi+width ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hKeepRows : ∀ z, keep z → Outside rows (2*count) z)
    (hKeepSlab : ∀ z, keep z → Outside hi width z)
    (hDescIDs : Apart desc 3 ids count)
    (hDescProducts : Apart desc 3 products count)
    (hDescSlab : Apart desc 3 hi width)
    (hKeepDesc : ∀ z, keep z → Outside desc 3 z)
    (hIDs : OracleWalshInitializedRange live ids count)
    (hProducts : OracleWalshInitializedRange live products count)
    (hSlab : OracleWalshInitializedRange live hi width)
    (hData : ∀ b : Fin count, let owner := ownerRouteIncidencePairEquiv route (order b)
      μ (ids+b.val) = (owner.1.val : ℤ) ∧ μ (products+b.val) = rowValue owner.1 owner.2)
    (hMass : ∀ z : Fin width, |μ (hi+z.val)|+∑ g : ↥(route z), |rowValue z g| ≤ lim.word) :
    ∃ out t ready, OracleNativeInitializedExec lim P d
      (selectorHighNativePreparedTileBody pDesc entry)
      ⟨frame [rows,desc,ids,products,count,hi],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
      (∀ z, keep z → out.mem z = μ z) ∧ t ≤ 120*count+125 := by
  obtain ⟨mid,work,next,hWrite,hWork,hDesc,hFrame,hIDBase,hProductBase,hCount⟩ :=
    selectorHighNativeOwnerDescriptor_exec (d := d+1) (μ := μ) (live := live)
      hDescCode hSpace hDescFit (by omega : ids ≤ lim.space)
      (by omega : products ≤ lim.space) (by omega : count ≤ lim.space)
  have hID (b : Fin count) : mid.mem (ids+b.val) = μ (ids+b.val) := by
    apply hFrame
    unfold Outside
    unfold Apart at hDescIDs
    omega
  have hProduct (b : Fin count) : mid.mem (products+b.val) = μ (products+b.val) := by
    apply hFrame
    unfold Outside
    unfold Apart at hDescProducts
    omega
  have hBase (z : Fin width) : mid.mem (hi+z.val) = μ (hi+z.val) := by
    apply hFrame
    unfold Outside
    unfold Apart at hDescSlab
    omega
  obtain ⟨out,time,ready,hRun,hLive,hValues,hKeeps,hTime⟩ :=
    selectorHighNativePackedOwnerPass_exec (d := d+1) route order rowValue keep
      hEntry hProduce hPack hScatter hDepth hSpace hDescFit hRowsFit hIDsFit hProductsFit
      hSlabFit hIDsApart hProductsApart hSlabApart hKeepRows hKeepSlab
      hDesc (hIDs.mono hWrite.keeps) (hProducts.mono hWrite.keeps) (hSlab.mono hWrite.keeps)
      hIDBase hProductBase hCount
      (fun b => ⟨(hID b).trans (hData b).1,(hProduct b).trans (hData b).2⟩)
      (fun z => by rw [hBase z]; exact hMass z)
  unfold selectorHighNativePreparedTileBody
  refine ⟨_,_,ready,.seq
    (.call (σ' := mid) (t := work) (r' := next) ?_ ?_ hDescCode (by omega) ?_)
    (.call (σ' := out) (t := time) (r := next) (r' := ready) ?_ ?_ hEntry (by omega) ?_),
    hLive,?_,?_,?_⟩
  · light_side
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame] using hWrite
  · light_side
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame,Function.update_of_ne] using hRun
  · intro z
    exact (hValues z).trans (by rw [hBase z])
  · intro z hz
    exact (hKeeps z hz).trans (hFrame z (hKeepDesc z hz))
  · norm_num [Expr.cost]
    omega

/-- Invoke the existing prepared scatter routine through the tile ID lookup. -/
theorem selectorHighNativeIndexedPreparedTile_accumulate
    {lim : Limits} {P : Program}
    {d t pPrepared tile bank pDesc entry pProduce pPack pScatter rows desc ids products count hi width groups : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hPrepared : P[pPrepared]? = some (selectorHighNativePreparedTileBody pDesc entry))
    (hDescCode : P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescFit : desc+3 ≤ lim.space) (hRowsFit : rows+2*count ≤ lim.space)
    (hIDsFit : ids+count ≤ lim.space) (hProductsFit : products+count ≤ lim.space)
    (hSlabFit : hi+width ≤ lim.space)
    (hIDsApart : Apart ids count rows (2*count))
    (hProductsApart : Apart products count rows (2*count))
    (hSlabApart : Apart rows (2*count) hi width)
    (hKeepRows : ∀ z, keep z → Outside rows (2*count) z)
    (hKeepSlab : ∀ z, keep z → Outside hi width z)
    (hDescIDs : Apart desc 3 ids count)
    (hDescProducts : Apart desc 3 products count)
    (hDescSlab : Apart desc 3 hi width)
    (hKeepDesc : ∀ z, keep z → Outside desc 3 z)
    (hIDs : OracleWalshInitializedRange live ids count)
    (hProducts : OracleWalshInitializedRange live products count)
    (hSlab : OracleWalshInitializedRange live hi width)
    (hData : ∀ b : Fin count, let owner := ownerRouteIncidencePairEquiv route (order b)
      μ (ids+b.val) = (owner.1.val : ℤ) ∧ μ (products+b.val) = rowValue owner.1 owner.2)
    (hMass : ∀ z : Fin width, |μ (hi+z.val)|+∑ g : ↥(route z), |rowValue z g| ≤ lim.word)  
    (hHi : 0 < hi)
    (hHeader : μ (hi-1) = (bank : ℤ)) (hHeaderLive : (hi : ℤ)-1 ∈ live)
    (hRowLive : OracleWalshInitializedRange live (bank+5*tile) 5)
    (hRows : μ (bank+5*tile) = (rows : ℤ))
    (hDesc : μ (bank+5*tile+1) = (desc : ℤ))
    (hIDWord : μ (bank+5*tile+2) = (ids : ℤ))
    (hProductWord : μ (bank+5*tile+3) = (products : ℤ))
    (hCount : μ (bank+5*tile+4) = (count : ℤ))
    (hRun : Exec lim P d (selectorHighNativeIndexedPreparedTileBody pPrepared)
      ⟨frame [tile,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighNativeIndexedPreparedTileBody pPrepared)
      ⟨frame [tile,hi],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z : Fin width, out.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
      (∀ z, keep z → out.mem z = μ z) ∧ t ≤ 120*count+155 := by
  let Post (s : State) (work : ℕ) (ready : Set ℤ) :=
    OracleWalshInitializedRange ready hi width ∧
    (∀ z : Fin width, s.mem (hi+z.val) = μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) ∧
    (∀ z, keep z → s.mem z = μ z) ∧ work ≤ 120*count+125
  obtain ⟨ready,after,work,hTrace,hMem,hTime,hSpan,hValue,hKeep,hCost⟩ :=
    selectorHighNativeIndexedPreparedTile_initialized Post hPrepared hHi hHeader hHeaderLive
      hRowLive hRows hDesc hIDWord hProductWord hCount hRun (by
        intro after work hExec
        obtain ⟨reference,fuel,ready,hTrack,hSpan,hValue,hKeep,hCost⟩ :=
          selectorHighNativePreparedTile_exec (d := d+1) route order rowValue keep
            hDescCode hEntry hProduce hPack hScatter (by omega) hSpace hDescFit hRowsFit
            hIDsFit hProductsFit hSlabFit hIDsApart hProductsApart hSlabApart hKeepRows
            hKeepSlab hDescIDs hDescProducts hDescSlab hKeepDesc hIDs hProducts hSlab hData hMass
        obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hExec hTrack.exec
        exact ⟨ready,hTrack,hSpan,hValue,hKeep,hCost⟩)
  refine ⟨ready,hTrace,hSpan,?_,?_,by omega⟩
  · simpa only [hMem] using hValue
  · simpa only [hMem] using hKeep

/-- Clear the raw kernel's fixed scratch and mailbox cells while retaining
the outer dispatcher controls at addresses 77 through 80. -/
def selectorHighClearTileScratch : List EndStatement.Instr :=
  (List.range 77).map fun a => .add (a : ℤ) cZERO cZERO

private theorem selectorHighClearTileScratch_effect
    {w : ℕ} (cells : List ℕ) (m : ℤ → BitVec w) (hZero : m cZERO = 0) (z : ℤ) :
    effects (cells.map fun a => EndStatement.Instr.add (a : ℤ) cZERO cZERO) m z =
      if ∃ a ∈ cells, (a : ℤ) = z then 0 else m z := by
  classical
  induction cells generalizing m with
  | nil => simp [effects]
  | cons a cells ih =>
    have hNe : cZERO ≠ (a : ℤ) := by unfold cZERO; omega
    change effects (cells.map fun a => EndStatement.Instr.add (a : ℤ) cZERO cZERO)
      (Function.update m (a : ℤ) (m cZERO+m cZERO)) z = _
    rw [hZero,show (0 : BitVec w)+0 = 0 by simp,ih _ (by simpa only [Function.update_of_ne hNe] using hZero)]
    by_cases hz : ∃ a ∈ cells, (a : ℤ) = z
    · have hh : ∃ a' ∈ a :: cells, (a' : ℤ) = z := by
        obtain ⟨b,hb,rfl⟩ := hz
        exact ⟨b,List.mem_cons_of_mem _ hb,rfl⟩
      rw [if_pos hz,if_pos hh]
    · rw [if_neg hz]
      by_cases heq : z = (a : ℤ)
      · simp [heq]
      · have hrev : (a : ℤ) ≠ z := Ne.symm heq
        simp [heq,hrev,hz]

theorem selectorHighClearTileScratch_steps {w : ℕ} {code : List EndStatement.Instr}
    {pos : ℕ} {m : ℤ → BitVec w}
    (hCode : CodeAt code pos selectorHighClearTileScratch) (hZero : m cZERO = 0) :
    ∃ clean, Steps code 77 ⟨pos,m⟩ ⟨pos+77,clean⟩ ∧
      (∀ z : ℤ, 0 ≤ z → z < 77 → clean z = 0) ∧
      (∀ z : ℤ, z < 0 ∨ 77 ≤ z → clean z = m z) := by
  let clean := effects selectorHighClearTileScratch m
  have hLen : selectorHighClearTileScratch.length = 77 := by simp [selectorHighClearTileScratch]
  have hSteps := steps_straight selectorHighClearTileScratch pos m hCode (by
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    trivial)
  rw [hLen] at hSteps
  refine ⟨clean,hSteps,?_,?_⟩
  · intro z hlo hhi
    have h : ∃ a ∈ List.range 77, (a : ℤ) = z :=
      ⟨z.toNat,List.mem_range.mpr (by omega),by omega⟩
    exact (selectorHighClearTileScratch_effect (List.range 77) m hZero z).trans (if_pos h)
  · intro z hz
    have h : ¬ ∃ a ∈ List.range 77, (a : ℤ) = z := by
      rintro ⟨a,ha,rfl⟩
      have := List.mem_range.mp ha
      omega
    exact (selectorHighClearTileScratch_effect (List.range 77) m hZero z).trans (if_neg h)

/-- Use the same compiled program for a callback whose native heap ends
before the raw selector arena. The code and the stack layout are identical. -/
def selectorHighCallbackSetting {w : ℕ} (S : Setting w)
    (heap : ℕ) (hHeap : heap ≤ S.lim.space) : Setting w :=
  { S with
    toSizes := { S.toSizes with
      lim := { S.lim with space := heap }
      fits := ⟨S.fits.word, by change 2 * (heap : ℤ) < (2 : ℤ)^w; have := S.fits.space; omega, S.fits.stack, S.fits.pool_lt⟩ } }

/-- A staged compiler frame can enter the restricted callback heap without
repacking its registers, stack, or native memory. -/
theorem selectorHighCallbackStart {w : ℕ} {S : Setting w}
    {d pos stack heap : ℕ} {cmd : Stmt} {σ : State} {m : ℤ → BitVec w}
    (hHeap : heap ≤ S.lim.space) (hStart : Start S d cmd σ pos stack m) :
    Start (selectorHighCallbackSetting S heap hHeap) d cmd σ pos stack m := by
  refine ⟨⟨⟨hStart.rel.one,hStart.rel.zero,hStart.rel.neg,hStart.rel.pool,
    hStart.rel.fp,hStart.rel.loc,?_⟩,hStart.low,hStart.high⟩,
    hStart.codeAt,hStart.below,hStart.width,hStart.bounded,hStart.room⟩
  intro a ha
  exact hStart.rel.mem a ((show a < heap from ha).trans_le hHeap)

/-- The compiled callback leaves the raw arena intact once its address
starts beyond the callback heap. -/
theorem selectorHighCallback_preservesArena {w : ℕ} {S : Setting w}
    {t pos stack n : ℕ} {cmd : Stmt} {σ : State} {m out : ℤ → BitVec w}
    (hStackPos : 1 ≤ stack)
    (hFinish : Finished S cmd σ t pos stack m out n)
    (z : ℤ) (hz : (S.lim.space : ℤ) ≤ z) : out z = m z := by
  have hOut : z ∉ Writable S.toSizes stack := by
    have hz₀ : 0 ≤ z := by omega
    simp only [Writable,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,not_or]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro h
      simp only [Scratch,Temps,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at h
      rcases h with (h | h | h | h) | (h | ⟨j,_,_,h⟩) <;>
        simp only [cD,cRET,cRR,cNFP,cADDR,cT] at h <;> omega
    · unfold cFP
      omega
    · intro h
      obtain ⟨j,hStack,_,rfl⟩ := h
      unfold cStack at hz₀
      omega
    · omega
  exact hFinish.agree.cell hOut

/-- Reconstruct the heap after a raw step that preserves the compiler frame. -/
theorem selectorHighRawStep_frame
    {w : ℕ} {S : Setting w} {stack : ℕ}
    {σ : State} {before after : ℤ → BitVec w}
    (hFrame : Framed S.toSizes σ stack before) (hBound : σ.Bounded S.lim)
    (hNegative : ∀ z, z < 0 → after z = before z)
    (hChanged : ∀ a : ℕ, a < S.lim.space → after a ≠ before a →
      |(after a).toInt| ≤ S.lim.word) :
    let next := {σ with mem := fun a => if a < S.lim.space then (after a).toInt else σ.mem a}
    Framed S.toSizes next stack after ∧ next.Bounded S.lim := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,hFrame.low,hFrame.high⟩,hBound.1,?_⟩
  · rw [hNegative cONE (by decide)]
    exact hFrame.rel.one
  · rw [hNegative cZERO (by decide)]
    exact hFrame.rel.zero
  · rw [hNegative cNEG (by decide)]
    exact hFrame.rel.neg
  · intro n hn
    rw [hNegative (cPool n) (by unfold cPool; omega)]
    exact hFrame.rel.pool n hn
  · rw [hNegative cFP (by decide)]
    exact hFrame.rel.fp
  · intro x hx
    rw [hNegative (cStack (stack+x)) (by unfold cStack; have := hFrame.low; omega)]
    exact hFrame.rel.loc x hx
  · intro a ha
    simp only [if_pos ha]
    exact (ThreeSumApsp.WordRam.wd_toInt (after a)).symm
  · intro a
    by_cases ha : a < S.lim.space
    · simp only [if_pos ha]
      by_cases h : after a = before a
      · rw [h,hFrame.rel.mem a ha,
          ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 a))]
        exact hBound.2 a
      · exact hChanged a ha h
    · simpa only [if_neg ha] using hBound.2 a

/-- Reuse a staged continuation frame when the raw readout preserves negative
addresses. Only changed native heap cells need a separate word bound. -/
theorem selectorHighReadout_resumeStart
    {w : ℕ} {S : Setting w} {d pos stack : ℕ} {cmd : Stmt}
    {σ : State} {before after : ℤ → BitVec w}
    (hStart : Start S d cmd σ pos stack before)
    (hNegative : ∀ z, z < 0 → after z = before z)
    (hChanged : ∀ a : ℕ, a < S.lim.space → after a ≠ before a →
      |(after a).toInt| ≤ S.lim.word) :
    Start S d cmd
      {σ with mem := fun a => if a < S.lim.space then (after a).toInt else σ.mem a}
      pos stack after := by
  obtain ⟨hFrame,hBound⟩ := selectorHighRawStep_frame hStart.toFramed hStart.bounded hNegative hChanged
  exact ⟨hFrame,hStart.codeAt,hStart.below,hStart.width,hBound,hStart.room⟩

/-- The descriptor relay copies bounded heap words into the mailbox and
uses only a bounded cursor and count for its two computed words. -/
theorem selectorHighRelay_frame
    {w : ℕ} {S : Setting w} {stack row count : ℕ} {σ : State}
    {before ready : ℤ → BitVec w}
    (hFrame : Framed S.toSizes σ stack before) (hBound : σ.Bounded S.lim)
    (hRelay : SelectorTileBatchRowReady before ready (row : ℤ))
    (hTest : ready 31 = BitVec.ofInt w (-(count : ℤ)))
    (hRow : row+11 ≤ S.lim.space) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hCount : (count : ℤ) ≤ S.lim.word) :
    let next := {σ with mem := fun a => if a < S.lim.space then (ready a).toInt else σ.mem a}
    Framed S.toSizes next stack ready ∧ next.Bounded S.lim := by
  apply selectorHighRawStep_frame hFrame hBound
  · intro z hz
    exact hRelay.frame z (by omega) (by omega) (by omega) (Or.inl (by omega))
  · intro a ha hDiff
    have hRead (j : ℕ) (hj : j < 11) :
        |(before ((row : ℤ)+j)).toInt| ≤ S.lim.word := by
      rw [← Nat.cast_add,hFrame.rel.mem _ (by omega),
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 _))]
      exact hBound.2 _
    by_cases h20 : a = 20
    · subst a
      change |(ready 20).toInt| ≤ S.lim.word
      rw [hRelay.metadata]
      simpa using hRead 0 (by decide)
    by_cases h31 : a = 31
    · subst a
      change |(ready 31).toInt| ≤ S.lim.word
      have hWord : |-(count : ℤ)| ≤ S.lim.word := by
        simpa [abs_of_nonneg (show (0 : ℤ) ≤ count by positivity)] using hCount
      rw [hTest,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
      exact hWord
    by_cases h77 : a = 77
    · subst a
      change |(ready 77).toInt| ≤ S.lim.word
      have hWord : |(row : ℤ)+11| ≤ S.lim.word := by
        rw [abs_of_nonneg (by positivity)]
        omega
      rw [hRelay.cursor,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
      exact hWord
    by_cases hMailbox : 55 ≤ a ∧ a < 65
    · let j : Fin 10 := ⟨a-55,by omega⟩
      have hAddr : (a : ℤ) = 55+j.val := by dsimp [j]; omega
      rw [hAddr,hRelay.mailbox]
      have hj := hRead (j.val+1) (by have := j.isLt; omega)
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hj
    · exact (hDiff (hRelay.frame a (by omega) (by omega) (by omega) (by omega))).elim

/-- Advancing the dispatcher counter retains the native frame and bounds. -/
theorem selectorHighAdvance_frame
    {w : ℕ} {S : Setting w} {stack remaining : ℕ} {σ : State}
    {before : ℤ → BitVec w}
    (hFrame : Framed S.toSizes σ stack before) (hBound : σ.Bounded S.lim)
    (hCounter : before 78 = BitVec.ofInt w (-(remaining+1 : ℤ)))
    (hUnit : before 80 = 1) (hRemaining : (remaining : ℤ) ≤ S.lim.word) :
    let next := {σ with mem := fun a =>
      if a < S.lim.space then ((selectorBatchAdvance before) a).toInt else σ.mem a}
    Framed S.toSizes next stack (selectorBatchAdvance before) ∧ next.Bounded S.lim := by
  apply selectorHighRawStep_frame hFrame hBound
  · intro z hz
    exact Function.update_of_ne (by omega) _ _
  · intro a _ hDiff
    have h : a = 78 := by
      by_contra hNe
      exact hDiff (Function.update_of_ne (by exact_mod_cast hNe) _ _)
    subst a
    change |((selectorBatchAdvance before) 78).toInt| ≤ S.lim.word
    have hVal : (selectorBatchAdvance before) 78 = BitVec.ofInt w (-(remaining : ℤ)) := by
      rw [selectorBatchAdvance,Function.update_self,hCounter,hUnit,
        ← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_add]
      congr 1
      omega
    have hWord : |-(remaining : ℤ)| ≤ S.lim.word := by
      simpa [abs_of_nonneg (show (0 : ℤ) ≤ remaining by positivity)] using hRemaining
    rw [hVal,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
    exact hWord

/-- Write the six native callback arguments at the record pointer in
the last word of the packed selector descriptor. -/
def selectorHighPackedArgsWriterBody : Stmt :=
  .set 4 (M (v 0 +' k 10)) ;;
  .store (v 4) (v 1) ;;
  .store (v 4 +' k 1) (v 2) ;;
  .store (v 4 +' k 2) (M (v 0 +' k 1)) ;;
  .store (v 4 +' k 3) (M (v 0 +' k 5)) ;;
  .store (v 4 +' k 4) (M (v 0 +' k 6)) ;;
  .store (v 4 +' k 5) (v 3)

theorem selectorHighPackedArgsWriter_meets
    {lim : Limits} {P : Program} {d entry row record rows desc ids products count hi : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighPackedArgsWriterBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRow : row+11 ≤ lim.space) (hRecord : record+6 ≤ lim.space)
    (hApart : Apart row 11 record 6)
    (hRows : rows ≤ lim.space) (hDesc : desc ≤ lim.space) (hHi : hi ≤ lim.space)
    (hIDs : ids ≤ lim.space) (hProducts : products ≤ lim.space) (hCount : count ≤ lim.space)
    (hPtr : μ (row+10) = (record : ℤ))
    (hID : μ (row+1) = (ids : ℤ)) (hProduct : μ (row+5) = (products : ℤ))
    (hLength : μ (row+6) = (count : ℤ)) :
    Meets lim P entry d [row,rows,desc,hi] μ 64 (fun _ out =>
      SameOutside μ out record 6 ∧
      ∀ j : Fin 6, out (record+j.val) =
        ([rows,desc,ids,products,count,hi] : List ℤ)[j.val]) := by
  have hAway (i j : ℕ) (hi : i < 11) (hj : j < 6) : row+i ≠ record+j := by
    unfold Apart at hApart
    omega
  have hRow1 : ((row : ℤ)+1).toNat = row+1 := by omega
  have hRow5 : ((row : ℤ)+5).toNat = row+5 := by omega
  have hRow6 : ((row : ℤ)+6).toNat = row+6 := by omega
  have hRow10 : ((row : ℤ)+10).toNat = row+10 := by omega
  have hRec1 : ((record : ℤ)+1).toNat = record+1 := by omega
  have hRec2 : ((record : ℤ)+2).toNat = record+2 := by omega
  have hRec3 : ((record : ℤ)+3).toNat = record+3 := by omega
  have hRec4 : ((record : ℤ)+4).toNat = record+4 := by omega
  have hRec5 : ((record : ℤ)+5).toNat = record+5 := by omega
  have hPtr' : μ ((row : ℤ)+10).toNat = (record : ℤ) := by rw [hRow10,hPtr]
  apply Meets.of_body he
  unfold selectorHighPackedArgsWriterBody
  light_set (record : ℤ) using hPtr'
  light_store record (rows : ℤ)
  light_store (record+1) (desc : ℤ) using hRec1
  have hNe1_0 : row+1 ≠ record := by simpa using hAway 1 0 (by decide) (by decide)
  have hNe1_1 : row+1 ≠ record+1 := by simpa using hAway 1 1 (by decide) (by decide)
  light_store (record+2) (ids : ℤ) using hRec2,hRow1,hID,Function.update_of_ne hNe1_0,Function.update_of_ne hNe1_1
  have hNe5_0 : row+5 ≠ record := by simpa using hAway 5 0 (by decide) (by decide)
  have hNe5_1 : row+5 ≠ record+1 := by simpa using hAway 5 1 (by decide) (by decide)
  have hNe5_2 : row+5 ≠ record+2 := by simpa using hAway 5 2 (by decide) (by decide)
  light_store (record+3) (products : ℤ) using hRec3,hRow5,hProduct,Function.update_of_ne hNe5_0,Function.update_of_ne hNe5_1,Function.update_of_ne hNe5_2
  have hNe6_0 : row+6 ≠ record := by simpa using hAway 6 0 (by decide) (by decide)
  have hNe6_1 : row+6 ≠ record+1 := by simpa using hAway 6 1 (by decide) (by decide)
  have hNe6_2 : row+6 ≠ record+2 := by simpa using hAway 6 2 (by decide) (by decide)
  have hNe6_3 : row+6 ≠ record+3 := by simpa using hAway 6 3 (by decide) (by decide)
  light_store (record+4) (count : ℤ) using hRec4,hRow6,hLength,Function.update_of_ne hNe6_0,Function.update_of_ne hNe6_1,Function.update_of_ne hNe6_2,Function.update_of_ne hNe6_3
  light_store (record+5) (hi : ℤ) using hRec5
  refine ⟨?_,?_⟩
  · intro z hz
    unfold Outside at hz
    simp [Function.update_of_ne (show z ≠ record+5 by omega),
      Function.update_of_ne (show z ≠ record+4 by omega),
      Function.update_of_ne (show z ≠ record+3 by omega),
      Function.update_of_ne (show z ≠ record+2 by omega),
      Function.update_of_ne (show z ≠ record+1 by omega),
      Function.update_of_ne (show z ≠ record by omega)]
  · intro j
    fin_cases j <;> simp

theorem selectorHighPackedArgsWriter_initialized
    {lim : Limits} {P : Program} {d t row record rows desc hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hLive : OracleWalshInitializedRange live row 11)
    (hPtr : μ (row+10) = (record : ℤ))
    (hExec : Exec lim P d selectorHighPackedArgsWriterBody ⟨frame [row,rows,desc,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorHighPackedArgsWriterBody
      ⟨frame [row,rows,desc,hi],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready record 6 ∧ SameOutside μ out.mem record 6 := by
  have hPtr' : μ ((row : ℤ)+10).toNat = (record : ℤ) := by
    rw [show ((row : ℤ)+10).toNat = row+10 by omega,hPtr]
  unfold selectorHighPackedArgsWriterBody at hExec ⊢
  cases hExec with | seq hLoad hExec =>
  cases hLoad with | set hLoad =>
  cases hExec with | seq hStore0 hExec =>
  cases hStore0 with | store ha0 hv0 hf0 =>
  cases hExec with | seq hStore1 hExec =>
  cases hStore1 with | store ha1 hv1 hf1 =>
  cases hExec with | seq hStore2 hExec =>
  cases hStore2 with | store ha2 hv2 hf2 =>
  cases hExec with | seq hStore3 hExec =>
  cases hStore3 with | store ha3 hv3 hf3 =>
  cases hExec with | seq hStore4 hExec =>
  cases hStore4 with | store ha4 hv4 hf4 =>
  cases hExec with | store ha5 hv5 hf5 =>
  refine ⟨_,.seq (.set hLoad ⟨by trivial,hLive 10 (by decide) (by decide)⟩)
    (.seq (.store ha0 hv0 hf0 trivial trivial)
    (.seq (.store ha1 hv1 hf1 (by trivial) trivial)
    (.seq (.store ha2 hv2 hf2 (by trivial) ?_)
    (.seq (.store ha3 hv3 hf3 (by trivial) ?_)
    (.seq (.store ha4 hv4 hf4 (by trivial) ?_)
          (.store ha5 hv5 hf5 (by trivial) trivial)))))),?_,?_⟩
  · refine ⟨by trivial,?_⟩
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    exact hLive 1 (by decide) (by decide)
  · refine ⟨by trivial,?_⟩
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    exact hLive 5 (by decide) (by decide)
  · refine ⟨by trivial,?_⟩
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    exact hLive 6 (by decide) (by decide)
  · intro j hj hJ
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.val,Op.eval,frame,hPtr']

  · intro z hz
    unfold Outside at hz
    have hNe (k : ℤ) (hk : 0 ≤ k) (hk' : k < 6) : z ≠ ((record : ℤ)+k).toNat := by omega
    simp [Expr.val,Op.eval,frame,Function.update_of_ne,hPtr',
      Function.update_of_ne (hNe 2 (by decide) (by decide)),
      Function.update_of_ne (hNe 3 (by decide) (by decide)),
      Function.update_of_ne (hNe 4 (by decide) (by decide)),
      Function.update_of_ne (hNe 5 (by decide) (by decide))]
    rw [Function.update_of_ne (show z ≠ record+1 by omega),
      Function.update_of_ne (show z ≠ record by omega)]

/-- Populate the companion argument records in descriptor order. All
tiles in a shift borrow the same row buffer and descriptor scratch. -/
def selectorHighPackedArgsSweepBody (pWrite : ℕ) : Stmt :=
  .for 5 (v 1) (.call pWrite [v 0 +' k 11 *' v 5,v 2,v 3,v 4] 6)

/-- The six callback words of each tile follow its six scatter words.
Preservation is measured against just the callback words written by the sweep. -/
def SelectorHighCompanionOutside (records total z : ℕ) : Prop :=
  ∀ j < total, Outside (records+12*j) 6 z

/-- Place each scatter descriptor and its callback record after the
dispatch table and its sentinel. The scatter words are outside every
callback write, including the callbacks of neighboring tiles. -/
theorem selectorHighCompanionLayout
    {base total space : ℕ} (hBase : 81 ≤ base) (hSpace : base+23*total+7 ≤ space) :
    let cursor := base+11*total
    let records := cursor+7
    80 < records ∧ records+12*total ≤ space ∧
      Apart base (11*total) records (12*total) ∧
      SelectorHighCompanionOutside records total cursor ∧
      ∀ j < total, ∀ k < 6, SelectorHighCompanionOutside records total (cursor+1+12*j+k) := by
  intro cursor records
  refine ⟨by dsimp [cursor,records]; omega,by dsimp [cursor,records]; omega,Or.inl (by omega),?_,?_⟩
  · intro j hj
    exact Or.inl (by omega)
  · intro j hj k hk a ha
    unfold Outside
    by_cases h : j ≤ a <;> omega

theorem selectorHighPackedArgsSweep_meets
    {lim : Limits} {P : Program} {d entry pWrite base total records rows desc hi : ℕ}
    {μ : ℕ → ℤ} (ids products count : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighPackedArgsSweepBody pWrite))
    (hWrite : P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescriptors : base+11*total ≤ lim.space) (hRecords : records+12*total ≤ lim.space)
    (hApart : Apart base (11*total) records (12*total))
    (hRows : rows ≤ lim.space) (hDesc : desc ≤ lim.space) (hHi : hi ≤ lim.space)
    (hFieldsFit : ∀ j < total, ids j ≤ lim.space ∧ products j ≤ lim.space ∧ count j ≤ lim.space)
    (hFields : ∀ j < total, let row := base+11*j
      μ (row+10) = ((records+12*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧ μ (row+6) = (count j : ℤ)) :
    Meets lim P entry d [base,total,rows,desc,hi] μ (96*total+10) (fun _ out =>
      (∀ z, SelectorHighCompanionOutside records total z → out z = μ z) ∧
      ∀ j < total, ∀ k : Fin 6, out (records+12*j+k.val) =
        ([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val]) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ z, SelectorHighCompanionOutside records total z → mem z = μ z) ∧
    ∀ j < n, ∀ k : Fin 6, mem (records+12*j+k.val) =
      ([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val]
  have hCountWord : (total : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighPackedArgsSweepBody
  refine Ends.forScratch [6] Inv total 80 ⟨fun _ _ => rfl,by simp⟩ ?_ ?_ ?_
    (by simp) (by simp) hCountWord (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hOutside,hPrior⟩
    let row := base+11*j
    let record := records+12*j
    have hRowFit : row+11 ≤ lim.space := by dsimp [row]; omega
    have hRecordFit : record+6 ≤ lim.space := by dsimp [record]; omega
    have hSeparate : Apart row 11 record 6 := by
      unfold Apart at hApart ⊢
      dsimp [row,record]
      omega
    have hSource (k : ℕ) (hk : k < 11) : mem (row+k) = μ (row+k) := by
      apply hOutside
      intro i hi
      unfold Outside
      unfold Apart at hApart
      dsimp [row]
      omega
    obtain ⟨hPtr,hID,hProduct,hLength⟩ := hFields j hj
    obtain ⟨hIDFit,hProductFit,hLengthFit⟩ := hFieldsFit j hj
    have hWriteRun := selectorHighPackedArgsWriter_meets (d := d+1)
      hWrite hSpace hRowFit hRecordFit hSeparate hRows hDesc hHi hIDFit hProductFit hLengthFit
      ((hSource 10 (by decide)).trans hPtr) ((hSource 1 (by decide)).trans hID)
      ((hSource 5 (by decide)).trans hProduct) ((hSource 6 (by decide)).trans hLength)
    have hRowWord : (row : ℤ) ≤ lim.word := by omega
    have hIndexWord : (11 : ℤ)*j ≤ lim.word := by dsimp [row] at hRowWord; omega
    refine Ends.callTo hWriteRun ?_ ?_ hDepth (by light_time)
    · intro _ out ⟨hFrame,hRecord⟩
      constructor
      · intro z hz
        exact (hFrame z (hz j hj)).trans (hOutside z hz)
      · intro i hi' k
        by_cases hEq : i = j
        · subst i
          exact hRecord k
        · have hk := k.isLt
          change out (records+12*i+k.val) = _
          rw [hFrame (records+12*i+k.val) (by unfold Outside; dsimp [record]; omega)]
          exact hPrior i (by omega) k
    · light_side [row,Nat.cast_add,Nat.cast_mul]
  · intro _ _ h
    exact h
  · intros
    light_side

theorem selectorHighPackedArgsSweep_initialized
    {lim : Limits} {P : Program} {d t pWrite base total records rows desc hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hWrite : P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hApart : Apart base (11*total) records (12*total))
    (hLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hPtr : ∀ j < total, μ (base+11*j+10) = ((records+12*j : ℕ) : ℤ))
    (hExec : Exec lim P d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ out t live ready ∧
      (∀ j < total, OracleWalshInitializedRange ready ((records+12*j : ℕ) : ℤ) 6) ∧
      (∀ z, SelectorHighCompanionOutside records total z → out.mem z = μ z) ∧ (∀ x ≥ 7, out.loc x = 0) := by
  let Inv (j : ℕ) (s : State) (r : Set ℤ) :=
    s.loc 0 = (base : ℤ) ∧ s.loc 1 = (total : ℤ) ∧ s.loc 2 = (rows : ℤ) ∧
    s.loc 3 = (desc : ℤ) ∧ s.loc 4 = (hi : ℤ) ∧ s.loc 5 = (j : ℤ) ∧
    live ⊆ r ∧ (∀ i < j, OracleWalshInitializedRange r ((records+12*i : ℕ) : ℤ) 6) ∧
    (∀ z, SelectorHighCompanionOutside records total z → s.mem z = μ z) ∧ (∀ x ≥ 7, s.loc x = 0)
  suffices h : ∃ ready, OracleNativeInitializedExec lim P d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ out t live ready ∧ Inv total out ready by
    obtain ⟨ready,hTrace,_,_,_,_,_,_,_,hRecords,hFrame,hLoc⟩ := h
    exact ⟨ready,hTrace,hRecords,hFrame,hLoc⟩
  unfold selectorHighPackedArgsSweepBody at hExec ⊢
  refine oracleNativeFor_initialized (m := total) _ _ Inv hExec ?_ ?_ ?_
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,Set.Subset.rfl,by simp,fun _ _ => rfl,?_⟩
    intro x hx
    simp [frame,List.getD_eq_getElem?_getD,Function.update_of_ne (show x ≠ 5 by omega),show ¬ x < 5 by omega]
  · intro j s r h
    exact ⟨h.2.2.2.2.2.1,h.2.1,trivial⟩
  · intro j hj a b work r hInv hCall
    obtain ⟨h0,h1,h2,h3,h4,h5,hReady,hPrior,hFrame,hLoc⟩ := hInv
    cases hCall with | @call _ _ mid _ _ _ _ time hArgs he hd hCall =>
    rw [hWrite,Option.some.injEq] at he
    subst_vars
    let row := base+11*j
    let record := records+12*j
    have hPtr' : a.mem (row+10) = (record : ℤ) := by
      refine (hFrame _ ?_).trans (hPtr j hj)
      intro i hi
      unfold Outside
      unfold Apart at hApart
      dsimp [row]
      omega
    have hRowLive : OracleWalshInitializedRange r row 11 := by
      intro i hi' hi''
      apply hReady
      have h := hLive (11*(j : ℤ)+i) (by omega) (by push_cast; omega)
      simpa [row,Nat.cast_add,Nat.cast_mul,add_assoc] using h
    have hRun : Exec lim P (d+1) selectorHighPackedArgsWriterBody
        ⟨frame [row,rows,desc,hi],a.mem⟩ mid time := by
      simpa [Expr.val,Op.eval,h0,h2,h3,h4,h5,row,Nat.cast_add,Nat.cast_mul] using hCall
    obtain ⟨ready,hTrack,hRecord,hRest⟩ :=
      selectorHighPackedArgsWriter_initialized hRowLive hPtr' hRun
    refine ⟨ready,.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hWrite hd
      (by simpa [Expr.val,Op.eval,h0,h2,h3,h4,h5,row,Nat.cast_add,Nat.cast_mul] using hTrack),
      ?_,?_,?_,?_,?_,?_,hReady.trans hTrack.keeps,?_,?_,?_⟩
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simpa [Function.update_of_ne] using h3
    · simpa [Function.update_of_ne] using h4
    · simp [Expr.val,Op.eval,Function.update_of_ne,h5]
    · intro i hi'
      by_cases he : i = j
      · subst i
        exact hRecord
      · exact (hPrior i (by omega)).mono hTrack.keeps
    · intro z hz
      exact (hRest z (hz j hj)).trans (hFrame z hz)

    · intro x hx
      simpa [Function.update_of_ne (show x ≠ 5 by omega),Function.update_of_ne (show x ≠ 6 by omega)]
        using hLoc x hx

/-- Run the compiled argument preparation and publish both the packed records
and the bounded seven-local frame for the raw dispatcher. -/
theorem selectorHighPackedArgsSweep_compiled
    {w : ℕ} (S : Setting w) {d pos stack entry pWrite base total records rows desc hi : ℕ}
    {μ : ℕ → ℤ} {m : ℤ → BitVec w} {live ready : Set ℤ} {allowed : ℕ → Bool}
    (ids products count : ℕ → ℕ)
    (hStart : Start S d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ pos stack m)
    (he : S.P[entry]? = some (selectorHighPackedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hDepth : d < S.lim.depth) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hDescriptors : base+11*total ≤ S.lim.space) (hRecords : records+12*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (12*total))
    (hRows : rows ≤ S.lim.space) (hDesc : desc ≤ S.lim.space) (hHi : hi ≤ S.lim.space)
    (hFieldsFit : ∀ j < total, ids j ≤ S.lim.space ∧ products j ≤ S.lim.space ∧ count j ≤ S.lim.space)
    (hFields : ∀ j < total, let row := base+11*j
      μ (row+10) = ((records+12*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧ μ (row+6) = (count j : ℤ))
    (hLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : live ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedArgsSweepBody pWrite) = true) :
    ∃ (after : ℤ → BitVec w) (n : ℕ) (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
      n ≤ stepsPerStep S.disp*(96*total+10) ∧
      Steps S.code n ⟨pos,m⟩ ⟨pos+(selectorHighPackedArgsSweepBody pWrite).size S.F,after⟩ ∧
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack after ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧
      OracleWordInitializationTrace S.code n ⟨pos,m⟩ ready final ∧ ready ⊆ final ∧
      (∀ j < total, OracleWalshInitializedRange final ((records+12*j : ℕ) : ℤ) 6) ∧
      (∀ j < total, ∀ k : Fin 6, after ((records+12*j+k.val : ℕ) : ℤ) =
        BitVec.ofInt w (([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val])) ∧
      (∀ a : ℕ, SelectorHighCompanionOutside records total a → after (a : ℤ) = m (a : ℤ)) := by
  obtain ⟨body,hBody,out,t,hExec,hTime,_,hData⟩ :=
    selectorHighPackedArgsSweep_meets (μ := μ) ids products count he hWrite hDepth hSpace
      hDescriptors hRecords hApart hRows hDesc hHi hFieldsFit hFields
  rw [he,Option.some.injEq] at hBody
  subst body
  obtain ⟨native,hTrace,hRecordsLive,hOutside,hLoc⟩ :=
    selectorHighPackedArgsSweep_initialized hWrite hApart hLive (fun j hj => (hFields j hj).1) hExec
  obtain ⟨after,n,final,F,hMachine,hRetained,hEmbed⟩ :=
    oracleCompilerTracked_sim S hTrace hProc hCalls pos stack m ready hStart hFrame hZero hNeg hReady
  let locals (x : Fin 7) := out.loc x.val
  have hOut : (⟨frame (List.ofFn locals),out.mem⟩ : State) = out := by
    have hLoc' : frame (List.ofFn locals) = out.loc := by
      funext x
      by_cases hx : x < 7
      · simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hx,
          dif_pos,Option.getD_some,locals]
      · rw [hLoc x (by omega)]
        simp [frame,List.getD_eq_getElem?_getD,hx]
    cases out
    simp_all
  refine ⟨after,n,locals,out.mem,final,F.le.trans (Nat.mul_le_mul_left _ hTime),F.run,?_,?_,
    hMachine,hRetained,(fun j hj => (hRecordsLive j hj).mono hEmbed),?_,?_⟩
  · rw [hOut]
    exact ⟨F.rel,hStart.low,hStart.high⟩
  · rw [hOut]
    exact hExec.bounded hStart.bounded
  · intro j hj k
    have hk := k.isLt
    rw [F.rel.mem _ (by omega),hData j hj k]
  · intro a ha
    by_cases hFit : a < S.lim.space
    · rw [F.rel.mem a hFit,hOutside a ha,hStart.rel.mem a hFit]
    · exact selectorHighCallback_preservesArena hStart.low F a (by omega)

/-- Initialize a packed dispatcher in a live compiler frame. Its five
instructions only change the control words and preserve the native limits. -/
theorem selectorHighPackedDispatcherInit_frame
    {w : ℕ} (S : Setting w) {pos stack base total baseCell countCell : ℕ} {σ : State}
    {m : ℤ → BitVec w}
    (hCode : CodeAt S.code pos (selectorTileBatchDispatchInit baseCell countCell))
    (hFramed : Framed S.toSizes σ stack m) (hBound : σ.Bounded S.lim)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBase : m baseCell = BitVec.ofInt w base) (hCount : m countCell = BitVec.ofInt w total)
    (hBaseWord : (base : ℤ) ≤ S.lim.word) (hCountWord : (total : ℤ) ≤ S.lim.word)
    (hOneWord : 1 ≤ S.lim.word) :
    ∃ next,
      Steps S.code 5 ⟨pos,m⟩ ⟨pos+5,next⟩ ∧
      SelectorTileBatchDispatchCursor next base total 0 ∧
      (∀ z : ℤ, z < 77 ∨ 80 < z → next z = m z) ∧
      ∃ heap, Framed S.toSizes {σ with mem := heap} stack next ∧
        ({σ with mem := heap} : State).Bounded S.lim := by
  let block : List EndStatement.Instr :=
    [.one 80,.sub 79 79 79,.sub 78 79 countCell,.add 77 baseCell 79,.sub 79 79 80]
  change CodeAt S.code pos block at hCode
  let next := effects block m
  have hRun : Steps S.code 5 ⟨pos,m⟩ ⟨pos+5,next⟩ :=
    steps_straight block pos m hCode (by
      intro i hi
      simp [block] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial)
  have hBase77 : (baseCell : ℤ) ≠ 77 := by omega
  have hBase78 : (baseCell : ℤ) ≠ 78 := by omega
  have hBase79 : (baseCell : ℤ) ≠ 79 := by omega
  have hBase80 : (baseCell : ℤ) ≠ 80 := by omega
  have hCount79 : (countCell : ℤ) ≠ 79 := by omega
  have hCount80 : (countCell : ℤ) ≠ 80 := by omega
  have h77 : next 77 = BitVec.ofInt w base := by
    simp [next,block,effects_cons,effect,hBase77,hBase78,hBase79,hBase80,hBase]
  have h78 : next 78 = BitVec.ofInt w (-(total : ℤ)) := by
    simp [next,block,effects_cons,effect,hCount79,hCount80,hCount,-BitVec.ofInt_natCast,← BitVec.ofInt_neg]
  have h79 : next 79 = BitVec.ofInt w (-1) := by
    simp [next,block,effects_cons,effect,hCount79,hCount80]
    change -(BitVec.ofInt w 1) = BitVec.ofInt w (-1)
    rw [← BitVec.ofInt_neg]
  have h80 : next 80 = 1 := by
    simp [next,block,effects_cons,effect]
  have hKeep (z : ℤ) (hz : z < 77 ∨ 80 < z) : next z = m z := by
    simp [next,block,effects_cons,effect,Function.update_of_ne (show z ≠ 77 by omega),
      Function.update_of_ne (show z ≠ 78 by omega),Function.update_of_ne (show z ≠ 79 by omega),
      Function.update_of_ne (show z ≠ 80 by omega)]
  have hNegWord : |(-1 : ℤ)| ≤ S.lim.word := by simpa using hOneWord
  have hReady : SelectorTileBatchDispatchCursor next base total 0 := by
    refine ⟨?_,?_,?_,h80⟩
    · simpa using h77
    · simpa using h78
    · rw [h79,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hNegWord)]
      decide
  refine ⟨next,hRun,hReady,hKeep,(fun a => if a < S.lim.space then (next a).toInt else σ.mem a),?_⟩
  apply selectorHighRawStep_frame hFramed hBound
  · intro z hz
    exact hKeep z (Or.inl (by omega))
  · intro a ha hDiff
    have h : a = 77 ∨ a = 78 ∨ a = 79 ∨ a = 80 := by
      by_contra! h
      exact hDiff (hKeep a (by omega))
    rcases h with rfl | rfl | rfl | rfl
    · have hWord : |(base : ℤ)| ≤ S.lim.word := by simpa using hBaseWord
      change |(next 77).toInt| ≤ S.lim.word
      rw [h77,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
      exact hWord
    · have hWord : |-(total : ℤ)| ≤ S.lim.word := by simpa using hCountWord
      change |(next 78).toInt| ≤ S.lim.word
      rw [h78,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
      exact hWord
    · change |(next 79).toInt| ≤ S.lim.word
      rw [h79,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hNegWord)]
      exact hNegWord
    · have hWord : |(1 : ℤ)| ≤ S.lim.word := by simpa using hOneWord
      change |(next 80).toInt| ≤ S.lim.word
      rw [h80,← show BitVec.ofInt w 1 = 1 from rfl,
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hWord)]
      exact hWord

/-- Prepare the records and enter the initialized packed dispatcher in one compiled prefix. -/
theorem selectorHighPackedArgsSweep_enterDispatcher
    {w : ℕ} (S : Setting w) {d pos stack entry pWrite base total records rows desc hi baseCell countCell tail : ℕ}
    {μ : ℕ → ℤ} {m : ℤ → BitVec w} {live ready : Set ℤ} {allowed : ℕ → Bool}
    (ids products count : ℕ → ℕ)
    (hStart : Start S d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ pos stack m)
    (he : S.P[entry]? = some (selectorHighPackedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hDepth : d < S.lim.depth) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hDescriptors : base+11*total ≤ S.lim.space) (hRecords : records+12*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (12*total))
    (hRows : rows ≤ S.lim.space) (hDesc : desc ≤ S.lim.space) (hHi : hi ≤ S.lim.space)
    (hFieldsFit : ∀ j < total, ids j ≤ S.lim.space ∧ products j ≤ S.lim.space ∧ count j ≤ S.lim.space)
    (hFields : ∀ j < total, let row := base+11*j
      μ (row+10) = ((records+12*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧ μ (row+6) = (count j : ℤ))
    (hLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : live ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedArgsSweepBody pWrite) = true) 
    (hInitCode : CodeAt S.code (pos+(selectorHighPackedArgsSweepBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hRecordBase : 80 < records)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCompanionOutside records total countCell)
    (hBaseValue : m baseCell = BitVec.ofInt w base)
    (hCountValue : m countCell = BitVec.ofInt w total)
    (hOneWord : 1 ≤ S.lim.word) :
    let budget := stepsPerStep S.disp*(96*total+10)
    ∃ (next : ℤ → BitVec w) (slack : ℕ) (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
      slack ≤ budget ∧ EndStatement.exec S.code (tail+5+budget) pos m =
        EndStatement.exec S.code (tail+slack) (pos+(selectorHighPackedArgsSweepBody pWrite).size S.F+5) next ∧
      SelectorTileBatchDispatchCursor next base total 0 ∧
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final ∧
      (∀ j < total, OracleWalshInitializedRange final ((records+12*j : ℕ) : ℤ) 6) ∧
      (∀ j < total, ∀ k : Fin 6, next ((records+12*j+k.val : ℕ) : ℤ) =
        BitVec.ofInt w (([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val])) ∧
      (∀ a : ℕ, 81 ≤ a → SelectorHighCompanionOutside records total a → next (a : ℤ) = m (a : ℤ)) := by
  intro budget
  obtain ⟨after,n,locals,heap,final,hN,hPrep,hFramed,hBound,_,hRetained,hLive',hData,hOutside⟩ :=
    selectorHighPackedArgsSweep_compiled S ids products count hStart he hWrite hDepth hSpace
      hDescriptors hRecords hApart hRows hDesc hHi hFieldsFit hFields hLive hFrame hZero hNeg hReady
      hProc hCalls
  obtain ⟨next,hInit,hCursor,hKeep,heap',hNext,hNextBound⟩ :=
    selectorHighPackedDispatcherInit_frame S hInitCode hFramed hBound hBaseCell hCountCell
      ((hOutside _ hBaseOutside).trans hBaseValue) ((hOutside _ hCountOutside).trans hCountValue)
      (by omega) (by omega) hOneWord
  have hPrepRun := selectorHighSteps_continue hPrep (tail+(budget-n)+5)
  have hInitRun := selectorHighSteps_continue hInit (tail+(budget-n))
  have hFuel : tail+(budget-n)+5+n = tail+5+budget := by
    dsimp [budget]
    omega
  change EndStatement.exec S.code (tail+(budget-n)+5+n) pos m =
    EndStatement.exec S.code (tail+(budget-n)+5) (pos+(selectorHighPackedArgsSweepBody pWrite).size S.F) after
      at hPrepRun
  rw [hFuel] at hPrepRun
  refine ⟨next,budget-n,locals,heap',final,Nat.sub_le ..,hPrepRun.trans hInitRun,hCursor,
    hNext,hNextBound,hRetained,hLive',?_,?_⟩
  · intro j hj k
    rw [hKeep _ (Or.inr (by omega)),hData j hj k]
  · intro a ha hA
    exact (hKeep a (Or.inr (by omega))).trans (hOutside a hA)

/-- Load the callback arguments from an initialized six-word tile record.
The relay places its address in mailbox cell 64. -/
def selectorHighStageCallbackBody : Stmt :=
  .set 6 (M (k 64)) ;;
  .set 0 (M (v 6)) ;;
  .set 1 (M (v 6 +' k 1)) ;;
  .set 2 (M (v 6 +' k 2)) ;;
  .set 3 (M (v 6 +' k 3)) ;;
  .set 4 (M (v 6 +' k 4)) ;;
  .set 5 (M (v 6 +' k 5)) ;;
  .set 6 (k 0)

theorem selectorHighStageCallback_exec
    {lim : Limits} {P : Program} {d record : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    (locals : Fin 7 → ℤ) (args : Fin 6 → ℤ)
    (hMailboxFit : 64 < lim.space) (hMailboxLive : 64 ∈ live)
    (hMailbox : μ 64 = (record : ℤ))
    (hRecord : record+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLive : OracleWalshInitializedRange live record 6)
    (hData : ∀ j : Fin 6, μ (record+j.val) = args j)
    (hWord : ∀ j, |args j| ≤ lim.word) :
    ∃ t ≤ 45, OracleNativeInitializedExec lim P d selectorHighStageCallbackBody
      ⟨frame (List.ofFn locals),μ⟩ ⟨frame (List.ofFn args),μ⟩ t live live := by
  have hAddr (j : Fin 6) : ((record : ℤ)+j.val).toNat = record+j.val := by omega
  have hData0 : μ record = args 0 := hData 0
  have hWord0 : |args 0| ≤ lim.word := hWord 0
  have hRead0 : (record : ℤ)+0 ∈ live := hLive 0 (by decide) (by decide)
  have hData1 : μ (record+1) = args 1 := hData 1
  have hWord1 : |args 1| ≤ lim.word := hWord 1
  have hRead1 : (record : ℤ)+1 ∈ live := hLive 1 (by decide) (by decide)
  have hData2 : μ (record+2) = args 2 := hData 2
  have hWord2 : |args 2| ≤ lim.word := hWord 2
  have hRead2 : (record : ℤ)+2 ∈ live := hLive 2 (by decide) (by decide)
  have hData3 : μ (record+3) = args 3 := hData 3
  have hWord3 : |args 3| ≤ lim.word := hWord 3
  have hRead3 : (record : ℤ)+3 ∈ live := hLive 3 (by decide) (by decide)
  have hData4 : μ (record+4) = args 4 := hData 4
  have hWord4 : |args 4| ≤ lim.word := hWord 4
  have hRead4 : (record : ℤ)+4 ∈ live := hLive 4 (by decide) (by decide)
  have hData5 : μ (record+5) = args 5 := hData 5
  have hWord5 : |args 5| ≤ lim.word := hWord 5
  have hRead5 : (record : ℤ)+5 ∈ live := hLive 5 (by decide) (by decide)
  have hEnds : Ends lim P d selectorHighStageCallbackBody
      ⟨frame (List.ofFn locals),μ⟩ 45 (fun out => out = ⟨frame (List.ofFn args),μ⟩) := by
    unfold selectorHighStageCallbackBody
    light_set (record : ℤ) using hMailbox
    light_set (args 0) using hData0
    have hA1 : ((record : ℤ)+1).toNat = record+1 := hAddr 1
    light_set (args 1) using hA1,hData1
    have hA2 : ((record : ℤ)+2).toNat = record+2 := hAddr 2
    light_set (args 2) using hA2,hData2
    have hA3 : ((record : ℤ)+3).toNat = record+3 := hAddr 3
    light_set (args 3) using hA3,hData3
    have hA4 : ((record : ℤ)+4).toNat = record+4 := hAddr 4
    light_set (args 4) using hA4,hData4
    have hA5 : ((record : ℤ)+5).toNat = record+5 := hAddr 5
    light_set (args 5) using hA5,hData5
    light_set (0 : ℤ)
    change State.mk (frame (List.ofFn args ++ List.replicate 1 0)) μ = _
    rw [frame_append_zeros]
  obtain ⟨out,t,hExec,hTime,hOut⟩ := hEnds
  rw [← hOut]
  refine ⟨t,hTime,?_⟩
  unfold selectorHighStageCallbackBody at hExec ⊢
  cases hExec with | seq hM hExec =>
  cases hM with | set hsM =>
  cases hExec with | seq h0 hExec =>
  cases h0 with | set hs0 =>
  cases hExec with | seq h1 hExec =>
  cases h1 with | set hs1 =>
  cases hExec with | seq h2 hExec =>
  cases h2 with | set hs2 =>
  cases hExec with | seq h3 hExec =>
  cases h3 with | set hs3 =>
  cases hExec with | seq h4 hExec =>
  cases h4 with | set hs4 =>
  cases hExec with | seq h5 hExec =>
  cases h5 with | set hs5 =>
  cases hExec with | set hs6 =>
  refine .seq (.set hsM ⟨trivial,hMailboxLive⟩) (.seq (.set hs0 ?_) (.seq (.set hs1 ?_) (.seq (.set hs2 ?_)
    (.seq (.set hs3 ?_) (.seq (.set hs4 ?_) (.seq (.set hs5 ?_) (.set hs6 trivial)))))))
  · exact ⟨trivial,by simpa [Expr.val,hMailbox] using hRead0⟩
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hMailbox] using hRead1
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hMailbox] using hRead2
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hMailbox] using hRead3
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hMailbox] using hRead4
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hMailbox] using hRead5

/-- Run the staging code before the raw selector tile and establish the
callback's future entry frame in the same stack slot. -/
theorem selectorHighStageCallback_compiled
    {w : ℕ} (S : Setting w) {d pos stack record callbackPos : ℕ}
    {μ : ℕ → ℤ} {m : ℤ → BitVec w} {live ready : Set ℤ}
    {callback : Stmt} {allowed : ℕ → Bool}
    (locals : Fin 7 → ℤ) (args : Fin 6 → ℤ)
    (hStart : Start S d selectorHighStageCallbackBody
      ⟨frame (List.ofFn locals),μ⟩ pos stack m)
    (hMailboxFit : 64 < S.lim.space) (hMailboxLive : 64 ∈ live)
    (hMailbox : μ 64 = (record : ℤ))
    (hRecord : record+6 ≤ S.lim.space) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hLive : OracleWalshInitializedRange live record 6)
    (hData : ∀ j : Fin 6, μ (record+j.val) = args j)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : live ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hCode : CodeAt S.code callbackPos (compileStmt S.toCodeLayout callback callbackPos))
    (hBelow : callbackPos+callback.size S.F ≤ S.disp) (hWidth : callback.width ≤ S.F) :
    ∃ after n final, n ≤ stepsPerStep S.disp*45 ∧
      Steps S.code n ⟨pos,m⟩ ⟨pos+selectorHighStageCallbackBody.size S.F,after⟩ ∧
      (∀ z : ℤ, 0 ≤ z → after z = m z) ∧
      Start S d callback ⟨frame (List.ofFn args),μ⟩ callbackPos stack after ∧
      OracleWordInitializationTrace S.code n ⟨pos,m⟩ ready final ∧ ready ⊆ final := by
  have hWord (j : Fin 6) : |args j| ≤ S.lim.word := by
    rw [← hData j]
    exact hStart.bounded.2 _
  obtain ⟨t,hTime,hExec⟩ := selectorHighStageCallback_exec locals args hMailboxFit hMailboxLive hMailbox hRecord hSpace hLive hData hWord
  obtain ⟨after,n,final,F,hTrace,hReady',_⟩ :=
    oracleCompilerTracked_sim S hExec hProc hStageFit pos stack m ready hStart hFrame hZero hNeg hReady
  refine ⟨after,n,final,F.le.trans (Nat.mul_le_mul_left _ hTime),F.run,?_,?_,hTrace,hReady'⟩
  · intro z hz
    by_cases ha : z.toNat < S.lim.space
    · rw [← Int.toNat_of_nonneg hz,F.rel.mem _ ha,hStart.rel.mem _ ha]
    · exact selectorHighCallback_preservesArena hStart.low F z (by omega)
  · refine ⟨⟨F.rel,hStart.low,hStart.high⟩,hCode,hBelow,hWidth,⟨?_,hStart.bounded.2⟩,hStart.room⟩
    intro x
    by_cases hx : x < 6
    · have hVal : frame (List.ofFn args) x = args ⟨x,hx⟩ := by
        simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hx,
          dif_pos,Option.getD_some]
      rw [show (⟨frame (List.ofFn args),μ⟩ : State).loc x = _ from hVal]
      exact hWord ⟨x,hx⟩
    · have hVal : frame (List.ofFn args) x = 0 := by
        simp [frame,List.getD_eq_getElem?_getD,hx]
      rw [show (⟨frame (List.ofFn args),μ⟩ : State).loc x = _ from hVal,abs_zero]
      exact (abs_nonneg _).trans (hStart.bounded.2 0)

/-- The callback uses only the seven locals carried between dispatch rounds. -/
private theorem selectorHighPreparedTile_loc
    {lim : Limits} {P : Program} {d t pDesc entry : ℕ} {a b : State}
    (h : Exec lim P d (selectorHighNativePreparedTileBody pDesc entry) a b t)
    (x : ℕ) (hx : 7 ≤ x) : b.loc x = a.loc x := by
  unfold selectorHighNativePreparedTileBody at h
  cases h with | seq hA hB =>
  cases hA with | call _ _ _ _ =>
  cases hB with | call _ _ _ _ =>
  simp [Function.update_of_ne (show x ≠ 0 by omega),Function.update_of_ne (show x ≠ 6 by omega)]

/-- Execute the common native scatter continuation from a bounded selector
readout frame. Both raw selector variants supply this same interface. -/
theorem selectorHighCompiledScatterFromReadout
    {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    {d stack pDesc entry pProduce pPack pScatter rows desc hi width groups tail pos origin fuel : ℕ}
    {original start mid : ℤ → BitVec w} {allowed : ℕ → Bool} {μ : ℕ → ℤ}
    (route : Fin width → Finset (Fin groups))
    (order : Fin J.b.count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z → Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hDepth : d+2 < S.lim.depth) (hDescFit : desc+3 ≤ S.lim.space) (hRowsFit : rows+2*J.b.count ≤ S.lim.space)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count))
    (hProductsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count))
    (hSlabApart : Apart rows (2*J.b.count) hi width)
    (hIDsFit : J.ids.toNat+J.b.count ≤ S.lim.space)
    (hProductsFit : J.b.results.toNat+J.b.count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hDescIDs : Apart desc 3 J.ids.toNat J.b.count)
    (hDescProducts : Apart desc 3 J.b.results.toNat J.b.count)
    (hDescSlab : Apart desc 3 hi width)
    (hMassWord : ∀ z : Fin width, |(original ((hi+z.val : ℕ) : ℤ)).toInt| +
      ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word)
    (hSlabStart : ∀ z : Fin width, mid ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ))
    (hMidKeep : ∀ z : ℕ, keep z → mid (z : ℤ) = start z)
    (hData : ∀ j : Fin J.b.count,
      let owner := ownerRouteIncidencePairEquiv route (order j)
      (mid ((J.ids.toNat+j.val : ℕ) : ℤ)).toInt = (owner.1.val : ℤ) ∧
        (mid ((J.b.results.toNat+j.val : ℕ) : ℤ)).toInt = rowValue owner.1 owner.2)
    {r ready : Set ℤ}
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : r ⊆ ready)
    (hIDs : OracleWalshInitializedRange r J.ids.toNat J.b.count)
    (hProducts : OracleWalshInitializedRange r J.b.results.toNat J.b.count)
    (hSlab : OracleWalshInitializedRange r hi width) :
    let cmd := selectorHighNativePreparedTileBody pDesc entry
    let args : List ℤ := [rows,desc,J.ids.toNat,J.b.results.toNat,J.b.count,hi]
    let scatterFuel := stepsPerStep S.disp*(120*J.b.count+125)
    Start S d cmd ⟨frame args,μ⟩ pos stack mid →
    EndStatement.exec S.code fuel origin start = EndStatement.exec S.code (tail+scatterFuel) pos mid →
    ∃ next slack, slack ≤ scatterFuel ∧
      EndStatement.exec S.code fuel origin start =
        EndStatement.exec S.code (tail+slack) (pos+cmd.size S.F) next ∧
      (∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g)) ∧
      (∀ z : ℕ, keep z → next (z : ℤ) = start z) ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final := by
  intro cmd args scatterFuel hStart hContinue
  have hRead (a : ℕ) (ha : a < S.lim.space) : (mid (a : ℤ)).toInt = μ a := by
    rw [hStart.rel.mem a ha]
    exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hStart.bounded.2 a))
  have hWords (j : Fin J.b.count) :
      let owner := ownerRouteIncidencePairEquiv route (order j)
      μ (J.ids.toNat+j.val) = (owner.1.val : ℤ) ∧
        μ (J.b.results.toNat+j.val) = rowValue owner.1 owner.2 := by
    have hj := j.isLt
    exact ⟨(hRead _ (by omega)).symm.trans (hData j).1,
      (hRead _ (by omega)).symm.trans (hData j).2⟩
  have hMass (z : Fin width) :
      |μ (hi+z.val)|+∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word := by
    have hz := z.isLt
    rw [← hRead _ (by omega),hSlabStart z]
    exact hMassWord z
  obtain ⟨out,t,live,hTrace,_,hValues,hKeeps,hTime⟩ :=
    selectorHighNativePreparedTile_exec route order rowValue keep
      hDescCode hEntry hProduce hPack hScatter hDepth hSpace hDescFit hRowsFit
      hIDsFit hProductsFit hSlabFit hIDsApart hProductsApart hSlabApart
      (fun z h => (hKeep z h).1) (fun z h => (hKeep z h).2.1)
      hDescIDs hDescProducts hDescSlab (fun z h => (hKeep z h).2.2)
      hIDs hProducts hSlab hWords hMass
  obtain ⟨next,n,final,F,hMachine,hFinalReady,hFinal⟩ :=
    oracleCompilerTracked_sim S hTrace hProc hCalls pos stack mid ready hStart hFrame hZero hNeg hReady
  have hTime' : n ≤ scatterFuel := F.le.trans (Nat.mul_le_mul_left _ hTime)
  have hScatterRun := selectorHighSteps_continue F.run
  have hFuel : tail+scatterFuel = (tail+(scatterFuel-n))+n := by dsimp [scatterFuel]; omega
  refine ⟨next,scatterFuel-n,Nat.sub_le ..,?_,?_,?_,?_⟩
  · exact hContinue.trans (hFuel ▸ hScatterRun (tail+(scatterFuel-n)))
  · intro z
    have hz := z.isLt
    rw [F.rel.mem _ (by omega),hValues z]
    change BitVec.ofInt w (μ (hi+z.val)+∑ g : ↥(route z), rowValue z g) = _
    rw [BitVec.ofInt_add]
    change wd w (μ (hi+z.val)) + _ = _
    rw [← hStart.rel.mem _ (by omega),hSlabStart z]

  · intro z hz
    by_cases hFit : z < S.lim.space
    · rw [F.rel.mem z hFit,hKeeps z hz,← hStart.rel.mem z hFit,hMidKeep z hz]
    · exact (selectorHighCallback_preservesArena hStart.low F z (by omega)).trans (hMidKeep z hz)

  · let finalLocals (x : Fin 7) := out.loc x.val
    have hLoc : frame (List.ofFn finalLocals) = out.loc := by
      funext x
      by_cases hx : x < 7
      · simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hx,
          dif_pos,Option.getD_some,finalLocals]
      · have hx' : ¬ x < args.length := by simp [args]; omega
        have hZeroLoc : frame args x = 0 := by simp [frame,List.getD_eq_getElem?_getD,hx']
        rw [selectorHighPreparedTile_loc hTrace.exec x (by omega)]
        change frame (List.ofFn finalLocals) x = frame args x
        rw [hZeroLoc]
        simp [frame,List.getD_eq_getElem?_getD,hx]
    have hOut : (⟨frame (List.ofFn finalLocals),out.mem⟩ : State) = out := by
      cases out
      simp_all
    refine ⟨finalLocals,out.mem,final,?_,?_,hFinalReady⟩
    · rw [hOut]
      exact ⟨F.rel,hStart.low,hStart.high⟩
    · rw [hOut]
      exact hTrace.exec.bounded hStart.bounded

/-- Link a single scheduled tile's actual readout to the compiled
descriptor writer and native scatter continuation. The entry witness
supplies the live compiler frame at the join. -/
theorem selectorHighCompiledTileReadoutScatter
    {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    {d stack pDesc entry pProduce pPack pScatter rows desc hi width groups tail : ℕ} {row : ℤ}
    {original start : ℤ → BitVec w} {allowed : ℕ → Bool}
    (before after : List EndStatement.Instr)
    (route : Fin width → Finset (Fin groups))
    (order : Fin J.b.count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z →
      77 ≤ z ∧ (z ≤ 80 ∨ J.b.RuntimeCallerCell J.p.start (z : ℤ)) ∧
      Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z)
    (hCode : S.code = before ++ selectorTileRuntimeBatch before.length ++ selectorHighClearTileScratch ++ after)
    (hResultsLower : 77 ≤ J.b.results)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original start row)
    (hRoute : ∀ j : Fin J.b.count,
      let owner := ownerRouteIncidencePairEquiv route (order j)
      J.request j.val = (owner.1.val : ℤ) ∧
      (J.A*J.B) (J.rows j.val) (J.cols j.val) = rowValue owner.1 owner.2)
    (hCaller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
      J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ))
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hArena : S.lim.space ≤ J.p.start)
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (S.lim.space : ℤ) ≤ J.d.table)
    (hArenaWord : (J.p.power : ℤ) ≤ S.lim.word)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hDepth : d+2 < S.lim.depth) (hDescFit : desc+3 ≤ S.lim.space) (hRowsFit : rows+2*J.b.count ≤ S.lim.space)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count))
    (hProductsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count))
    (hSlabApart : Apart rows (2*J.b.count) hi width)
    (hIDsFit : J.ids.toNat+J.b.count ≤ S.lim.space)
    (hProductsFit : J.b.results.toNat+J.b.count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hDescIDs : Apart desc 3 J.ids.toNat J.b.count)
    (hDescProducts : Apart desc 3 J.b.results.toNat J.b.count)
    (hDescSlab : Apart desc 3 hi width) :
    let cmd := selectorHighNativePreparedTileBody pDesc entry
    let rawPos := before.length+1015
    let pos := rawPos+77
    let args : List ℤ := [rows,desc,J.ids.toNat,J.b.results.toNat,J.b.count,hi]
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    let scatterFuel := stepsPerStep S.disp*(120*J.b.count+125)
    (∀ z : Fin width,
      |(original ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word) →
    ∀ (initialHeap : ℕ → ℤ) (r ready : Set ℤ),
      Start S d cmd ⟨frame args,initialHeap⟩ pos stack start →
      OracleCompilerFrameInitialized S.toSizes stack ready → cZERO ∈ ready → cNEG ∈ ready → r ⊆ ready →
      OracleWalshInitializedRange r J.ids.toNat J.b.count →
      OracleWalshInitializedRange r J.b.results.toNat J.b.count →
      OracleWalshInitializedRange r hi width →
    ∃ next slack, slack ≤ scatterFuel ∧
      EndStatement.exec S.code (tail+scatterFuel+77+tileFuel) before.length start =
        EndStatement.exec S.code (tail+slack) (pos+cmd.size S.F) next ∧
      (∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g)) ∧
      (∀ z : ℕ, keep z → next (z : ℤ) = start z) ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final := by
  intro cmd rawPos pos args tileFuel scatterFuel hMassWord initialHeap r ready
    hStaged hFrame hZero hNeg hReady hIDs hProducts hSlab
  obtain ⟨raw,hTile,hRawCells,hRawFrame,hRawNegative,hControls,hRawRequest,_⟩ :=
    J.runRelayedReadout before (selectorHighClearTileScratch ++ after) original start row
      (tail+scatterFuel+77) hPrepared hRelay
  have hTile' : EndStatement.exec S.code (tail+scatterFuel+77+tileFuel) before.length start =
      EndStatement.exec S.code (tail+scatterFuel+77) rawPos raw := by
    simpa only [hCode,tileFuel,rawPos,List.append_assoc] using hTile
  have hCleanup : CodeAt S.code rawPos selectorHighClearTileScratch := by
    rw [hCode]
    unfold CodeAt
    have hLen : rawPos = (before ++ selectorTileRuntimeBatch before.length).length := by
      simp [rawPos,selectorTileRuntimeBatch_length]
    rw [hLen,List.append_assoc (before ++ selectorTileRuntimeBatch before.length),
      List.drop_left]
    exact List.prefix_append ..
  have hRawZero : raw cZERO = 0 := by
    rw [hRawNegative _ (by decide),hStaged.rel.zero]
    rfl
  obtain ⟨mid,hClean,hCleanZero,hCleanKeep⟩ := selectorHighClearTileScratch_steps hCleanup hRawZero
  have hContinue : EndStatement.exec S.code (tail+scatterFuel+77+tileFuel) before.length start =
      EndStatement.exec S.code (tail+scatterFuel) pos mid :=
    hTile'.trans (selectorHighSteps_continue hClean (tail+scatterFuel))
  have hCells (j : ℕ) (hj : j < J.b.count) :
      mid (J.ids+j) = BitVec.ofInt w (J.request j) ∧
      (mid (J.b.results+j)).toInt = (J.A*J.B) (J.rows j) (J.cols j) := by
    have := J.idsLower
    rw [hCleanKeep _ (Or.inr (by omega)),hCleanKeep _ (Or.inr (by omega))]
    exact hRawCells j hj
  have hTileFrame (z : ℤ) (hz : 81 ≤ z) (h : J.b.RuntimeCallerCell J.p.start z) :
      mid z = original z := (hCleanKeep z (Or.inr (by omega))).trans (hRawFrame z hz h)
  have hNegative (z : ℤ) (hz : z < 0) : mid z = start z :=
    (hCleanKeep z (Or.inl hz)).trans (hRawNegative z hz)
  let μ (a : ℕ) := if a < S.lim.space then (mid a).toInt else initialHeap a
  have hData (j : Fin J.b.count) :
      let owner := ownerRouteIncidencePairEquiv route (order j)
      (mid ((J.ids.toNat+j.val : ℕ) : ℤ)).toInt = (owner.1.val : ℤ) ∧
        (mid ((J.b.results.toNat+j.val : ℕ) : ℤ)).toInt = rowValue owner.1 owner.2 := by
    have hIDsCast : ((J.ids.toNat+j.val : ℕ) : ℤ) = J.ids+j.val := by
      rw [Nat.cast_add,Int.toNat_of_nonneg (by have := J.idsLower; omega)]
    have hResultsCast : ((J.b.results.toNat+j.val : ℕ) : ℤ) = J.b.results+j.val := by
      rw [Nat.cast_add,Int.toNat_of_nonneg (by have := J.b.resultLower; have := J.b.requestLower; have := J.b.stateLower; omega)]
    refine ⟨?_,?_⟩
    · rw [hIDsCast,(hCells j.val j.isLt).1,(hRoute j).1]
      have hz := (ownerRouteIncidencePairEquiv route (order j)).1.isLt
      exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (by
        rw [abs_of_nonneg (by positivity)]
        omega))
    · rw [hResultsCast,(hCells j.val j.isLt).2,(hRoute j).2]
  have hStart : Start S d cmd ⟨frame args,μ⟩ pos stack mid := by
    apply selectorHighReadout_resumeStart hStaged hNegative
    intro a ha hNe
    by_cases hLow : a < 77
    · have hWord := (abs_nonneg _).trans (hStaged.bounded.2 a)
      rw [hCleanZero a (by positivity) (by omega)]
      change |(0#w).toInt| ≤ S.lim.word
      simpa using hWord
    by_cases hControl : a < 81
    · exact (hNe ((hCleanKeep a (Or.inr (by omega))).trans
        (hControls a (by omega) (by omega)))).elim
    by_cases hCallerCell : 81 ≤ (a : ℤ) ∧ J.b.RuntimeCallerCell J.p.start (a : ℤ)
    · exact (hNe ((hTileFrame _ hCallerCell.1 hCallerCell.2).trans
        (hRelay.frame _ (by omega) (by omega) (by omega) (Or.inr (by omega))).symm)).elim
    by_cases hIDsCell : ∃ j : Fin J.b.count, a = J.ids.toNat+j.val
    · obtain ⟨j,rfl⟩ := hIDsCell
      rw [(hData j).1,abs_of_nonneg (by positivity)]
      have := (ownerRouteIncidencePairEquiv route (order j)).1.isLt
      omega
    by_cases hResultsCell : ∃ j : Fin J.b.count, a = J.b.results.toNat+j.val
    · obtain ⟨j,rfl⟩ := hResultsCell
      rw [(hData j).2]
      let owner := ownerRouteIncidencePairEquiv route (order j)
      have hOne := Finset.single_le_sum
        (f := fun g : ↥(route owner.1) => |rowValue owner.1 g|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ owner.2)
      exact hOne.trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hMassWord owner.1))
    have hHigh := hCleanKeep a (Or.inr (by omega))
    have hResultOutside : (a : ℤ) < J.b.results ∨ J.b.results+J.b.count ≤ (a : ℤ) := by
      by_contra! hOverlap
      have hBase : 0 ≤ J.b.results := by omega
      have hBaseCast : (J.b.results.toNat : ℤ) = J.b.results := Int.toNat_of_nonneg hBase
      let j : Fin J.b.count := ⟨a-J.b.results.toNat,by omega⟩
      exact hResultsCell ⟨j,by dsimp [j]; omega⟩
    have hRequestInside : J.b.requests ≤ (a : ℤ) ∧ (a : ℤ) < J.b.requests+J.b.count := by
      by_contra! hOutside
      apply hCallerCell
      refine ⟨by omega,by omega,by omega,⟨by omega,?_⟩,Or.inr (by omega),?_,hResultOutside⟩
      · rcases hTable with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      · omega
    have hReqBase : 0 ≤ J.b.requests := by
      have := J.b.requestLower
      have := J.b.stateLower
      omega
    have hReqCast : (J.b.requests.toNat : ℤ) = J.b.requests := Int.toNat_of_nonneg hReqBase
    let j := a-J.b.requests.toNat
    have hj : j < J.b.count := by dsimp [j]; omega
    have ha' : (a : ℤ) = J.b.requests+j := by dsimp [j]; omega
    have hSourceWord : |J.b.source j| ≤ S.lim.word := by
      have hSource := (selectorTraceAddress_mem (J.p.rows*J.p.cols) J.p.rank J.p.depth
        J.p.outputWork (finFunctionFinEquiv (fun s => finProdFinEquiv (J.rows j s,J.cols j s)))).2
      change _ < J.p.power at hSource
      rw [J.source j hj,abs_of_nonneg (by positivity)]
      exact (Int.ofNat_le.mpr hSource.le).trans hArenaWord
    rw [hHigh,ha',hRawRequest j hj,ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hSourceWord)]
    exact hSourceWord
  have hMidKeep (z : ℕ) (hz : keep z) : mid (z : ℤ) = start z := by
    have hRawKeep : raw (z : ℤ) = start z := by
      obtain ⟨hLow,hProtect,_⟩ := hKeep z hz
      by_cases hSmall : z ≤ 80
      · exact hControls z (by omega) (by omega)
      · rcases hProtect with h | h
        · omega
        · exact (hRawFrame z (by omega) h).trans
            (hRelay.frame z (by omega) (by omega) (by omega) (Or.inr (by omega))).symm
    have hMidKeep := (hCleanKeep z (Or.inr (by have := (hKeep z hz).1; omega))).trans hRawKeep
    exact hMidKeep
  exact selectorHighCompiledScatterFromReadout S J route order rowValue keep
    (fun z hz => (hKeep z hz).2.2) hSpace hProc hCalls hDescCode hEntry hProduce hDepth
    hDescFit hRowsFit hPack hScatter hIDsApart hProductsApart hSlabApart hIDsFit
    hProductsFit hSlabFit hDescIDs hDescProducts hDescSlab hMassWord
    (fun z => hTileFrame _ (hCaller z).1 (hCaller z).2) hMidKeep hData
    hFrame hZero hNeg hReady hIDs hProducts hSlab hStart hContinue

/-- A caller cell outside the cleaned tile's arena, available in either
the ordinary caller prefix or the untouched suffix. -/
def SelectorHighCleanedCallerCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (stop z : ℕ) : Prop :=
  J.b.RuntimeCallerCell J.p.start (z : ℤ) ∨ stop ≤ z ∧ J.d.Protected z

/-- Execute a high tile and its native scatter using the cleaned same-heap return. -/
theorem selectorHighCompiledCleanedTileReadoutScatter
    {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    {d stack pDesc entry pProduce pPack pScatter rows desc hi width groups tail stop record : ℕ} {row : ℤ}
    {original start : ℤ → BitVec w} {allowed : ℕ → Bool}
    (before after : List EndStatement.Instr)
    (route : Fin width → Finset (Fin groups))
    (order : Fin J.b.count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z →
      77 ≤ z ∧ (z ≤ 80 ∨ SelectorHighCleanedCallerCell J stop z) ∧
      Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z)
    (hCode : S.code = before ++ selectorTileRuntimeBatch before.length ++
      selectorHighPackedArenaCleanup (before.length+1015) ++ after)
    (hCleanup : SelectorHighCleanupReady J original row record J.p.start stop)
    (hPool : 7 ≤ S.disp)
    (hArenaEnd : J.p.endAddress ≤ stop)
    (hTailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x)
    (hTop : (stop : ℤ) < (2 : ℤ)^(w-1))
    (hIDsEnd : J.ids+J.b.count ≤ (J.p.start : ℤ))
    (hResultsEnd : J.b.results+J.b.count ≤ (J.p.start : ℤ))
    (hSourceWord : ∀ j < J.b.count, |J.b.source j| ≤ S.lim.word)
    (hResultsLower : 77 ≤ J.b.results)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original start row)
    (hRoute : ∀ j : Fin J.b.count,
      let owner := ownerRouteIncidencePairEquiv route (order j)
      J.request j.val = (owner.1.val : ℤ) ∧
      (J.A*J.B) (J.rows j.val) (J.cols j.val) = rowValue owner.1 owner.2)
    (hCaller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
      J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ))
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hDepth : d+2 < S.lim.depth) (hDescFit : desc+3 ≤ S.lim.space) (hRowsFit : rows+2*J.b.count ≤ S.lim.space)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count))
    (hProductsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count))
    (hSlabApart : Apart rows (2*J.b.count) hi width)
    (hIDsFit : J.ids.toNat+J.b.count ≤ S.lim.space)
    (hProductsFit : J.b.results.toNat+J.b.count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hDescIDs : Apart desc 3 J.ids.toNat J.b.count)
    (hDescProducts : Apart desc 3 J.b.results.toNat J.b.count)
    (hDescSlab : Apart desc 3 hi width) :
    let cmd := selectorHighNativePreparedTileBody pDesc entry
    let pos := before.length+1106
    let args : List ℤ := [rows,desc,J.ids.toNat,J.b.results.toNat,J.b.count,hi]
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    let scatterFuel := stepsPerStep S.disp*(120*J.b.count+125)
    (∀ z : Fin width,
      |(original ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word) →
    ∀ (initialHeap : ℕ → ℤ) (r ready : Set ℤ),
      Start S d cmd ⟨frame args,initialHeap⟩ pos stack start →
      OracleCompilerFrameInitialized S.toSizes stack ready → cZERO ∈ ready → cNEG ∈ ready → r ⊆ ready →
      OracleWalshInitializedRange r J.ids.toNat J.b.count →
      OracleWalshInitializedRange r J.b.results.toNat J.b.count →
      OracleWalshInitializedRange r hi width →
    ∃ next slack, slack ≤ scatterFuel ∧
      EndStatement.exec S.code (tail+scatterFuel+(5*(stop-J.p.start)+87)+tileFuel) before.length start =
        EndStatement.exec S.code (tail+slack) (pos+cmd.size S.F) next ∧
      (∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g)) ∧
      (∀ z : ℕ, keep z → next (z : ℤ) = start z) ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final := by
  intro cmd pos args tileFuel scatterFuel hMassWord initialHeap r ready
    hStaged hFrame hZero hNeg hReady hIDs hProducts hSlab
  have hRequestWord (j : ℕ) (hj : j < J.b.count) : |J.request j| ≤ S.lim.word := by
    let owner := ownerRouteIncidencePairEquiv route (order ⟨j,hj⟩)
    rw [(hRoute ⟨j,hj⟩).1,abs_of_nonneg (by positivity)]
    have hOwner := owner.1.isLt
    omega
  have hProductWord (j : ℕ) (hj : j < J.b.count) :
      |(J.A*J.B) (J.rows j) (J.cols j)| ≤ S.lim.word := by
    let owner := ownerRouteIncidencePairEquiv route (order ⟨j,hj⟩)
    rw [(hRoute ⟨j,hj⟩).2]
    have hOne := Finset.single_le_sum
      (f := fun g : ↥(route owner.1) => |rowValue owner.1 g|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ owner.2)
    exact hOne.trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hMassWord owner.1))
  obtain ⟨mid,hExec,hStart,hCells,hKeepRead,hControls,hSuffix⟩ :=
    J.runCleanedToStart S before after original start row (tail+scatterFuel) stop record
      hCode hStaged hPrepared hRelay hCleanup hPool hArenaEnd hTailDiv hTop
      hTable hResultsLower hIDsEnd hResultsEnd hRequestWord hProductWord hSourceWord
  have hData (j : Fin J.b.count) :
      let owner := ownerRouteIncidencePairEquiv route (order j)
      (mid ((J.ids.toNat+j.val : ℕ) : ℤ)).toInt = (owner.1.val : ℤ) ∧
        (mid ((J.b.results.toNat+j.val : ℕ) : ℤ)).toInt = rowValue owner.1 owner.2 := by
    have hIDsCast : ((J.ids.toNat+j.val : ℕ) : ℤ) = J.ids+j.val := by
      rw [Nat.cast_add,Int.toNat_of_nonneg (by have := J.idsLower; omega)]
    have hResultsCast : ((J.b.results.toNat+j.val : ℕ) : ℤ) = J.b.results+j.val := by
      rw [Nat.cast_add,Int.toNat_of_nonneg (by have := J.b.resultLower; have := J.b.requestLower; have := J.b.stateLower; omega)]
    refine ⟨?_,?_⟩
    · rw [hIDsCast,(hCells j.val j.isLt).1,(hRoute j).1]
      have hz := (ownerRouteIncidencePairEquiv route (order j)).1.isLt
      exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (by
        rw [abs_of_nonneg (by positivity)]
        omega))
    · rw [hResultsCast,(hCells j.val j.isLt).2,(hRoute j).2]
  have hMidKeep (z : ℕ) (hz : keep z) : mid (z : ℤ) = start z := by
    obtain ⟨hLow,hProtect,_⟩ := hKeep z hz
    by_cases hSmall : z ≤ 80
    · exact hControls z (by omega) (by omega)
    · rcases hProtect with h | h
      · omega
      · have hOut : mid (z : ℤ) = original z := by
          rcases h with h | ⟨hEnd,hDiv⟩
          · exact hKeepRead z (by omega) (by have := h.2.1; omega) h
          · exact hSuffix z hEnd hDiv
        exact hOut.trans (hRelay.frame z (by omega) (by omega) (by omega) (Or.inr (by omega))).symm
  exact selectorHighCompiledScatterFromReadout S J route order rowValue keep
    (fun z hz => (hKeep z hz).2.2) hSpace hProc hCalls hDescCode hEntry hProduce hDepth
    hDescFit hRowsFit hPack hScatter hIDsApart hProductsApart hSlabApart hIDsFit
    hProductsFit hSlabFit hDescIDs hDescProducts hDescSlab hMassWord
    (fun z => hKeepRead _ (by have := (hCaller z).1; omega)
      (by have := (hCaller z).2.2.1; omega) (hCaller z).2)
    hMidKeep hData hFrame hZero hNeg hReady hIDs hProducts hSlab hStart hExec

/-- Link the staged high tile at an absolute dispatcher position. -/
def selectorHighStagedTileCode (G : CodeLayout) (pDesc entry pos : ℕ) : List EndStatement.Instr :=
  let stage := compileStmt G selectorHighStageCallbackBody pos
  let rawPos := pos+stage.length
  let callback := selectorHighNativePreparedTileBody pDesc entry
  stage ++ selectorTileRuntimeBatch rawPos ++ selectorHighClearTileScratch ++
    compileStmt G callback (rawPos+1015+77)

/-- Execute staging, selector readout, cleanup and scatter for one scheduled tile. -/
theorem selectorHighCompiledStagedTile
    {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    {d record stack pDesc entry pProduce pPack pScatter rows desc hi width groups tail : ℕ} {row : ℤ}
    {original start : ℤ → BitVec w} {allowed : ℕ → Bool}
    (pre post : List EndStatement.Instr)
    (route : Fin width → Finset (Fin groups))
    (order : Fin J.b.count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z →
      77 ≤ z ∧ (z ≤ 80 ∨ J.b.RuntimeCallerCell J.p.start (z : ℤ)) ∧
      Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z)
    (hCode : S.code = pre ++ selectorHighStagedTileCode S.toCodeLayout pDesc entry pre.length ++ post)
    (hRow : 0 ≤ row) (hRecordAddress : J.scatter.desc+6 = (record : ℤ))
    (hResultsLower : 77 ≤ J.b.results)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original start row)
    (hRoute : ∀ j : Fin J.b.count,
      let owner := ownerRouteIncidencePairEquiv route (order j)
      J.request j.val = (owner.1.val : ℤ) ∧
      (J.A*J.B) (J.rows j.val) (J.cols j.val) = rowValue owner.1 owner.2)
    (hCaller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
      J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ))
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hArena : S.lim.space ≤ J.p.start)
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (S.lim.space : ℤ) ≤ J.d.table)
    (hArenaWord : (J.p.power : ℤ) ≤ S.lim.word)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hDepth : d+2 < S.lim.depth) (hDescFit : desc+3 ≤ S.lim.space) (hRowsFit : rows+2*J.b.count ≤ S.lim.space)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count))
    (hProductsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count))
    (hSlabApart : Apart rows (2*J.b.count) hi width)
    (hIDsFit : J.ids.toNat+J.b.count ≤ S.lim.space)
    (hProductsFit : J.b.results.toNat+J.b.count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hDescIDs : Apart desc 3 J.ids.toNat J.b.count)
    (hDescProducts : Apart desc 3 J.b.results.toNat J.b.count)
    (hDescSlab : Apart desc 3 hi width) :
    let cmd := selectorHighNativePreparedTileBody pDesc entry
    let stagePos := pre.length
    let stage := compileStmt S.toCodeLayout selectorHighStageCallbackBody stagePos
    let before := pre ++ stage
    let rawPos := before.length+1015
    let pos := rawPos+77
    let args : List ℤ := [rows,desc,J.ids.toNat,J.b.results.toNat,J.b.count,hi]
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    let scatterFuel := stepsPerStep S.disp*(120*J.b.count+125)
    (∀ z : Fin width,
      |(original ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word) →
    ∀ (locals : Fin 7 → ℤ) (initialHeap : ℕ → ℤ) (r ready : Set ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),initialHeap⟩ stack start →
      (⟨frame (List.ofFn locals),initialHeap⟩ : State).Bounded S.lim →
      stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q →
      selectorHighStageCallbackBody.width ≤ S.F →
      64 < S.lim.space → (64 : ℤ) ∈ r →
      record+6 ≤ S.lim.space → OracleWalshInitializedRange r record 6 →
      (∀ j : Fin 6, initialHeap (record+j.val) = args[j.val]'(by simp [args,j.isLt])) →
      oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true →
      pos+cmd.size S.F ≤ S.disp → cmd.width ≤ S.F →
      OracleCompilerFrameInitialized S.toSizes stack ready → cZERO ∈ ready → cNEG ∈ ready → r ⊆ ready →
      OracleWalshInitializedRange r J.ids.toNat J.b.count →
      OracleWalshInitializedRange r J.b.results.toNat J.b.count →
      OracleWalshInitializedRange r hi width →
    let stageFuel := stepsPerStep S.disp*45
    ∃ next slack, slack ≤ stageFuel+scatterFuel ∧
      EndStatement.exec S.code (tail+stageFuel+scatterFuel+77+tileFuel) stagePos start =
        EndStatement.exec S.code (tail+slack)
          (pre.length+(selectorHighStagedTileCode S.toCodeLayout pDesc entry pre.length).length) next ∧
      (∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g)) ∧
      (∀ z : ℕ, keep z → next (z : ℤ) = start z) ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final := by
  intro cmd stagePos stage before rawPos pos args tileFuel scatterFuel hMassWord locals initialHeap r ready
    hFramed hBound hRoom hStageWidth hMailboxFit hMailboxLive hRecord hRecordLive hData hStageFit hBelow hWidth
    hFrame hZero hNeg hReady hIDs hProducts hSlab stageFuel
  let after := compileStmt S.toCodeLayout cmd pos ++ post
  have hStageEnd : stagePos+selectorHighStageCallbackBody.size S.F = before.length := by
    simp [before,stage,stagePos,length_compileStmt]
  have hLink : S.code = before ++ selectorTileRuntimeBatch before.length ++ selectorHighClearTileScratch ++ after := by
    simpa only [selectorHighStagedTileCode,before,stage,stagePos,rawPos,pos,cmd,after,
      List.length_append,List.append_assoc] using hCode
  have hStageCode : CodeAt S.code stagePos stage := by
    rw [hLink]
    unfold CodeAt
    simp only [before,stagePos,List.append_assoc,List.drop_left]
    exact List.prefix_append ..
  have hCallbackCode : CodeAt S.code pos (compileStmt S.toCodeLayout cmd pos) := by
    rw [hLink]
    unfold CodeAt
    have hLen : pos = (before ++ selectorTileRuntimeBatch before.length ++ selectorHighClearTileScratch).length := by
      simp [pos,rawPos,selectorTileRuntimeBatch_length,selectorHighClearTileScratch]
    rw [hLen,List.drop_left,← hLen]
    exact List.prefix_append ..
  have hStart : Start S d selectorHighStageCallbackBody
      ⟨frame (List.ofFn locals),initialHeap⟩ stagePos stack start :=
    ⟨hFramed,hStageCode,by omega,hStageWidth,hBound,hRoom⟩
  have hMailbox : initialHeap 64 = (record : ℤ) := by
    have hMailboxBits := (hRelay.unpack hPrepared.descriptor).2.2
    rw [hRecordAddress] at hMailboxBits
    have hEncoded : wd w (initialHeap 64) = wd w (record : ℤ) :=
      (hFramed.rel.mem 64 hMailboxFit).symm.trans hMailboxBits
    have hRecordWord : |(record : ℤ)| ≤ S.lim.word := by
      rw [abs_of_nonneg (by positivity)]
      omega
    have hDecoded := congrArg BitVec.toInt hEncoded
    rw [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 64)),
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hRecordWord)] at hDecoded
    exact hDecoded
  let tableArgs (j : Fin 6) := args[j.val]'(by simp [args,j.isLt])
  have hArgs : List.ofFn tableArgs = args := by
    apply List.ext_getElem
    · simp [args]
    · intro j hj hj'
      rw [List.getElem_ofFn]
  obtain ⟨staged,n,live,hTime,hRun,hPositive,hStaged,hTrace,hLive⟩ :=
    selectorHighStageCallback_compiled S locals tableArgs hStart hMailboxFit hMailboxLive hMailbox hRecord hSpace hRecordLive hData
      hFrame hZero hNeg hReady hProc hStageFit hCallbackCode hBelow hWidth
  rw [hArgs] at hStaged
  let orig (z : ℤ) := if z < 0 then staged z else original z
  have hOrig (z : ℤ) (hz : 0 ≤ z) : orig z = original z := if_neg (by omega)
  have hPrepared' : J.Prepared orig row := hPrepared.transport (fun z hz => by
    apply hOrig
    cases hz with
    | offsets j hj => exact (by have := (J.offsetsAddr j hj).1; omega)
    | ids j hj => have := J.idsLower; positivity
    | scatter j => have := J.scatterLower; positivity
    | descriptor j => positivity
    | metadata j => positivity
    | coefL i j => positivity
    | coefR i j => positivity
    | coefO i j => positivity
    | inputL x hx => positivity
    | inputR x hx => positivity)
  have hRelay' : SelectorTileBatchRowReady orig staged row := by
    refine ⟨(hPositive _ (by decide)).trans hRelay.cursor,?_,?_,?_⟩
    · rw [hPositive _ (by decide),hRelay.metadata,hOrig _ hRow]
    · intro j
      rw [hPositive _ (by positivity),hRelay.mailbox j,hOrig _ (by positivity)]
    · intro z h77 h20 h31 hScope
      by_cases hz : z < 0
      · exact (if_pos hz).symm
      · rw [hPositive _ (by omega),hRelay.frame _ h77 h20 h31 hScope,hOrig _ (by omega)]
  have hMass' (z : Fin width) :
      |(orig ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word := by
    rw [hOrig _ (by positivity)]
    exact hMassWord z
  obtain ⟨next,slack,hSlack,hTile,hValues,hKeepTile,hFinalTile⟩ :=
    selectorHighCompiledTileReadoutScatter S J (tail := tail+(stageFuel-n)) before after
      route order rowValue keep hKeep hLink hResultsLower hPrepared' hRelay' hRoute hCaller
      hSpace hArena hTable hArenaWord hProc hCalls hDescCode hEntry hProduce
      hDepth hDescFit hRowsFit hPack hScatter hIDsApart hProductsApart hSlabApart
      hIDsFit hProductsFit hSlabFit hDescIDs hDescProducts hDescSlab
      hMass' initialHeap r live hStaged (hFrame.mono hLive) (hLive hZero) (hLive hNeg)
      (hReady.trans hLive) hIDs hProducts hSlab
  have hStage := selectorHighSteps_continue hRun (tail+(stageFuel-n)+scatterFuel+77+tileFuel)
  rw [hStageEnd] at hStage
  have hFuel : tail+(stageFuel-n)+scatterFuel+77+tileFuel+n = tail+stageFuel+scatterFuel+77+tileFuel := by
    dsimp [stageFuel]
    omega
  change EndStatement.exec S.code (tail+(stageFuel-n)+scatterFuel+77+tileFuel+n) stagePos start =
    EndStatement.exec S.code (tail+(stageFuel-n)+scatterFuel+77+tileFuel) before.length staged at hStage
  rw [hFuel] at hStage
  refine ⟨next,stageFuel-n+slack,by omega,?_,?_,?_,?_⟩
  · simpa only [selectorHighStagedTileCode,stagePos,before,stage,pos,rawPos,cmd,
      List.length_append,selectorTileRuntimeBatch_length,length_compileStmt,Nat.add_assoc,
      show selectorHighClearTileScratch.length = 77 by simp [selectorHighClearTileScratch]]
      using hStage.trans hTile
  · intro z
    rw [hValues z,hOrig _ (by positivity)]

  · intro z hz
    exact (hKeepTile z hz).trans (hPositive z (by positivity))

  · obtain ⟨locals,heap,final,hFinal,hBound,hKeep⟩ := hFinalTile
    exact ⟨locals,heap,final,hFinal,hBound,hLive.trans hKeep⟩

/-- Write the two cleanup arguments after the six scatter-continuation
arguments, leaving those arguments intact. -/
def selectorHighCleanupRecordTailBody : Stmt :=
  .store (v 0 +' k 6) (v 1) ;;
  .store (v 0 +' k 7) (v 2)

theorem selectorHighCleanupRecordTail_exec
    {lim : Limits} {P : Program} {d record cut stop : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRecord : record+8 ≤ lim.space)
    (hOrder : cut ≤ stop) (hStop : stop ≤ lim.space) :
    ∃ out t ready, OracleNativeInitializedExec lim P d selectorHighCleanupRecordTailBody
      ⟨frame [record,cut,-(↑(stop-cut) : ℤ)],μ⟩ out t live ready ∧ t ≤ 20 ∧
      OracleWalshInitializedRange ready (record+6) 2 ∧ SameOutside μ out.mem (record+6) 2 ∧
      out.mem (record+6) = (cut : ℤ) ∧ out.mem (record+7) = -(↑(stop-cut) : ℤ) := by
  have hSix : ((record : ℤ)+6).toNat = record+6 := by omega
  have hSeven : ((record : ℤ)+7).toNat = record+7 := by omega
  have hCut : |(cut : ℤ)| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have hCount : |-(↑(stop-cut) : ℤ)| ≤ lim.word := by rw [abs_neg,abs_of_nonneg (by positivity)]; omega
  have hEnds : Ends lim P d selectorHighCleanupRecordTailBody
      ⟨frame [record,cut,-(↑(stop-cut) : ℤ)],μ⟩ 20
      (fun out => SameOutside μ out.mem (record+6) 2 ∧
        out.mem (record+6) = (cut : ℤ) ∧ out.mem (record+7) = -(↑(stop-cut) : ℤ)) := by
    unfold selectorHighCleanupRecordTailBody
    light_store (record+6) (cut : ℤ) using hSix
    light_store (record+7) (-(↑(stop-cut) : ℤ)) using hSeven
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      simp [Function.update_of_ne (show z ≠ record+6 by omega),
        Function.update_of_ne (show z ≠ record+7 by omega)]
    · simp
  obtain ⟨out,t,hExec,hTime,hOut⟩ := hEnds
  refine ⟨out,t,insert ((record : ℤ)+7) (insert ((record : ℤ)+6) live),?_,hTime,?_,hOut⟩
  · unfold selectorHighCleanupRecordTailBody at hExec ⊢
    cases hExec with | seq hA hB =>
    cases hA with | store ha va fa =>
    cases hB with | store hb vb fb =>
    exact .seq (.store ha va fa (by trivial) trivial) (.store hb vb fb (by trivial) trivial)
  · intro j hj hJ
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> simp [Nat.cast_add,add_assoc]

/-- Populate one complete companion record from the packed row and its
arena bounds. -/
def selectorHighPackedCleanedArgsWriterBody (pArgs pTail : ℕ) : Stmt :=
  .call pArgs [v 0,v 1,v 2,v 3] 6 ;;
  .call pTail [M (v 0 +' k 10),v 4,v 4 -' v 5] 6

theorem selectorHighPackedCleanedArgsWriter_meets
    {lim : Limits} {P : Program} {d entry pArgs pTail row record rows desc ids products count hi cut stop : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hArgs : P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hTail : P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRow : row+11 ≤ lim.space) (hRecord : record+8 ≤ lim.space)
    (hApart : Apart row 11 record 8)
    (hRows : rows ≤ lim.space) (hDesc : desc ≤ lim.space) (hHi : hi ≤ lim.space)
    (hIDs : ids ≤ lim.space) (hProducts : products ≤ lim.space) (hCount : count ≤ lim.space)
    (hOrder : cut ≤ stop) (hStop : stop ≤ lim.space)
    (hPtr : μ (row+10) = (record : ℤ))
    (hID : μ (row+1) = (ids : ℤ)) (hProduct : μ (row+5) = (products : ℤ))
    (hLength : μ (row+6) = (count : ℤ)) :
    Meets lim P entry d [row,rows,desc,hi,cut,stop] μ 125 (fun _ out =>
      SameOutside μ out record 8 ∧
      (∀ k : Fin 6, out (record+k.val) =
        ([rows,desc,ids,products,count,hi] : List ℤ)[k.val]) ∧
      out (record+6) = (cut : ℤ) ∧ out (record+7) = -(↑(stop-cut) : ℤ)) := by
  have ha : Apart row 11 record 6 := by unfold Apart at *; omega
  have hArgsRun := selectorHighPackedArgsWriter_meets (d := d+1) hArgs hSpace hRow
    (by omega) ha hRows hDesc hHi hIDs hProducts hCount hPtr hID hProduct hLength
  apply Meets.of_body he
  unfold selectorHighPackedCleanedArgsWriterBody
  refine Ends.callToThen hArgsRun ?_ (by light_side) hDepth (by light_time)
  rintro _ mem ⟨hArgsKeep,hArgsData⟩
  have hTailRun : Meets lim P pTail (d+1) [record,cut,-(↑(stop-cut) : ℤ)] mem 20
      (fun _ out => SameOutside mem out (record+6) 2 ∧
        out (record+6) = (cut : ℤ) ∧ out (record+7) = -(↑(stop-cut) : ℤ)) := by
    apply Meets.of_body hTail
    obtain ⟨out,t,_,hExec,ht,_,hData⟩ :=
      selectorHighCleanupRecordTail_exec (P := P) (d := d+1) (μ := mem) (live := ∅)
        hSpace hRecord hOrder hStop
    exact ⟨out,t,hExec.exec,ht,hData⟩
  have hArgPtr : mem (((row : ℤ)+10).toNat) = (record : ℤ) := by
    rw [show ((row : ℤ)+10).toNat = row+10 by omega,
      hArgsKeep (row+10) (by unfold Outside; unfold Apart at hApart; omega),hPtr]
  have hDiff : (cut : ℤ) - (stop : ℤ) = -(↑(stop-cut) : ℤ) := by omega
  refine Ends.callTo hTailRun ?_ ?_ hDepth (by light_time)
  · rintro _ out ⟨hKeep,hCut,hCount⟩
    refine ⟨?_,?_,hCut,hCount⟩
    · intro z hz
      exact (hKeep z (by unfold Outside at *; omega)).trans
        (hArgsKeep z (by unfold Outside at *; omega))
    · intro k
      exact (hKeep _ (Or.inl (by have := k.isLt; omega))).trans (hArgsData k)
  · light_side [hArgPtr,hDiff]

theorem selectorHighPackedCleanedArgsWriter_initialized
    {lim : Limits} {P : Program} {d t pArgs pTail row record rows desc hi cut stop : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hArgsCode : P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hTailCode : P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hLive : OracleWalshInitializedRange live row 11)
    (hApart : Apart row 11 record 8)
    (hPtr : μ (row+10) = (record : ℤ))
    (hExec : Exec lim P d (selectorHighPackedCleanedArgsWriterBody pArgs pTail)
      ⟨frame [row,rows,desc,hi,cut,stop],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighPackedCleanedArgsWriterBody pArgs pTail)
      ⟨frame [row,rows,desc,hi,cut,stop],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready record 8 ∧ SameOutside μ out.mem record 8 := by
  unfold selectorHighPackedCleanedArgsWriterBody at hExec ⊢
  cases hExec with | seq hA hB =>
  cases hA with | @call _ _ mid _ _ _ _ work hArgs he hd hA =>
  rw [hArgsCode,Option.some.injEq] at he
  subst_vars
  have hWrite : Exec lim P (d+1) selectorHighPackedArgsWriterBody
      ⟨frame [row,rows,desc,hi],μ⟩ mid work := by
    simpa [frame,Expr.val] using hA
  obtain ⟨ready,hTrack,hRecord,hKeep⟩ := selectorHighPackedArgsWriter_initialized hLive hPtr hWrite
  have hPtr' : mid.mem ((row : ℤ)+10).toNat = (record : ℤ) := by
    rw [show ((row : ℤ)+10).toNat = row+10 by omega,
      hKeep (row+10) (by unfold Outside; unfold Apart at hApart; omega),hPtr]
  cases hB with | @call _ _ after _ _ _ _ work' hArgs' he hd' hB =>
  rw [hTailCode,Option.some.injEq] at he
  subst_vars
  have hTail : Exec lim P (d+1) selectorHighCleanupRecordTailBody
      ⟨frame [record,cut,(cut : ℤ)-stop],mid.mem⟩ after work' := by
    simpa [frame,Expr.val,Op.eval,hPtr'] using hB
  have hTailData : ∃ final, OracleNativeInitializedExec lim P (d+1) selectorHighCleanupRecordTailBody
      ⟨frame [record,cut,(cut : ℤ)-stop],mid.mem⟩ after work' ready final ∧
      OracleWalshInitializedRange final record 8 ∧ SameOutside mid.mem after.mem (record+6) 2 := by
    unfold selectorHighCleanupRecordTailBody at hTail ⊢
    cases hTail with | seq hL hR =>
    cases hL with | store ha va fa =>
    cases hR with | store hb vb fb =>
    refine ⟨_,.seq (.store ha va fa (by trivial) trivial)
      (.store hb vb fb (by trivial) trivial),?_,?_⟩
    · intro k hlo hhi
      by_cases h : k < 6
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hRecord k hlo h))
      · have hCase : k = 6 ∨ k = 7 := by omega
        rcases hCase with rfl | rfl <;> simp [frame,Expr.val,Op.eval]
    · intro z hz
      unfold Outside at hz
      simp [frame,Expr.val,Op.eval,show ((record : ℤ)+6).toNat = record+6 by omega,
        show ((record : ℤ)+7).toNat = record+7 by omega,Function.update_of_ne (show z ≠ record+6 by omega),
        Function.update_of_ne (show z ≠ record+7 by omega)]
  obtain ⟨final,hTailTrack,hFinal,hTailFrame⟩ := hTailData
  refine ⟨final,.seq
    (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hArgsCode hd
      (by simpa [frame,Expr.val] using hTrack))
    (.call (σ' := after) hArgs' ?_ hTailCode hd'
      (by simpa [frame,Expr.val,Op.eval,hPtr'] using hTailTrack)),hFinal,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl | rfl | rfl
    · exact ⟨by trivial,hTrack.keeps (hLive 10 (by decide) (by decide))⟩
    · trivial
    · trivial
  · intro z hz
    exact (hTailFrame z (by unfold Outside at *; omega)).trans
      (hKeep z (by unfold Outside at *; omega))

/-- Populate the companion records in order using a table of arena bounds. -/
def selectorHighPackedCleanedArgsSweepBody (pWrite : ℕ) : Stmt :=
  .for 6 (v 1) (.call pWrite
    [v 0 +' k 11 *' v 6,v 2,v 3,v 4,M (v 5 +' k 2 *' v 6),M (v 5 +' k 2 *' v 6 +' k 1)] 7)

def SelectorHighCleanedCompanionOutside (records total z : ℕ) : Prop :=
  ∀ j < total, Outside (records+14*j) 8 z

def SelectorHighCleanedCompanionData (records rows desc hi : ℕ)
    (ids products count cut stop : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℤ) : Prop :=
  (∀ k : Fin 6, mem (records+14*j+k.val) =
    ([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val]) ∧
  mem (records+14*j+6) = (cut j : ℤ) ∧ mem (records+14*j+7) = -(↑(stop j-cut j) : ℤ)

theorem selectorHighPackedCleanedArgsSweep_meets
    {lim : Limits} {P : Program} {d entry pWrite pArgs pTail base total records bounds rows desc hi : ℕ}
    {μ : ℕ → ℤ} (ids products count cut stop : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hArgs : P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hTail : P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDescriptors : base+11*total ≤ lim.space) (hRecords : records+14*total ≤ lim.space)
    (hBounds : bounds+2*total ≤ lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hRows : rows ≤ lim.space) (hDesc : desc ≤ lim.space) (hHi : hi ≤ lim.space)
    (hFieldsFit : ∀ j < total, ids j ≤ lim.space ∧ products j ≤ lim.space ∧ count j ≤ lim.space)
    (hArenaFit : ∀ j < total, cut j ≤ stop j ∧ stop j ≤ lim.space)
    (hFields : ∀ j < total, let row := base+11*j
      μ (row+10) = ((records+14*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧ μ (row+6) = (count j : ℤ))
    (hBoundData : ∀ j < total, μ (bounds+2*j) = (cut j : ℤ) ∧
      μ (bounds+2*j+1) = (stop j : ℤ)) :
    Meets lim P entry d [base,total,rows,desc,hi,bounds] μ (170*total+10) (fun _ out =>
      (∀ z, SelectorHighCleanedCompanionOutside records total z → out z = μ z) ∧
      ∀ j < total, SelectorHighCleanedCompanionData records rows desc hi ids products count cut stop j out) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ z, SelectorHighCleanedCompanionOutside records total z → mem z = μ z) ∧
    ∀ j < n, SelectorHighCleanedCompanionData records rows desc hi ids products count cut stop j mem
  have hCountWord : (total : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighPackedCleanedArgsSweepBody
  refine Ends.forScratch [7] Inv total 154 ⟨fun _ _ => rfl,by simp⟩ ?_ ?_ ?_
    (by simp) (by simp) hCountWord (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hOutside,hPrior⟩
    let row := base+11*j
    let record := records+14*j
    have hReadRow (k : ℕ) (hk : k < 11) : mem (row+k) = μ (row+k) := by
      apply hOutside
      intro i hi
      unfold Outside
      unfold Apart at hApart
      dsimp [row]
      omega
    have hReadBounds (k : ℕ) (hk : k < 2) : mem (bounds+2*j+k) = μ (bounds+2*j+k) := by
      apply hOutside
      intro i hi
      unfold Outside
      unfold Apart at hBoundsApart
      omega
    obtain ⟨hCut,hStop⟩ := hArenaFit j hj
    obtain ⟨hIDFit,hProductFit,hCountFit⟩ := hFieldsFit j hj
    obtain ⟨hPtr,hID,hProduct,hLength⟩ := hFields j hj
    have hRun := selectorHighPackedCleanedArgsWriter_meets (d := d+1) hWrite hArgs hTail
      (by omega) hSpace (show row+11 ≤ lim.space by dsimp [row]; omega)
      (show record+8 ≤ lim.space by dsimp [record]; omega)
      (show Apart row 11 record 8 by unfold Apart at *; dsimp [row,record]; omega)
      hRows hDesc hHi hIDFit hProductFit hCountFit hCut hStop
      ((hReadRow 10 (by decide)).trans hPtr) ((hReadRow 1 (by decide)).trans hID)
      ((hReadRow 5 (by decide)).trans hProduct) ((hReadRow 6 (by decide)).trans hLength)
    have hRead0 : mem (((bounds : ℤ)+2*(j : ℤ)).toNat) = (cut j : ℤ) := by
      rw [show ((bounds : ℤ)+2*(j : ℤ)).toNat = bounds+2*j by omega]
      exact (by simpa using hReadBounds 0 (by decide) :
        mem (bounds+2*j) = μ (bounds+2*j)).trans (hBoundData j hj).1
    have hRead1 : mem (((bounds : ℤ)+2*(j : ℤ)+1).toNat) = (stop j : ℤ) := by
      rw [show ((bounds : ℤ)+2*(j : ℤ)+1).toNat = bounds+2*j+1 by omega]
      exact (hReadBounds 1 (by decide)).trans (hBoundData j hj).2
    refine Ends.callTo hRun ?_ ?_ (by omega) (by light_time)
    · intro _ out ⟨hFrame,hRecord⟩
      refine ⟨fun z hz => (hFrame z (hz j hj)).trans (hOutside z hz),?_⟩
      intro i hi
      by_cases heq : i = j
      · subst i
        exact hRecord
      · have hSaved (k : ℕ) (hk : k < 8) : out (records+14*i+k) = mem (records+14*i+k) :=
          hFrame _ (by unfold Outside; dsimp [record]; omega)
        obtain ⟨hData,hCutData,hStopData⟩ := hPrior i (by omega)
        exact ⟨fun k => (hSaved k.val (by have := k.isLt; omega)).trans (hData k),
          (hSaved 6 (by decide)).trans hCutData,(hSaved 7 (by decide)).trans hStopData⟩
    · light_side [row,Nat.cast_add,Nat.cast_mul,hRead0,hRead1]
  · intro _ _ h
    exact h
  · intros
    light_side

theorem selectorHighPackedCleanedArgsSweep_initialized
    {lim : Limits} {P : Program} {d t pWrite pArgs pTail base total records rows desc hi bounds : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (cut stop : ℕ → ℕ)
    (hWrite : P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hArgsCode : P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hTailCode : P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hBoundsLive : OracleWalshInitializedRange live bounds ((2*total : ℕ) : ℤ))
    (hBounds : ∀ j < total, μ (bounds+2*j) = (cut j : ℤ) ∧ μ (bounds+2*j+1) = (stop j : ℤ))
    (hLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hPtr : ∀ j < total, μ (base+11*j+10) = ((records+14*j : ℕ) : ℤ))
    (hExec : Exec lim P d (selectorHighPackedCleanedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighPackedCleanedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ out t live ready ∧
      (∀ j < total, OracleWalshInitializedRange ready ((records+14*j : ℕ) : ℤ) 8) ∧
      (∀ z, SelectorHighCleanedCompanionOutside records total z → out.mem z = μ z) ∧ (∀ x ≥ 8, out.loc x = 0) := by
  let Inv (j : ℕ) (s : State) (r : Set ℤ) :=
    s.loc 0 = (base : ℤ) ∧ s.loc 1 = (total : ℤ) ∧ s.loc 2 = (rows : ℤ) ∧
    s.loc 3 = (desc : ℤ) ∧ s.loc 4 = (hi : ℤ) ∧ s.loc 5 = (bounds : ℤ) ∧ s.loc 6 = (j : ℤ) ∧
    live ⊆ r ∧ (∀ i < j, OracleWalshInitializedRange r ((records+14*i : ℕ) : ℤ) 8) ∧
    (∀ z, SelectorHighCleanedCompanionOutside records total z → s.mem z = μ z) ∧ (∀ x ≥ 8, s.loc x = 0)
  suffices h : ∃ ready, OracleNativeInitializedExec lim P d (selectorHighPackedCleanedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ out t live ready ∧ Inv total out ready by
    obtain ⟨ready,hTrace,_,_,_,_,_,_,_,_,hRecords,hFrame,hLoc⟩ := h
    exact ⟨ready,hTrace,hRecords,hFrame,hLoc⟩
  unfold selectorHighPackedCleanedArgsSweepBody at hExec ⊢
  refine oracleNativeFor_initialized (m := total) _ _ Inv hExec ?_ ?_ ?_
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Set.Subset.rfl,by simp,fun _ _ => rfl,?_⟩
    intro x hx
    simp [frame,List.getD_eq_getElem?_getD,Function.update_of_ne (show x ≠ 6 by omega),show ¬ x < 6 by omega]
  · intro j s r h
    exact ⟨h.2.2.2.2.2.2.1,h.2.1,trivial⟩
  · intro j hj a b work r hInv hCall
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,hReady,hPrior,hFrame,hLoc⟩ := hInv
    cases hCall with | @call _ _ mid _ _ _ _ time hArgs he hd hCall =>
    rw [hWrite,Option.some.injEq] at he
    subst_vars
    let row := base+11*j
    let record := records+14*j
    have hPtr' : a.mem (row+10) = (record : ℤ) := by
      refine (hFrame _ ?_).trans (hPtr j hj)
      intro i hi
      unfold Outside
      unfold Apart at hApart
      dsimp [row]
      omega
    have hRowLive : OracleWalshInitializedRange r row 11 := by
      intro i hi' hi''
      apply hReady
      have h := hLive (11*(j : ℤ)+i) (by omega) (by push_cast; omega)
      simpa [row,Nat.cast_add,Nat.cast_mul,add_assoc] using h
    have hAccess (k : ℕ) (hk : k < 2) : ((bounds : ℤ)+2*(j : ℤ)+k) ∈ r := by
      apply hReady
      have h := hBoundsLive (2*(j : ℤ)+k) (by omega) (by push_cast; omega)
      simpa [add_assoc] using h
    have hBoundKeep (k : ℕ) (hk : k < 2) : a.mem (bounds+2*j+k) = μ (bounds+2*j+k) := by
      apply hFrame
      intro i hi
      unfold Outside
      unfold Apart at hBoundsApart
      omega
    have hRead0 : a.mem (((bounds : ℤ)+2*(j : ℤ)).toNat) = (cut j : ℤ) := by
      rw [show ((bounds : ℤ)+2*(j : ℤ)).toNat = bounds+2*j by omega]
      exact (by simpa using hBoundKeep 0 (by decide) :
        a.mem (bounds+2*j) = μ (bounds+2*j)).trans (hBounds j hj).1
    have hRead1 : a.mem (((bounds : ℤ)+2*(j : ℤ)+1).toNat) = (stop j : ℤ) := by
      rw [show ((bounds : ℤ)+2*(j : ℤ)+1).toNat = bounds+2*j+1 by omega]
      exact (hBoundKeep 1 (by decide)).trans (hBounds j hj).2
    have hRun : Exec lim P (d+1) (selectorHighPackedCleanedArgsWriterBody pArgs pTail)
        ⟨frame [row,rows,desc,hi,cut j,stop j],a.mem⟩ mid time := by
      simpa [Expr.val,Op.eval,h0,h2,h3,h4,h5,h6,row,Nat.cast_add,Nat.cast_mul,hRead0,hRead1] using hCall
    obtain ⟨ready,hTrack,hRecord,hRest⟩ :=
      selectorHighPackedCleanedArgsWriter_initialized hArgsCode hTailCode hRowLive
        (by unfold Apart at *; dsimp [row,record]; omega) hPtr' hRun
    refine ⟨ready,.call (σ' := mid) hArgs ?_ hWrite hd
      (by simpa [Expr.val,Op.eval,h0,h2,h3,h4,h5,h6,row,Nat.cast_add,Nat.cast_mul,hRead0,hRead1] using hTrack),
      ?_,?_,?_,?_,?_,?_,?_,hReady.trans hTrack.keeps,?_,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · trivial
      · refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,h5,h6] using hAccess 0 (by decide)
      · refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,h5,h6] using hAccess 1 (by decide)
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simpa [Function.update_of_ne] using h3
    · simpa [Function.update_of_ne] using h4
    · simpa [Function.update_of_ne] using h5
    · simp [Expr.val,Op.eval,Function.update_of_ne,h6]
    · intro i hi'
      by_cases he : i = j
      · subst i
        exact hRecord
      · exact (hPrior i (by omega)).mono hTrack.keeps
    · intro z hz
      exact (hRest z (hz j hj)).trans (hFrame z hz)

    · intro x hx
      simpa [Function.update_of_ne (show x ≠ 6 by omega),Function.update_of_ne (show x ≠ 7 by omega)]
        using hLoc x hx

/-- Reset the loop's return slot before the seven-local high dispatcher. -/
def selectorHighPackedCleanedArgsSweepEntryBody (pWrite : ℕ) : Stmt :=
  selectorHighPackedCleanedArgsSweepBody pWrite ;; .set 7 (k 0)

/-- Compile record preparation and enter the raw dispatcher with the cursor initialized. -/
theorem selectorHighPackedCleanedArgsSweep_enterDispatcher
    {w : ℕ} (S : Setting w)
    {d pos stack entry pWrite pArgs pTail base total records bounds rows desc hi baseCell countCell tail : ℕ}
    {μ : ℕ → ℤ} {m : ℤ → BitVec w} {live ready : Set ℤ} {allowed : ℕ → Bool} (ids products count cut stop : ℕ → ℕ)
    (he : S.P[entry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hArgs : S.P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hTail : S.P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hDepth : d+1 < S.lim.depth) (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hDescriptors : base+11*total ≤ S.lim.space) (hRecords : records+14*total ≤ S.lim.space)
    (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hRows : rows ≤ S.lim.space) (hDesc : desc ≤ S.lim.space) (hHi : hi ≤ S.lim.space)
    (hFieldsFit : ∀ j < total, ids j ≤ S.lim.space ∧ products j ≤ S.lim.space ∧ count j ≤ S.lim.space)
    (hArenaFit : ∀ j < total, cut j ≤ stop j ∧ stop j ≤ S.lim.space)
    (hFields : ∀ j < total, let row := base+11*j
      μ (row+10) = ((records+14*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧ μ (row+6) = (count j : ℤ))
    (hBoundData : ∀ j < total, μ (bounds+2*j) = (cut j : ℤ) ∧
      μ (bounds+2*j+1) = (stop j : ℤ))
    (hStart : Start S d (selectorHighPackedCleanedArgsSweepEntryBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ pos stack m)
    (hLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hBoundsLive : OracleWalshInitializedRange live bounds ((2*total : ℕ) : ℤ))
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : live ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedCleanedArgsSweepEntryBody pWrite) = true)
    (hInitCode : CodeAt S.code (pos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hRecordBase : 80 < records)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCleanedCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCleanedCompanionOutside records total countCell)
    (hBaseValue : m baseCell = BitVec.ofInt w base)
    (hCountValue : m countCell = BitVec.ofInt w total)
    (hOneWord : 1 ≤ S.lim.word) :
    let budget := stepsPerStep S.disp*(170*total+12)
    ∃ (next : ℤ → BitVec w) (slack : ℕ) (state : State) (final : Set ℤ),
      slack ≤ budget ∧ EndStatement.exec S.code (tail+5+budget) pos m =
        EndStatement.exec S.code (tail+slack) (pos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F+5) next ∧
      SelectorTileBatchDispatchCursor next base total 0 ∧
      Framed S.toSizes state stack next ∧ state.Bounded S.lim ∧
      (∀ i ≥ 7, state.loc i = 0) ∧ ready ⊆ final ∧
      (∀ j < total, OracleWalshInitializedRange final ((records+14*j : ℕ) : ℤ) 8) ∧
      (∀ j < total, SelectorHighCleanedCompanionData records rows desc hi ids products count cut stop j state.mem) ∧
      (∀ a : ℕ, 81 ≤ a → SelectorHighCleanedCompanionOutside records total a → next (a : ℤ) = m (a : ℤ)) := by
  intro budget
  obtain ⟨body,hBody,out,t,hExec,hTime,_,hData⟩ :=
    selectorHighPackedCleanedArgsSweep_meets (μ := μ) ids products count cut stop he hWrite hArgs hTail
      hDepth hSpace hDescriptors hRecords hBounds hApart hBoundsApart hRows hDesc hHi
      hFieldsFit hArenaFit hFields hBoundData
  rw [he,Option.some.injEq] at hBody
  subst body
  obtain ⟨native,hTrace,hLive',hOutside,hLoc⟩ :=
    selectorHighPackedCleanedArgsSweep_initialized cut stop hWrite hArgs hTail hApart hBoundsApart
      hBoundsLive hBoundData hLive (fun j hj => (hFields j hj).1) hExec
  let reset : State := {out with loc := Function.update out.loc 7 0}
  have hSafe : Expr.Safe S.lim out (k 0) := by
    simp [Expr.Safe]
    omega
  have hReset : OracleNativeInitializedExec S.lim S.P d (.set 7 (k 0)) out reset
      ((k 0).cost+1) native native := by
    exact .set hSafe trivial
  have hWhole : OracleNativeInitializedExec S.lim S.P d
      (selectorHighPackedCleanedArgsSweepEntryBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ reset (t+((k 0).cost+1)) live native :=
    .seq hTrace hReset
  obtain ⟨after,n,final,F,_,hRetained,hEmbed⟩ :=
    oracleCompilerTracked_sim S hWhole hProc hCalls pos stack m ready hStart hFrame hZero hNeg hReady
  have hBound := hWhole.exec.bounded hStart.bounded
  have hFramed : Framed S.toSizes reset stack after := ⟨F.rel,hStart.low,hStart.high⟩
  have hResetLoc (i : ℕ) (hi : 7 ≤ i) : reset.loc i = 0 := by
    by_cases he : i = 7
    · subst i
      simp [reset]
    · simpa [reset,Function.update_of_ne he] using hLoc i (by omega)
  have hAfter (a : ℕ) (ha : SelectorHighCleanedCompanionOutside records total a) :
      after (a : ℤ) = m a := by
    by_cases hFit : a < S.lim.space
    · rw [F.rel.mem a hFit,hOutside a ha,hStart.rel.mem a hFit]
    · exact selectorHighCallback_preservesArena hStart.low F a (by omega)
  obtain ⟨next,hInit,hCursor,hKeep,heap',hNext,hNextBound⟩ :=
    selectorHighPackedDispatcherInit_frame S hInitCode hFramed hBound hBaseCell hCountCell
      ((hAfter _ hBaseOutside).trans hBaseValue) ((hAfter _ hCountOutside).trans hCountValue)
      (by omega) (by omega) hOneWord
  have hN : n ≤ budget := F.le.trans (Nat.mul_le_mul_left _ (by
    simp [Expr.cost]
    omega))
  have hPrepRun := selectorHighSteps_continue F.run (tail+(budget-n)+5)
  have hInitRun := selectorHighSteps_continue hInit (tail+(budget-n))
  have hFuel : tail+(budget-n)+5+n = tail+5+budget := by omega
  change EndStatement.exec S.code (tail+(budget-n)+5+n) pos m =
    EndStatement.exec S.code (tail+(budget-n)+5)
      (pos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F) after at hPrepRun
  rw [hFuel] at hPrepRun
  refine ⟨next,budget-n,{reset with mem := heap'},final,Nat.sub_le ..,hPrepRun.trans hInitRun,
    hCursor,hNext,hNextBound,hResetLoc,hRetained,(fun j hj => (hLive' j hj).mono hEmbed),?_,?_⟩
  · intro j hj
    have hSync (k : ℕ) (hk : k < 8) : heap' (records+14*j+k) = out.mem (records+14*j+k) := by
      have hFit : records+14*j+k < S.lim.space := by omega
      have hEncoded := (hNext.rel.mem _ hFit).symm.trans
        ((hKeep _ (Or.inr (by omega))).trans (hFramed.rel.mem _ hFit))
      have hWord := hNextBound.2 (records+14*j+k)
      have hWord' := hBound.2 (records+14*j+k)
      have hd := congrArg BitVec.toInt hEncoded
      rw [toInt_wd (S.fits.inRange hWord),toInt_wd (S.fits.inRange hWord')] at hd
      exact hd
    obtain ⟨hArgsData,hCut,hStop⟩ := hData j hj
    exact ⟨fun k => (hSync k.val (by have := k.isLt; omega)).trans (hArgsData k),
      (hSync 6 (by decide)).trans hCut,(hSync 7 (by decide)).trans hStop⟩
  · intro a ha hA
    exact (hKeep a (Or.inr (by omega))).trans (hAfter a hA)

/-- Link the staged high tile at an absolute dispatcher position. -/
def selectorHighCleanedStagedTileCode (G : CodeLayout) (pDesc entry pos : ℕ) : List EndStatement.Instr :=
  let stage := compileStmt G selectorHighStageCallbackBody pos
  let rawPos := pos+stage.length
  let callback := selectorHighNativePreparedTileBody pDesc entry
  stage ++ selectorTileRuntimeBatch rawPos ++
    selectorHighPackedArenaCleanup (rawPos+1015) ++
    compileStmt G callback (rawPos+1106)

/-- Execute staging, selector readout, cleanup and scatter for one scheduled tile. -/
theorem selectorHighCompiledCleanedStagedTile
    {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    {d record stack pDesc entry pProduce pPack pScatter rows desc hi width groups tail stop : ℕ} {row : ℤ}
    {original start : ℤ → BitVec w} {allowed : ℕ → Bool}
    (pre post : List EndStatement.Instr)
    (route : Fin width → Finset (Fin groups))
    (order : Fin J.b.count ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (z : Fin width) → ↥(route z) → ℤ) (keep : ℕ → Prop)
    (hKeep : ∀ z, keep z →
      77 ≤ z ∧ (z ≤ 80 ∨ SelectorHighCleanedCallerCell J stop z) ∧
      Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z)
    (hCode : S.code = pre ++ selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry pre.length ++ post)
    (hCleanup : SelectorHighCleanupReady J original row record J.p.start stop)
    (hPool : 7 ≤ S.disp)
    (hArenaEnd : J.p.endAddress ≤ stop)
    (hTailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x)
    (hTop : (stop : ℤ) < (2 : ℤ)^(w-1))
    (hIDsEnd : J.ids+J.b.count ≤ (J.p.start : ℤ))
    (hResultsEnd : J.b.results+J.b.count ≤ (J.p.start : ℤ))
    (hSourceWord : ∀ j < J.b.count, |J.b.source j| ≤ S.lim.word)
    (hRow : 0 ≤ row) (hRecordAddress : J.scatter.desc+6 = (record : ℤ))
    (hResultsLower : 77 ≤ J.b.results)
    (hPrepared : J.Prepared original row) (hRelay : SelectorTileBatchRowReady original start row)
    (hRoute : ∀ j : Fin J.b.count,
      let owner := ownerRouteIncidencePairEquiv route (order j)
      J.request j.val = (owner.1.val : ℤ) ∧
      (J.A*J.B) (J.rows j.val) (J.cols j.val) = rowValue owner.1 owner.2)
    (hCaller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
      J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ))
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hTable : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hDepth : d+2 < S.lim.depth) (hDescFit : desc+3 ≤ S.lim.space) (hRowsFit : rows+2*J.b.count ≤ S.lim.space)
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hIDsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count))
    (hProductsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count))
    (hSlabApart : Apart rows (2*J.b.count) hi width)
    (hIDsFit : J.ids.toNat+J.b.count ≤ S.lim.space)
    (hProductsFit : J.b.results.toNat+J.b.count ≤ S.lim.space)
    (hSlabFit : hi+width ≤ S.lim.space)
    (hDescIDs : Apart desc 3 J.ids.toNat J.b.count)
    (hDescProducts : Apart desc 3 J.b.results.toNat J.b.count)
    (hDescSlab : Apart desc 3 hi width) :
    let cmd := selectorHighNativePreparedTileBody pDesc entry
    let stagePos := pre.length
    let stage := compileStmt S.toCodeLayout selectorHighStageCallbackBody stagePos
    let before := pre ++ stage
    let pos := before.length+1106
    let cleanFuel := 5*(stop-J.p.start)+87
    let args : List ℤ := [rows,desc,J.ids.toNat,J.b.results.toNat,J.b.count,hi]
    let tileFuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    let scatterFuel := stepsPerStep S.disp*(120*J.b.count+125)
    (∀ z : Fin width,
      |(original ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word) →
    ∀ (locals : Fin 7 → ℤ) (initialHeap : ℕ → ℤ) (r ready : Set ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),initialHeap⟩ stack start →
      (⟨frame (List.ofFn locals),initialHeap⟩ : State).Bounded S.lim →
      stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q →
      selectorHighStageCallbackBody.width ≤ S.F →
      64 < S.lim.space → (64 : ℤ) ∈ r →
      record+6 ≤ S.lim.space → OracleWalshInitializedRange r record 6 →
      (∀ j : Fin 6, initialHeap (record+j.val) = args[j.val]'(by simp [args,j.isLt])) →
      oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true →
      pos+cmd.size S.F ≤ S.disp → cmd.width ≤ S.F →
      OracleCompilerFrameInitialized S.toSizes stack ready → cZERO ∈ ready → cNEG ∈ ready → r ⊆ ready →
      OracleWalshInitializedRange r J.ids.toNat J.b.count →
      OracleWalshInitializedRange r J.b.results.toNat J.b.count →
      OracleWalshInitializedRange r hi width →
    let stageFuel := stepsPerStep S.disp*45
    ∃ next slack, slack ≤ stageFuel+scatterFuel ∧
      EndStatement.exec S.code (tail+stageFuel+scatterFuel+cleanFuel+tileFuel) stagePos start =
        EndStatement.exec S.code (tail+slack)
          (pre.length+(selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry pre.length).length) next ∧
      (∀ z : Fin width, next ((hi+z.val : ℕ) : ℤ) = original ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(route z), rowValue z g)) ∧
      (∀ z : ℕ, keep z → next (z : ℤ) = start z) ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ) (final : Set ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim ∧ ready ⊆ final := by
  intro cmd stagePos stage before pos cleanFuel args tileFuel scatterFuel hMassWord locals initialHeap r ready
    hFramed hBound hRoom hStageWidth hMailboxFit hMailboxLive hRecord hRecordLive hData hStageFit hBelow hWidth
    hFrame hZero hNeg hReady hIDs hProducts hSlab stageFuel
  let after := compileStmt S.toCodeLayout cmd pos ++ post
  have hStageEnd : stagePos+selectorHighStageCallbackBody.size S.F = before.length := by
    simp [before,stage,stagePos,length_compileStmt]
  have hLink : S.code = before ++ selectorTileRuntimeBatch before.length ++
      selectorHighPackedArenaCleanup (before.length+1015) ++ after := by
    simpa only [selectorHighCleanedStagedTileCode,before,stage,stagePos,pos,cmd,after,Nat.add_assoc,
      List.length_append,List.append_assoc] using hCode
  have hStageCode : CodeAt S.code stagePos stage := by
    rw [hLink]
    unfold CodeAt
    simp only [before,stagePos,List.append_assoc,List.drop_left]
    exact List.prefix_append ..
  have hCallbackCode : CodeAt S.code pos (compileStmt S.toCodeLayout cmd pos) := by
    rw [hLink]
    unfold CodeAt
    have hLen : pos = (before ++ selectorTileRuntimeBatch before.length ++
        selectorHighPackedArenaCleanup (before.length+1015)).length := by
      simp [pos,selectorTileRuntimeBatch_length,Nat.add_assoc]
    rw [hLen,List.drop_left,← hLen]
    exact List.prefix_append ..
  have hStart : Start S d selectorHighStageCallbackBody
      ⟨frame (List.ofFn locals),initialHeap⟩ stagePos stack start :=
    ⟨hFramed,hStageCode,by omega,hStageWidth,hBound,hRoom⟩
  have hMailbox : initialHeap 64 = (record : ℤ) := by
    have hMailboxBits := (hRelay.unpack hPrepared.descriptor).2.2
    rw [hRecordAddress] at hMailboxBits
    have hEncoded : wd w (initialHeap 64) = wd w (record : ℤ) :=
      (hFramed.rel.mem 64 hMailboxFit).symm.trans hMailboxBits
    have hRecordWord : |(record : ℤ)| ≤ S.lim.word := by
      rw [abs_of_nonneg (by positivity)]
      omega
    have hDecoded := congrArg BitVec.toInt hEncoded
    rw [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 64)),
      ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hRecordWord)] at hDecoded
    exact hDecoded
  let tableArgs (j : Fin 6) := args[j.val]'(by simp [args,j.isLt])
  have hArgs : List.ofFn tableArgs = args := by
    apply List.ext_getElem
    · simp [args]
    · intro j hj hj'
      rw [List.getElem_ofFn]
  obtain ⟨staged,n,live,hTime,hRun,hPositive,hStaged,hTrace,hLive⟩ :=
    selectorHighStageCallback_compiled S locals tableArgs hStart hMailboxFit hMailboxLive hMailbox hRecord hSpace hRecordLive hData
      hFrame hZero hNeg hReady hProc hStageFit hCallbackCode hBelow hWidth
  rw [hArgs] at hStaged
  let orig (z : ℤ) := if z < 0 then staged z else original z
  have hOrig (z : ℤ) (hz : 0 ≤ z) : orig z = original z := if_neg (by omega)
  have hPrepared' : J.Prepared orig row := hPrepared.transport (fun z hz => by
    apply hOrig
    cases hz with
    | offsets j hj => exact (by have := (J.offsetsAddr j hj).1; omega)
    | ids j hj => have := J.idsLower; positivity
    | scatter j => have := J.scatterLower; positivity
    | descriptor j => positivity
    | metadata j => positivity
    | coefL i j => positivity
    | coefR i j => positivity
    | coefO i j => positivity
    | inputL x hx => positivity
    | inputR x hx => positivity)
  have hRelay' : SelectorTileBatchRowReady orig staged row := by
    refine ⟨(hPositive _ (by decide)).trans hRelay.cursor,?_,?_,?_⟩
    · rw [hPositive _ (by decide),hRelay.metadata,hOrig _ hRow]
    · intro j
      rw [hPositive _ (by positivity),hRelay.mailbox j,hOrig _ (by positivity)]
    · intro z h77 h20 h31 hScope
      by_cases hz : z < 0
      · exact (if_pos hz).symm
      · rw [hPositive _ (by omega),hRelay.frame _ h77 h20 h31 hScope,hOrig _ (by omega)]
  have hMass' (z : Fin width) :
      |(orig ((hi+z.val : ℕ) : ℤ)).toInt| +
        ∑ g : ↥(route z), |rowValue z g| ≤ S.lim.word := by
    rw [hOrig _ (by positivity)]
    exact hMassWord z
  obtain ⟨next,slack,hSlack,hTile,hValues,hKeepTile,hFinalTile⟩ :=
    selectorHighCompiledCleanedTileReadoutScatter S J (tail := tail+(stageFuel-n)) before after
      route order rowValue keep hKeep hLink (hCleanup.transport (fun z hz => hOrig z (by omega))) hPool
      hArenaEnd hTailDiv hTop hIDsEnd hResultsEnd hSourceWord hResultsLower hPrepared' hRelay' hRoute hCaller
      hSpace hTable hProc hCalls hDescCode hEntry hProduce
      hDepth hDescFit hRowsFit hPack hScatter hIDsApart hProductsApart hSlabApart
      hIDsFit hProductsFit hSlabFit hDescIDs hDescProducts hDescSlab
      hMass' initialHeap r live hStaged (hFrame.mono hLive) (hLive hZero) (hLive hNeg)
      (hReady.trans hLive) hIDs hProducts hSlab
  have hStage := selectorHighSteps_continue hRun (tail+(stageFuel-n)+scatterFuel+cleanFuel+tileFuel)
  rw [hStageEnd] at hStage
  have hFuel : tail+(stageFuel-n)+scatterFuel+cleanFuel+tileFuel+n = tail+stageFuel+scatterFuel+cleanFuel+tileFuel := by
    dsimp [stageFuel,cleanFuel]
    omega
  change EndStatement.exec S.code (tail+(stageFuel-n)+scatterFuel+cleanFuel+tileFuel+n) stagePos start =
    EndStatement.exec S.code (tail+(stageFuel-n)+scatterFuel+cleanFuel+tileFuel) before.length staged at hStage
  rw [hFuel] at hStage
  refine ⟨next,stageFuel-n+slack,by omega,?_,?_,?_,?_⟩
  · have hPC (n : ℕ) : 1015+(91+n) = 1106+n := by omega
    simpa only [selectorHighCleanedStagedTileCode,stagePos,before,stage,pos,cmd,cleanFuel,
      List.length_append,selectorTileRuntimeBatch_length,length_compileStmt,Nat.add_assoc,
      selectorHighPackedArenaCleanup_length,hPC]
      using hStage.trans hTile
  · intro z
    rw [hValues z,hOrig _ (by positivity)]

  · intro z hz
    exact (hKeepTile z hz).trans (hPositive z (by positivity))

  · obtain ⟨locals,heap,final,hFinal,hBound,hKeep⟩ := hFinalTile
    exact ⟨locals,heap,final,hFinal,hBound,hLive.trans hKeep⟩

/-- Restrict the canonical owner incidences to the rows assigned to a tile. -/
noncomputable def selectorHighCoverageRoute {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) : Finset (Fin groups) := by
  classical
  exact ((route z).attach.filter fun g => (cover.symm ⟨z,g⟩).1 = j).image Subtype.val

theorem selectorHighCoverageRoute_mem {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) (g : Fin groups) :
    g ∈ selectorHighCoverageRoute route cover j z ↔
      ∃ hg : g ∈ route z, (cover.symm ⟨z,⟨g,hg⟩⟩).1 = j := by
  classical
  unfold selectorHighCoverageRoute
  constructor
  · intro h
    obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp h
    exact ⟨g'.property,(Finset.mem_filter.mp hg').2⟩
  · rintro ⟨hg,hj⟩
    exact Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hj⟩,rfl⟩

/-- A tile's rows enumerate its restricted incidences without duplicates. -/
noncomputable def selectorHighCoverageLocal {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z))) (j : Fin total) :
    Fin (count j) ≃ (Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z)) := by
  classical
  let f (r : Fin (count j)) : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) :=
    let x := cover ⟨j,r⟩
    ⟨x.1,⟨x.2.val,(selectorHighCoverageRoute_mem route cover j x.1 x.2.val).mpr
      ⟨x.2.property,congrArg Sigma.fst (cover.symm_apply_apply ⟨j,r⟩)⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro r r' h
    have he : cover ⟨j,r⟩ = cover ⟨j,r'⟩ :=
      Sigma.subtype_ext
        (congrArg (fun x : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) => x.1) h)
        (congrArg (fun x : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) => x.2.val) h)
    have := cover.injective he
    exact (Sigma.mk.inj_iff.mp this).2.eq
  · rintro ⟨z,g⟩
    obtain ⟨hg,hj⟩ := (selectorHighCoverageRoute_mem route cover j z g.val).mp g.property
    let x := cover.symm ⟨z,⟨g.val,hg⟩⟩
    have unpack (y : Σ k, Fin (count k)) (k : Fin total) (hk : y.1 = k) :
        (⟨k,hk ▸ y.2⟩ : Σ k, Fin (count k)) = y := by
      subst k
      rfl
    refine ⟨hj ▸ x.2,?_⟩
    have hx : cover ⟨j,hj ▸ x.2⟩ = ⟨z,⟨g.val,hg⟩⟩ := by
      rw [unpack x j hj]
      exact cover.apply_symm_apply _
    exact Sigma.subtype_ext (congrArg (fun x : Σ z : Fin width, ↥(route z) => x.1) hx)
      (congrArg (fun x : Σ z : Fin width, ↥(route z) => x.2.val) hx)

/-- The scatter order for an individual tile is induced by the checked
coverage of the complete schedule. -/
noncomputable def selectorHighCoverageOrder {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z))) (j : Fin total) :
    Fin (count j) ≃ Fin (ownerRouteIncidences (selectorHighCoverageRoute route cover j)).length :=
  (selectorHighCoverageLocal route cover j).trans
    (ownerRouteIncidencePairEquiv (selectorHighCoverageRoute route cover j)).symm

theorem selectorHighCoverageOrder_coordinates {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (r : Fin (count j)) :
    let owner := ownerRouteIncidencePairEquiv (selectorHighCoverageRoute route cover j)
      (selectorHighCoverageOrder route cover j r)
    owner.1 = (cover ⟨j,r⟩).1 ∧ owner.2.val = (cover ⟨j,r⟩).2.val := by
  dsimp only [selectorHighCoverageOrder,Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-- The coverage partition preserves any sum over owner rows at a fixed destination.
In particular it preserves both the signed contribution and the absolute mass. -/
theorem selectorHighCoverage_sum {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (z : Fin width) (term : Fin groups → ℤ) :
    (∑ j : Fin total, ∑ g ∈ selectorHighCoverageRoute route cover j z, term g) =
      ∑ g ∈ route z, term g := by
  classical
  let assignment (g : ↥(route z)) := (cover.symm ⟨z,g⟩).1
  have hImage (j : Fin total) : selectorHighCoverageRoute route cover j z =
      ((route z).attach.filter fun g => assignment g = j).map (Function.Embedding.subtype _) := by
    unfold selectorHighCoverageRoute
    rw [Finset.map_eq_image]
    rfl
  calc
    _ = ∑ j : Fin total, ∑ g ∈ (route z).attach.filter (fun g => assignment g = j), term g.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hImage,Finset.sum_map]
      rfl
    _ = ∑ j : Fin total, ∑ g ∈ (route z).attach, if assignment g = j then term g.val else 0 := by
      simp only [Finset.sum_filter]
    _ = ∑ g ∈ (route z).attach, term g.val := by
      rw [Finset.sum_comm]
      simp
    _ = _ := Finset.sum_attach _ _

/-- Transport a routed coefficient through the restriction to a tile. -/
def selectorHighCoverageInclusion {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) (g : ↥(selectorHighCoverageRoute route cover j z)) :
    ↥(route z) :=
  ⟨g.val,by
    obtain ⟨hg,_⟩ := (selectorHighCoverageRoute_mem route cover j z g.val).mp g.property
    exact hg⟩

theorem selectorHighCoverage_sum_coefficients {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (z : Fin width) (term : ↥(route z) → ℤ) :
    (∑ j : Fin total, ∑ g : ↥(selectorHighCoverageRoute route cover j z),
      term (selectorHighCoverageInclusion route cover j z g)) = ∑ g : ↥(route z), term g := by
  classical
  let extended (g : Fin groups) := if hg : g ∈ route z then term ⟨g,hg⟩ else 0
  have hTile (j : Fin total) :
      (∑ g : ↥(selectorHighCoverageRoute route cover j z),
        term (selectorHighCoverageInclusion route cover j z g)) =
        ∑ g ∈ selectorHighCoverageRoute route cover j z, extended g := by
    rw [← Finset.sum_attach (selectorHighCoverageRoute route cover j z) extended]
    apply Finset.sum_congr rfl
    intro g _
    have hg : g.val ∈ route z := (selectorHighCoverageInclusion route cover j z g).property
    simp only [extended,dif_pos hg]
    rfl
  calc
    _ = ∑ j : Fin total, ∑ g ∈ selectorHighCoverageRoute route cover j z, extended g :=
      Finset.sum_congr rfl (fun j _ => hTile j)
    _ = ∑ g ∈ route z, extended g := selectorHighCoverage_sum route cover z extended
    _ = _ := by
      rw [← Finset.sum_attach (route z) extended]
      apply Finset.sum_congr rfl
      intro g _
      simp only [extended,dif_pos g.property]

/-- The absolute mass of a complete sweep bounds the input of each tile's
signed scatter. The machine prefix is decoded using the same word limit. -/
theorem selectorHighPackedPrefix_word
    {w : ℕ} {S : Setting w} {total j : ℕ} (hj : j < total)
    (initial current : BitVec w) (value mass : ℕ → ℤ)
    (hMass : ∀ k < total, |value k| ≤ mass k)
    (hTotal : |initial.toInt|+∑ k ∈ Finset.range total, mass k ≤ S.lim.word)
    (hCurrent : current = initial+BitVec.ofInt w (∑ k ∈ Finset.range j, value k)) :
    |current.toInt|+mass j ≤ S.lim.word := by
  let partialValue := initial.toInt+∑ k ∈ Finset.range j, value k
  have hEarlier : |partialValue| ≤ |initial.toInt|+∑ k ∈ Finset.range j, mass k := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hMass k ((Finset.mem_range.mp hk).trans hj))
  have hNext : |partialValue|+mass j ≤ S.lim.word := by
    calc
      _ ≤ |initial.toInt|+(∑ k ∈ Finset.range (j+1), mass k) := by
        rw [Finset.sum_range_succ,← add_assoc]
        exact add_le_add hEarlier le_rfl
      _ ≤ |initial.toInt|+(∑ k ∈ Finset.range total, mass k) := by
        apply add_le_add le_rfl
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt hj)) (fun k hk _ =>
            (abs_nonneg _).trans (hMass k (Finset.mem_range.mp hk)))
      _ ≤ _ := hTotal
  have hBound : |partialValue| ≤ S.lim.word :=
    (le_add_of_nonneg_right ((abs_nonneg _).trans (hMass j hj))).trans hNext
  have hDecode : current.toInt = partialValue := by
    rw [hCurrent,← BitVec.ofInt_toInt (x := initial),← BitVec.ofInt_add]
    exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hBound)
  simpa only [hDecode] using hNext

/-- A scheduled row's routed sum and absolute mass satisfy the prefix budget
independently for each slab destination. -/
theorem selectorHighPackedOwnerPrefix_word
    {w : ℕ} {S : Setting w} {hi width groups total j : ℕ} (hj : j < total)
    (initial current : ℤ → BitVec w) (route : ℕ → Fin width → Finset (Fin groups))
    (rowValue : ∀ k z, ↥(route k z) → ℤ)
    (hTotal : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ k ∈ Finset.range total, ∑ g : ↥(route k z), |rowValue k z g| ≤ S.lim.word)
    (hCurrent : ∀ z : Fin width, current ((hi+z.val : ℕ) : ℤ) =
      initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ k ∈ Finset.range j, ∑ g : ↥(route k z), rowValue k z g)) :
    ∀ z : Fin width, |(current ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(route j z), |rowValue j z g| ≤ S.lim.word := by
  intro z
  exact selectorHighPackedPrefix_word (S := S) hj _ _
    (fun k => ∑ g : ↥(route k z), rowValue k z g)
    (fun k => ∑ g : ↥(route k z), |rowValue k z g|)
    (fun _ _ => Finset.abs_sum_le_sum_abs _ _) (hTotal z) (hCurrent z)

/-- Run a packed sweep of the linked high-tile code. The relay and the
counter are accounted for here; the tile contract provides its routed update. -/
theorem selectorHighCompiledPackedSweep
    {w : ℕ} (S : Setting w) {stack hi width groups base total tail : ℕ}
    (before after : List EndStatement.Instr) (kernel : ℕ → List EndStatement.Instr)
    (initial : ℤ → BitVec w)
    (requests coreFuel : ℕ → ℕ) (route : ℕ → Fin width → Finset (Fin groups))
    (rowValue : ∀ j z, ↥(route j z) → ℤ)
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hCursor : SelectorTileBatchDispatchCursor initial base total 0)
    (hInit : ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack initial ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim)
    (hDescriptor : ∀ j < total, keep j (base+11*j+6) ∧
      initial ((base+11*j+6 : ℕ) : ℤ) = BitVec.ofInt w (requests j))
    (hCount : ∀ j < total, (requests j : ℤ) ≤ S.lim.word)
    (hCountFit : ∀ j < total, (requests j : ℤ) ≤ (2 : ℤ)^(w-1))
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ k ∈ Finset.range total, ∑ g : ↥(route k z), |rowValue k z g| ≤ S.lim.word) :
    let value := fun j (z : Fin width) => ∑ g : ↥(route j z), rowValue j z g
    (∀ j < total, requests j = 0 → ∀ z, value j z = 0) →
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    (∀ j < total, requests j ≠ 0 →
      ∀ (mem ready : ℤ → BitVec w) (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
      (∀ a, keep j a → mem (a : ℤ) = initial (a : ℤ)) →
      (∀ z : Fin width, |(mem ((hi+z.val : ℕ) : ℤ)).toInt|+
        ∑ g : ↥(route j z), |rowValue j z g| ≤ S.lim.word) →
      SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack ready →
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim →
      ∀ pre post : List EndStatement.Instr, ∀ fuel : ℕ,
      pre.length = before.length+28 →
      pre ++ kernel pre.length ++ post = code →
      ∃ out slack, slack ≤ coreFuel j ∧
        EndStatement.exec code (fuel+coreFuel j) pre.length ready =
          EndStatement.exec code (fuel+slack) (pre.length+(kernel pre.length).length) out ∧
        SelectorTileBatchControlFrame ready out ∧
        (∀ a, keep (j+1) a → out (a : ℤ) = ready (a : ℤ)) ∧
        (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) =
          mem ((hi+z.val : ℕ) : ℤ)+BitVec.ofInt w (value j z)) ∧
        ∃ (locals' : Fin 7 → ℤ) (heap' : ℕ → ℤ),
          Framed S.toSizes ⟨frame (List.ofFn locals'),heap'⟩ stack out ∧
          (⟨frame (List.ofFn locals'),heap'⟩ : State).Bounded S.lim) →
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    ∃ out slack, slack ≤ budget ∧
      EndStatement.exec S.code (tail+2+budget) before.length initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ j ∈ Finset.range total, value j z)) ∧
      (∀ a, keep total a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  intro value hEmpty code hCode hTile budget
  let frameReady (mem : ℤ → BitVec w) := ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
    Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack mem ∧
    (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim
  let inv (j : ℕ) (mem : ℤ → BitVec w) :=
    (∀ a, keep j a → mem (a : ℤ) = initial (a : ℤ)) ∧
    (∀ z : Fin width, mem ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
      BitVec.ofInt w (∑ k ∈ Finset.range j, value k z)) ∧ frameReady mem
  have hRelayHigh {mem ready : ℤ → BitVec w} {row : ℤ}
      (hRelay : SelectorTileBatchRowReady mem ready row) (a : ℕ) (ha : 81 ≤ a) :
      ready (a : ℤ) = mem (a : ℤ) :=
    hRelay.frame a (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hFrameRelay (j : ℕ) (hj : j < total) {mem ready : ℤ → BitVec w}
      (hFrame : frameReady mem)
      (hRelay : SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)))
      (hTest : ready 31 = BitVec.ofInt w (-(requests j : ℤ))) : frameReady ready := by
    obtain ⟨locals,heap,hBefore,hBound⟩ := hFrame
    have hAddress : ((base+11*j : ℕ) : ℤ) = base+11*(j : ℤ) := by push_cast; rfl
    rw [← hAddress] at hRelay
    obtain ⟨hAfter,hBound'⟩ := selectorHighRelay_frame hBefore hBound hRelay hTest
      (by omega) hSpace (hCount j hj)
    exact ⟨locals,_,hAfter,hBound'⟩
  have hAdvance (j : ℕ) (hj : j < total) {mem out : ℤ → BitVec w}
      (hFrame : frameReady out) (hCursor : SelectorTileBatchDispatchCursor mem base total j)
      (h78 : out 78 = mem 78) (h80 : out 80 = mem 80) : frameReady (selectorBatchAdvance out) := by
    obtain ⟨locals,heap,hOut,hBound⟩ := hFrame
    have hCounter : out 78 = BitVec.ofInt w (-((total-(j+1) : ℕ)+1 : ℤ)) := by
      rw [h78,hCursor.remaining]
      congr 1
      omega
    obtain ⟨hNext,hBound'⟩ := selectorHighAdvance_frame hOut hBound hCounter
      (h80.trans hCursor.unit) (by omega)
    exact ⟨locals,_,hNext,hBound'⟩
  have hInitial : inv 0 initial := ⟨fun _ _ => rfl,by simp,hInit⟩
  obtain ⟨out,slack,hSlack,hRun,hInv,hCursor'⟩ :=
    selectorTileBatchDispatchWith_packedSlack kernel before after initial base total tail
      requests coreFuel inv hw (by omega) hTop hInitial hCursor
      (fun j hj mem hMem => by
        have h := (hMem.1 _ (hDescriptor j hj).1).trans (hDescriptor j hj).2
        push_cast at h
        exact h)
      hCountFit
      (fun j hj hNonempty mem hMem hCursor ready hRelay hTest pre post fuel hPC hLinked => by
        obtain ⟨locals,heap,hFramed,hBound⟩ := hFrameRelay j hj hMem.2.2 hRelay hTest
        have hWord := selectorHighPackedOwnerPrefix_word (S := S) hj initial mem route rowValue
          hTotalMass hMem.2.1
        obtain ⟨out,slack,hSlack,hRun,hCtrl,hPreserve,hValues,hFrameOut⟩ :=
          hTile j hj hNonempty mem ready locals heap hMem.1 hWord hRelay hFramed hBound
            pre post fuel hPC hLinked
        refine ⟨out,slack,hSlack,by rw [hLinked]; exact hRun,hCtrl,?_,?_,?_⟩
        · intro a ha
          rw [selectorBatchAdvance,Function.update_of_ne (by have := hKeep (j+1) a ha; omega),
            hPreserve a ha,hRelayHigh hRelay a (hKeep (j+1) a ha),hMem.1 a (hKeepNext j hj a ha)]
        · intro z
          have hz : 81 ≤ hi+z.val := by omega
          rw [selectorBatchAdvance,Function.update_of_ne (by omega),hValues z,hMem.2.1 z,
            Finset.sum_range_succ,BitVec.ofInt_add,BitVec.add_assoc]
        · exact hAdvance j hj hFrameOut hCursor
            ((hCtrl 78 (by decide) (by decide)).trans (hRelay.frame 78 (by decide) (by decide) (by decide) (Or.inr (by decide))))
            ((hCtrl 80 (by decide) (by decide)).trans (hRelay.frame 80 (by decide) (by decide) (by decide) (Or.inr (by decide)))))
      (fun j hj hZero mem hMem hCursor ready hRelay hTest => by
        refine ⟨?_,?_,?_⟩
        · intro a ha
          rw [selectorBatchAdvance,Function.update_of_ne (by have := hKeep (j+1) a ha; omega),
            hRelayHigh hRelay a (hKeep (j+1) a ha),hMem.1 a (hKeepNext j hj a ha)]
        · intro z
          have hz : 81 ≤ hi+z.val := by omega
          rw [selectorBatchAdvance,Function.update_of_ne (by omega),hRelayHigh hRelay _ hz,
            hMem.2.1 z,Finset.sum_range_succ,hEmpty j hj hZero z,add_zero]
        · exact hAdvance j hj (hFrameRelay j hj hMem.2.2 hRelay hTest) hCursor
            (hRelay.frame 78 (by decide) (by decide) (by decide) (Or.inr (by decide)))
            (hRelay.frame 80 (by decide) (by decide) (by decide) (Or.inr (by decide))))
  exact ⟨out,slack,hSlack,by simpa only [hCode] using hRun,hInv.2.1,hInv.1,hCursor',hInv.2.2⟩

/-- Static heap placement for a packed high tile and its six-word argument record. -/
structure SelectorHighPackedTilePlacement {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    (rows desc record hi width : ℕ) (keep : ℕ → Prop) : Prop where
  resultsLower : 77 ≤ J.b.results
  recordAddress : J.scatter.desc+6 = (record : ℤ)
  recordFit : record+6 ≤ S.lim.space
  recordKeep : ∀ k : Fin 6, keep (record+k.val)
  caller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
    J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ)
  arena : S.lim.space ≤ J.p.start
  table : J.d.table+J.d.bits ≤ 81 ∨ (S.lim.space : ℤ) ≤ J.d.table
  arenaWord : (J.p.power : ℤ) ≤ S.lim.word
  descFit : desc+3 ≤ S.lim.space
  rowsFit : rows+2*J.b.count ≤ S.lim.space
  idsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count)
  productsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count)
  slabApart : Apart rows (2*J.b.count) hi width
  idsFit : J.ids.toNat+J.b.count ≤ S.lim.space
  productsFit : J.b.results.toNat+J.b.count ≤ S.lim.space
  slabFit : hi+width ≤ S.lim.space
  descIDs : Apart desc 3 J.ids.toNat J.b.count
  descProducts : Apart desc 3 J.b.results.toNat J.b.count
  descSlab : Apart desc 3 hi width
  keepCells : ∀ z, keep z →
    J.b.RuntimeCallerCell J.p.start (z : ℤ) ∧
    Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z
  rowsLower : 81 ≤ rows
  descLower : 81 ≤ desc

def selectorHighStagedTileFuel {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w) : ℕ :=
  stepsPerStep S.disp*45+stepsPerStep S.disp*(120*J.b.count+125)+77+
    ((16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+((10*J.b.count+2)+20)+26)

/-- Instantiate the packed sweep using protected prepared jobs and their argument records. -/
theorem selectorHighCompiledPackedTiles
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi width groups base total tail : ℕ}
    {allowed : ℕ → Bool}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (jobs : ℕ → SelectorTileScheduledJob w) (rows desc record : ℕ → ℕ)
    (globalRoute : Fin width → Finset (Fin groups))
    (coefficient : ∀ z, ↥(globalRoute z) → ℤ)
    (cover : (Σ j : Fin total, Fin (jobs j.val).b.count) ≃ (Σ z : Fin width, ↥(globalRoute z)))
    (keep : ℕ → Prop)
    (hKeep : ∀ a, keep a → 81 ≤ a) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hCursor : SelectorTileBatchDispatchCursor initial base total 0)
    (hInit : ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack initial ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim)
    (hLayout : ∀ j < total, SelectorHighPackedTilePlacement S (jobs j) (rows j) (desc j)
      (record j) hi width keep)
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep z.toNat)
    (hArgs : ∀ j < total, ∀ k : Fin 6,
      initial ((record j+k.val : ℕ) : ℤ) = BitVec.ofInt w
        ([rows j,desc j,(jobs j).ids.toNat,(jobs j).b.results.toNat,(jobs j).b.count,hi] : List ℤ)[k.val])
    (hRoute : ∀ j : Fin total, ∀ k : Fin (jobs j.val).b.count,
      let owner := cover ⟨j,k⟩
      (jobs j.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j.val).A*(jobs j.val).B) ((jobs j.val).rows k.val) ((jobs j.val).cols k.val) =
        coefficient owner.1 owner.2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (initialized : Set ℤ)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack initialized)
    (hZero : cZERO ∈ initialized) (hNeg : cNEG ∈ initialized)
    (hMailbox : (64 : ℤ) ∈ initialized)
    (hSlabLive : OracleWalshInitializedRange initialized hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange initialized (record j) 6 ∧
      OracleWalshInitializedRange initialized (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange initialized (jobs j).b.results.toNat (jobs j).b.count)
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(globalRoute z), |coefficient z g| ≤ S.lim.word) :
    let kernel := selectorHighStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighStagedTileFuel S (jobs j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    ∃ out slack, slack ≤ budget ∧
      EndStatement.exec S.code (tail+2+budget) before.length initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(globalRoute z), coefficient z g)) ∧
      (∀ a, keep a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  classical
  intro kernel code hCode hBelow requests coreFuel budget
  let route (j : ℕ) (z : Fin width) : Finset (Fin groups) :=
    if hj : j < total then selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩ z else ∅
  have hLocal (j : ℕ) (hj : j < total) (z : Fin width) :
      route j z = selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩ z := by
    simp only [route,dif_pos hj]
  let order (j : ℕ) (hj : j < total) :
      Fin (jobs j).b.count ≃ Fin (ownerRouteIncidences (route j)).length :=
    (selectorHighCoverageOrder globalRoute cover ⟨j,hj⟩).trans
      (finCongr (congrArg (fun r => (ownerRouteIncidences r).length) (funext (hLocal j hj))).symm)
  let rowValue (j : ℕ) (z : Fin width) (g : ↥(route j z)) : ℤ :=
    if hj : j < total then
      coefficient z (selectorHighCoverageInclusion globalRoute cover ⟨j,hj⟩ z
        ⟨g.val,(hLocal j hj z) ▸ g.property⟩)
    else 0
  let value := fun j (z : Fin width) => ∑ g : ↥(route j z), rowValue j z g
  have hMassSum (z : Fin width) (f : ℤ → ℤ) :
      (∑ j ∈ Finset.range total, ∑ g : ↥(route j z), f (rowValue j z g)) =
        ∑ g : ↥(globalRoute z), f (coefficient z g) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (selectorHighCoverage_sum_coefficients globalRoute cover z (fun g => f (coefficient z g)))
    let e : ↥(route j.val z) ≃ ↥(selectorHighCoverageRoute globalRoute cover j z) :=
      Equiv.setCongr (congrArg (fun s : Finset (Fin groups) => (s : Set (Fin groups))) (hLocal j.val j.isLt z))
    exact Fintype.sum_equiv e _ _ (fun g => by simp only [rowValue,dif_pos j.isLt]; rfl)
  have hTotalMass' (z : Fin width) :
      |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ j ∈ Finset.range total, ∑ g : ↥(route j z), |rowValue j z g| ≤ S.lim.word := by
    rw [hMassSum z abs]
    exact hTotalMass z
  have hRoute' (j : ℕ) (hj : j < total) (k : Fin (jobs j).b.count) :
      let owner := ownerRouteIncidencePairEquiv (route j) (order j hj k)
      (jobs j).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j).A*(jobs j).B) ((jobs j).rows k.val) ((jobs j).cols k.val) =
        rowValue j owner.1 owner.2 := by
    let r := selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩
    have he : route j = r := funext (hLocal j hj)
    let incl (s : Fin width → Finset (Fin groups)) (he' : s = r)
        (u : Σ z : Fin width, ↥(s z)) : ↥(globalRoute u.1) :=
      selectorHighCoverageInclusion globalRoute cover ⟨j,hj⟩ u.1
        ⟨u.2.val,by change u.2.val ∈ r u.1; rw [← congrFun he' u.1]; exact u.2.property⟩
    have hCoordinates (s : Fin width → Finset (Fin groups)) (he' : s = r) :
        let e := (selectorHighCoverageOrder globalRoute cover ⟨j,hj⟩).trans
          (finCongr (congrArg (fun f => (ownerRouteIncidences f).length) he').symm)
        let u := ownerRouteIncidencePairEquiv s (e k)
        (⟨u.1,incl s he' u⟩ : Σ z : Fin width, ↥(globalRoute z)) = cover ⟨⟨j,hj⟩,k⟩ := by
      subst s
      have hc := selectorHighCoverageOrder_coordinates globalRoute cover ⟨j,hj⟩ k
      exact Sigma.subtype_ext hc.1 hc.2
    have hc := hCoordinates (route j) he
    have h := hRoute ⟨j,hj⟩ k
    rw [← hc] at h
    simpa only [incl,order,rowValue,dif_pos hj] using h
  have hDescriptor (j : ℕ) (hj : j < total) :
      keep (base+11*j+6) ∧ initial ((base+11*j+6 : ℕ) : ℤ) = BitVec.ofInt w (requests j) := by
    let k : Fin (jobs j).rowWords.length := ⟨6,by simp [SelectorTileScheduledJob.rowWords]⟩
    have hc := hInputKeep j hj _ (.descriptor k)
    have ha : ((base+11*j+6 : ℕ) : ℤ) = (base : ℤ)+11*j+k.val := by
      simp [k,Nat.cast_add,Nat.cast_mul]
    constructor
    · rw [← Int.toNat_natCast (base+11*j+6),ha]
      exact hc.2
    · rw [ha]
      exact (hInput j hj).descriptor k
  have hCount (j : ℕ) (hj : j < total) : (requests j : ℤ) ≤ S.lim.word := by
    have := (hLayout j hj).idsFit
    dsimp [requests]
    omega
  have hEmpty (j : ℕ) (hj : j < total) (hZero : requests j = 0) (z : Fin width) :
      value j z = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    have bad : Fin (requests j) :=
      (order j hj).symm ((ownerRouteIncidencePairEquiv (route j)).symm ⟨z,g⟩)
    exact Fin.elim0 (hZero ▸ bad)
  have sweep := selectorHighCompiledPackedSweep S (tail := tail) before after
    (selectorHighStagedTileCode S.toCodeLayout pDesc entry) initial requests coreFuel route rowValue
    (fun _ => keep) (fun _ => hKeep) (fun _ _ _ ha => ha) hHi
    hBase hRows hSpace hw hTop hCursor hInit hDescriptor hCount (fun j _ => (jobs j).batchCount_le_word)
    hTotalMass' hEmpty hCode
  obtain ⟨out,slack,hSlack,hRun,hValue,hKeep',hCursor',hFrame'⟩ := sweep (by
    intro j hj hNonempty mem ready locals heap hPreserve hMass hRelay hFramed hBound pre post fuel hPC hLinked
    let J := jobs j
    let L := hLayout j hj
    let keepTile (z : ℕ) := keep z ∨ (77 ≤ z ∧ z ≤ 80)
    have hKeepTile (z : ℕ) (hz : keepTile z) :
        77 ≤ z ∧ (z ≤ 80 ∨ J.b.RuntimeCallerCell J.p.start (z : ℤ)) ∧
        Outside (rows j) (2*J.b.count) z ∧ Outside hi width z ∧ Outside (desc j) 3 z := by
      rcases hz with hz | ⟨hLo,hUp⟩
      · have h := L.keepCells z hz
        exact ⟨by have := hKeep z hz; omega,Or.inr h.1,h.2⟩
      · have := L.rowsLower
        have := L.descLower
        exact ⟨hLo,Or.inl hUp,by unfold Outside; omega,by unfold Outside; omega,by unfold Outside; omega⟩
    have hPrepared : J.Prepared mem (base+11*(j : ℤ)) := (hInput j hj).transport (fun z hz => by
      obtain ⟨hZ,hK⟩ := hInputKeep j hj z hz
      simpa only [Int.toNat_of_nonneg hZ] using hPreserve z.toNat hK)
    have hRecord (k : Fin 6) :
        heap (record j+k.val) = ([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ)[k.val] := by
      have hAddr := L.recordFit
      have hK := L.recordKeep k
      have hZ := hKeep _ hK
      have hRelayKeep := hRelay.frame ((record j+k.val : ℕ) : ℤ)
        (by omega) (by omega) (by omega) (Or.inr (by omega))
      have hEncoded := (hFramed.rel.mem _ (by omega)).symm.trans
        (hRelayKeep.trans ((hPreserve _ hK).trans (hArgs j hj k)))
      have hDecoded := congrArg BitVec.toInt hEncoded
      have hArgsWord (k : Fin 6) :
          |([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ)[k.val]| ≤ S.lim.word := by
        have := L.rowsFit
        have := L.descFit
        have := L.idsFit
        have := L.productsFit
        have := L.slabFit
        have hMem := List.getElem_mem
          (l := ([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ))
          (n := k.val) (by simp)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hMem
        rcases hMem with h | h | h | h | h | h <;>
          rw [h,abs_of_nonneg (by positivity)] <;> (try dsimp [J]) <;> omega
      rw [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 _)),
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hArgsWord k))] at hDecoded
      exact hDecoded
    have hEnd : pre.length+(kernel pre.length).length ≤ S.disp := by
      simpa only [hPC] using hBelow
    obtain ⟨hRecordLive,hIDsLive,hProductsLive⟩ := hTileLive j hj
    obtain ⟨out,slack,hSlack,hRun,hValues,hKeeps,hFinal⟩ :=
      selectorHighCompiledStagedTile S J (d := d) (stack := stack) (tail := fuel) pre post (route j)
        (order j hj) (rowValue j) keepTile hKeepTile (hCode.trans hLinked.symm)
        (by positivity) L.recordAddress L.resultsLower hPrepared hRelay (hRoute' j hj) L.caller
        hSpace L.arena L.table L.arenaWord hProc hCalls hDescCode hEntry hProduce hDepth L.descFit L.rowsFit
        hPack hScatter L.idsApart L.productsApart L.slabApart L.idsFit L.productsFit L.slabFit
        L.descIDs L.descProducts L.descSlab hMass locals heap initialized initialized hFramed hBound hRoom hStageWidth
        (by have := L.recordFit; have := hKeep _ (L.recordKeep 0); omega) hMailbox
        L.recordFit hRecordLive hRecord hStageFit
        (by
          simp [kernel,selectorHighStagedTileCode,selectorTileRuntimeBatch_length,length_compileStmt,
            selectorHighClearTileScratch,List.length_append,Nat.add_assoc] at hEnd ⊢
          omega)
        hWidth hFrame hZero hNeg Set.Subset.rfl hIDsLive hProductsLive hSlabLive
    refine ⟨out,slack,?_,?_,?_,(fun z hz => hKeeps z (Or.inl hz)),hValues,?_⟩
    · exact hSlack.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
    · simpa only [hCode,kernel,coreFuel,selectorHighStagedTileFuel,J,Nat.add_assoc] using hRun
    · intro z hlo hhi
      have hz : 0 ≤ z := by omega
      simpa only [Int.toNat_of_nonneg hz] using
        hKeeps z.toNat (Or.inr ⟨by omega,by omega⟩)
    · obtain ⟨loc,heap,hFinalReady,hFramed,hBound,_⟩ := hFinal
      exact ⟨loc,heap,hFramed,hBound⟩
    )
  refine ⟨out,slack,hSlack,hRun,?_,hKeep',hCursor',hFrame'⟩
  intro z
  rw [hValue z]
  congr 1
  exact congrArg (BitVec.ofInt w) (hMassSum z id)

structure SelectorHighPackedCleanedPlacement {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    (rows desc record hi width stop : ℕ) (current keep : ℕ → Prop) : Prop where
  resultsLower : 77 ≤ J.b.results
  recordAddress : J.scatter.desc+6 = (record : ℤ)
  recordFit : record+6 ≤ S.lim.space
  recordKeep : ∀ k : Fin 6, current (record+k.val)
  caller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
    J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ)
  arenaEnd : J.p.endAddress ≤ stop
  tailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x
  top : (stop : ℤ) < (2 : ℤ)^(w-1)
  idsEnd : J.ids+J.b.count ≤ (J.p.start : ℤ)
  productsEnd : J.b.results+J.b.count ≤ (J.p.start : ℤ)
  sourceWord : ∀ k < J.b.count, |J.b.source k| ≤ S.lim.word
  table : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table
  descFit : desc+3 ≤ S.lim.space
  rowsFit : rows+2*J.b.count ≤ S.lim.space
  idsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count)
  productsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count)
  slabApart : Apart rows (2*J.b.count) hi width
  idsFit : J.ids.toNat+J.b.count ≤ S.lim.space
  productsFit : J.b.results.toNat+J.b.count ≤ S.lim.space
  slabFit : hi+width ≤ S.lim.space
  descIDs : Apart desc 3 J.ids.toNat J.b.count
  descProducts : Apart desc 3 J.b.results.toNat J.b.count
  descSlab : Apart desc 3 hi width
  keepCells : ∀ z, keep z →
    SelectorHighCleanedCallerCell J stop z ∧
    Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z
  rowsLower : 81 ≤ rows
  descLower : 81 ≤ desc

/-- Only the read cells of jobs that can still run need to survive a cleanup. -/
def SelectorHighPendingCells {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (base total : ℕ) (permanent : ℕ → Prop) (j a : ℕ) : Prop :=
  permanent a ∨ ∃ i, j ≤ i ∧ i < total ∧ (jobs i).ReadCell (base+11*(i : ℤ)) (a : ℤ)

/-- Place each arena after the preceding arenas and their division tables.
The division table for the current tile begins at its arena's end. -/
def selectorHighAscendingArena (shape : ℕ → SelectorTileArena) (divisionBits : ℕ → ℕ)
    (lowEnd j : ℕ) : SelectorTileArena :=
  { shape j with start := lowEnd+
    ∑ i ∈ Finset.range j, (({ shape i with start := 0 } : SelectorTileArena).endAddress+divisionBits i) }

theorem selectorHighAscendingArena_endAddress (shape : ℕ → SelectorTileArena)
    (divisionBits : ℕ → ℕ) (lowEnd j : ℕ) :
    (selectorHighAscendingArena shape divisionBits lowEnd j).endAddress+divisionBits j =
      (selectorHighAscendingArena shape divisionBits lowEnd (j+1)).start := by
  have hShift (p : SelectorTileArena) (offset : ℕ) :
      ({ p with start := offset } : SelectorTileArena).endAddress =
        offset+({ p with start := 0 } : SelectorTileArena).endAddress := by
    simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
      SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
      SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
      SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
      SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
      SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.reserve,
      SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth]
    omega
  unfold selectorHighAscendingArena
  rw [hShift]
  simp only [Finset.sum_range_succ,Nat.add_assoc]

theorem selectorHighAscendingArena_ordered (shape : ℕ → SelectorTileArena)
    (divisionBits : ℕ → ℕ) (lowEnd : ℕ)
    {j i : ℕ} (h : j < i) :
    (selectorHighAscendingArena shape divisionBits lowEnd j).endAddress+divisionBits j ≤
      (selectorHighAscendingArena shape divisionBits lowEnd i).start := by
  rw [selectorHighAscendingArena_endAddress]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _

/-- Use the actual scratch table at the end of each arena to discharge the
table and suffix conditions of the cleaned callback. -/
theorem selectorHighAscendingArena_cleanupPlacement {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (shape : ℕ → SelectorTileArena)
    (lowEnd total space : ℕ)
    (hArena : ∀ j < total, (jobs j).p =
      selectorHighAscendingArena shape (fun i => (jobs i).d.bits) lowEnd j)
    (hTable : ∀ j < total, (jobs j).d.table = ((jobs j).p.endAddress : ℤ))
    (hFit : (selectorHighAscendingArena shape (fun i => (jobs i).d.bits) lowEnd total).start ≤ space) :
    let stop := fun j => (jobs j).p.endAddress+(jobs j).d.bits
    (∀ j < total, (jobs j).p.endAddress ≤ stop j ∧ stop j ≤ space) ∧
    (∀ j < total, ∀ i < total, j < i → stop j ≤ (jobs i).p.start) ∧
    (∀ j < total, ((jobs j).p.start : ℤ) ≤ (jobs j).d.table) ∧
    (∀ j < total, ∀ a : ℕ, stop j ≤ a → (jobs j).d.Protected a) ∧
    (∀ j < total, (stop j : ℤ) < (2 : ℤ)^(w-1)) := by
  intro stop
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    refine ⟨Nat.le_add_right _ _,?_⟩
    exact (by
      dsimp [stop]
      rw [hArena j hj]
      exact selectorHighAscendingArena_ordered shape (fun i => (jobs i).d.bits) lowEnd hj :
      stop j ≤ (selectorHighAscendingArena shape (fun i => (jobs i).d.bits) lowEnd total).start).trans hFit
  · intro j hj i hi hij
    dsimp [stop]
    rw [hArena j hj,hArena i hi]
    exact selectorHighAscendingArena_ordered shape (fun i => (jobs i).d.bits) lowEnd hij
  · intro j hj
    rw [hTable j hj]
    exact_mod_cast (jobs j).p.start_le_endAddress
  · intro j hj a ha
    have hlo := (jobs j).d.tableLower
    rw [hTable j hj] at hlo
    exact ⟨by dsimp [stop] at ha; omega,Or.inr (by rw [hTable j hj]; dsimp [stop] at ha; omega)⟩
  · intro j hj
    have ht := (jobs j).d.tableUpper
    rw [hTable j hj] at ht
    simpa [stop,Nat.cast_add] using ht

/-- The extra cleanup work after the transform arena is linear in the
division-table length and is charged only for nonempty tiles. -/
theorem SelectorTileScheduledJob.cleanupFuel_arenaAndDivision {w : ℕ}
    (J : SelectorTileScheduledJob w) (hCount : 0 < J.b.count) :
    5*(J.p.endAddress+J.d.bits-J.p.start)+87 ≤
      (5*(J.p.endAddress-J.p.start)+87)+5*J.d.bits*J.b.count := by
  have hStart := J.p.start_le_endAddress
  have hMul := Nat.mul_le_mul_left (5*J.d.bits) hCount
  omega

theorem selectorHighPendingCells_geometry
    {w : ℕ} (S : Setting w) (jobs : ℕ → SelectorTileScheduledJob w)
    (base total lowEnd rows desc hi width : ℕ) (stop : ℕ → ℕ) (permanent : ℕ → Prop)
    (hPermanentLower : ∀ a, permanent a → 81 ≤ a)
    (hRead : ∀ i < total, ∀ z, (jobs i).ReadCell (base+11*(i : ℤ)) z →
      81 ≤ z ∧ (z < (lowEnd : ℤ) ∨ ((jobs i).p.start : ℤ) ≤ z ∧ z < (jobs i).p.endAddress))
    (hOrdered : ∀ j < total, ∀ i < total, j < i → stop j ≤ (jobs i).p.start)
    (hFit : ∀ i < total, (jobs i).p.endAddress ≤ S.lim.space)
    (hScratch : ∀ j < total, rows+2*(jobs j).b.count ≤ stop j ∧
      hi+width ≤ stop j ∧ desc+3 ≤ stop j)
    (hTailDiv : ∀ j < total, ∀ a, stop j ≤ a → a < S.lim.space → (jobs j).d.Protected a)
    (hPermanent : ∀ j < total, ∀ a, permanent a →
      SelectorHighCleanedCallerCell (jobs j) (stop j) a ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a)
    (hPrefix : ∀ j < total, ∀ i < total, j < i → ∀ a < lowEnd,
      (jobs i).ReadCell (base+11*(i : ℤ)) (a : ℤ) →
      SelectorHighCleanedCallerCell (jobs j) (stop j) a ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a) :
    let keep := SelectorHighPendingCells jobs base total permanent
    (∀ j a, keep j a → 81 ≤ a) ∧
    (∀ j a, keep (j+1) a → keep j a) ∧
    (∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat) ∧
    (∀ j < total, ∀ a, keep (j+1) a →
      SelectorHighCleanedCallerCell (jobs j) (stop j) a ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a) ∧
    (∀ a, keep total a ↔ permanent a) := by
  intro keep
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j a ha
    rcases ha with ha | ⟨i,_,hi,hCell⟩
    · exact hPermanentLower a ha
    · have h := (hRead i hi a hCell).1
      omega
  · intro j a ha
    rcases ha with ha | ⟨i,hji,hi,hCell⟩
    · exact Or.inl ha
    · exact Or.inr ⟨i,by omega,hi,hCell⟩
  · intro j hj z hz
    have hZ : 0 ≤ z := by have h := (hRead j hj z hz).1; omega
    exact ⟨hZ,Or.inr ⟨j,le_rfl,hj,by simpa only [Int.toNat_of_nonneg hZ] using hz⟩⟩
  · intro j hj a ha
    rcases ha with ha | ⟨i,hji,hi,hCell⟩
    · exact hPermanent j hj a ha
    · rcases (hRead i hi a hCell).2 with hLow | ⟨hStart,hEnd⟩
      · exact hPrefix j hj i hi (by omega) a (by omega) hCell
      · have hAfter := hOrdered j hj i hi (by omega)
        have haEnd := hFit i hi
        obtain ⟨hRows,hHi,hDesc⟩ := hScratch j hj
        refine ⟨Or.inr ⟨by omega,hTailDiv j hj a (by omega) (by omega)⟩,?_,?_,?_⟩
        all_goals exact Or.inr (by omega)
  · intro a
    constructor
    · rintro (ha | ⟨i,hlo,hhi,_⟩)
      · exact ha
      · omega
    · exact Or.inl

/-- In the ascending allocation, only the permanent low buffers require
pairwise protection checks. The arena allocation proves all suffix checks. -/
theorem selectorHighPendingCells_ofAscending
    {w : ℕ} (S : Setting w) (jobs : ℕ → SelectorTileScheduledJob w)
    (shape : ℕ → SelectorTileArena) (base total lowEnd rows desc hi width : ℕ)
    (permanent : ℕ → Prop)
    (hArena : ∀ j < total, (jobs j).p =
      selectorHighAscendingArena shape (fun i => (jobs i).d.bits) lowEnd j)
    (hTable : ∀ j < total, (jobs j).d.table = ((jobs j).p.endAddress : ℤ))
    (hFit : (selectorHighAscendingArena shape (fun i => (jobs i).d.bits) lowEnd total).start ≤ S.lim.space)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ lowEnd)
    (hRouting : ∀ j < total,
      (jobs j).ids+(jobs j).b.count ≤ (lowEnd : ℤ) ∧
      (jobs j).scatter.desc+6 ≤ (lowEnd : ℤ) ∧
      ∀ i < (jobs j).b.count, (jobs j).offsets+(jobs j).request i < (lowEnd : ℤ))
    (hScratch : ∀ j < total, rows+2*(jobs j).b.count ≤ lowEnd ∧
      hi+width ≤ lowEnd ∧ desc+3 ≤ lowEnd)
    (hPermanentLower : ∀ a, permanent a → 81 ≤ a)
    (hPermanent : ∀ j < total, ∀ a, permanent a →
      (jobs j).b.RuntimeCallerCell (jobs j).p.start (a : ℤ) ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a)
    (hPrefix : ∀ j < total, ∀ i < total, j < i → ∀ a < lowEnd,
      (jobs i).ReadCell (base+11*(i : ℤ)) (a : ℤ) →
      (jobs j).b.RuntimeCallerCell (jobs j).p.start (a : ℤ) ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a) :
    let stop := fun j => (jobs j).p.endAddress+(jobs j).d.bits
    let keep := SelectorHighPendingCells jobs base total permanent
    (∀ j a, keep j a → 81 ≤ a) ∧
    (∀ j a, keep (j+1) a → keep j a) ∧
    (∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat) ∧
    (∀ j < total, ∀ a, keep (j+1) a →
      SelectorHighCleanedCallerCell (jobs j) (stop j) a ∧
      Outside rows (2*(jobs j).b.count) a ∧ Outside hi width a ∧ Outside desc 3 a) ∧
    (∀ a, keep total a ↔ permanent a) := by
  intro stop keep
  obtain ⟨hStop,hOrdered,_,hTail,_⟩ :=
    selectorHighAscendingArena_cleanupPlacement jobs shape lowEnd total S.lim.space hArena hTable hFit
  have hRead (j : ℕ) (hj : j < total) (z : ℤ)
      (hz : (jobs j).ReadCell (base+11*(j : ℤ)) z) :
      81 ≤ z ∧ (z < (lowEnd : ℤ) ∨ ((jobs j).p.start : ℤ) ≤ z ∧ z < (jobs j).p.endAddress) := by
    obtain ⟨hIDs,hScatter,hOffsets⟩ := hRouting j hj
    exact hz.region (by omega) (by omega) hIDs hScatter hOffsets
  apply selectorHighPendingCells_geometry S jobs base total lowEnd rows desc hi width stop permanent
    hPermanentLower hRead hOrdered (fun j hj => (hStop j hj).1.trans (hStop j hj).2)
  · intro j hj
    have hStart : lowEnd ≤ (jobs j).p.start := by
      rw [hArena j hj]
      exact Nat.le_add_right _ _
    have hEnd := hStart.trans (jobs j).p.start_le_endAddress |>.trans (hStop j hj).1
    obtain ⟨hR,hH,hD⟩ := hScratch j hj
    exact ⟨hR.trans hEnd,hH.trans hEnd,hD.trans hEnd⟩
  · exact fun j hj a ha _ => hTail j hj a ha
  · intro j hj a ha
    obtain ⟨hCell,hRest⟩ := hPermanent j hj a ha
    exact ⟨Or.inl hCell,hRest⟩
  · intro j hj i hi hji a ha hCell
    obtain ⟨hC,hRest⟩ := hPrefix j hj i hi hji a ha hCell
    exact ⟨Or.inl hC,hRest⟩

def selectorHighCleanedStagedTileFuel {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w) (stop : ℕ) : ℕ :=
  stepsPerStep S.disp*45+stepsPerStep S.disp*(120*J.b.count+125)+(5*(stop-J.p.start)+87)+
    ((16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+((10*J.b.count+2)+20)+26)

/-- The extra transform-arena cleanup increases only the coefficient of
the padded rank power. Division-table cleanup is paid per requested row. -/
theorem SelectorTileScheduledJob.cleanedDispatchCharge_logRate {w : ℕ}
    (S : Setting w) (J : SelectorTileScheduledJob w) (inner : ℕ) (W : ℝ)
    (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.leftWidth ≤ J.p.rank) (hRight : J.p.rightWidth ≤ J.p.rank)
    (hOutput : J.p.outWidth ≤ J.p.rank) (hW : 0 ≤ W)
    (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W) :
    let p := J.p
    let cleanupCoeff := 5*(53+3*p.rank*p.rank+4*p.rank)+87+
      5*(21+90*(1+2*p.rank))*(p.depth+1)
    let transformCoeff := selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+
      45*p.depth+232
    (selectorBatchDispatchCharge J.b.count
      (selectorHighCleanedStagedTileFuel S J (p.endAddress+J.d.bits)) : ℝ) ≤
      ((transformCoeff+cleanupCoeff : ℕ) : ℝ)*(p.inner : ℝ)^W*(inner : ℝ)^W+
        (((21*J.d.bits+41)*J.b.count+78+stepsPerStep S.disp*(120*J.b.count+170) : ℕ) : ℝ) := by
  intro p cleanupCoeff transformCoeff
  let V := (p.inner : ℝ)^W*(inner : ℝ)^W
  have hNonneg : 0 ≤ V := by dsimp [V]; positivity
  have hPad : p.inner^p.depth ≤ p.inner*inner := by
    change J.p.inner^J.p.depth ≤ J.p.inner*inner
    rw [hDepth,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hInner.ne')
  have hPower : ((p.rank^p.depth : ℕ) : ℝ) ≤ V := by
    push_cast
    exact alignedRankPower_le_rate p.inner p.rank p.depth inner W hW (by positivity)
      hRank (by exact_mod_cast hPad)
  have hCore := p.runtimeBatchFuel_logRate J.h J.F inner J.d.bits J.b.count W
    hDepth hInner hLeft hRight hOutput hW hRank
  have hArena : 5*(p.endAddress-p.start)+87 ≤ cleanupCoeff*p.rank^p.depth := by
    have hFuel := p.highCleanupFuel_le p.rank J.h.rank hLeft hRight hOutput le_rfl
    have hOne : 1 ≤ p.rank^p.depth := Nat.pow_pos J.h.rank
    have hConstant := Nat.mul_le_mul_left (5*(53+3*p.rank*p.rank+4*p.rank)+87) hOne
    rw [mul_one] at hConstant
    exact hFuel.trans (by
      calc
        _ ≤ (5*(53+3*p.rank*p.rank+4*p.rank)+87)*p.rank^p.depth+
            5*(21+90*(1+2*p.rank))*((p.depth+1)*p.rank^p.depth) :=
          Nat.add_le_add_right hConstant _
        _ = _ := by dsimp [cleanupCoeff]; ring)
  by_cases hEmpty : J.b.count = 0
  · rw [selectorBatchDispatchCharge,if_pos hEmpty]
    push_cast
    have hCoeff : 0 ≤ (transformCoeff : ℝ)+(cleanupCoeff : ℝ) := by positivity
    have hStartup : 0 ≤ ((transformCoeff : ℝ)+(cleanupCoeff : ℝ))*V :=
      mul_nonneg hCoeff hNonneg
    rw [mul_assoc]
    dsimp [V] at hStartup
    have hRead : 0 ≤ (21*(J.d.bits : ℝ)+41)*J.b.count := by positivity
    have hCompiled : 0 ≤ (stepsPerStep S.disp : ℝ)*(120*(J.b.count : ℝ)+170) := by positivity
    linarith only [hStartup,hRead,hCompiled]
  have hCleanup := J.cleanupFuel_arenaAndDivision (Nat.pos_of_ne_zero hEmpty)
  have hCleanBound :
      ((5*(p.endAddress+J.d.bits-p.start)+87 : ℕ) : ℝ) ≤
        (cleanupCoeff : ℝ)*V+((5*J.d.bits*J.b.count : ℕ) : ℝ) := by
    refine (Nat.cast_le.mpr (hCleanup.trans (Nat.add_le_add_right hArena _))).trans ?_
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hPower (Nat.cast_nonneg cleanupCoeff)) le_rfl
  change _ ≤ (transformCoeff : ℝ)*(p.inner : ℝ)^W*(inner : ℝ)^W+
    (((16*J.d.bits+41)*J.b.count+50 : ℕ) : ℝ) at hCore
  rw [selectorBatchDispatchCharge,if_neg hEmpty]
  unfold selectorHighCleanedStagedTileFuel
  push_cast at hCore hCleanBound ⊢
  dsimp [V] at hCleanBound
  nlinarith only [hCore,hCleanBound]

/-- Collect the visitor, bounds copy, companion writer, dispatcher setup,
and cleaned tile charges into one per-shift ledger. -/
theorem selectorHighCleanedVisitDispatch_fuel_eq {w : ℕ}
    (S : Setting w) (jobs : ℕ → SelectorTileScheduledJob w)
    (work stop : ℕ → ℕ) (total : ℕ) :
    2+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count
      (selectorHighCleanedStagedTileFuel S (jobs j) (stop j)))+
      5+stepsPerStep S.disp*(170*total+12)+stepsPerStep S.disp*(60*total+19)+
      stepsPerStep S.disp*((∑ j ∈ Finset.range total, (work j+80))+10+40) =
    7+stepsPerStep S.disp*81+
      ∑ j ∈ Finset.range total, (stepsPerStep S.disp*(work j+310)+
        selectorBatchDispatchCharge (jobs j).b.count
          (selectorHighCleanedStagedTileFuel S (jobs j) (stop j))) := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_id,mul_add,Finset.mul_sum]
  ring

/-- The squared-logarithmic regional shift count pays for the fixed
entry charge of each cleaned shift within the high-phase exponent. -/
theorem selectorHighCleanedShiftTotal_le {w : ℕ} (S : Setting w)
    (cover overhead : ℕ) (Z δ : ℝ) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D budget C : ℝ) (n shifts : ℕ) (tiles : ℕ → ℕ),
      1 ≤ D → 0 < n → (n : ℝ) ≤ D^Z → δ ≤ budget →
      shifts ≤ cover*(Nat.log 2 n+1)^2 →
      (∑ q ∈ Finset.range shifts, (tiles q : ℝ)) ≤ C*D^budget →
      (∑ q ∈ Finset.range shifts, ((overhead+(7+stepsPerStep S.disp*81)+tiles q : ℕ) : ℝ))
        ≤ (K+C)*D^budget := by
  obtain ⟨A,hA,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow
    1 2 1 1 Z (δ/2) (by decide) hZ (by positivity)
  let setup : ℝ := (overhead+(7+stepsPerStep S.disp*81) : ℕ)
  refine ⟨setup*cover*A^2,by positivity,?_⟩
  intro D budget C n shifts tiles hD hn hnCap hExponent hShifts hTiles
  have hDepth := hCoeff D n hD hn hnCap
  have hScalar : Nat.log 2 n+1 ≤
      selectorTensorPreparedScalarCoeff 1 2 1 1 (Nat.log 2 n).succ := by
    simp only [selectorTensorPreparedScalarCoeff]
    omega
  have hLog : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ A*D^(δ/2) :=
    (Nat.cast_le.mpr hScalar).trans hDepth
  have hSquare := pow_le_pow_left₀ (by positivity : 0 ≤ ((Nat.log 2 n+1 : ℕ) : ℝ)) hLog 2
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ D)] at hSquare
  norm_num at hSquare
  have hRate : (shifts : ℝ) ≤ (cover : ℝ)*A^2*D^δ := by
    calc
      (shifts : ℝ) ≤ (cover : ℝ)*((Nat.log 2 n+1 : ℕ) : ℝ)^2 := by exact_mod_cast hShifts
      _ ≤ (cover : ℝ)*(A^2*D^δ) := mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add, Nat.cast_one] using hSquare) (by positivity)
      _ = _ := by ring
  have hSetup : (shifts : ℝ)*setup ≤ (setup*cover*A^2)*D^budget := by
    calc
      (shifts : ℝ)*setup ≤ ((cover : ℝ)*A^2*D^δ)*setup :=
        mul_le_mul_of_nonneg_right hRate (by positivity)
      _ = (setup*cover*A^2)*D^δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD hExponent)
        (by positivity)
  simp only [Nat.cast_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_mul]
  simpa only [setup, Nat.cast_add] using add_le_add hSetup hTiles

/-- A regional native sweep inherits the grouped tile exponent, including
the fixed native loop overhead and the fixed entry charge of each shift. -/
theorem oracleLightHighNativeCleanedSweep_le {w : ℕ} (S : Setting w)
    (cover : ℕ) (Z δ : ℝ) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {lim : Limits} {P : Program} {d t pPass ctx passes hi : ℕ}
      {μ : ℕ → ℤ} {out : State} {body : Stmt}
      (Ready : ℕ → (ℕ → ℤ) → Prop) (tiles : ℕ → ℕ)
      (D budget C : ℝ) (n : ℕ),
      1 ≤ D → 0 < n → (n : ℝ) ≤ D^Z → δ ≤ budget →
      passes ≤ cover*(Nat.log 2 n+1)^2 →
      (∑ q ∈ Finset.range passes, (tiles q : ℝ)) ≤ C*D^budget →
      P[pPass]? = some body → Ready 0 μ →
      Exec lim P d (oracleLightHighNativeShiftSweepBody pPass) ⟨frame [ctx,passes,hi],μ⟩ out t →
      (∀ j < passes, ∀ mem after work, Ready j mem →
        Exec lim P (d+1) body ⟨frame [ctx,j,hi],mem⟩ after work →
        work ≤ 7+stepsPerStep S.disp*81+tiles j ∧ Ready (j+1) after.mem) →
      (t : ℝ) ≤ (K+C)*D^budget := by
  obtain ⟨K,hK,hShift⟩ := selectorHighCleanedShiftTotal_le S cover 13 Z δ hZ hδ
  refine ⟨K+6,by positivity,?_⟩
  intro lim P d t pPass ctx passes hi μ out body Ready tiles D budget C n
    hD hn hnCap hExponent hCount hTiles hPass hReady hRun hStep
  have hNative := oracleLightHighNativeShiftSweep_time Ready
    (fun j => 7+stepsPerStep S.disp*81+tiles j) hPass hReady hRun hStep
  have hSum := hShift D budget C n passes tiles hD hn hnCap hExponent hCount hTiles
  have hBound : (t : ℝ) ≤ 6 +
      ∑ q ∈ Finset.range passes, ((13+(7+stepsPerStep S.disp*81)+tiles q : ℕ) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_assoc] using hNative)
  have hOne : 1 ≤ D^budget := Real.one_le_rpow hD (hδ.le.trans hExponent)
  calc
    (t : ℝ) ≤ 6 + (K+C)*D^budget := hBound.trans (add_le_add_right hSum 6)
    _ ≤ 6*D^budget + (K+C)*D^budget := by linarith only [hOne]
    _ = _ := by ring

/-- The variable cost of one cleaned tile, including its visitor. -/
def SelectorTileScheduledJob.cleanedShiftTileCharge {w : ℕ}
    (J : SelectorTileScheduledJob w) (S : Setting w) (work : ℕ) : ℕ :=
  stepsPerStep S.disp*(work+310)+selectorBatchDispatchCharge J.b.count
    (selectorHighCleanedStagedTileFuel S J (J.p.endAddress+J.d.bits))

/-- A shift-local enumeration of the grouped tiles pays the grouped
clock exactly once over all shift ordinals. -/
theorem selectorHighCleanedShiftTiles_sum {w : ℕ} {G T : Type*}
    (S : Setting w) (groups : Finset G) (tiles : G → Finset T)
    (shift : G → ℕ) (passes : ℕ) (total : ℕ → ℕ)
    (job : G → T → SelectorTileScheduledJob w) (work : G → T → ℕ)
    (localJob : ℕ → ℕ → SelectorTileScheduledJob w) (localWork : ℕ → ℕ → ℕ)
    (hShift : ∀ g ∈ groups, shift g < passes)
    (hSchedule : ∀ q < passes, ∃ e : Fin (total q) ≃
      {p // p ∈ (groups.filter (fun g => shift g = q)).sigma tiles},
      ∀ j, (localJob q j.val).cleanedShiftTileCharge S (localWork q j.val) =
        (job (e j).val.fst (e j).val.snd).cleanedShiftTileCharge S
          (work (e j).val.fst (e j).val.snd)) :
    (∑ q ∈ Finset.range passes, ∑ j ∈ Finset.range (total q),
      (localJob q j).cleanedShiftTileCharge S (localWork q j)) =
    ∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).cleanedShiftTileCharge S (work g t) := by
  classical
  let charge (g : G) (t : T) := (job g t).cleanedShiftTileCharge S (work g t)
  calc
    _ = ∑ q ∈ Finset.range passes, ∑ g ∈ groups with shift g = q, ∑ t ∈ tiles g, charge g t := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨e,he⟩ := hSchedule q (Finset.mem_range.mp hq)
      let s := (groups.filter (fun g => shift g = q)).sigma tiles
      let f (p : Sigma (fun _ : G => T)) := charge p.fst p.snd
      change _ = ∑ g ∈ groups.filter (fun g => shift g = q), ∑ t ∈ tiles g, charge g t
      rw [Finset.sum_sigma']
      change _ = ∑ p ∈ s, f p
      calc
        _ = ∑ j : Fin (total q), (localJob q j.val).cleanedShiftTileCharge S (localWork q j.val) := by
          rw [Finset.sum_fin_eq_sum_range]
          exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
        _ = ∑ j : Fin (total q), f (e j).val := Finset.sum_congr rfl fun j _ => he j
        _ = ∑ p : {p // p ∈ s}, f p.val := e.sum_comp (fun p => f p.val)
        _ = ∑ p ∈ s, f p := (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun g hg => Finset.mem_range.mpr (hShift g hg)) (fun g => ∑ t ∈ tiles g, charge g t)

/-- Enumerate the tiles for one physical shift in group order and then
in the provided order of tiles within each group. -/
def selectorHighShiftTileList {G T : Type*} (groups : List G)
    (tiles : G → List T) (shift : G → ℕ) (q : ℕ) : List (Sigma fun _ : G => T) :=
  (groups.filter (fun g => shift g == q)).sigma tiles

theorem selectorHighShiftTileList_mem {G T : Type*} {groups : List G}
    {tiles : G → List T} {shift : G → ℕ} {q : ℕ} {p : Sigma fun _ : G => T} :
    p ∈ selectorHighShiftTileList groups tiles shift q ↔
      p.fst ∈ groups ∧ shift p.fst = q ∧ p.snd ∈ tiles p.fst := by
  rcases p with ⟨g,t⟩
  simp only [selectorHighShiftTileList, List.mem_sigma, List.mem_filter, beq_iff_eq, and_assoc]

/-- The list gives the exact dispatcher enumeration when its input
group and tile lists represent the corresponding finite sets. -/
noncomputable def selectorHighShiftTileList_equiv {G T : Type*}
    (groups : List G) (tiles : G → List T) (shift : G → ℕ) (q : ℕ)
    (groupSet : Finset G) (tileSet : G → Finset T)
    (hGroups : groups.Nodup) (hTiles : ∀ g, (tiles g).Nodup)
    (hGroupSet : ∀ g, g ∈ groups ↔ g ∈ groupSet)
    (hTileSet : ∀ g t, t ∈ tiles g ↔ t ∈ tileSet g) :
    Fin (selectorHighShiftTileList groups tiles shift q).length ≃
      {p // p ∈ (groupSet.filter (fun g => shift g = q)).sigma tileSet} := by
  classical
  exact
    ((hGroups.filter _).sigma hTiles).getEquiv _ |>.trans
    (Equiv.subtypeEquivRight fun p => by
      change p ∈ selectorHighShiftTileList groups tiles shift q ↔ _
      rcases p with ⟨g,t⟩
      rw [selectorHighShiftTileList_mem, Finset.mem_sigma, Finset.mem_filter,
        hGroupSet, hTileSet, and_assoc])

@[simp] theorem selectorHighShiftTileList_equiv_val {G T : Type*}
    (groups : List G) (tiles : G → List T) (shift : G → ℕ) (q : ℕ)
    (groupSet : Finset G) (tileSet : G → Finset T)
    (hGroups : groups.Nodup) (hTiles : ∀ g, (tiles g).Nodup)
    (hGroupSet : ∀ g, g ∈ groups ↔ g ∈ groupSet)
    (hTileSet : ∀ g t, t ∈ tiles g ↔ t ∈ tileSet g)
    (j : Fin (selectorHighShiftTileList groups tiles shift q).length) :
    (selectorHighShiftTileList_equiv groups tiles shift q groupSet tileSet
      hGroups hTiles hGroupSet hTileSet j).val =
        (selectorHighShiftTileList groups tiles shift q).get j := rfl

/-- Charge the dispatcher records in the order of the enumerated list.
A caller supplies the corresponding job and visitor work for each record. -/
theorem selectorHighShiftTileList_charge_sum {w : ℕ} {G T : Type*}
    (S : Setting w) (groups : List G) (tiles : G → List T)
    (groupSet : Finset G) (tileSet : G → Finset T) (shift : G → ℕ) (passes : ℕ)
    (job : G → T → SelectorTileScheduledJob w) (work : G → T → ℕ)
    (localJob : ℕ → ℕ → SelectorTileScheduledJob w) (localWork : ℕ → ℕ → ℕ)
    (hGroups : groups.Nodup) (hTiles : ∀ g, (tiles g).Nodup)
    (hGroupSet : ∀ g, g ∈ groups ↔ g ∈ groupSet)
    (hTileSet : ∀ g t, t ∈ tiles g ↔ t ∈ tileSet g)
    (hShift : ∀ g ∈ groupSet, shift g < passes)
    (hRecords : ∀ q < passes, ∀ j : Fin (selectorHighShiftTileList groups tiles shift q).length,
      let p := (selectorHighShiftTileList groups tiles shift q).get j
      localJob q j.val = job p.fst p.snd ∧ localWork q j.val = work p.fst p.snd) :
    (∑ q ∈ Finset.range passes,
      ∑ j ∈ Finset.range (selectorHighShiftTileList groups tiles shift q).length,
        (localJob q j).cleanedShiftTileCharge S (localWork q j)) =
    ∑ g ∈ groupSet, ∑ t ∈ tileSet g, (job g t).cleanedShiftTileCharge S (work g t) := by
  apply selectorHighCleanedShiftTiles_sum S groupSet tileSet shift passes
    (fun q => (selectorHighShiftTileList groups tiles shift q).length) job work localJob localWork hShift
  intro q hq
  refine ⟨selectorHighShiftTileList_equiv groups tiles shift q groupSet tileSet
    hGroups hTiles hGroupSet hTileSet, ?_⟩
  intro j
  obtain ⟨hJob,hWork⟩ := hRecords q hq j
  rw [hJob,hWork,selectorHighShiftTileList_equiv_val]

/-- Depth-independent coefficient for a cleaned tile, including a
depth-linear bound on the native visitor work. -/
def selectorHighCleanedMachineCoeff (i k j rank bitSlope tick visitCoeff : ℕ) : ℕ :=
  selectorArenaPreparedMachineCoeff i k j rank 0 1+
    (5*(53+3*rank*rank+4*rank)+87+5*(21+90*(1+2*rank)))+
    (21*bitSlope+41+78+tick*290+tick*(visitCoeff+310))

theorem SelectorTileScheduledJob.cleanedVisitFuel_logRate {w : ℕ}
    (S : Setting w) (J : SelectorTileScheduledJob w) (inner bitSlope tick visitCoeff work : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.leftWidth ≤ J.p.rank) (hRight : J.p.rightWidth ≤ J.p.rank)
    (hOutput : J.p.outWidth ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hBits : J.d.bits ≤ bitSlope*(J.p.depth+1))
    (hCount : J.b.count ≤ J.p.rank^J.p.depth)
    (hTick : stepsPerStep S.disp ≤ tick)
    (hWork : work ≤ visitCoeff*(J.p.depth+1)*J.p.rank^J.p.depth) :
    let p := J.p
    let charge := selectorBatchDispatchCharge J.b.count
      (selectorHighCleanedStagedTileFuel S J (p.endAddress+J.d.bits))
    ((stepsPerStep S.disp*(work+310)+charge : ℕ) : ℝ) ≤
      ((selectorHighCleanedMachineCoeff p.rows p.inner p.cols p.rank bitSlope tick visitCoeff*
        (p.depth+1) : ℕ) : ℝ) * (p.inner : ℝ)^W * (inner : ℝ)^W := by
  intro p charge
  let n := p.depth+1
  let power := p.rank^p.depth
  let V := (p.inner : ℝ)^W*(inner : ℝ)^W
  let A := selectorArenaPreparedMachineCoeff p.rows p.inner p.cols p.rank 0 1
  let B := 5*(53+3*p.rank*p.rank+4*p.rank)+87+5*(21+90*(1+2*p.rank))
  let R := 21*bitSlope+41+78+tick*290+tick*(visitCoeff+310)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hPowerOne : 1 ≤ power := Nat.pow_pos J.h.rank
  have hPad : p.inner^p.depth ≤ p.inner*inner := by
    change J.p.inner^J.p.depth ≤ J.p.inner*inner
    rw [hDepth,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hInner.ne')
  have hPower : (power : ℝ) ≤ V := by
    dsimp only [power,V]
    push_cast
    exact alignedRankPower_le_rate p.inner p.rank p.depth inner W hW (by positivity)
      hRank (by exact_mod_cast hPad)
  have hCoeff :
      selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 ≤ A*n := by
    refine le_trans ?_ (selectorArenaPreparedMachineCoeff_le_depth p.rows p.inner p.cols p.rank 0 p.depth)
    unfold selectorArenaPreparedMachineCoeff selectorArenaRuntimeMetadataFuel
    have hDepthCharge := Nat.mul_le_mul_left p.depth
      (show 45 ≤ 94*p.rows*p.inner+60*p.rows+105 by omega)
    rw [Nat.mul_comm p.depth 45] at hDepthCharge
    omega
  have hCleanup :
      5*(53+3*p.rank*p.rank+4*p.rank)+87+
        5*(21+90*(1+2*p.rank))*(p.depth+1) ≤ B*n := by
    have hConst := Nat.mul_le_mul_left (5*(53+3*p.rank*p.rank+4*p.rank)+87) hn
    rw [mul_one] at hConst
    unfold B
    rw [Nat.add_mul]
    exact Nat.add_le_add_right hConst _
  have hBits' : J.d.bits ≤ bitSlope*n := hBits
  have hCount' : J.b.count ≤ power := hCount
  have hWork' : work ≤ visitCoeff*n*power := hWork
  have hExtra : stepsPerStep S.disp*(work+310)+
      ((21*J.d.bits+41)*J.b.count+78+stepsPerStep S.disp*(120*J.b.count+170)) ≤ R*n*power := by
    calc
      _ ≤ tick*(visitCoeff*n*power+310)+
          ((21*(bitSlope*n)+41)*power+78+tick*(120*power+170)) := by gcongr
      _ ≤ tick*(visitCoeff*n*power+310*n*power)+
          ((21*(bitSlope*n)+41*n)*power+78*n*power+tick*(120*n*power+170*n*power)) := by
        have hNP : 1 ≤ n*power := Nat.mul_pos hn hPowerOne
        gcongr <;> first
          | exact hn
          | exact hPowerOne
          | exact Nat.le_mul_of_pos_right _ hn
          | rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hNP
      _ = R*n*power := by unfold R; ring
  have hDispatch := J.cleanedDispatchCharge_logRate S inner W hDepth hInner hLeft hRight hOutput hW hRank
  dsimp only at hDispatch
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hFirst := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add hCoeff hCleanup)) hV
  have hLast := mul_le_mul_of_nonneg_left hPower (Nat.cast_nonneg (R*n))
  have hExtra' := (Nat.cast_le (α := ℝ)).mpr hExtra
  unfold selectorHighCleanedMachineCoeff
  push_cast at hFirst hLast hExtra' hDispatch ⊢
  dsimp [charge,V,A,B,R,n,p] at hDispatch hFirst hLast hExtra' ⊢
  push_cast at hDispatch hFirst hLast hExtra' ⊢
  nlinarith only [hDispatch,hFirst,hLast,hExtra']

/-- Lift the cleaned visit-and-dispatch cost of the concrete tiles into
the same group startup and selected-row exponents as the product ledger. -/
theorem selectorHighCleanedGroupedFuel_le {w : ℕ} {G : Type} {T : Type*}
    (S : Setting w) (i k j rank bitSlope tick visitCoeff : ℕ)
    (hTick : stepsPerStep S.disp ≤ tick) (a b W Z δ : ℝ)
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
        C*(D^(U+B+Z*(W-b-1)+δ)+D^(U+R+Z*(W-b-a)+δ)) := by
  let K := selectorHighCleanedMachineCoeff i k j rank bitSlope tick visitCoeff
  obtain ⟨A,hA,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow i k j rank Z δ hk hZ hδ
  let F := (K : ℝ)*A*(k : ℝ)^W
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨8*F,by positivity,?_⟩
  intro groups tiles rows inner jobs maxInner D B R U hD hmaxPos hmaxCap hInner
    hjobs hJobsUpper hBases hRequests hTiles job work hJob
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let fuel (g : G) : ℕ := ⌊F*D^δ*(inner g : ℝ)^W⌋₊
  have hRealF (g : G) : 0 ≤ F*D^δ*(inner g : ℝ)^W := by positivity
  have hFuel (g : G) : (fuel g : ℝ) ≤ (F*D^δ)*(inner g : ℝ)^W :=
    Nat.floor_le (hRealF g)
  have hSize (g : G) (hg : g ∈ groups) : (inner g : ℝ) ≤ D^Z :=
    (by exact_mod_cast (hInner g hg).2 : (inner g : ℝ) ≤ maxInner).trans hmaxCap
  have hCap (g : G) (hg : g ∈ groups) (t : T) (ht : t ∈ tiles g) :
      let J := job g t
      stepsPerStep S.disp*(work g t+310)+selectorBatchDispatchCharge J.b.count
        (selectorHighCleanedStagedTileFuel S J (J.p.endAddress+J.d.bits)) ≤ fuel g := by
    let J := job g t
    obtain ⟨hi,hk',hj,hRank',hDepth,hBits,hDistinct,hWork⟩ := hJob g hg t ht
    change J.p.rows = i at hi
    change J.p.inner = k at hk'
    change J.p.cols = j at hj
    change J.p.rank = rank at hRank'
    change J.p.depth = (Nat.log k (inner g)).succ at hDepth
    have hLeft' : J.p.leftWidth ≤ J.p.rank := by simpa only [SelectorTileArena.leftWidth,hi,hk',hRank'] using hLeft
    have hRight' : J.p.rightWidth ≤ J.p.rank := by simpa only [SelectorTileArena.rightWidth,hk',hj,hRank'] using hRight
    have hOut' : J.p.rows*J.p.cols ≤ J.p.rank := by simpa only [hi,hj,hRank'] using hOut
    have hRankRate : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W := by simpa only [hRank',hk'] using hRank
    have hBound := J.cleanedVisitFuel_logRate S (inner g) bitSlope tick visitCoeff (work g t) W
      (by simpa only [hk'] using hDepth) (hInner g hg).1 hLeft' hRight' hOut' hW hRankRate
      hBits (J.count_le_rankPower_of_injective hOut' hDistinct) hTick hWork
    dsimp only at hBound
    rw [hi,hk',hj,hRank',hDepth] at hBound
    have hDepthMax : (Nat.log k (inner g)).succ ≤ (Nat.log k maxInner).succ :=
      Nat.succ_le_succ (Nat.log_mono_right (b := k) (hInner g hg).2)
    have hSize : (Nat.log k maxInner).succ+1 ≤
        selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ := by
      unfold selectorTensorPreparedScalarCoeff
      have h := Nat.mul_le_mul_right (Nat.log k maxInner).succ (show 1 ≤ 2*(i*k+k*j+rank)+1 by omega)
      simp only [one_mul] at h
      omega
    have hDepthRate : (((Nat.log k (inner g)).succ+1 : ℕ) : ℝ) ≤ A*D^δ :=
      (Nat.cast_le.mpr (by omega : (Nat.log k (inner g)).succ+1 ≤ _)).trans
        (hCoeff D maxInner hD hmaxPos hmaxCap)
    apply (Nat.le_floor_iff (hRealF g)).mpr
    refine hBound.trans ?_
    rw [Nat.cast_mul]
    change (K : ℝ)*(((Nat.log k (inner g)).succ+1 : ℕ) : ℝ)*((k : ℝ)^W)*(inner g : ℝ)^W ≤
      F*D^δ*(inner g : ℝ)^W
    calc
      _ ≤ (K : ℝ)*(A*D^δ)*(k : ℝ)^W*(inner g : ℝ)^W := by gcongr
      _ = _ := by unfold F; ring
  have hsum : (∑ g ∈ groups, ∑ t ∈ tiles g,
      let J := job g t
      ((stepsPerStep S.disp*(work g t+310)+selectorBatchDispatchCharge J.b.count
        (selectorHighCleanedStagedTileFuel S J (J.p.endAddress+J.d.bits)) : ℕ) : ℝ)) ≤
      ∑ g ∈ groups, (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*
        (jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro g hg
    calc
      _ ≤ ∑ _t ∈ tiles g, (fuel g : ℝ) :=
        Finset.sum_le_sum fun t ht => by
          dsimp only
          exact Nat.cast_le.mpr (hCap g hg t ht)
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

/-- Instantiate the packed sweep using protected prepared jobs and their argument records. -/
theorem selectorHighCompiledPackedCleanedTiles
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi width groups base total tail : ℕ}
    {allowed : ℕ → Bool}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (jobs : ℕ → SelectorTileScheduledJob w) (rows desc record stop : ℕ → ℕ)
    (globalRoute : Fin width → Finset (Fin groups))
    (coefficient : ∀ z, ↥(globalRoute z) → ℤ)
    (cover : (Σ j : Fin total, Fin (jobs j.val).b.count) ≃ (Σ z : Fin width, ↥(globalRoute z)))
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a)
    (hPool : 7 ≤ S.disp) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hCursor : SelectorTileBatchDispatchCursor initial base total 0)
    (hInit : ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack initial ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim)
    (hLayout : ∀ j < total, SelectorHighPackedCleanedPlacement S (jobs j) (rows j) (desc j)
      (record j) hi width (stop j) (keep j) (keep (j+1)))
    (hCleanup : ∀ j < total, SelectorHighCleanupReady (jobs j) initial
      (base+11*(j : ℤ)) (record j) (jobs j).p.start (stop j))
    (hCleanupKeep : ∀ j < total, keep j (base+11*j+10) ∧
      keep j (record j+6) ∧ keep j (record j+7))
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat)
    (hArgs : ∀ j < total, ∀ k : Fin 6,
      initial ((record j+k.val : ℕ) : ℤ) = BitVec.ofInt w
        ([rows j,desc j,(jobs j).ids.toNat,(jobs j).b.results.toNat,(jobs j).b.count,hi] : List ℤ)[k.val])
    (hRoute : ∀ j : Fin total, ∀ k : Fin (jobs j.val).b.count,
      let owner := cover ⟨j,k⟩
      (jobs j.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j.val).A*(jobs j.val).B) ((jobs j.val).rows k.val) ((jobs j.val).cols k.val) =
        coefficient owner.1 owner.2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (initialized : Set ℤ)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack initialized)
    (hZero : cZERO ∈ initialized) (hNeg : cNEG ∈ initialized)
    (hMailbox : (64 : ℤ) ∈ initialized)
    (hSlabLive : OracleWalshInitializedRange initialized hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange initialized (record j) 6 ∧
      OracleWalshInitializedRange initialized (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange initialized (jobs j).b.results.toNat (jobs j).b.count)
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(globalRoute z), |coefficient z g| ≤ S.lim.word) :
    let kernel := selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighCleanedStagedTileFuel S (jobs j) (stop j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    ∃ out slack, slack ≤ budget ∧
      EndStatement.exec S.code (tail+2+budget) before.length initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(globalRoute z), coefficient z g)) ∧
      (∀ a, keep total a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  classical
  intro kernel code hCode hBelow requests coreFuel budget
  let route (j : ℕ) (z : Fin width) : Finset (Fin groups) :=
    if hj : j < total then selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩ z else ∅
  have hLocal (j : ℕ) (hj : j < total) (z : Fin width) :
      route j z = selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩ z := by
    simp only [route,dif_pos hj]
  let order (j : ℕ) (hj : j < total) :
      Fin (jobs j).b.count ≃ Fin (ownerRouteIncidences (route j)).length :=
    (selectorHighCoverageOrder globalRoute cover ⟨j,hj⟩).trans
      (finCongr (congrArg (fun r => (ownerRouteIncidences r).length) (funext (hLocal j hj))).symm)
  let rowValue (j : ℕ) (z : Fin width) (g : ↥(route j z)) : ℤ :=
    if hj : j < total then
      coefficient z (selectorHighCoverageInclusion globalRoute cover ⟨j,hj⟩ z
        ⟨g.val,(hLocal j hj z) ▸ g.property⟩)
    else 0
  let value := fun j (z : Fin width) => ∑ g : ↥(route j z), rowValue j z g
  have hMassSum (z : Fin width) (f : ℤ → ℤ) :
      (∑ j ∈ Finset.range total, ∑ g : ↥(route j z), f (rowValue j z g)) =
        ∑ g : ↥(globalRoute z), f (coefficient z g) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (selectorHighCoverage_sum_coefficients globalRoute cover z (fun g => f (coefficient z g)))
    let e : ↥(route j.val z) ≃ ↥(selectorHighCoverageRoute globalRoute cover j z) :=
      Equiv.setCongr (congrArg (fun s : Finset (Fin groups) => (s : Set (Fin groups))) (hLocal j.val j.isLt z))
    exact Fintype.sum_equiv e _ _ (fun g => by simp only [rowValue,dif_pos j.isLt]; rfl)
  have hTotalMass' (z : Fin width) :
      |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ j ∈ Finset.range total, ∑ g : ↥(route j z), |rowValue j z g| ≤ S.lim.word := by
    rw [hMassSum z abs]
    exact hTotalMass z
  have hRoute' (j : ℕ) (hj : j < total) (k : Fin (jobs j).b.count) :
      let owner := ownerRouteIncidencePairEquiv (route j) (order j hj k)
      (jobs j).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j).A*(jobs j).B) ((jobs j).rows k.val) ((jobs j).cols k.val) =
        rowValue j owner.1 owner.2 := by
    let r := selectorHighCoverageRoute globalRoute cover ⟨j,hj⟩
    have he : route j = r := funext (hLocal j hj)
    let incl (s : Fin width → Finset (Fin groups)) (he' : s = r)
        (u : Σ z : Fin width, ↥(s z)) : ↥(globalRoute u.1) :=
      selectorHighCoverageInclusion globalRoute cover ⟨j,hj⟩ u.1
        ⟨u.2.val,by change u.2.val ∈ r u.1; rw [← congrFun he' u.1]; exact u.2.property⟩
    have hCoordinates (s : Fin width → Finset (Fin groups)) (he' : s = r) :
        let e := (selectorHighCoverageOrder globalRoute cover ⟨j,hj⟩).trans
          (finCongr (congrArg (fun f => (ownerRouteIncidences f).length) he').symm)
        let u := ownerRouteIncidencePairEquiv s (e k)
        (⟨u.1,incl s he' u⟩ : Σ z : Fin width, ↥(globalRoute z)) = cover ⟨⟨j,hj⟩,k⟩ := by
      subst s
      have hc := selectorHighCoverageOrder_coordinates globalRoute cover ⟨j,hj⟩ k
      exact Sigma.subtype_ext hc.1 hc.2
    have hc := hCoordinates (route j) he
    have h := hRoute ⟨j,hj⟩ k
    rw [← hc] at h
    simpa only [incl,order,rowValue,dif_pos hj] using h
  have hDescriptor (j : ℕ) (hj : j < total) :
      keep j (base+11*j+6) ∧ initial ((base+11*j+6 : ℕ) : ℤ) = BitVec.ofInt w (requests j) := by
    let k : Fin (jobs j).rowWords.length := ⟨6,by simp [SelectorTileScheduledJob.rowWords]⟩
    have hc := hInputKeep j hj _ (.descriptor k)
    have ha : ((base+11*j+6 : ℕ) : ℤ) = (base : ℤ)+11*j+k.val := by
      simp [k,Nat.cast_add,Nat.cast_mul]
    constructor
    · rw [← Int.toNat_natCast (base+11*j+6),ha]
      exact hc.2
    · rw [ha]
      exact (hInput j hj).descriptor k
  have hCount (j : ℕ) (hj : j < total) : (requests j : ℤ) ≤ S.lim.word := by
    have := (hLayout j hj).idsFit
    dsimp [requests]
    omega
  have hEmpty (j : ℕ) (hj : j < total) (hZero : requests j = 0) (z : Fin width) :
      value j z = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    have bad : Fin (requests j) :=
      (order j hj).symm ((ownerRouteIncidencePairEquiv (route j)).symm ⟨z,g⟩)
    exact Fin.elim0 (hZero ▸ bad)
  have sweep := selectorHighCompiledPackedSweep S (tail := tail) before after
    (selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry) initial requests coreFuel route rowValue
    keep hKeep hKeepNext hHi
    hBase hRows hSpace hw hTop hCursor hInit hDescriptor hCount (fun j _ => (jobs j).batchCount_le_word)
    hTotalMass' hEmpty hCode
  obtain ⟨out,slack,hSlack,hRun,hValue,hKeep',hCursor',hFrame'⟩ := sweep (by
    intro j hj hNonempty mem ready locals heap hPreserve hMass hRelay hFramed hBound pre post fuel hPC hLinked
    let J := jobs j
    let L := hLayout j hj
    let keepTile (z : ℕ) := keep (j+1) z ∨ (77 ≤ z ∧ z ≤ 80)
    have hKeepTile (z : ℕ) (hz : keepTile z) :
        77 ≤ z ∧ (z ≤ 80 ∨ SelectorHighCleanedCallerCell J (stop j) z) ∧
        Outside (rows j) (2*J.b.count) z ∧ Outside hi width z ∧ Outside (desc j) 3 z := by
      rcases hz with hz | ⟨hLo,hUp⟩
      · have h := L.keepCells z hz
        exact ⟨by have := hKeep (j+1) z hz; omega,Or.inr h.1,h.2⟩
      · have := L.rowsLower
        have := L.descLower
        exact ⟨hLo,Or.inl hUp,by unfold Outside; omega,by unfold Outside; omega,by unfold Outside; omega⟩
    have hPrepared : J.Prepared mem (base+11*(j : ℤ)) := (hInput j hj).transport (fun z hz => by
      obtain ⟨hZ,hK⟩ := hInputKeep j hj z hz
      simpa only [Int.toNat_of_nonneg hZ] using hPreserve z.toNat hK)
    have hCleanupMem : SelectorHighCleanupReady J mem (base+11*(j : ℤ))
        (record j) J.p.start (stop j) := by
      have C := hCleanup j hj
      obtain ⟨hLink,hPtr,hCount⟩ := hCleanupKeep j hj
      have hLinkAddr : ((base+11*j+10 : ℕ) : ℤ) = (base : ℤ)+11*(j : ℤ)+10 := by push_cast; rfl
      refine { C with link := ?_, ptr := ?_, count := ?_ }
      · rw [← hLinkAddr]
        exact (hPreserve _ hLink).trans (hLinkAddr ▸ C.link)
      · have h : mem ((record j : ℤ)+6) = initial ((record j : ℤ)+6) := by
          simpa only [Nat.cast_add,Nat.cast_ofNat] using (hPreserve _ hPtr)
        exact h.trans C.ptr
      · have h : mem ((record j : ℤ)+7) = initial ((record j : ℤ)+7) := by
          simpa only [Nat.cast_add,Nat.cast_ofNat] using (hPreserve _ hCount)
        exact h.trans C.count
    have hRecord (k : Fin 6) :
        heap (record j+k.val) = ([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ)[k.val] := by
      have hAddr := L.recordFit
      have hK := L.recordKeep k
      have hZ := hKeep j _ hK
      have hRelayKeep := hRelay.frame ((record j+k.val : ℕ) : ℤ)
        (by omega) (by omega) (by omega) (Or.inr (by omega))
      have hEncoded := (hFramed.rel.mem _ (by omega)).symm.trans
        (hRelayKeep.trans ((hPreserve _ hK).trans (hArgs j hj k)))
      have hDecoded := congrArg BitVec.toInt hEncoded
      have hArgsWord (k : Fin 6) :
          |([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ)[k.val]| ≤ S.lim.word := by
        have := L.rowsFit
        have := L.descFit
        have := L.idsFit
        have := L.productsFit
        have := L.slabFit
        have hMem := List.getElem_mem
          (l := ([rows j,desc j,J.ids.toNat,J.b.results.toNat,J.b.count,hi] : List ℤ))
          (n := k.val) (by simp)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hMem
        rcases hMem with h | h | h | h | h | h <;>
          rw [h,abs_of_nonneg (by positivity)] <;> (try dsimp [J]) <;> omega
      rw [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hBound.2 _)),
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hArgsWord k))] at hDecoded
      exact hDecoded
    have hEnd : pre.length+(kernel pre.length).length ≤ S.disp := by
      simpa only [hPC] using hBelow
    obtain ⟨hRecordLive,hIDsLive,hProductsLive⟩ := hTileLive j hj
    obtain ⟨out,slack,hSlack,hRun,hValues,hKeeps,hFinal⟩ :=
      selectorHighCompiledCleanedStagedTile S J (d := d) (stack := stack) (tail := fuel) pre post (route j)
        (order j hj) (rowValue j) keepTile hKeepTile (hCode.trans hLinked.symm)
        hCleanupMem hPool L.arenaEnd L.tailDiv L.top L.idsEnd L.productsEnd L.sourceWord (by positivity) L.recordAddress L.resultsLower hPrepared hRelay (hRoute' j hj) L.caller
        hSpace L.table hProc hCalls hDescCode hEntry hProduce hDepth L.descFit L.rowsFit
        hPack hScatter L.idsApart L.productsApart L.slabApart L.idsFit L.productsFit L.slabFit
        L.descIDs L.descProducts L.descSlab hMass locals heap initialized initialized hFramed hBound hRoom hStageWidth
        (by have := L.recordFit; have := hKeep j _ (L.recordKeep 0); omega) hMailbox
        L.recordFit hRecordLive hRecord hStageFit
        (by
          simp [kernel,selectorHighCleanedStagedTileCode,selectorTileRuntimeBatch_length,length_compileStmt,
            List.length_append,Nat.add_assoc] at hEnd ⊢
          omega)
        hWidth hFrame hZero hNeg Set.Subset.rfl hIDsLive hProductsLive hSlabLive
    refine ⟨out,slack,?_,?_,?_,(fun z hz => hKeeps z (Or.inl hz)),hValues,?_⟩
    · exact hSlack.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
    · simpa only [hCode,kernel,coreFuel,selectorHighCleanedStagedTileFuel,J,Nat.add_assoc] using hRun
    · intro z hlo hhi
      have hz : 0 ≤ z := by omega
      simpa only [Int.toNat_of_nonneg hz] using
        hKeeps z.toNat (Or.inr ⟨by omega,by omega⟩)
    · obtain ⟨loc,heap,hFinalReady,hFramed,hBound,_⟩ := hFinal
      exact ⟨loc,heap,hFramed,hBound⟩
    )
  refine ⟨out,slack,hSlack,hRun,?_,hKeep',hCursor',hFrame'⟩
  intro z
  rw [hValue z]
  congr 1
  exact congrArg (BitVec.ofInt w) (hMassSum z id)

/-- Copy the arena endpoints from the immutable visitor argument rows to
the two-column table consumed by the cleaned record sweep. -/
def selectorHighCleanupBoundsBody (argc cutField stopField : ℕ) : Stmt :=
  .for 3 (v 1) (
    .set 4 (v 0 +' k argc *' v 3) ;;
    .store (v 2 +' k 2 *' v 3) (M (v 4 +' k cutField)) ;;
    .store (v 2 +' k 2 *' v 3 +' k 1) (M (v 4 +' k stopField)))

theorem selectorHighCleanupBounds_meets
    {lim : Limits} {P : Program} {d entry argc cutField stopField ctx total bounds : ℕ}
    {μ : ℕ → ℤ} (cut stop : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighCleanupBoundsBody argc cutField stopField))
    (hCutField : cutField < argc) (hStopField : stopField < argc)
    (hArgc : (argc : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hContext : ctx+argc*total ≤ lim.space) (hBounds : bounds+2*total ≤ lim.space)
    (hApart : Apart ctx (argc*total) bounds (2*total))
    (hValues : ∀ j < total, cut j ≤ lim.space ∧ stop j ≤ lim.space)
    (hData : ∀ j < total,
      μ (ctx+argc*j+cutField) = (cut j : ℤ) ∧ μ (ctx+argc*j+stopField) = (stop j : ℤ)) :
    Meets lim P entry d [ctx,total,bounds] μ (60*total+10) (fun _ out =>
      SameOutside μ out bounds (2*total) ∧
      ∀ j < total, out (bounds+2*j) = (cut j : ℤ) ∧ out (bounds+2*j+1) = (stop j : ℤ)) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) := SameOutside μ mem bounds (2*total) ∧
    ∀ j < n, mem (bounds+2*j) = (cut j : ℤ) ∧ mem (bounds+2*j+1) = (stop j : ℤ)
  have hCountWord : (total : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighCleanupBoundsBody
  refine Ends.forScratch [4] Inv total 44 ⟨fun _ _ => rfl,by simp⟩ ?_ ?_ ?_
    (by simp) (by simp) hCountWord (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hKeep,hPrior⟩
    let src := ctx+argc*j
    let dst := bounds+2*j
    have hNext : argc*j+argc ≤ argc*total := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left argc (show j+1 ≤ total by omega)
    have hSrc : src+argc ≤ lim.space := by dsimp [src]; omega
    have hDst : dst+2 ≤ lim.space := by dsimp [dst]; omega
    have hRead (k : ℕ) (hk : k < argc) : mem (src+k) = μ (src+k) := by
      apply hKeep
      unfold Outside
      unfold Apart at hApart
      dsimp [src]
      omega
    have hCut : mem (src+cutField) = (cut j : ℤ) :=
      (hRead _ hCutField).trans (hData j hj).1
    have hStop : mem (src+stopField) = (stop j : ℤ) :=
      (hRead _ hStopField).trans (hData j hj).2
    have hValues' := hValues j hj
    have hCutAddr : ((src : ℤ)+cutField).toNat = src+cutField := by omega
    have hStopAddr : ((src : ℤ)+stopField).toNat = src+stopField := by omega
    have hDstAddr : ((dst : ℤ)+1).toNat = dst+1 := by omega
    have hNe : src+stopField ≠ dst := by
      unfold Apart at hApart
      dsimp [src,dst]
      omega
    have hDstInt : (dst : ℤ) = (bounds : ℤ)+2*(j : ℤ) := by simp [dst,Nat.cast_add,Nat.cast_mul]
    light_set (src : ℤ) using src,Nat.cast_add,Nat.cast_mul
    light_store dst (cut j : ℤ) using hDstInt,hCutAddr,hCut
    light_store (dst+1) (stop j : ℤ) using hDstInt,hDstAddr,hStopAddr,hStop,Function.update_of_ne hNe
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      have h0 : z ≠ dst := by dsimp [dst]; omega
      have h1 : z ≠ dst+1 := by dsimp [dst]; omega
      simpa only [Function.update_of_ne h0,Function.update_of_ne h1] using hKeep z hz
    · intro i hi
      by_cases heq : i = j
      · subst i
        simp [dst]
      · have hi' : i < j := by omega
        have h0 : bounds+2*i ≠ dst := by dsimp [dst]; omega
        have h1 : bounds+2*i ≠ dst+1 := by dsimp [dst]; omega
        have h2 : bounds+2*i+1 ≠ dst := by dsimp [dst]; omega
        have h3 : bounds+2*i+1 ≠ dst+1 := by dsimp [dst]; omega
        simpa only [Function.update_of_ne h0,Function.update_of_ne h1,
          Function.update_of_ne h2,Function.update_of_ne h3] using hPrior i hi'
  · intro _ _ h
    exact h
  · intros
    light_side

theorem selectorHighCleanupBounds_initialized
    {lim : Limits} {P : Program} {d t argc cutField stopField ctx total bounds : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hCut : cutField < argc) (hStop : stopField < argc)
    (hContext : OracleWalshInitializedRange live ctx ((argc*total : ℕ) : ℤ))
    (hExec : Exec lim P d (selectorHighCleanupBoundsBody argc cutField stopField)
      ⟨frame [ctx,total,bounds],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighCleanupBoundsBody argc cutField stopField)
      ⟨frame [ctx,total,bounds],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready bounds ((2*total : ℕ) : ℤ) := by
  let Inv (j : ℕ) (σ : State) (r : Set ℤ) :=
    σ.loc 0 = (ctx : ℤ) ∧ σ.loc 1 = (total : ℤ) ∧ σ.loc 2 = (bounds : ℤ) ∧
    σ.loc 3 = (j : ℤ) ∧ live ⊆ r ∧ OracleWalshInitializedRange r bounds ((2*j : ℕ) : ℤ)
  suffices h : ∃ ready, OracleNativeInitializedExec lim P d (selectorHighCleanupBoundsBody argc cutField stopField)
      ⟨frame [ctx,total,bounds],μ⟩ out t live ready ∧ Inv total out ready by
    obtain ⟨ready,hTrace,_,_,_,_,_,hWritten⟩ := h
    exact ⟨ready,hTrace,hWritten⟩
  unfold selectorHighCleanupBoundsBody at hExec ⊢
  refine oracleNativeFor_initialized (m := total) _ _ Inv hExec ?_ ?_ ?_
  · refine ⟨rfl,rfl,rfl,rfl,Set.Subset.rfl,?_⟩
    intro i hlo hhi
    simp at hhi
    omega
  · intro j σ r h
    exact ⟨h.2.2.2.1,h.2.1,trivial⟩
  · intro j hj a b work r hInv hStep
    obtain ⟨h0,h1,h2,h3,hReady,hPrior⟩ := hInv
    cases hStep with | seq hSet hRest =>
    cases hSet with | set hs =>
    cases hRest with | seq hA hB =>
    cases hA with | store ha va fa =>
    cases hB with | store hb vb fb =>
    have hRead (k : ℕ) (hk : k < argc) : ((ctx : ℤ)+(argc : ℤ)*j+k) ∈ r := by
      have hIndex : argc*j+k < argc*total := by
        have h := Nat.mul_le_mul_left argc (show j+1 ≤ total by omega)
        rw [Nat.mul_succ] at h
        omega
      have hIndex' : (argc : ℤ)*j+k < ((argc*total : ℕ) : ℤ) := by exact_mod_cast hIndex
      exact hReady (by simpa only [add_assoc] using hContext ((argc : ℤ)*j+k) (by positivity) hIndex')
    have hReadsCut : ((ctx : ℤ)+(argc : ℤ)*j+cutField) ∈ r := hRead cutField hCut
    have hReadsStop : ((ctx : ℤ)+(argc : ℤ)*j+stopField) ∈ r := hRead stopField hStop
    refine ⟨_,.seq (.set hs (by trivial)) (.seq
      (.store ha va fa (by trivial) ?_) (.store hb vb fb (by trivial) ?_)),?_,?_,?_,?_,?_,?_⟩
    · exact ⟨by trivial,by simpa [Expr.val,Op.eval,Function.update_of_ne,h0,h3] using hReadsCut⟩
    · exact ⟨by trivial,Set.mem_insert_of_mem _ (by
        simpa [Expr.val,Op.eval,Function.update_of_ne,h0,h3] using hReadsStop)⟩
    · simpa [Function.update_of_ne] using h0
    · simpa [Function.update_of_ne] using h1
    · simpa [Function.update_of_ne] using h2
    · simp [Expr.val,Op.eval,Function.update_of_ne,h3]
    · exact fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hReady hz))
    · intro k hk hEnd
      by_cases h : k < (2 : ℤ)*j
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hPrior k hk (by simpa using h)))
      · have hEnd' : k < (2 : ℤ)*(j+1) := by exact_mod_cast hEnd
        have hCases : k = (2 : ℤ)*j ∨ k = (2 : ℤ)*j+1 := by omega
        rcases hCases with hEq | hEq <;>
          simp [Expr.val,Op.eval,Function.update_of_ne,h2,h3,hEq,add_assoc]

/-- Publish the base and count fields from packed shift metadata into
the two-word records read by the native sweep. -/
theorem oracleLightHighNativeShiftRecords_publish
    {lim : Limits} {P : Program} {d entry argc baseField countField src passes ctx : ℕ}
    {μ : ℕ → ℤ} {live : Set ℤ}
    (base count : ℕ → ℕ)
    (hCode : P[entry]? = some (selectorHighCleanupBoundsBody argc baseField countField))
    (hBaseField : baseField < argc) (hCountField : countField < argc)
    (hArgc : (argc : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+argc*passes ≤ lim.space) (hCtx : ctx+2*passes ≤ lim.space)
    (hApart : Apart src (argc*passes) ctx (2*passes))
    (hValues : ∀ j < passes, base j ≤ lim.space ∧ count j ≤ lim.space)
    (hData : ∀ j < passes,
      μ (src+argc*j+baseField) = (base j : ℤ) ∧ μ (src+argc*j+countField) = (count j : ℤ))
    (hLive : OracleWalshInitializedRange live src ((argc*passes : ℕ) : ℤ)) :
    ∃ out t ready, OracleNativeInitializedExec lim P d
      (selectorHighCleanupBoundsBody argc baseField countField)
      ⟨frame [src,passes,ctx],μ⟩ out t live ready ∧
      t ≤ 60*passes+10 ∧ SameOutside μ out.mem ctx (2*passes) ∧
      ∀ j < passes, out.mem (ctx+2*j) = (base j : ℤ) ∧
        out.mem (ctx+2*j+1) = (count j : ℤ) ∧
        OracleWalshInitializedRange ready (ctx+2*j) 2 := by
  obtain ⟨body,hBody,out,t,hExec,hCost,hFrame,hWords⟩ :=
    selectorHighCleanupBounds_meets (μ := μ) (d := d) base count hCode hBaseField hCountField
      hArgc hTwo hSpace hSrc hCtx hApart hValues hData
  rw [hCode,Option.some.injEq] at hBody
  subst body
  obtain ⟨ready,hTrace,hSpan⟩ :=
    selectorHighCleanupBounds_initialized hBaseField hCountField hLive hExec
  refine ⟨out,t,ready,hTrace,hCost,hFrame,?_⟩
  intro j hj
  exact ⟨(hWords j hj).1,(hWords j hj).2,fun i hi hEnd => by
    have hIndex : (2 : ℤ)*j+i < ((2*passes : ℕ) : ℤ) := by push_cast; omega
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc] using
      hSpan ((2 : ℤ)*j+i) (by positivity) hIndex⟩

/-- Convert the boundaries of contiguous tile slices to the base and
count records read by the native shift dispatcher. -/
def oracleLightHighShiftCSRDescriptorsBody (stride : ℕ) : Stmt :=
  .for 4 (v 1) (
    .set 5 (M (v 0 +' v 4)) ;;
    .set 6 (M (v 0 +' v 4 +' k 1)) ;;
    .store (v 2 +' k 2 *' v 4) (v 3 +' k stride *' v 5) ;;
    .store (v 2 +' k 2 *' v 4 +' k 1) (v 6 -' v 5))

theorem oracleLightHighShiftCSRDescriptors_meets
    {lim : Limits} {P : Program} {d entry stride ptr passes ctx first : ℕ}
    {μ : ℕ → ℤ} (offset : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightHighShiftCSRDescriptorsBody stride))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hStride : (stride : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hPtr : ptr+passes+1 ≤ lim.space) (hCtx : ctx+2*passes ≤ lim.space)
    (hApart : Apart ptr (passes+1) ctx (2*passes))
    (hOffset : ∀ j ≤ passes, offset j ≤ lim.space ∧ first+stride*offset j ≤ lim.space)
    (hMono : ∀ j < passes, offset j ≤ offset (j+1))
    (hData : ∀ j ≤ passes, μ (ptr+j) = (offset j : ℤ)) :
    Meets lim P entry d [ptr,passes,ctx,first] μ (64*passes+6) (fun _ out =>
      SameOutside μ out ctx (2*passes) ∧ ∀ j < passes,
      out (ctx+2*j) = ((first+stride*offset j : ℕ) : ℤ) ∧
      out (ctx+2*j+1) = ((offset (j+1)-offset j : ℕ) : ℤ)) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) := SameOutside μ mem ctx (2*passes) ∧
    ∀ j < n, mem (ctx+2*j) = ((first+stride*offset j : ℕ) : ℤ) ∧
      mem (ctx+2*j+1) = ((offset (j+1)-offset j : ℕ) : ℤ)
  have hCountWord : (passes : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightHighShiftCSRDescriptorsBody
  refine Ends.forScratch [5,6] Inv passes 56 ⟨fun _ _ => rfl,by simp⟩ ?_ ?_ ?_
    (by simp) (by simp) hCountWord (by simp [Expr.cost]; omega)
  · intro j loc mem hj ⟨hKeep,hPrior⟩
    let dst := ctx+2*j
    have hRead (i : ℕ) (hi : i ≤ passes) : mem (ptr+i) = (offset i : ℤ) := by
      rw [hKeep]
      · exact hData i hi
      · unfold Apart at hApart
        unfold Outside
        omega
    have hCur := hRead j (by omega)
    have hNext := hRead (j+1) (by omega)
    have hCurAddr : ((ptr : ℤ)+j).toNat = ptr+j := by omega
    have hNextAddr : ((ptr : ℤ)+j+1).toNat = ptr+(j+1) := by omega
    have hDstInt : (dst : ℤ) = (ctx : ℤ)+2*(j : ℤ) := by simp [dst,Nat.cast_add,Nat.cast_mul]
    have hDstAddr : ((dst : ℤ)+1).toNat = dst+1 := by omega
    obtain ⟨hCurFit,hBaseFit⟩ := hOffset j (by omega)
    have hNextFit := (hOffset (j+1) (by omega)).1
    have hMon := hMono j hj
    have hCountEq : ((offset (j+1)-offset j : ℕ) : ℤ) =
        (offset (j+1) : ℤ)-offset j := Int.ofNat_sub hMon
    light_set (offset j : ℤ) using hCurAddr,hCur
    light_set (offset (j+1) : ℤ) using hNextAddr,hNext
    light_store dst ((first+stride*offset j : ℕ) : ℤ) using hDstInt,Nat.cast_add,Nat.cast_mul
    light_store (dst+1) ((offset (j+1)-offset j : ℕ) : ℤ) using hDstInt,hDstAddr,hCountEq
    refine ⟨?_,?_⟩
    · intro z hz
      unfold Outside at hz
      have h0 : z ≠ dst := by dsimp [dst]; omega
      have h1 : z ≠ dst+1 := by dsimp [dst]; omega
      simpa only [Function.update_of_ne h0,Function.update_of_ne h1] using hKeep z hz
    · intro i hi
      by_cases hEq : i = j
      · subst i
        simp [dst]
      · have hi' : i < j := by omega
        have h0 : ctx+2*i ≠ dst := by dsimp [dst]; omega
        have h1 : ctx+2*i ≠ dst+1 := by dsimp [dst]; omega
        have h2 : ctx+2*i+1 ≠ dst := by dsimp [dst]; omega
        have h3 : ctx+2*i+1 ≠ dst+1 := by dsimp [dst]; omega
        simpa only [Function.update_of_ne h0,Function.update_of_ne h1,
          Function.update_of_ne h2,Function.update_of_ne h3] using hPrior i hi'
  · intro _ _ h
    exact h
  · intros
    light_side

theorem oracleLightHighShiftCSRDescriptors_initialized
    {lim : Limits} {P : Program} {d t stride ptr passes ctx first : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (hPtr : OracleWalshInitializedRange live ptr ((passes+1 : ℕ) : ℤ))
    (hExec : Exec lim P d (oracleLightHighShiftCSRDescriptorsBody stride)
      ⟨frame [ptr,passes,ctx,first],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighShiftCSRDescriptorsBody stride)
      ⟨frame [ptr,passes,ctx,first],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready ctx ((2*passes : ℕ) : ℤ) := by
  let Inv (j : ℕ) (s : State) (r : Set ℤ) :=
    s.loc 0 = (ptr : ℤ) ∧ s.loc 1 = (passes : ℤ) ∧ s.loc 2 = (ctx : ℤ) ∧
    s.loc 4 = (j : ℤ) ∧ live ⊆ r ∧ OracleWalshInitializedRange r ctx ((2*j : ℕ) : ℤ)
  unfold oracleLightHighShiftCSRDescriptorsBody at hExec ⊢
  obtain ⟨ready,hTrace,hFinal⟩ := oracleNativeFor_initialized _ _ Inv hExec
    ⟨rfl,rfl,rfl,rfl,Set.Subset.rfl,by intro i hi hlt; simp at hlt; omega⟩
    (fun _ _ _ h => ⟨h.2.2.2.1,h.2.1,trivial⟩) (by
      intro j hj a b work r hInv hStep
      obtain ⟨h0,h1,h2,h4,hReady,hPrior⟩ := hInv
      cases hStep with | seq hCur rest =>
      cases hCur with | set hCur =>
      cases rest with | seq hNext rest =>
      cases hNext with | set hNext =>
      cases rest with | seq hBase hCount =>
      cases hBase with | store ha va fa =>
      cases hCount with | store hb vb fb =>
      have hRead0 := hReady (hPtr j (by positivity) (by push_cast; omega))
      have hRead1 := hReady (hPtr (j+1) (by positivity) (by push_cast; omega))
      refine ⟨_,.seq (.set hCur ?_) (.seq (.set hNext ?_)
        (.seq (.store ha va fa (by trivial) (by trivial))
          (.store hb vb fb (by trivial) (by trivial)))),?_,?_,?_,?_,?_,?_⟩
      · exact ⟨by trivial,by simpa [Expr.val,Op.eval,h0,h4] using hRead0⟩
      · exact ⟨by trivial,by simpa [Expr.val,Op.eval,Function.update_of_ne,h0,h4,add_assoc] using hRead1⟩
      · simpa [Function.update_of_ne] using h0
      · simpa [Function.update_of_ne] using h1
      · simpa [Function.update_of_ne] using h2
      · simp [Expr.val,Op.eval,Function.update_of_ne,h4]
      · exact fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hReady hz))
      · intro k hk hEnd
        by_cases h : k < (2 : ℤ)*j
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hPrior k hk (by simpa using h)))
        · have hEnd' : k < (2 : ℤ)*(j+1) := by exact_mod_cast hEnd
          have hCases : k = (2 : ℤ)*j ∨ k = (2 : ℤ)*j+1 := by omega
          rcases hCases with hEq | hEq <;>
            simp [Expr.val,Op.eval,Function.update_of_ne,h2,h4,hEq,add_assoc])
  exact ⟨ready,hTrace,hFinal.2.2.2.2.2⟩

/-- Stably bucket tile IDs by shift and publish one view of the sorted
ID array per shift, including the empty views. -/
def oracleLightHighShiftBucketsBody (pBuckets pDescriptors : ℕ) : Stmt :=
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pDescriptors [v 5,v 4,v 6,v 2] 0

open ThreeSumApsp in
theorem oracleLightHighShiftBuckets_meets
    {lim : Limits} {P : Program} {d entry pBuckets pSort pDescriptors n src dst key passes ptr ctx : ℕ}
    {μ : ℕ → ℤ} (shift : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightHighShiftBucketsBody pBuckets pDescriptors))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hDescriptors : P[pDescriptors]? = some (oracleLightHighShiftCSRDescriptorsBody 1))
    (hKeys : ∀ i < n, μ (key+i) = (shift i : ℤ))
    (hShift : ∀ i < n, shift i < passes)
    (hSrc : src+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hKey : key+n ≤ lim.space) (hPtr : ptr+(passes+1) ≤ lim.space)
    (hCtx : ctx+2*passes ≤ lim.space)
    (hSD : Apart src n dst n) (hSK : Apart src n key n) (hSP : Apart src n ptr (passes+1))
    (hDK : Apart dst n key n) (hDP : Apart dst n ptr (passes+1))
    (hKP : Apart key n ptr (passes+1))
    (hPC : Apart ptr (passes+1) ctx (2*passes)) (hDC : Apart dst n ctx (2*passes))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [n,src,dst,key,passes,ptr,ctx] μ
      (13*n+countSortTime n passes+64*passes+60) (fun _ out =>
      (∀ i < n, out (dst+sortPos shift n i) = (i : ℤ)) ∧
      ∀ q < passes, out (ctx+2*q) = ((dst+cntLt shift q n : ℕ) : ℤ) ∧
        out (ctx+2*q+1) = (cntEq shift q n : ℤ)) := by
  have hSortRun := selectorRequestBuckets_meets (μ := μ) (d := d+1) (protect := 0)
    hBuckets hSort hKeys hShift hSrc hDst hKey hPtr hSD hSK hSP hDK hDP hKP
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hSpace (by omega) hDepth
  apply Meets.of_body he
  unfold oracleLightHighShiftBucketsBody
  refine Ends.next (13*n+countSortTime n passes+43)
    (Ends.callTo hSortRun ?_ (by light_side) (by omega) (by light_time)) (by omega)
  · intro ret mem hState
    obtain ⟨hPlaced,hStarts,_,_⟩ := hState
    have hOffset (q : ℕ) (_ : q ≤ passes) :
        cntLt shift q n ≤ lim.space ∧ dst+1*cntLt shift q n ≤ lim.space := by
      have := cntLt_le (kf := shift) q n
      simp only [one_mul]
      omega
    have hDescRun := oracleLightHighShiftCSRDescriptors_meets
      (μ := mem) (d := d+1) (first := dst) (ptr := ptr) (ctx := ctx)
      (passes := passes) (cntLt shift · n) hDescriptors hSpace (by omega) hTwo
      (by omega) hCtx hPC hOffset
      (fun q _ => cntLt_mono_left (kf := shift) (Nat.le_succ q) n) hStarts
    refine Ends.callTo hDescRun ?_ ?_ (by omega) (by light_time)
    · intro _ out ⟨hSame,hDesc⟩
      refine ⟨?_,?_⟩
      · intro i hi
        have hPos := sortPos_lt shift hi
        have hOutside : Outside ctx (2*passes) (dst+sortPos shift n i) := by
          unfold Apart at hDC
          unfold Outside
          omega
        change out (dst+sortPos shift n i) = (i : ℤ)
        rw [hSame _ hOutside,hPlaced i hi]
      · intro q hq
        simpa only [one_mul,cntLt_succ_left,Nat.add_sub_cancel_left] using hDesc q hq

    · simp [Expr.Safe,Expr.val]

open ThreeSumApsp in
theorem oracleLightHighShiftBuckets_initialized
    {lim : Limits} {P : Program} {d t pBuckets pSort pDescriptors n src dst key passes ptr ctx protect : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} (shift : ℕ → ℕ)
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hDescriptors : P[pDescriptors]? = some (oracleLightHighShiftCSRDescriptorsBody 1))
    (hKeys : ∀ i < n, μ (key+i) = (shift i : ℤ))
    (hShift : ∀ i < n, shift i < passes)
    (hSrc : src+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hKey : key+n ≤ lim.space) (hPtr : ptr+(passes+1) ≤ lim.space)
    (hCtx : ctx+2*passes ≤ lim.space)
    (hSD : Apart src n dst n) (hSK : Apart src n key n) (hSP : Apart src n ptr (passes+1))
    (hDK : Apart dst n key n) (hDP : Apart dst n ptr (passes+1))
    (hKP : Apart key n ptr (passes+1))
    (hPC : Apart ptr (passes+1) ctx (2*passes)) (hDC : Apart dst n ctx (2*passes))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hProtect : protect ≤ src ∧ protect ≤ dst ∧ protect ≤ ptr ∧ protect ≤ ctx)
    (hKeyLive : OracleWalshInitializedRange live key n)
    (hRun : Exec lim P d (oracleLightHighShiftBucketsBody pBuckets pDescriptors)
      ⟨frame [n,src,dst,key,passes,ptr,ctx],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighShiftBucketsBody pBuckets pDescriptors)
      ⟨frame [n,src,dst,key,passes,ptr,ctx],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready dst n ∧
      (∀ i < n, out.mem (dst+sortPos shift n i) = (i : ℤ)) ∧
      (∀ q < passes, out.mem (ctx+2*q) = ((dst+cntLt shift q n : ℕ) : ℤ) ∧
        out.mem (ctx+2*q+1) = (cntEq shift q n : ℤ) ∧
        OracleWalshInitializedRange ready (ctx+2*q) 2) ∧
      Kept μ out.mem protect ∧
      t ≤ 13*n+countSortTime n passes+64*passes+60 := by
  unfold oracleLightHighShiftBucketsBody at hRun ⊢
  cases hRun with | seq sort desc =>
  cases sort with | @call _ _ mid _ _ _ _ sortTime hArgs hCode hCallDepth hSortExec =>
  rw [hBuckets,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨sorted,hTrackSort,hIDs,hOffsets,hStarts,hPlaced,hKeep,hSortTime⟩ :=
    oracleLightSelectorRequestBuckets_fromKeys_initialized (protect := protect) shift hBuckets hSort
      hKeys hShift hSrc hDst hKey hPtr hSD hSK hSP hDK hDP hKP
      hProtect.1 hProtect.2.1 hProtect.2.2.1 hSpace (by omega) hDepth hKeyLive hSortExec
  cases desc with | @call _ _ last _ _ _ _ descTime hArgs' hCode hCallDepth' hDescExec =>
  rw [hDescriptors,Option.some.injEq] at hCode
  cases hCode
  have hDescRun : Exec lim P (d+1) (oracleLightHighShiftCSRDescriptorsBody 1)
      ⟨frame [ptr,passes,ctx,dst],mid.mem⟩ last descTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hDescExec
  have hOffset (q : ℕ) (_ : q ≤ passes) :
      cntLt shift q n ≤ lim.space ∧ dst+1*cntLt shift q n ≤ lim.space := by
    have := cntLt_le (kf := shift) q n
    simp only [one_mul]
    omega
  obtain ⟨decl,hDecl,ref,_,hRef,hTime,hFrame,hRecords⟩ :=
    oracleLightHighShiftCSRDescriptors_meets (μ := mid.mem) (d := d+1)
      (first := dst) (ptr := ptr) (ctx := ctx) (passes := passes) (cntLt shift · n)
      hDescriptors hSpace (by omega) hTwo (by omega) hCtx hPC hOffset
      (fun q _ => cntLt_mono_left (kf := shift) (Nat.le_succ q) n) hStarts
  rw [hDescriptors,Option.some.injEq] at hDecl
  subst decl
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hDescRun hRef
  obtain ⟨ready,hTrackDesc,hSpan⟩ := oracleLightHighShiftCSRDescriptors_initialized hOffsets hDescRun
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads])
    hBuckets hCallDepth hTrackSort)
    (.call (σ' := last) hArgs' (by simp [OracleNativeExpressionReads]) hDescriptors hCallDepth'
      (by simpa [frame,Expr.val,Function.update_of_ne] using hTrackDesc)),
    hIDs.mono hTrackDesc.keeps,?_,?_,?_,?_⟩
  · intro i hi
    have hPos := sortPos_lt shift hi
    have hOutside : Outside ctx (2*passes) (dst+sortPos shift n i) := by
      unfold Apart at hDC
      unfold Outside
      omega
    exact (hFrame _ hOutside).trans (hPlaced i hi)
  · intro q hq
    obtain ⟨hBase,hCount⟩ := hRecords q hq
    refine ⟨by simpa only [one_mul] using hBase,
      by simpa only [cntLt_succ_left,Nat.add_sub_cancel_left] using hCount,?_⟩
    intro i hi hEnd
    have hIndex : (2 : ℤ)*q+i < ((2*passes : ℕ) : ℤ) := by push_cast; omega
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc] using
      hSpan ((2 : ℤ)*q+i) (by positivity) hIndex
  · intro z hz
    exact (hFrame z (Or.inl (hz.trans_le hProtect.2.2.2))).trans (hKeep z hz)
  · change (8+sortTime)+(6+descTime) ≤ _
    omega

section

open ThreeSumApsp

/-- The stable sort gives a bijection between the local positions of a
shift and the original tile IDs with that shift key. -/
noncomputable def selectorHighShiftBucketEquiv (shift : ℕ → ℕ) (n q : ℕ) :
    Fin (cntEq shift q n) ≃ {i : Fin n // shift i.val = q} := by
  have bounds (i : {i : Fin n // shift i.val = q}) :
      cntLt shift q n ≤ sortPos shift n i.val.val ∧
      sortPos shift n i.val.val < cntLt shift q n + cntEq shift q n := by
    simpa only [cntLt_succ_left] using
      (selectorSortPos_in_bucket_iff shift i.val.isLt).mpr i.property
  let f (i : {i : Fin n // shift i.val = q}) : Fin (cntEq shift q n) :=
    ⟨sortPos shift n i.val.val - cntLt shift q n,by have := bounds i; omega⟩
  have hf (i : {i : Fin n // shift i.val = q}) :
      cntLt shift q n + (f i).val = sortPos shift n i.val.val := by
    dsimp [f]
    have := bounds i
    omega
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro a b h
    apply Subtype.ext
    apply Fin.ext
    exact eq_of_sortPos_eq (kf := shift) a.val.isLt b.val.isLt (by rw [← hf a,← hf b,h])
  · intro j
    have hPos : cntLt shift q n + j.val < n := by
      have h := cntLt_le (kf := shift) (q+1) n
      rw [cntLt_succ_left] at h
      have := j.isLt
      omega
    obtain ⟨i,hi,hSort⟩ := exists_sortPos_eq shift hPos
    have hKey := (selectorSortPos_in_bucket_iff shift (b := q) hi).mp (by
      rw [hSort,cntLt_succ_left]
      have := j.isLt
      omega)
    let x : {i : Fin n // shift i.val = q} := ⟨⟨i,hi⟩,hKey⟩
    refine ⟨x,Fin.ext ?_⟩
    have h := hf x
    change cntLt shift q n+(f x).val = sortPos shift n i at h
    omega

theorem selectorHighShiftBucketEquiv_position (shift : ℕ → ℕ) (n q : ℕ)
    (j : Fin (cntEq shift q n)) :
    sortPos shift n (selectorHighShiftBucketEquiv shift n q j).val.val =
      cntLt shift q n+j.val := by
  let e := selectorHighShiftBucketEquiv shift n q
  have h := congrArg Fin.val (e.symm_apply_apply j)
  change sortPos shift n (e j).val.val-cntLt shift q n = j.val at h
  have hLower :=
    ((selectorSortPos_in_bucket_iff shift (e j).val.isLt).mpr (e j).property).1
  exact (Nat.sub_eq_iff_eq_add hLower).mp h |>.trans (Nat.add_comm _ _)

theorem selectorHighShiftBucketEquiv_read {shift : ℕ → ℕ} {n q dst : ℕ}
    {mem : ℕ → ℤ} (hSorted : ∀ i < n, mem (dst+sortPos shift n i) = (i : ℤ))
    (j : Fin (cntEq shift q n)) :
    mem (dst+cntLt shift q n+j.val) = ((selectorHighShiftBucketEquiv shift n q j).val.val : ℤ) := by
  simpa only [selectorHighShiftBucketEquiv_position,Nat.add_assoc] using
    hSorted _ (selectorHighShiftBucketEquiv shift n q j).val.isLt

/-- Summing costs over the actual sorted slice positions charges every
original tile ID exactly once. -/
theorem selectorHighShiftBuckets_sum {M : Type*} [AddCommMonoid M]
    (shift : ℕ → ℕ) (n passes : ℕ) (charge : Fin n → M)
    (hShift : ∀ i < n, shift i < passes) :
    (∑ q ∈ Finset.range passes, ∑ j : Fin (cntEq shift q n),
      charge (selectorHighShiftBucketEquiv shift n q j).val) = ∑ i, charge i := by
  classical
  calc
    _ = ∑ q ∈ Finset.range passes, ∑ i ∈ (Finset.univ : Finset (Fin n)) with shift i.val = q, charge i := by
      apply Finset.sum_congr rfl
      intro q _
      rw [(selectorHighShiftBucketEquiv shift n q).sum_comp (fun i => charge i.val)]
      exact (Finset.sum_subtype _ (by simp) charge).symm
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_range.mpr (hShift i.val i.isLt)) charge

/-- Enumerate shifts and their sorted tile positions as the original
tile IDs. This is the permutation used by the concrete bucket layout. -/
noncomputable def selectorHighShiftTileIndexEquiv {n passes : ℕ}
    (shift : Fin n → Fin passes) (key : ℕ → ℕ)
    (hKey : ∀ i : Fin n, key i.val = (shift i).val) :
    (Σ q : Fin passes, Fin (cntEq key q.val n)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun q =>
    (selectorHighShiftBucketEquiv key n q.val).trans
      (Equiv.subtypeEquivRight (fun i => by rw [hKey i]; exact Fin.val_inj)))).trans
    (Equiv.sigmaFiberEquiv shift)

@[simp] theorem selectorHighShiftTileIndexEquiv_apply {n passes : ℕ}
    (shift : Fin n → Fin passes) (key : ℕ → ℕ)
    (hKey : ∀ i : Fin n, key i.val = (shift i).val)
    (q : Fin passes) (j : Fin (cntEq key q.val n)) :
    selectorHighShiftTileIndexEquiv shift key hKey ⟨q,j⟩ =
      (selectorHighShiftBucketEquiv key n q.val j).val := rfl

/-- Join the complete ragged tile traversals of the physical shifts.
The row count of a tile is the product of its two clipped dimensions. -/
noncomputable def selectorHighGlobalRaggedRouteCover
    {w n passes width groups : ℕ} (shift : Fin n → Fin passes)
    (key : ℕ → ℕ) (hKey : ∀ i : Fin n, key i.val = (shift i).val)
    (job : Fin n → SelectorTileScheduledJob w) (fallback : SelectorTileScheduledJob w)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (tileRows tileCols : Fin passes → Fin groups → ℕ)
    (hRows : ∀ q g, 0 < tileRows q g) (hCols : ∀ q g, 0 < tileCols q g)
    (tiles : ∀ q : Fin passes, Fin (cntEq key q.val n) ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows (route q)) 1 (tileRows q) (tileCols q))
    (hCount : ∀ q (j : Fin (cntEq key q.val n)),
      let t := tiles q j
      let i := (selectorHighShiftBucketEquiv key n q.val j).val
      (job i).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows (route q) t.1) (tileRows q t.1) t.2.1.val *
          selectorTileLiveLength 1 (tileCols q t.1) t.2.2.val) :
    (Σ i : Fin n, Fin (job i).b.count) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) := by
  let jobs (q : Fin passes) (j : ℕ) :=
    if hj : j < cntEq key q.val n then job (selectorHighShiftBucketEquiv key n q.val ⟨j,hj⟩).val else fallback
  let tileIndex := selectorHighShiftTileIndexEquiv shift key hKey
  let localCover (q : Fin passes) :
      (Σ j : Fin (cntEq key q.val n), Fin (job (selectorHighShiftBucketEquiv key n q.val j).val).b.count) ≃
        (Σ z : Fin width, ↥(route q z)) :=
    (Equiv.sigmaCongrRight (fun j => finCongr (by dsimp only [jobs]; rw [dif_pos j.isLt]))).trans
      ((selectorOwnerRaggedSingleColumnCoverage (jobs q) (route q) (tileRows q) (tileCols q)
        (hRows q) (hCols q) (tiles q) (by
          intro j
          dsimp only [jobs]; rw [dif_pos j.isLt]
          exact hCount q j)).trans
        (ownerRouteIncidencePairEquiv (route q)))
  exact ((Equiv.sigmaCongrLeft (β := fun i => Fin (job i).b.count) tileIndex).symm.trans
    (Equiv.sigmaAssoc (fun (q : Fin passes) (j : Fin (cntEq key q.val n)) => Fin (job (tileIndex ⟨q,j⟩)).b.count))).trans (Equiv.sigmaCongrRight localCover)

theorem selectorHighGlobalRaggedRouteCover_shift
    {w n passes width groups : ℕ} (shift : Fin n → Fin passes)
    (key : ℕ → ℕ) (hKey : ∀ i : Fin n, key i.val = (shift i).val)
    (job : Fin n → SelectorTileScheduledJob w) (fallback : SelectorTileScheduledJob w)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (tileRows tileCols : Fin passes → Fin groups → ℕ)
    (hRows : ∀ q g, 0 < tileRows q g) (hCols : ∀ q g, 0 < tileCols q g)
    (tiles : ∀ q : Fin passes, Fin (cntEq key q.val n) ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows (route q)) 1 (tileRows q) (tileCols q))
    (hCount : ∀ q (j : Fin (cntEq key q.val n)),
      let t := tiles q j
      let i := (selectorHighShiftBucketEquiv key n q.val j).val
      (job i).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows (route q) t.1) (tileRows q t.1) t.2.1.val *
          selectorTileLiveLength 1 (tileCols q t.1) t.2.2.val)
    (row : Σ i : Fin n, Fin (job i).b.count) :
    (selectorHighGlobalRaggedRouteCover shift key hKey job fallback route tileRows tileCols
      hRows hCols tiles hCount row).fst.val = key row.fst.val := by
  let index := selectorHighShiftTileIndexEquiv shift key hKey
  change (index.symm row.fst).fst.val = key row.fst.val
  let i := index.symm row.fst
  change i.fst.val = key row.fst.val
  have hIndex : index ⟨i.fst,i.snd⟩ = row.fst := by
    show index i = row.fst
    exact index.apply_symm_apply row.fst
  rw [← hIndex]
  exact (selectorHighShiftBucketEquiv key n i.fst.val i.snd).property.symm

/-- Restrict a global row cover to one sorted shift slice. The global
cover records the shift of every routed incidence. -/
noncomputable def selectorHighSortedRouteCover
    {n passes width groups : ℕ}
    (shift : ℕ → ℕ) (count : Fin n → ℕ)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (cover : (Σ i : Fin n, Fin (count i)) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)))
    (hShift : ∀ row, (cover row).fst.val = shift row.fst.val) (q : Fin passes) :
    (Σ j : Fin (cntEq shift q.val n), Fin (count (selectorHighShiftBucketEquiv shift n q.val j).val)) ≃
      (Σ z : Fin width, ↥(route q z)) := by
  let e := selectorHighShiftBucketEquiv shift n q.val
  let rows := Equiv.sigmaCongrLeft (β := fun i => Fin (count i.val)) e
  let liftRow (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      Σ i : Fin n, Fin (count i) := ⟨(rows u).fst.val,(rows u).snd⟩
  have hq (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      (cover (liftRow u)).fst = q := Fin.ext ((hShift _).trans (rows u).fst.property)
  let f (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      Σ z : Fin width, ↥(route q z) :=
    cast (congrArg (fun q => Σ z : Fin width, ↥(route q z)) (hq u)) (cover (liftRow u)).snd
  have hPair (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      (⟨q,f u⟩ : Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) = cover (liftRow u) := by
    unfold f
    exact Sigma.ext (hq u).symm (cast_heq _ _)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hRows : liftRow a = liftRow b := cover.injective (by rw [← hPair a,← hPair b,hab])
    apply rows.injective
    apply Sigma.ext
    · exact Subtype.ext (congrArg Sigma.fst hRows)
    · exact (Sigma.ext_iff.mp hRows).2
  · intro z
    let r := cover.symm ⟨q,z⟩
    have hR : cover r = ⟨q,z⟩ := cover.apply_symm_apply _
    have hr : shift r.fst.val = q.val :=
      (hShift r).symm.trans (congrArg (fun p => p.fst.val) hR)
    let u := rows.symm ⟨⟨r.fst,hr⟩,r.snd⟩
    have hU : liftRow u = r := by
      unfold liftRow u
      rw [rows.apply_symm_apply]
    refine ⟨u,?_⟩
    have hz : (⟨q,f u⟩ : Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) = ⟨q,z⟩ :=
      (hPair u).trans (hU ▸ hR)
    exact eq_of_heq (Sigma.ext_iff.mp hz).2

/-- Resorting rows preserves the original incidence, including both
its slab address and its coefficient index. -/
theorem selectorHighSortedRouteCover_apply
    {n passes width groups : ℕ}
    (shift : ℕ → ℕ) (count : Fin n → ℕ)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (cover : (Σ i : Fin n, Fin (count i)) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)))
    (hShift : ∀ row, (cover row).fst.val = shift row.fst.val) (q : Fin passes)
    (j : Fin (cntEq shift q.val n)) (r : Fin (count (selectorHighShiftBucketEquiv shift n q.val j).val)) :
    (⟨q,selectorHighSortedRouteCover shift count route cover hShift q ⟨j,r⟩⟩ :
      Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) =
      cover ⟨(selectorHighShiftBucketEquiv shift n q.val j).val,r⟩ := by
  let row : Σ i : Fin n, Fin (count i) := ⟨(selectorHighShiftBucketEquiv shift n q.val j).val,r⟩
  have h : (cover row).fst = q :=
    Fin.ext ((hShift row).trans (selectorHighShiftBucketEquiv shift n q.val j).property)
  exact Sigma.ext h.symm (cast_heq _ _)

/-- The row IDs and selected products in the sorted schedule satisfy
the same routed readout contract as the original jobs. -/
theorem selectorHighSortedRouteCover_readout
    {w n passes width groups : ℕ} (shift : ℕ → ℕ) (job : Fin n → SelectorTileScheduledJob w)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (cover : (Σ i : Fin n, Fin (job i).b.count) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)))
    (hShift : ∀ row, (cover row).fst.val = shift row.fst.val)
    (coefficient : ∀ q z, ↥(route q z) → ℤ)
    (hRow : ∀ (i : Fin n) (r : Fin (job i).b.count),
      let p := cover ⟨i,r⟩
      (job i).request r.val = (p.snd.fst.val : ℤ) ∧
      ((job i).A*(job i).B) ((job i).rows r.val) ((job i).cols r.val) = coefficient p.fst p.snd.fst p.snd.snd)
    (q : Fin passes) (j : Fin (cntEq shift q.val n)) :
    let i := (selectorHighShiftBucketEquiv shift n q.val j).val
    ∀ r : Fin (job i).b.count,
      let p := selectorHighSortedRouteCover shift (fun i => (job i).b.count) route cover hShift q ⟨j,r⟩
      (job i).request r.val = (p.fst.val : ℤ) ∧
      ((job i).A*(job i).B) ((job i).rows r.val) ((job i).cols r.val) = coefficient q p.fst p.snd := by
  intro i r p
  have hPair := selectorHighSortedRouteCover_apply shift (fun i => (job i).b.count) route cover hShift q j r
  have h := hRow i r
  dsimp only at h
  rw [← hPair] at h
  exact h

/-- Separate the completed shifts from the current slice using the
original tile IDs, so the word bound counts each tile's mass once. -/
theorem selectorHighSortedTile_word
    {w n q : ℕ} (S : Setting w) (shift : ℕ → ℕ)
    (value mass : Fin n → ℤ) (initial current : BitVec w)
    (j : Fin (cntEq shift q n))
    (hMass : ∀ i, |value i| ≤ mass i)
    (hTotal : |initial.toInt|+∑ i, mass i ≤ S.lim.word)
    (hCurrent : current = initial+BitVec.ofInt w
      ((∑ i : Fin n with shift i.val < q, value i) +
        ∑ k ∈ Finset.range j.val,
          if hk : k < cntEq shift q n then value (selectorHighShiftBucketEquiv shift n q ⟨k,hk⟩).val else 0)) :
    |current.toInt|+mass (selectorHighShiftBucketEquiv shift n q j).val ≤ S.lim.word := by
  classical
  let e := selectorHighShiftBucketEquiv shift n q
  let previous : Finset (Fin n) := Finset.univ.filter fun i => shift i.val < q
  let here : Finset (Fin n) := Finset.univ.filter fun i => shift i.val = q
  let preValue := ∑ i ∈ previous, value i
  let preMass := ∑ i ∈ previous, mass i
  let hereMass := ∑ i ∈ here, mass i
  have hNonneg (i : Fin n) : 0 ≤ mass i := (abs_nonneg _).trans (hMass i)
  have hDisjoint : Disjoint previous here := by
    rw [Finset.disjoint_left]
    intro i hp hh
    have hp' := (Finset.mem_filter.mp hp).2
    have hh' := (Finset.mem_filter.mp hh).2
    omega
  have hSplit : preMass+hereMass ≤ ∑ i, mass i := by
    dsimp [preMass,hereMass]
    rw [← Finset.sum_union hDisjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hNonneg i)
  have hBefore : |initial.toInt+preValue| ≤ |initial.toInt|+preMass :=
    (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => hMass i))))
  have hBudget : |initial.toInt+preValue|+hereMass ≤ S.lim.word := by
    linarith only [hBefore,hSplit,hTotal]
  have hFit : |initial.toInt+preValue| ≤ S.lim.word :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hNonneg i))).trans hBudget
  let start := initial+BitVec.ofInt w preValue
  have hDecode : start.toInt = initial.toInt+preValue := by
    rw [show start = BitVec.ofInt w (initial.toInt+preValue) by
      unfold start
      rw [BitVec.ofInt_add,BitVec.ofInt_toInt]]
    exact ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hFit)
  let tileValue (k : ℕ) := if hk : k < cntEq shift q n then value (e ⟨k,hk⟩).val else 0
  let tileMass (k : ℕ) := if hk : k < cntEq shift q n then mass (e ⟨k,hk⟩).val else 0
  have hHere : (∑ k ∈ Finset.range (cntEq shift q n), tileMass k) = hereMass := by
    calc
      _ = ∑ k : Fin (cntEq shift q n), mass (e k).val := by rw [Finset.sum_fin_eq_sum_range]
      _ = ∑ i : {i : Fin n // shift i.val = q}, mass i.val := e.sum_comp (fun i => mass i.val)
      _ = _ := (Finset.sum_subtype here (by simp [here]) mass).symm
  have hLocal : current = start+BitVec.ofInt w (∑ k ∈ Finset.range j.val, tileValue k) := by
    rw [hCurrent,BitVec.ofInt_add,← BitVec.add_assoc]
  have hResult := selectorHighPackedPrefix_word (S := S) j.isLt start current tileValue tileMass
    (fun k hk => by simpa only [tileValue,tileMass,dif_pos hk] using hMass (e ⟨k,hk⟩).val)
    (by rw [hDecode,hHere]; exact hBudget) hLocal
  simpa only [tileMass,dif_pos j.isLt] using hResult

theorem selectorHighShiftBuckets_clock (shift : ℕ → ℕ) (n passes : ℕ)
    (charge : Fin n → ℕ) (hShift : ∀ i < n, shift i < passes) :
    (∑ q ∈ Finset.range passes, (6 + ∑ j : Fin (cntEq shift q n),
      (15+charge (selectorHighShiftBucketEquiv shift n q j).val))) =
      6*passes+15*n+∑ i, charge i := by
  rw [Finset.sum_add_distrib]
  have h := selectorHighShiftBuckets_sum shift n passes (fun i => 15+charge i) hShift
  rw [h,Finset.sum_add_distrib]
  simp [Nat.mul_comm, Nat.add_assoc]

end

open ThreeSumApsp in
/-- Discharge one shift consumer using the verified sorted ID slice.
Only the individual tile call needs to supply a contribution. -/
theorem oracleLightHighNativeSortedSlice_initialized
    {lim : Limits} {P : Program} {d t pTile n q dst hi width : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {body : Stmt}
    (shift : ℕ → ℕ) (cost : Fin n → ℕ) (value : Fin n → ℕ → ℤ)
    (keep : ℕ → Prop) (Ready : (ℕ → ℤ) → Set ℤ → Prop)
    (hTile : P[pTile]? = some body)
    (hIDs : ∀ i < n, μ (dst+sortPos shift n i) = (i : ℤ))
    (hIDsLive : OracleWalshInitializedRange live dst n)
    (hSlab : OracleWalshInitializedRange live hi width) (hReady : Ready μ live)
    (hRun : Exec lim P d (oracleLightHighNativeTileSliceBody pTile)
      ⟨frame [dst+cntLt shift q n,cntEq shift q n,hi],μ⟩ out t)
    (hStep : ∀ (i : Fin n), shift i.val = q → ∀ mem after work r,
      Ready mem r → OracleWalshInitializedRange r hi width →
      Exec lim P (d+1) body ⟨frame [i.val,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body ⟨frame [i.val,hi],mem⟩ after work r next ∧
        Ready after.mem next ∧ (∀ z < width, after.mem (hi+z) = mem (hi+z)+value i z) ∧
        (∀ z, keep z ∨ (dst ≤ z ∧ z < dst+n) → after.mem z = mem z) ∧ work ≤ cost i) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeTileSliceBody pTile)
      ⟨frame [dst+cntLt shift q n,cntEq shift q n,hi],μ⟩ out t live ready ∧
      Ready out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+
        ∑ j : Fin (cntEq shift q n), value (selectorHighShiftBucketEquiv shift n q j).val z) ∧
      (∀ z, keep z ∨ (dst ≤ z ∧ z < dst+n) → out.mem z = μ z) ∧
      t ≤ 6+∑ j : Fin (cntEq shift q n), (15+cost (selectorHighShiftBucketEquiv shift n q j).val) := by
  let e := selectorHighShiftBucketEquiv shift n q
  let base := dst+cntLt shift q n
  let len := cntEq shift q n
  let tile (j : ℕ) := if hj : j < len then (e ⟨j,hj⟩).val.val else 0
  let delta (j z : ℕ) := if hj : j < len then value (e ⟨j,hj⟩).val z else 0
  let fuel (j : ℕ) := if hj : j < len then cost (e ⟨j,hj⟩).val else 0
  let Keep (z : ℕ) := keep z ∨ (dst ≤ z ∧ z < dst+n)
  have hEnd : cntLt shift q n+len ≤ n := by
    rw [← cntLt_succ_left]
    exact cntLt_le shift _ _
  have hInitIDs : ∀ j < len, μ (base+j) = (tile j : ℤ) := by
    intro j hj
    simpa only [tile,dif_pos hj,base] using selectorHighShiftBucketEquiv_read hIDs ⟨j,hj⟩
  have hLocalLive : OracleWalshInitializedRange live base len := by
    intro j hj hLt
    have hIndex : (cntLt shift q n : ℤ)+j < n := by omega
    simpa only [base,Nat.cast_add,add_assoc] using
      hIDsLive ((cntLt shift q n : ℤ)+j) (by omega) hIndex
  have step : ∀ j < len, ∀ mem after work r, Ready mem r →
      OracleWalshInitializedRange r hi width →
      Exec lim P (d+1) body ⟨frame [tile j,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body ⟨frame [tile j,hi],mem⟩ after work r next ∧
        Ready after.mem next ∧ (∀ z < width, after.mem (hi+z) = mem (hi+z)+delta j z) ∧
        (∀ z, Keep z → after.mem z = mem z) ∧ work ≤ fuel j := by
    intro j hj mem after work r hReady hSlab hExec
    let i := e ⟨j,hj⟩
    simpa only [tile,delta,fuel,dif_pos hj] using
      hStep i.val i.property mem after work r hReady hSlab (by simpa only [tile,dif_pos hj] using hExec)
  obtain ⟨ready,hTrace,hFinal,hSpan,hDelta,hKeep⟩ :=
    oracleLightHighNativeTileSlice_initialized tile delta Keep (fun _ => Ready)
      hTile hReady hSlab hInitIDs hLocalLive hRun (by
        intro j hj mem after work r hReady hSpan hExec
        obtain ⟨next,hTrace,hNext,hDelta,hKeep,_⟩ := step j hj mem after work r hReady hSpan hExec
        refine ⟨next,hTrace,hNext,hDelta,?_⟩
        intro z hz
        rcases hz with hz | hz
        · exact hKeep z hz
        · exact hKeep z (Or.inr (by dsimp [base] at hz; omega)))
  let Inv (_ : ℕ) (mem : ℕ → ℤ) := ∃ r, Ready mem r ∧
    OracleWalshInitializedRange r hi width ∧ (∀ j < len, mem (base+j) = (tile j : ℤ))
  have hTime := oracleLightHighNativeTileSlice_time tile Inv fuel hTile
    (show Inv 0 μ from ⟨live,hReady,hSlab,hInitIDs⟩)
    (fun j hj _ h => h.choose_spec.2.2 j hj) hRun (by
      rintro j hj mem after work ⟨r,hReady,hSpan,hIDs⟩ hExec
      obtain ⟨next,hTrace,hNext,_,hKeep,hCost⟩ := step j hj mem after work r hReady hSpan hExec
      refine ⟨hCost,next,hNext,hSpan.mono hTrace.keeps,?_⟩
      intro i hi
      rw [hKeep _ (Or.inr (by dsimp [base]; omega)),hIDs i hi])
  refine ⟨ready,hTrace,hFinal,hSpan,?_,hKeep,?_⟩
  · intro z hz
    rw [hDelta z hz]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
  · refine hTime.trans_eq ?_
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun j hj => by simp [fuel,len,Finset.mem_range.mp hj,e]

/-- Group tile IDs, publish the resulting slices, and consume them in ordinal order. -/
def oracleLightHighNativeBucketsAndSweepBody (pSchedule pSweep : ℕ) : Stmt :=
  .call pSchedule [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .call pSweep [v 6,v 4,v 7] 0

open ThreeSumApsp in
theorem oracleLightHighNativeBucketsAndSweep_initialized
    {lim : Limits} {P : Program} {d t pSchedule pBuckets pSort pDescriptors pSweep pPass pTiles
      n src dst key passes ptr ctx hi width protect : ℕ}
    {μ : ℕ → ℤ} {live : Set ℤ} {out : State} {body : Stmt}
    (shift cost : ℕ → ℕ) (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hSchedule : P[pSchedule]? = some (oracleLightHighShiftBucketsBody pBuckets pDescriptors))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hDescriptors : P[pDescriptors]? = some (oracleLightHighShiftCSRDescriptorsBody 1))
    (hSweep : P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass))
    (hPass : P[pPass]? = some (oracleLightHighNativeShiftRecordBody pTiles))
    (hTiles : P[pTiles]? = some body)
    (hKeys : ∀ i < n, μ (key+i) = (shift i : ℤ))
    (hShift : ∀ i < n, shift i < passes)
    (hSrc : src+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hKey : key+n ≤ lim.space) (hPtr : ptr+(passes+1) ≤ lim.space)
    (hCtx : ctx+2*passes ≤ lim.space)
    (hSD : Apart src n dst n) (hSK : Apart src n key n) (hSP : Apart src n ptr (passes+1))
    (hDK : Apart dst n key n) (hDP : Apart dst n ptr (passes+1))
    (hKP : Apart key n ptr (passes+1))
    (hPC : Apart ptr (passes+1) ctx (2*passes)) (hDC : Apart dst n ctx (2*passes))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hProtect : protect ≤ src ∧ protect ≤ dst ∧ protect ≤ ptr ∧ protect ≤ ctx)
    (hSlab : hi+width ≤ protect) (hKeep : ∀ z, keep z → z < protect)
    (hKeyLive : OracleWalshInitializedRange live key n)
    (hSlabLive : OracleWalshInitializedRange live hi width)
    (hFirst : ∀ mem r, live ⊆ r → Kept μ mem protect → Ready 0 mem r)
    (hRun : Exec lim P d (oracleLightHighNativeBucketsAndSweepBody pSchedule pSweep)
      ⟨frame [n,src,dst,key,passes,ptr,ctx,hi],μ⟩ out t)
    (hConsume : ∀ j < passes, ∀ mem after work r,
      Ready j mem r → OracleWalshInitializedRange r hi width →
      OracleWalshInitializedRange r dst n →
      (∀ i < n, mem (dst+sortPos shift n i) = (i : ℤ)) →
      Exec lim P (d+3) body ⟨frame [dst+cntLt shift j n,cntEq shift j n,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+3) body
        ⟨frame [dst+cntLt shift j n,cntEq shift j n,hi],mem⟩ after work r next ∧
        Ready (j+1) after.mem next ∧ (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z ∨ ¬ Outside ctx (2*passes) z ∨ ¬ Outside dst n z → after.mem z = mem z) ∧
        work ≤ cost j) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (oracleLightHighNativeBucketsAndSweepBody pSchedule pSweep)
      ⟨frame [n,src,dst,key,passes,ptr,ctx,hi],μ⟩ out t live ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+(∑ j ∈ Finset.range passes, value j z)) ∧
      (∀ z, keep z → out.mem z = μ z) ∧
      t ≤ 13*n+countSortTime n passes+64*passes+80+∑ j ∈ Finset.range passes, (28+cost j) := by
  unfold oracleLightHighNativeBucketsAndSweepBody at hRun ⊢
  cases hRun with | seq schedule sweep =>
  cases schedule with | @call _ _ mid _ _ _ _ scheduleTime hArgs hCode hDepth' hScheduleExec =>
  rw [hSchedule,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨scheduled,hTrack,hIDs,hPlaced,hRecords,hFrame,hScheduleCost⟩ :=
    oracleLightHighShiftBuckets_initialized shift hBuckets hSort hDescriptors hKeys hShift
      hSrc hDst hKey hPtr hCtx hSD hSK hSP hDK hDP hKP hPC hDC hSpace hTwo
      (by omega : (d+1)+1 < lim.depth) hProtect hKeyLive hScheduleExec
  cases sweep with | @call _ _ last _ _ _ _ sweepTime hArgs' hCode hCallDepth hSweepExec =>
  rw [hSweep,Option.some.injEq] at hCode
  cases hCode
  have hSweepRun : Exec lim P (d+1) (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],mid.mem⟩ last sweepTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hSweepExec
  let Inv (j : ℕ) (mem : ℕ → ℤ) (r : Set ℤ) := Ready j mem r ∧
    OracleWalshInitializedRange r dst n ∧
    (∀ i < n, mem (dst+sortPos shift n i) = (i : ℤ)) ∧
    (∀ q < passes, mem (ctx+2*q) = ((dst+cntLt shift q n : ℕ) : ℤ) ∧
      mem (ctx+2*q+1) = (cntEq shift q n : ℤ) ∧ OracleWalshInitializedRange r (ctx+2*q) 2)
  have hInitial : Inv 0 mid.mem scheduled := ⟨hFirst _ _ hTrack.keeps hFrame,hIDs,hPlaced,hRecords⟩
  obtain ⟨ready,hSweepTrace,hFinal,hSpan,hDelta,hPreserve,hSweepCost⟩ :=
    oracleLightHighNativeRecordSweep_initialized (fun j => dst+cntLt shift j n)
      (fun j => cntEq shift j n) cost value keep Inv hPass hTiles hInitial
      (hSlabLive.mono hTrack.keeps) hSweepRun (fun j hj _ _ h => h.2.2.2 j hj) (by
        intro j hj mem after work r hInv hSpan hExec
        obtain ⟨next,hTrace,hNext,hDelta,hKeep',hCost⟩ :=
          hConsume j hj mem after work r hInv.1 hSpan hInv.2.1 hInv.2.2.1 hExec
        refine ⟨next,hTrace,⟨hNext,hInv.2.1.mono hTrace.keeps,?_,?_⟩,hDelta,
          fun z hz => hKeep' z (Or.inl hz),hCost⟩
        · intro i hi
          have hPos := sortPos_lt shift hi
          rw [hKeep' _ (Or.inr (Or.inr (by unfold Outside; omega))),hInv.2.2.1 i hi]
        · intro q hq
          obtain ⟨hBase,hCount,hLive⟩ := hInv.2.2.2 q hq
          refine ⟨?_,?_,hLive.mono hTrace.keeps⟩
          · rw [hKeep' _ (Or.inr (Or.inl (by unfold Outside; omega))),hBase]
          · rw [hKeep' _ (Or.inr (Or.inl (by unfold Outside; omega))),hCount])
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads])
    hSchedule hDepth' hTrack) (.call (σ' := last) hArgs' (by simp [OracleNativeExpressionReads])
      hSweep hCallDepth (by simpa [frame,Expr.val,Function.update_of_ne] using hSweepTrace)),
    hFinal.1,hSpan,?_,?_,?_⟩
  · intro z hz
    rw [hDelta z hz,hFrame _ (by omega)]
  · intro z hz
    exact (hPreserve z hz).trans (hFrame z (hKeep z hz))
  · change (9+scheduleTime)+(5+sweepTime) ≤ _
    omega

/-- Publish the shift descriptors and sweep the already initialized slab. -/
def oracleLightHighNativePublishAndSweepBody (pPublish pSweep : ℕ) : Stmt :=
  .call pPublish [v 0,v 1,v 2] 4 ;;
  .call pSweep [v 2,v 1,v 3] 0

theorem oracleLightHighNativePublishAndSweep_initialized
    {lim : Limits} {P : Program} {d t pPublish pSweep pPass pTiles
      argc baseField countField src passes ctx hi width : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {out : State} {body : Stmt}
    (base count cost : ℕ → ℕ) (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hPublish : P[pPublish]? = some (selectorHighCleanupBoundsBody argc baseField countField))
    (hSweep : P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass))
    (hPass : P[pPass]? = some (oracleLightHighNativeShiftRecordBody pTiles))
    (hTiles : P[pTiles]? = some body)
    (hBaseField : baseField < argc) (hCountField : countField < argc)
    (hArgc : (argc : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+argc*passes ≤ lim.space) (hCtx : ctx+2*passes ≤ lim.space)
    (hApart : Apart src (argc*passes) ctx (2*passes))
    (hSlabApart : Apart hi width ctx (2*passes))
    (hKeep : ∀ z, keep z → Outside ctx (2*passes) z)
    (hValues : ∀ j < passes, base j ≤ lim.space ∧ count j ≤ lim.space)
    (hData : ∀ j < passes,
      μ (src+argc*j+baseField) = (base j : ℤ) ∧ μ (src+argc*j+countField) = (count j : ℤ))
    (hSrcLive : OracleWalshInitializedRange r src ((argc*passes : ℕ) : ℤ))
    (hSlabLive : OracleWalshInitializedRange r hi width)
    (hFirst : ∀ mem live, r ⊆ live → SameOutside μ mem ctx (2*passes) → Ready 0 mem live)
    (hRun : Exec lim P d (oracleLightHighNativePublishAndSweepBody pPublish pSweep)
      ⟨frame [src,passes,ctx,hi],μ⟩ out t)
    (hConsume : ∀ j < passes, ∀ mem after work live,
      Ready j mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+3) body ⟨frame [base j,count j,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+3) body
        ⟨frame [base j,count j,hi],mem⟩ after work live next ∧ Ready (j+1) after.mem next ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z ∨ ¬ Outside ctx (2*passes) z → after.mem z = mem z) ∧ work ≤ cost j) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (oracleLightHighNativePublishAndSweepBody pPublish pSweep)
      ⟨frame [src,passes,ctx,hi],μ⟩ out t r ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ z < width, out.mem (hi+z) = μ (hi+z)+(∑ j ∈ Finset.range passes, value j z)) ∧
      (∀ z, keep z → out.mem z = μ z) ∧
      t ≤ 26+∑ j ∈ Finset.range passes, (88+cost j) := by
  unfold oracleLightHighNativePublishAndSweepBody at hRun ⊢
  cases hRun with | seq publish sweep =>
  cases publish with | @call _ _ mid _ _ _ _ pubTime hArgs hCode hDepth hPubExec =>
  rw [hPublish,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨published,pubCost,live,hPub,hPubCost,hFrame,hRecords⟩ :=
    oracleLightHighNativeShiftRecords_publish (μ := μ) (d := d+1) base count hPublish
      hBaseField hCountField hArgc hTwo hSpace hSrc hCtx hApart hValues hData hSrcLive
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hPubExec hPub.exec
  cases sweep with | @call _ _ last _ _ _ _ sweepTime hArgs' hCode hDepth' hSweepExec =>
  rw [hSweep,Option.some.injEq] at hCode
  cases hCode
  have hSweepRun : Exec lim P (d+1) (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],mid.mem⟩ last sweepTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hSweepExec
  let Records (mem : ℕ → ℤ) (ready : Set ℤ) := ∀ j < passes,
    mem (ctx+2*j) = (base j : ℤ) ∧ mem (ctx+2*j+1) = (count j : ℤ) ∧
      OracleWalshInitializedRange ready (ctx+2*j) 2
  let Inv j mem ready := Ready j mem ready ∧ Records mem ready
  have hInit : Inv 0 mid.mem live := ⟨hFirst _ _ hPub.keeps hFrame,hRecords⟩
  obtain ⟨ready,hTrace,hFinal,hSpan,hDelta,hPreserve,hSweepCost⟩ :=
    oracleLightHighNativeRecordSweep_initialized base count cost value keep Inv hPass hTiles
      hInit (hSlabLive.mono hPub.keeps) hSweepRun
      (fun j hj mem live h => h.2 j hj)
      (by
        intro j hj mem after work live hInv hSpan hExec
        obtain ⟨next,hTrack,hNext,hDelta,hKeep',hCost⟩ :=
          hConsume j hj mem after work live hInv.1 hSpan hExec
        refine ⟨next,hTrack,⟨hNext,?_⟩,hDelta,fun z hz => hKeep' z (Or.inl hz),hCost⟩
        intro q hq
        obtain ⟨hBase,hCount,hLive⟩ := hInv.2 q hq
        refine ⟨?_,?_,hLive.mono hTrack.keeps⟩
        · rw [hKeep' _ (Or.inr (by unfold Outside; omega)),hBase]
        · rw [hKeep' _ (Or.inr (by unfold Outside; omega)),hCount])
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hPublish hDepth hPub)
    (.call (σ' := last) hArgs' (by simp [OracleNativeExpressionReads]) hSweep hDepth'
      (by simpa [frame,Expr.val,Function.update_of_ne] using hTrace)),
    hFinal.1,hSpan,?_,?_,?_⟩
  · intro z hz
    have hOutside : Outside ctx (2*passes) (hi+z) := by
      unfold Apart at hSlabApart
      unfold Outside
      omega
    rw [hDelta z hz,hFrame _ hOutside]
  · intro z hz
    exact (hPreserve z hz).trans (hFrame z (hKeep z hz))
  · rw [show (∑ j ∈ Finset.range passes, (88+cost j)) =
        60*passes+∑ j ∈ Finset.range passes, (28+cost j) by
          simp only [show 88 = 60+28 by decide,Nat.add_assoc,Finset.sum_add_distrib,
            Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
          omega]
    change (5+pubTime)+(5+sweepTime) ≤ _
    omega

/-- Materialize the bounds table while retaining the six arguments of the
following companion-record sweep. -/
def selectorHighCleanupBoundsThenFrameBody (pBounds : ℕ) : Stmt :=
  .call pBounds [v 6,v 1,v 5] 7 ;; .set 6 (k 0) ;; .set 7 (k 0)

theorem selectorHighCleanupBounds_compiled
    {w : ℕ} (S : Setting w)
    {d stack pos nextPos pBounds argc cutField stopField ctx total bounds base rows desc hi : ℕ}
    {μ : ℕ → ℤ} {m : ℤ → BitVec w} {live ready : Set ℤ} {allowed : ℕ → Bool} {nextCmd : Stmt}
    (cut stop : ℕ → ℕ)
    (hBoundsCode : S.P[pBounds]? = some (selectorHighCleanupBoundsBody argc cutField stopField))
    (hStart : Start S d (selectorHighCleanupBoundsThenFrameBody pBounds)
      ⟨frame [base,total,rows,desc,hi,bounds,ctx],μ⟩ pos stack m)
    (hCutField : cutField < argc) (hStopField : stopField < argc)
    (hArgc : (argc : ℤ) ≤ S.lim.word) (hTwo : 2 ≤ S.lim.word)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d < S.lim.depth)
    (hContext : ctx+argc*total ≤ S.lim.space) (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart ctx (argc*total) bounds (2*total))
    (hValues : ∀ j < total, cut j ≤ S.lim.space ∧ stop j ≤ S.lim.space)
    (hData : ∀ j < total,
      μ (ctx+argc*j+cutField) = (cut j : ℤ) ∧ μ (ctx+argc*j+stopField) = (stop j : ℤ))
    (hLive : OracleWalshInitializedRange live ctx ((argc*total : ℕ) : ℤ))
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready) (hReady : live ⊆ ready)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighCleanupBoundsThenFrameBody pBounds) = true)
    (hNextCode : CodeAt S.code nextPos (compileStmt S.toCodeLayout nextCmd nextPos))
    (hBelow : nextPos+nextCmd.size S.F ≤ S.disp) (hWidth : nextCmd.width ≤ S.F) :
    ∃ (next : ℤ → BitVec w) (heap : ℕ → ℤ) (n : ℕ) (final : Set ℤ),
      n ≤ stepsPerStep S.disp*(60*total+19) ∧
      Steps S.code n ⟨pos,m⟩ ⟨pos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F,next⟩ ∧
      Start S d nextCmd ⟨frame [base,total,rows,desc,hi,bounds],heap⟩ nextPos stack next ∧
      ready ⊆ final ∧ OracleWalshInitializedRange final bounds ((2*total : ℕ) : ℤ) ∧
      (∀ j < total, heap (bounds+2*j) = (cut j : ℤ) ∧ heap (bounds+2*j+1) = (stop j : ℤ)) ∧
      (∀ a : ℕ, Outside bounds (2*total) a → next (a : ℤ) = m (a : ℤ)) := by
  obtain ⟨body,hCode,out,t,hExec,hTime,hKeep,hBoundsData⟩ :=
    selectorHighCleanupBounds_meets (μ := μ) cut stop hBoundsCode hCutField hStopField
      hArgc hTwo hSpace hContext hBounds hApart hValues hData
  rw [hBoundsCode,Option.some.injEq] at hCode
  subst body
  obtain ⟨tracked,hTrace,hWritten⟩ :=
    selectorHighCleanupBounds_initialized hCutField hStopField hLive hExec
  let σ : State := ⟨frame [base,total,rows,desc,hi,bounds,ctx],μ⟩
  let mid : State := ⟨Function.update σ.loc 7 (out.loc 0),out.mem⟩
  let removedCtx : State := {mid with loc := Function.update mid.loc 6 0}
  let done : State := {removedCtx with loc := Function.update removedCtx.loc 7 0}
  have hCall : OracleNativeInitializedExec S.lim S.P d (.call pBounds [v 6,v 1,v 5] 7)
      σ mid (5+t) live tracked := by
    refine .call (σ' := out) ?_ (by simp [OracleNativeExpressionReads]) hBoundsCode hDepth ?_
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [σ,Expr.Safe,Expr.val,frame,abs_le] <;> omega
    · simpa [σ,Expr.val,frame] using hTrace
  have hSafe (state : State) : Expr.Safe S.lim state (k 0) := by simp [Expr.Safe]; omega
  have hWhole : OracleNativeInitializedExec S.lim S.P d (selectorHighCleanupBoundsThenFrameBody pBounds)
      σ done ((5+t)+4) live tracked :=
    .seq hCall (.seq (.set (hSafe _) trivial) (.set (hSafe _) trivial))
  have hDone : done = ⟨frame [base,total,rows,desc,hi,bounds],out.mem⟩ := by
    change State.mk (Function.update (Function.update (Function.update σ.loc 7 (out.loc 0)) 6 0) 7 0)
      out.mem = _
    congr 1
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl
  obtain ⟨next,n,final,F,_,hRetained,hEmbed⟩ :=
    oracleCompilerTracked_sim S hWhole hProc hCalls pos stack m ready hStart hFrame hZero hNeg hReady
  have hRun := F.run
  have hRel := F.rel
  have hBound := hWhole.exec.bounded hStart.bounded
  rw [hDone] at hRel hBound
  refine ⟨next,out.mem,n,final,F.le.trans (Nat.mul_le_mul_left _ (by omega)),hRun,
    ⟨⟨hRel,hStart.low,hStart.high⟩,hNextCode,hBelow,hWidth,hBound,hStart.room⟩,
    hRetained,hWritten.mono hEmbed,hBoundsData,?_⟩
  intro a ha
  by_cases hFit : a < S.lim.space
  · rw [hRel.mem a hFit,hKeep a ha,hStart.rel.mem a hFit]
  · exact selectorHighCallback_preservesArena hStart.low F a (by omega)

/-- Prepare the companion records and execute the cleaned high sweep in a single compiled run. -/
theorem selectorHighCompiledPrepareAndDispatchCleanedTiles
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi width groups base total tail prepPos prepEntry pWrite pArgs pTail records bounds baseCell countCell rows desc : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (jobs : ℕ → SelectorTileScheduledJob w) (stop : ℕ → ℕ)
    (hPrepStart : Start S d (selectorHighPackedCleanedArgsSweepEntryBody pWrite)
      ⟨frame [base,total,rows,desc,hi,bounds],μ⟩ prepPos stack initial)
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hWriteArgs : S.P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hWriteTail : S.P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedCleanedArgsSweepEntryBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F+5)
    (hRecords : records+14*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hSlabOutside : Apart hi width records (14*total))
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCleanedCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCleanedCompanionOutside records total countCell)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hBoundsLive : OracleWalshInitializedRange live bounds ((2*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hBoundsData : ∀ j < total, μ (bounds+2*j) = ((jobs j).p.start : ℤ) ∧
      μ (bounds+2*j+1) = (stop j : ℤ))
    (hStopFit : ∀ j < total, stop j ≤ S.lim.space)
    (globalRoute : Fin width → Finset (Fin groups))
    (coefficient : ∀ z, ↥(globalRoute z) → ℤ)
    (cover : (Σ j : Fin total, Fin (jobs j.val).b.count) ≃ (Σ z : Fin width, ↥(globalRoute z)))
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a)
    (hPool : 7 ≤ S.disp) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hLayout : ∀ j < total, SelectorHighPackedCleanedPlacement S (jobs j) rows desc
      (records+14*j) hi width (stop j) (keep j) (keep (j+1)))
    (hCleanupCaller : ∀ j < total,
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((base : ℤ)+11*j+10)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+6 : ℤ)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+7 : ℤ)))
    (hCleanupKeep : ∀ j < total, keep j (base+11*j+10) ∧
      keep j (records+14*j+6) ∧ keep j (records+14*j+7))
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCleanedCompanionOutside records total z.toNat)
    (hRoute : ∀ j : Fin total, ∀ k : Fin (jobs j.val).b.count,
      let owner := cover ⟨j,k⟩
      (jobs j.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j.val).A*(jobs j.val).B) ((jobs j.val).rows k.val) ((jobs j.val).cols k.val) =
        coefficient owner.1 owner.2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(globalRoute z), |coefficient z g| ≤ S.lim.word) :
    let kernel := selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighCleanedStagedTileFuel S (jobs j) (stop j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(170*total+12)
    ∃ out slack, slack ≤ budget+prepBudget ∧
      EndStatement.exec S.code (tail+2+budget+5+prepBudget) prepPos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(globalRoute z), coefficient z g)) ∧
      (∀ a, keep total a → SelectorHighCleanedCompanionOutside records total a →
        out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  intro kernel code hCode hBelow requests coreFuel budget prepBudget
  let ids j := (jobs j).ids.toNat
  let products j := (jobs j).b.results.toNat
  have hFieldsFit (j : ℕ) (hj : j < total) :
      ids j ≤ S.lim.space ∧ products j ≤ S.lim.space ∧ requests j ≤ S.lim.space := by
    have ha := (hLayout j hj).idsFit
    have hb := (hLayout j hj).productsFit
    dsimp [ids,products,requests]
    omega
  have hFields (j : ℕ) (hj : j < total) : let row := base+11*j
      μ (row+10) = ((records+14*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧
      μ (row+6) = (requests j : ℤ) := by
    let row := base+11*j
    have hRowCast : (row : ℤ) = base+11*(j : ℤ) := by simp [row,Nat.cast_add,Nat.cast_mul]
    have hRead (i : ℕ) (hi' : i < 11) (v : ℤ)
        (h : initial ((row+i : ℕ) : ℤ) = BitVec.ofInt w v) (hv : |v| ≤ S.lim.word) :
        μ (row+i) = v := by
      have hFit : row+i < S.lim.space := by dsimp [row]; omega
      have hEq := congrArg BitVec.toInt ((hPrepStart.rel.mem _ hFit).symm.trans h)
      rwa [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hPrepStart.bounded.2 _)),
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hv)] at hEq
    have hID : ((ids j : ℕ) : ℤ) = (jobs j).ids :=
      Int.toNat_of_nonneg (by have := (jobs j).idsLower; omega)
    have hResult : ((products j : ℕ) : ℤ) = (jobs j).b.results :=
      Int.toNat_of_nonneg (by have := (hLayout j hj).resultsLower; omega)
    have hRecord : ((records+14*j : ℕ) : ℤ) = (jobs j).scatter.desc+6 :=
      (hLayout j hj).recordAddress.symm
    have hData (i : Fin 11) :
        initial ((row+i.val : ℕ) : ℤ) =
          BitVec.ofInt w ((jobs j).rowWords[i.val]'(by simpa [SelectorTileScheduledJob.rowWords] using i.isLt)) := by
      have hd := (hInput j hj).descriptor ⟨i.val,by simp [SelectorTileScheduledJob.rowWords]⟩
      rw [Nat.cast_add,hRowCast]
      convert hd using 1
      rw [List.get_eq_getElem]
      try rfl
    obtain ⟨hIDFit,hResultFit,hCountFit⟩ := hFieldsFit j hj
    refine ⟨hRead 10 (by decide) _ ?_ ?_,hRead 1 (by decide) _ ?_ ?_,
      hRead 5 (by decide) _ ?_ ?_,hRead 6 (by decide) _ ?_ ?_⟩
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hRecord] using hData 10
    · rw [abs_of_nonneg (by positivity)]
      omega
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hID] using hData 1
    · rw [abs_of_nonneg (by positivity)]
      omega
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hResult] using hData 5
    · rw [abs_of_nonneg (by positivity)]
      omega
    · exact hData 6
    · rw [abs_of_nonneg (by positivity)]
      omega
  have hArenaFit (j : ℕ) (hj : j < total) : (jobs j).p.start ≤ stop j ∧ stop j ≤ S.lim.space :=
    ⟨(jobs j).p.start_le_endAddress.trans (hLayout j hj).arenaEnd,hStopFit j hj⟩
  obtain ⟨next,slack,state,final,hSlack,hPrep,hCursor,hFramed,hBound,hLoc,hRetained,
      hRecordLive,hData,hPreserve⟩ :=
    selectorHighPackedCleanedArgsSweep_enterDispatcher S (tail := tail+2+budget)
      ids products requests (fun j => (jobs j).p.start) stop hPrepEntry hWrite hWriteArgs hWriteTail
      (by omega) hSpace hRows hRecords hBounds hApart hBoundsApart hRowsFit hDescFit hHiFit
      hFieldsFit hArenaFit hFields hBoundsData hPrepStart hDescriptorLive hBoundsLive hFrame hZero hNeg
      hReady hProc hPrepCalls hInitCode hRecordBase hBaseCell hCountCell hBaseOutside hCountOutside
      hBaseValue hCountValue (by omega)
  let locals (i : Fin 7) := state.loc i.val
  have hFrameState : (⟨frame (List.ofFn locals),state.mem⟩ : State) = state := by
    have he : frame (List.ofFn locals) = state.loc := by
      funext i
      by_cases hi : i < 7
      · simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,
          dif_pos,Option.getD_some,locals]
      · simp [frame,List.getD_eq_getElem?_getD,hi,hLoc i (by omega)]
    cases state
    simp_all
  have hInitialFrame : ∃ locals : Fin 7 → ℤ, ∃ heap : ℕ → ℤ,
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack next ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim :=
    ⟨locals,state.mem,hFrameState ▸ hFramed,hFrameState ▸ hBound⟩
  have hPrepared (j : ℕ) (hj : j < total) : (jobs j).Prepared next (base+11*(j : ℤ)) :=
    (hInput j hj).transport (fun z hz => by
      obtain ⟨hZ,hK⟩ := hInputKeep j hj z hz
      simpa only [Int.toNat_of_nonneg hZ] using hPreserve z.toNat (hKeep j _ hK) (hInputOutside j hj z hz))
  have hCleanup (j : ℕ) (hj : j < total) :
      SelectorHighCleanupReady (jobs j) next (base+11*(j : ℤ)) (records+14*j) (jobs j).p.start (stop j) := by
    obtain ⟨hLinkCaller,hPtrCaller,hCountCaller⟩ := hCleanupCaller j hj
    obtain ⟨_,hCut,hEnd⟩ := hData j hj
    have hRowCast : ((base+11*j+10 : ℕ) : ℤ) = (base : ℤ)+11*(j : ℤ)+10 := by push_cast; rfl
    have hLink : next ((base+11*j+10 : ℕ) : ℤ) = BitVec.ofInt w (records+14*j) := by
      rw [hRowCast]
      have h := (hPrepared j hj).descriptor ⟨10,by simp [SelectorTileScheduledJob.rowWords]⟩
      simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,(hLayout j hj).recordAddress] using h
    refine ⟨by omega,by omega,?_,?_,?_,hLinkCaller,hPtrCaller,hCountCaller,?_,?_,?_⟩
    · apply S.fits.inRange
      rw [abs_of_nonneg (by positivity)]
      omega
    · apply S.fits.inRange
      rw [abs_of_nonneg (by positivity)]
      omega
    · apply S.fits.inRange
      rw [abs_of_nonneg (by positivity)]
      omega
    · simpa only [hRowCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hLink
    · simpa only [Nat.cast_add,Nat.cast_ofNat] using
        (hFramed.rel.mem (records+14*j+6) (by omega)).trans (congrArg (BitVec.ofInt w) hCut)
    · simpa only [Nat.cast_add,Nat.cast_ofNat] using
        (hFramed.rel.mem (records+14*j+7) (by omega)).trans (congrArg (BitVec.ofInt w) hEnd)
  have hArgs (j : ℕ) (hj : j < total) (k : Fin 6) :
      next ((records+14*j+k.val : ℕ) : ℤ) = BitVec.ofInt w
        ([rows,desc,ids j,products j,requests j,hi] : List ℤ)[k.val] := by
    rw [hFramed.rel.mem _ (by have := k.isLt; omega),(hData j hj).1 k]
  have hSlab (z : Fin width) : next ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ) := by
    apply hPreserve _ (by omega)
    intro j hj
    unfold Outside
    unfold Apart at hSlabOutside
    have := z.isLt
    omega
  obtain ⟨out,leftover,hLeft,hRun,hValues,hKeep',hCursor',hFinal⟩ :=
    selectorHighCompiledPackedCleanedTiles S (d := d) (tail := tail+slack) before after next
      jobs (fun _ => rows) (fun _ => desc) (fun j => records+14*j) stop globalRoute coefficient cover
      keep hKeep hKeepNext hPool hHi hBase hRows hSpace hw hTop hCursor hInitialFrame hLayout
      hCleanup hCleanupKeep hPrepared hInputKeep hArgs hRoute hProc hCalls hDescCode hEntry hProduce hPack
      hScatter hDepth hRoom hStageWidth hStageFit hWidth final (hFrame.mono hRetained)
      (hRetained hZero) (hRetained hNeg) (hRetained hMailbox) (hSlabLive.mono hRetained)
      (fun j hj => ⟨(fun k hk hk' => hRecordLive j hj k hk (by omega)),((hTileLive j hj).1).mono hRetained,
        ((hTileLive j hj).2).mono hRetained⟩)
      (fun z => by rw [hSlab z]; exact hTotalMass z) hCode hBelow
  have hBudget : slack+leftover ≤ budget+prepBudget := by
    rw [Nat.add_comm budget]
    exact Nat.add_le_add (show slack ≤ prepBudget from hSlack) (show leftover ≤ budget from hLeft)
  refine ⟨out,slack+leftover,hBudget,?_,?_,?_,hCursor',hFinal⟩
  · rw [← hBefore] at hPrep
    simpa only [prepBudget,kernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPrep.trans (by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRun)
  · intro z
    rw [hValues z,hSlab z]
  · intro a ha hOutside
    exact (hKeep' a ha).trans (hPreserve a (hKeep total a ha) hOutside)

/-- Read bounds from the visitor arguments, prepare the companion records,
and run the cleaned high dispatcher as one compiled execution. -/
theorem selectorHighCompiledBoundsPrepareAndDispatchCleanedTiles
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi width groups base total tail prepPos prepEntry pWrite pArgs pTail records bounds baseCell countCell rows desc copyPos pBounds argc cutField stopField ctx : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (jobs : ℕ → SelectorTileScheduledJob w) (stop : ℕ → ℕ)
    (hBoundsStart : Start S d (selectorHighCleanupBoundsThenFrameBody pBounds)
      ⟨frame [base,total,rows,desc,hi,bounds,ctx],μ⟩ copyPos stack initial)
    (hBoundsCode : S.P[pBounds]? = some (selectorHighCleanupBoundsBody argc cutField stopField))
    (hBoundsCalls : oracleCompilerCallsFit S.F allowed (selectorHighCleanupBoundsThenFrameBody pBounds) = true)
    (hPrepCode : CodeAt S.code prepPos
      (compileStmt S.toCodeLayout (selectorHighPackedCleanedArgsSweepEntryBody pWrite) prepPos))
    (hPrepBelow : prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F ≤ S.disp)
    (hPrepWidth : (selectorHighPackedCleanedArgsSweepEntryBody pWrite).width ≤ S.F)
    (hPrepPos : prepPos = copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F)
    (hCutField : cutField < argc) (hStopField : stopField < argc)
    (hArgc : (argc : ℤ) ≤ S.lim.word) (hTwo : 2 ≤ S.lim.word)
    (hContext : ctx+argc*total ≤ S.lim.space)
    (hContextApart : Apart ctx (argc*total) bounds (2*total))
    (hContextLive : OracleWalshInitializedRange live ctx ((argc*total : ℕ) : ℤ))
    (hContextData : ∀ j < total, μ (ctx+argc*j+cutField) = ((jobs j).p.start : ℤ) ∧
      μ (ctx+argc*j+stopField) = (stop j : ℤ))
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hWriteArgs : S.P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hWriteTail : S.P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedCleanedArgsSweepEntryBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F+5)
    (hRecords : records+14*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hSlabOutside : Apart hi width records (14*total))
    (hSlabBounds : Apart hi width bounds (2*total))
    (hBaseBounds : Outside bounds (2*total) baseCell)
    (hCountBounds : Outside bounds (2*total) countCell)
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCleanedCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCleanedCompanionOutside records total countCell)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hStopFit : ∀ j < total, stop j ≤ S.lim.space)
    (globalRoute : Fin width → Finset (Fin groups))
    (coefficient : ∀ z, ↥(globalRoute z) → ℤ)
    (cover : (Σ j : Fin total, Fin (jobs j.val).b.count) ≃ (Σ z : Fin width, ↥(globalRoute z)))
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a)
    (hPool : 7 ≤ S.disp) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hLayout : ∀ j < total, SelectorHighPackedCleanedPlacement S (jobs j) rows desc
      (records+14*j) hi width (stop j) (keep j) (keep (j+1)))
    (hCleanupCaller : ∀ j < total,
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((base : ℤ)+11*j+10)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+6 : ℤ)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+7 : ℤ)))
    (hCleanupKeep : ∀ j < total, keep j (base+11*j+10) ∧
      keep j (records+14*j+6) ∧ keep j (records+14*j+7))
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCleanedCompanionOutside records total z.toNat)
    (hInputBounds : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      Outside bounds (2*total) z.toNat)
    (hRoute : ∀ j : Fin total, ∀ k : Fin (jobs j.val).b.count,
      let owner := cover ⟨j,k⟩
      (jobs j.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j.val).A*(jobs j.val).B) ((jobs j.val).rows k.val) ((jobs j.val).cols k.val) =
        coefficient owner.1 owner.2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(globalRoute z), |coefficient z g| ≤ S.lim.word) :
    let kernel := selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighCleanedStagedTileFuel S (jobs j) (stop j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(170*total+12)
    let boundsBudget := stepsPerStep S.disp*(60*total+19)
    ∃ out slack, slack ≤ budget+prepBudget+boundsBudget ∧
      EndStatement.exec S.code (tail+2+budget+5+prepBudget+boundsBudget) copyPos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(globalRoute z), coefficient z g)) ∧
      (∀ a, keep total a → SelectorHighCleanedCompanionOutside records total a →
        Outside bounds (2*total) a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  intro kernel code hCode hBelow requests coreFuel budget prepBudget boundsBudget
  have hArena (j : ℕ) (hj : j < total) : (jobs j).p.start ≤ S.lim.space ∧ stop j ≤ S.lim.space :=
    ⟨((jobs j).p.start_le_endAddress.trans (hLayout j hj).arenaEnd).trans (hStopFit j hj),hStopFit j hj⟩
  obtain ⟨mid,heap,n,final,hCost,hCopy,hPrep,hRetained,hWritten,hData,hOutside⟩ :=
    selectorHighCleanupBounds_compiled S (fun j => (jobs j).p.start) stop hBoundsCode hBoundsStart
      hCutField hStopField hArgc hTwo hSpace (by omega) hContext hBounds hContextApart hArena
      hContextData hContextLive hFrame hZero hNeg hReady hProc hBoundsCalls hPrepCode hPrepBelow hPrepWidth
  have hPrepared (j : ℕ) (hj : j < total) : (jobs j).Prepared mid (base+11*(j : ℤ)) :=
    (hInput j hj).transport (fun z hz => by
      have hZ := (hInputKeep j hj z hz).1
      simpa only [Int.toNat_of_nonneg hZ] using hOutside z.toNat (hInputBounds j hj z hz))
  have hSlab (z : Fin width) : mid ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ) := by
    apply hOutside
    unfold Outside
    unfold Apart at hSlabBounds
    have := z.isLt
    omega
  obtain ⟨out,leftover,hLeft,hRun,hValues,hKeep',hCursor,hFinal⟩ :=
    selectorHighCompiledPrepareAndDispatchCleanedTiles S (tail := tail+(boundsBudget-n))
      before after mid jobs stop hPrep hPrepEntry hWrite hWriteArgs hWriteTail hPrepCalls hInitCode hBefore
      hRecords hRecordBase hBounds hApart hBoundsApart hSlabOutside hRowsFit hDescFit hHiFit hBaseCell
      hCountCell hBaseOutside hCountOutside ((hOutside _ hBaseBounds).trans hBaseValue)
      ((hOutside _ hCountBounds).trans hCountValue) (hDescriptorLive.mono (hReady.trans hRetained))
      hWritten Set.Subset.rfl hData hStopFit globalRoute coefficient cover keep hKeep hKeepNext hPool hHi
      hBase hRows hSpace hw hTop hLayout hCleanupCaller hCleanupKeep hPrepared hInputKeep hInputOutside
      hRoute hProc hCalls hDescCode hEntry hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth
      (hFrame.mono hRetained) (hRetained hZero) (hRetained hNeg) (hRetained hMailbox)
      (hSlabLive.mono hRetained)
      (fun j hj => ⟨((hTileLive j hj).1).mono hRetained,((hTileLive j hj).2).mono hRetained⟩)
      (fun z => by rw [hSlab z]; exact hTotalMass z) hCode hBelow
  have hCost' : n ≤ boundsBudget := hCost
  have hCopyExec := selectorHighSteps_continue hCopy (tail+(boundsBudget-n)+2+budget+5+prepBudget)
  have hFuel : tail+(boundsBudget-n)+2+budget+5+prepBudget+n =
      tail+2+budget+5+prepBudget+boundsBudget := by omega
  change EndStatement.exec S.code (tail+(boundsBudget-n)+2+budget+5+prepBudget+n) copyPos initial =
    EndStatement.exec S.code (tail+(boundsBudget-n)+2+budget+5+prepBudget)
      (copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F) mid at hCopyExec
  rw [hFuel,← hPrepPos] at hCopyExec
  refine ⟨out,boundsBudget-n+leftover,?_,?_,?_,?_,hCursor,hFinal⟩
  · have hLeft' : leftover ≤ budget+prepBudget := hLeft
    omega
  · exact hCopyExec.trans (by
      simpa only [budget,prepBudget,kernel,Nat.add_assoc] using hRun)
  · intro z
    rw [hValues z,hSlab z]
  · intro a ha hRecord hBoundsOutside
    exact (hKeep' a ha hRecord).trans (hOutside a hBoundsOutside)

/-- Every batch adds its integer contribution modulo the word modulus.
The combined signed value only needs to fit at the final readout. -/
theorem selectorHighScatter_accumulate {w passes : ℕ}
    (state : ℕ → ℤ → BitVec w) (charge : ℕ → ℤ → ℤ) (tracked : Set ℤ)
    (hStep : ∀ j < passes, ∀ z ∈ tracked,
      state (j+1) z = state j z + BitVec.ofInt w (charge j z))
    (z : ℤ) (hz : z ∈ tracked) :
    state passes z = state 0 z + BitVec.ofInt w (∑ j ∈ Finset.range passes, charge j z) := by
  have h (n : ℕ) (hn : n ≤ passes) :
      state n z = state 0 z + BitVec.ofInt w (∑ j ∈ Finset.range n, charge j z) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      change state 0 z = state 0 z + BitVec.ofNat w 0
      rw [BitVec.add_zero]
    | succ n ih =>
      rw [hStep n (by omega) z hz,ih (by omega),Finset.sum_range_succ,BitVec.ofInt_add,BitVec.add_assoc]
  exact h passes le_rfl

/-- Decode the accumulated high slab once, after all independently
prepared shift batches have scattered to their shared signed-run cells. -/
theorem selectorHighScatter_accumulate_signedRun {w requests dim left right H : ℕ}
    (hi : ℕ) (state : ℕ → ℤ → BitVec w)
    (total : ℕ → ℕ) (jobs : ℕ → ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (high : Fin requests → Fin left → Fin right → Fin (2*dim+1) → ℤ)
    (hw : 0 < w)
    (hStep : ∀ b < left*right, ∀ z ∈ tracked, state (b+1) z =
      state b z + BitVec.ofInt w (∑ j ∈ Finset.range (total b), (jobs b j).contribution z))
    (hZero : ∀ (q : Fin requests) (r : Fin (2*dim+1)), state 0 (selectorHighSignedRunTarget hi (q,r)) = 0)
    (hTrack : ∀ (q : Fin requests) (r : Fin (2*dim+1)), selectorHighSignedRunTarget hi (q,r) ∈ tracked)
    (hPass : ∀ (p : Fin left × Fin right) q r,
      let b := (finProdFinEquiv p).val
      (∑ j ∈ Finset.range (total b), (jobs b j).contribution (selectorHighSignedRunTarget hi (q,r))) =
        (Nat.lcmUpto H : ℤ)*high q p.1 p.2 r)
    (hFit : ∀ q r, |(Nat.lcmUpto H : ℤ) * ∑ i : Fin left, ∑ j : Fin right, high q i j r| <
      (2 : ℤ)^(w-1)) :
    ∀ q r, (state (left*right) (selectorHighSignedRunTarget hi (q,r))).toInt =
      (Nat.lcmUpto H : ℤ) * ∑ i : Fin left, ∑ j : Fin right, high q i j r := by
  intro q r
  let z := selectorHighSignedRunTarget hi (q,r)
  rw [selectorHighScatter_accumulate state
    (fun b z => ∑ j ∈ Finset.range (total b), (jobs b j).contribution z) tracked hStep z (hTrack q r),
    hZero q r]
  change (BitVec.ofNat w 0 + _).toInt = _
  rw [BitVec.zero_add]
  have hSum :
      (∑ b ∈ Finset.range (left*right), ∑ j ∈ Finset.range (total b), (jobs b j).contribution z) =
        (Nat.lcmUpto H : ℤ) * ∑ i : Fin left, ∑ j : Fin right, high q i j r := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ p : Fin left × Fin right, (Nat.lcmUpto H : ℤ)*high q p.1 p.2 r :=
        (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => (hPass p q r).symm)).symm
      _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type]
  rw [hSum]
  obtain ⟨hLo,hHi⟩ := abs_lt.mp (hFit q r)
  exact BitVec.toInt_ofInt_eq_self hw (by omega) hHi

/-- The scheduler's signed-run target is the ordinary request-major slab
address. This exposes the accumulated value at the physical memory offset. -/
theorem selectorHighSignedRunTarget_eq_flat {requests dim hi : ℕ}
    (q : Fin requests) (r : Fin (2*dim+1)) :
    selectorHighSignedRunTarget hi (q,r) =
      ((hi+q.val*(2*dim+1)+r.val : ℕ) : ℤ) := by
  unfold selectorHighSignedRunTarget selectorHighCountRunCell
  rw [selectorTranslatedRunRank_val]
  simp [Nat.add_assoc]

/-- The accumulated signed-run result decoded by the shift sweep at its
flat slab address, in the layout consumed by the translated count finish. -/
theorem selectorHighScatter_accumulate_signedRun_at
    {w requests dim left right H : ℕ}
    (hi : ℕ) (state : ℕ → ℤ → BitVec w)
    (total : ℕ → ℕ) (jobs : ℕ → ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (high : Fin requests → Fin left → Fin right → Fin (2*dim+1) → ℤ)
    (hw : 0 < w)
    (hStep : ∀ b < left*right, ∀ z ∈ tracked, state (b+1) z =
      state b z + BitVec.ofInt w (∑ j ∈ Finset.range (total b), (jobs b j).contribution z))
    (hZero : ∀ (q : Fin requests) (r : Fin (2*dim+1)),
      state 0 (selectorHighSignedRunTarget hi (q,r)) = 0)
    (hTrack : ∀ (q : Fin requests) (r : Fin (2*dim+1)),
      selectorHighSignedRunTarget hi (q,r) ∈ tracked)
    (hPass : ∀ (p : Fin left × Fin right) q r,
      let b := (finProdFinEquiv p).val
      (∑ j ∈ Finset.range (total b), (jobs b j).contribution
        (selectorHighSignedRunTarget hi (q,r))) =
        (Nat.lcmUpto H : ℤ)*high q p.1 p.2 r)
    (hFit : ∀ q r, |(Nat.lcmUpto H : ℤ) *
      ∑ i : Fin left, ∑ j : Fin right, high q i j r| < (2 : ℤ)^(w-1)) :
    ∀ q r, (state (left*right)
      ((hi+q.val*(2*dim+1)+r.val : ℕ) : ℤ)).toInt =
      (Nat.lcmUpto H : ℤ)*∑ i : Fin left, ∑ j : Fin right, high q i j r := by
  intro q r
  rw [← selectorHighSignedRunTarget_eq_flat (hi := hi) q r]
  exact selectorHighScatter_accumulate_signedRun hi state total jobs tracked high hw
    hStep hZero hTrack hPass hFit q r

open Classical in
/-- Decode the collapsed high slab when each shift pass emits its
phase-local dictionary contraction. -/
theorem selectorHighScatter_accumulate_regionalSingleton
    {I : Type} [Fintype I] [DecidableEq I] {M k w requests : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : Fin requests → WalshBandTransform ℤ M k)
    (QL QR : Fin requests → WalshBandBlock M k)
    (normalL normalR aL aR : Fin requests → Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin requests → Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (hi : ℕ) (state : ℕ → ℤ → BitVec w) (total : ℕ → ℕ)
    (jobs : ℕ → ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ) (hw : 0 < w)
    (hStep : ∀ b < shiftsL.length*shiftsR.length, ∀ z ∈ tracked, state (b+1) z =
      state b z + BitVec.ofInt w (∑ j ∈ Finset.range (total b), (jobs b j).contribution z)) :
    let target (q : Fin requests) (r : Fin (2*(M+k)+1)) := selectorHighSignedRunTarget hi (q,r)
    let high (q : Fin requests) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
        (r : Fin (2*(M+k)+1)) :=
      let run := (r.val : ℤ)-(M+k : ℕ)
      highRunNumerator
        (selectorLowCachedRegionalFoldFactors good Γ Ξ (left q) (right q) (QL q) (QR q)
          (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions sites capL capR i j run true)
        (cutoff q i j run)
    (∀ q r, state 0 (target q r) = 0) →
    (∀ q r, target q r ∈ tracked) →
    (∀ (p : Fin shiftsL.length × Fin shiftsR.length) q r,
      let b := (finProdFinEquiv p).val
      let run := (r.val : ℤ)-(M+k : ℕ)
      (∑ j ∈ Finset.range (total b), (jobs b j).contribution (target q r)) =
        selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ (left q) (right q)
          (QL q) (QR q) (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions sites
          capL capR p.1 p.2 run (cutoff q p.1 p.2 run) true) →
    (∀ q r, |(Nat.lcmUpto (2*M) : ℤ) * ∑ i, ∑ j, high q i j r| < (2 : ℤ)^(w-1)) →
    ∀ q r, (state (shiftsL.length*shiftsR.length) (target q r)).toInt =
      (Nat.lcmUpto (2*M) : ℤ) * ∑ i, ∑ j, high q i j r := by
  intro target high hZero hTrack hPass hFit
  refine selectorHighScatter_accumulate_signedRun hi state total jobs tracked high hw hStep
    hZero hTrack ?_ hFit
  intro p q r
  exact (hPass p q r).trans (selectorHighCachedRegionalDictionaryNumerator_eq position good Γ Ξ
    (left q) (right q) (QL q) (QR q) (normalL q) (normalR q) (aL q) (aR q)
    shiftsL shiftsR regions sites capL capR p.1 p.2 _ _ true)

private theorem selectorHighAbsLocalWeight (a : Fin 4) (b : Fin 3) :
    (∑ l : Option (Bool × Bool), |(highNormalWeight l a : ℤ)| * |(highOppositeWeight l b : ℤ)|) ≤ 4 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

open Classical in
/-- Bound the absolute dictionary mass even when all suffix labels are
included. This bound applies to any filtered subset used by the high path. -/
theorem selectorHighDictionary_absMass_le
    {L : ℕ} (left right : WalshOperandWords L → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hLeft : ∀ u, |left u| ≤ B) (hRight : ∀ u, |right u| ≤ B) :
    (∑ leaf : WalshSuffixLeaf L, |highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf|) ≤
      (12 : ℤ)^(2*L)*B^2*4^(2*L) := by
  let nl (u : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highNormalWeight (leaf (.inl i)) (u.1 i) : ℤ)|
  let ol (u : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highOppositeWeight (leaf (.inr i)) (u.2 i) : ℤ)|
  let nr (v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highNormalWeight (leaf (.inr i)) (v.1 i) : ℤ)|
  let orr (v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highOppositeWeight (leaf (.inl i)) (v.2 i) : ℤ)|
  have hL (leaf : WalshSuffixLeaf L) :
      |highWalshLeftDictionary left leaf| ≤ ∑ u, |left u| *(nl u leaf*ol u leaf) := by
    unfold highWalshLeftDictionary
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,Finset.abs_prod,nl,ol,le_refl]
  have hR (leaf : WalshSuffixLeaf L) :
      |highWalshRightDictionary right leaf| ≤ ∑ v, |right v| *(orr v leaf*nr v leaf) := by
    unfold highWalshRightDictionary
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,Finset.abs_prod,orr,nr,le_refl]
  have hLeaf (u v : WalshOperandWords L) :
      (∑ leaf : WalshSuffixLeaf L, (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf)) ≤ (4 : ℤ)^(2*L) := by
    let K (p : Fin L ⊕ Fin L) (l : Option (Bool × Bool)) : ℤ :=
      match p with
      | .inl i => |(highNormalWeight l (u.1 i) : ℤ)| * |(highOppositeWeight l (v.2 i) : ℤ)|
      | .inr i => |(highNormalWeight l (v.1 i) : ℤ)| * |(highOppositeWeight l (u.2 i) : ℤ)|
    calc
      _ = ∑ leaf : WalshSuffixLeaf L, ∏ p, K p (leaf p) := by
        apply Finset.sum_congr rfl
        intro leaf _
        rw [Fintype.prod_sum_type]
        simp only [K,Finset.prod_mul_distrib,nl,ol,nr,orr]
        ring
      _ = ∏ p, ∑ l, K p l := (Fintype.prod_sum K).symm
      _ ≤ ∏ _ : Fin L ⊕ Fin L, (4 : ℤ) := by
        apply Finset.prod_le_prod
        · intro p _
          apply Finset.sum_nonneg
          intro l _
          cases p <;> simp [K] <;> positivity
        · intro p _
          cases p with
          | inl i => exact selectorHighAbsLocalWeight (u.1 i) (v.2 i)
          | inr i => exact selectorHighAbsLocalWeight (v.1 i) (u.2 i)
      _ = _ := by simp [two_mul]
  have hPos (u v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :
      0 ≤ (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf) := by
    unfold nl ol orr nr
    positivity
  have hCard : (Fintype.card (WalshOperandWords L) : ℤ) = (12 : ℤ)^L := by
    simp only [WalshOperandWords,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ ∑ leaf : WalshSuffixLeaf L,
        (∑ u : WalshOperandWords L, |left u| *(nl u leaf*ol u leaf)) *
        (∑ v : WalshOperandWords L, |right v| *(orr v leaf*nr v leaf)) := by
      apply Finset.sum_le_sum
      intro leaf _
      rw [abs_mul]
      exact mul_le_mul (hL leaf) (hR leaf) (abs_nonneg _) ((abs_nonneg _).trans (hL leaf))
    _ = ∑ u : WalshOperandWords L, ∑ v : WalshOperandWords L,
        (|left u| *|right v|) * ∑ leaf : WalshSuffixLeaf L,
          (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro leaf _
      ring
    _ ≤ ∑ _u : WalshOperandWords L, ∑ _v : WalshOperandWords L, B^2*4^(2*L) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      rw [pow_two B]
      exact mul_le_mul (mul_le_mul (hLeft u) (hRight v) (abs_nonneg _) hB)
        (hLeaf u v) (Finset.sum_nonneg fun leaf _ => hPos u v leaf) (mul_nonneg hB hB)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard]
      rw [two_mul,pow_add]
      ring

/-- The all-label dictionary bound still fits the existing physical
word budget after summing across both translation lists and scaling by the LCM. -/
theorem selectorHighDictionary_absMass_word
    {n M k left right : ℕ} (hn : 0 < n)
    (hM : 3*M ≤ Nat.log 2 n+1) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    (Nat.lcmUpto (2*M) : ℤ)*left*right*
      ((12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))) ≤ (2*n : ℤ)^132 := by
  have hLcm := walshRedistribution_lcm_poly_le (H := 2*M) hn (by omega)
  have hBase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hRaw : 12^(2*(M+k)) ≤ (2 : ℕ)^(8*(M+k)) := calc
    _ ≤ (2^4)^(2*(M+k)) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hMass : left*right*(12^(2*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k))) ≤
      (2*n)^65 := calc
    _ ≤ (2^M*2^M)*((2 : ℕ)^(8*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k))) := by gcongr
    _ = 2^(16*(M+k)) := by
      rw [show (4 : ℕ) = 2^2 by decide, mul_pow,← pow_mul,← pow_mul,← pow_mul]
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ (2^(Nat.log 2 n+1))^65 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hNat : Nat.lcmUpto (2*M)*(left*right*
      (12^(2*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k)))) ≤ (2*n)^132 := calc
    _ ≤ (2*n)^60*(2*n)^65 := Nat.mul_le_mul hLcm hMass
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hInt := Int.ofNat_le.mpr hNat
  push_cast at hInt
  simpa only [mul_assoc] using hInt

/-- Source gating and the regional crop preserve the physical raw-operand
bound before the dictionary products are evaluated. -/
theorem selectorHighRegionalSourceGatedOperands_abs_le
    {M k : ℕ} {Region : Type*} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (hLeft : ∀ Q n f h, |left Q n f h| ≤ 1)
    (hRight : ∀ Q n f h, |right Q n f h| ≤ 1) :
    let operands := walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR i j run
    (∀ u, |operands.1 u| ≤ (2 : ℤ)^(M+k)*2^k) ∧
    (∀ v, |operands.2 v| ≤ (2 : ℤ)^(M+k)*2^k) := by
  have hBand (side : Bool) (band : WalshBandTransform ℤ M k) (cap : Region → ℕ)
      (h : ∀ Q n f a, |band Q n f a| ≤ 1) (Q : WalshBandBlock M k) n f a :
      |walshRegionalSourceGatedBand side band Γ shiftsL shiftsR i j regions sites cap Q n f a| ≤
        (2 : ℤ)^k := by
    unfold walshRegionalSourceGatedBand walshMaskBandByBlock
    split_ifs
    all_goals first
      | (unfold walshTransformBand
         simpa only [walshTranslatedBand,Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] using
           walshCoefficient_abs_le (fun b => walshTranslatedBand band (shiftsL.get i) (shiftsR.get j) Q n b a)
             f (B := 1) (fun _ => h _ _ _ _))
      | simpa only [abs_zero] using (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
  exact ⟨selectorWalshRegionalOperand_abs_le false good Γ Ξ _ run regions sites capL capR
      _ (by positivity) (hBand false left capL hLeft),
    selectorWalshRegionalOperand_abs_le true good Γ Ξ _ run regions sites capR capL
      _ (by positivity) (hBand true right capR hRight)⟩

open Classical in
/-- Restricting to distinct descendants and transporting through the
position permutation leaves a subset of all dictionary labels. -/
theorem selectorHighFilteredDictionary_absMass_le
    {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (position : (Fin L ⊕ Fin L) ≃ I) (query : I → Option (Bool × Bool))
    (left right : WalshOperandWords L → ℤ) (keep : Finset (alignedBasePrivateSites query → Option (Bool × Bool)))
    (B : ℤ) (hB : 0 ≤ B) (hLeft : ∀ u, |left u| ≤ B) (hRight : ∀ v, |right v| ≤ B) :
    (∑ u ∈ keep,
      |highWalshLeftDictionary left (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary right (((alignedDescendantEquiv query).symm u).val ∘ position)|) ≤
      (12 : ℤ)^(2*L)*B^2*4^(2*L) := by
  let map : (alignedBasePrivateSites query → Option (Bool × Bool)) ↪ WalshSuffixLeaf L :=
    ⟨fun u => ((alignedDescendantEquiv query).symm u).val ∘ position, by
      intro u v h
      apply (alignedDescendantEquiv query).symm.injective
      apply Subtype.ext
      funext p
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (position.symm p)⟩
  let mass (leaf : WalshSuffixLeaf L) := |highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf|
  have hMap := Finset.sum_map keep map mass
  change (∑ u ∈ keep, mass (map u)) ≤ _
  rw [← hMap]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (keep.map map))
    (fun _ _ _ => abs_nonneg _)).trans (selectorHighDictionary_absMass_le left right B hB hLeft hRight)

/-- The dictionary value written by one shift for a canonical physical
request, using the same mask pair as the low path. -/
noncomputable def OraclePackedLayout.physicalHighDictionaryNumerator
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := true) (sourceGates : Bool := false) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  selectorHighCachedRegionalDictionaryNumerator position good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR
    i j run (selectorLowFullFoldCutoff M) phaseMasks sourceGates

noncomputable def OraclePackedLayout.physicalHighDictionaryAbsMass
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ walshVectorEquiv k QL.2.2)
  let query := Sum.elim (highWalshQueryHalf QL.1.val QL.2.1 signsL)
    (highWalshQueryHalf QR.1.val QR.2.1 signsR) ∘ position.symm
  (Nat.lcmUpto (2*M) : ℤ) *
    ∑ u ∈ Finset.univ.filter (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
        selectorLowFullFoldCutoff M ≤ (ordinaryLeafSites u).card),
      |highWalshLeftDictionary operands.1 (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary operands.2 (((alignedDescendantEquiv query).symm u).val ∘ position)|

/-- Bound the redistributed owner rows by the mass of the same physical dictionary. -/
theorem OraclePackedLayout.physicalHighRankMajor_ownerAbsMass
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  have hMass := selectorHighRankMajor_regionalAbsMass position good
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    (fun u => (QL u).1.val) (fun u => (QR u).1.val)
    (fun u => (QL u).2.1) (fun u => (QR u).2.1)
    (fun u => (QL u).2.2) (fun u => (QR u).2.2)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    sites cap a (selectorLowFullFoldCutoff M) hat mem base jobs jobIndex q col true
    hc copied key route request select owner hCopy hSelect hRoute hTable
  let mass (L R : SelectorPhysicalSuffix good) :=
    let query := Sum.elim
      (highWalshQueryHalf L.1.val L.2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 L.1.val)ᵀ *ᵥ walshVectorEquiv k R.2.2)))
      (highWalshQueryHalf R.1.val R.2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 R.1.val)ᵀ *ᵥ walshVectorEquiv k L.2.2))) ∘
        position.symm
    (Nat.lcmUpto (2*M) : ℤ) *
      ∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          selectorLowFullFoldCutoff M ≤ (ordinaryLeafSites u).card),
        |observe ((alignedDescendantEquiv query).symm u).val|
  have hPhysical : mass (QL q) (QR q) = mass leftSuffix rightSuffix :=
    congrArg₂ mass hLeft hRight
  exact hMass.trans (le_of_eq hPhysical)

open Classical in
/-- The rank-major zeta bank recovers the signed physical dictionary
numerator through the routed owner groups. -/
theorem OraclePackedLayout.physicalHighRankMajor_ownerNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      layout.physicalHighDictionaryNumerator source hn plan position i j run true true := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  have hReadout := selectorHighRankMajor_regionalNumerator position good
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    (fun u => (QL u).1.val) (fun u => (QR u).1.val)
    (fun u => (QL u).2.1) (fun u => (QR u).2.1)
    (fun u => (QL u).2.2) (fun u => (QR u).2.2)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    sites cap a (selectorLowFullFoldCutoff M) hat mem base jobs jobIndex q col true
    hc copied key route request select owner hCopy hSelect hRoute hTable
  let numerator (L R : SelectorPhysicalSuffix good) :=
    selectorHighCachedRegionalDictionaryNumerator position good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      L.1.val R.1.val L.2.1 R.2.1 L.2.2 R.2.2
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
      (selectorLowFullFoldCutoff M) true true
  have hPhysical : numerator (QL q) (QR q) = numerator leftSuffix rightSuffix :=
    congrArg₂ numerator hLeft hRight
  exact hReadout.trans hPhysical

open Classical in
/-- A single physical dictionary label contributes only when it descends
from the request and meets the high cutoff. -/
noncomputable def OraclePackedLayout.physicalHighDictionaryLeafValue
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ walshVectorEquiv k QL.2.2)
  let query := Sum.elim (highWalshQueryHalf QL.1.val QL.2.1 signsL)
    (highWalshQueryHalf QR.1.val QR.2.1 signsR) ∘ position.symm
  if AlignedDescends query word then
    if selectorLowFullFoldCutoff M ≤ (Finset.univ.filter (fun p => query p = none ∧ word p ≠ none)).card then
      (Nat.lcmUpto (2*M) : ℤ) *
        (highWalshLeftDictionary operands.1 (word ∘ position) *
          highWalshRightDictionary operands.2 (word ∘ position))
    else 0
  else 0

/-- The physical absolute mass is the exact sum of the magnitudes of
the source-gated dictionary labels, in the global coordinates used by owners. -/
theorem OraclePackedLayout.physicalHighDictionaryAbsMass_eq_leafSum
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    layout.physicalHighDictionaryAbsMass source hn plan position i j run =
      ∑ word : I → Option (Bool × Bool),
        |layout.physicalHighDictionaryLeafValue source hn plan position i j run word| := by
  classical
  unfold physicalHighDictionaryAbsMass physicalHighDictionaryLeafValue
  dsimp only
  rw [highWalshDictionary_cutoff_reindex position _ _ _ _ abs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro word _
  simp only [mul_ite,mul_zero,apply_ite abs,abs_zero,abs_mul,
    abs_of_nonneg (show (0 : ℤ) ≤ Nat.lcmUpto (2*layout.middleBits) by positivity)]

/-- The source-gated numerator is the signed sum of the physical leaf values. -/
theorem OraclePackedLayout.physicalHighDictionaryNumerator_eq_leafSum
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    layout.physicalHighDictionaryNumerator source hn plan position i j run true true =
      ∑ word : I → Option (Bool × Bool),
        layout.physicalHighDictionaryLeafValue source hn plan position i j run word := by
  classical
  unfold physicalHighDictionaryNumerator selectorHighCachedRegionalDictionaryNumerator
    physicalHighDictionaryLeafValue
  dsimp only
  simp only [selectorHighCachedRegionalRawOperands, if_true]
  rw [(highWalshQuery_sharedCounts position _ _ _ _ _ _).1,
    highWalshDictionary_cutoff_reindex position _ _ _ _ (fun z : ℤ => z), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro word _
  simp only [mul_ite, mul_zero]

open Classical in
/-- Authenticating the owner values against the physical leaves supplies
both the routed sum and its absolute mass bound for one request. -/
theorem OraclePackedLayout.physicalHighDictionary_ownerReadout
    {I G Q Tag Job : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {K : G → Type*} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (copied : G → (I → Option (Bool × Bool)) → Prop)
    (key : ∀ g, (I → Option (Bool × Bool)) → K g)
    (route : Q → Finset G) (request : Q → Tag) (select : Q → ∀ g, K g → Prop)
    (value : (I → Option (Bool × Bool)) → Tag → Job → ℤ)
    (incident : Q → (I → Option (Bool × Bool)) → Prop)
    (owner : Q → (I → Option (Bool × Bool)) → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g key, select q g key → g ∈ route q)
    (q : Q) (job : Job)
    (hLeaf : ∀ b, (if incident q b then value b (request q) job else 0) =
      layout.physicalHighDictionaryLeafValue source hn plan position i j run b) :
    let coefficient := fun g : ↥(route q) =>
      alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ job
    (∑ g, coefficient g) =
        layout.physicalHighDictionaryNumerator source hn plan position i j run true true ∧
      (∑ g, |coefficient g|) ≤
        layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  intro coefficient
  have hSum := alignedOwnerCoefficientProduct_readout copied key route request select value
    incident owner hcopy hselect hroute q job
  have hMass := selectorHighOwnerCoefficient_absMass copied key route request select value
    incident owner hcopy hselect hroute q job
  rw [layout.physicalHighDictionaryNumerator_eq_leafSum source hn plan position i j run,
    layout.physicalHighDictionaryAbsMass_eq_leafSum source hn plan position i j run]
  constructor
  · calc
      _ = ∑ b, if incident q b then value b (request q) job else 0 := hSum
      _ = _ := Finset.sum_congr rfl fun b _ => hLeaf b
  · refine hMass.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    simpa only [apply_ite abs, abs_zero] using congrArg abs (hLeaf b)

theorem OraclePackedLayout.physicalHighDictionaryAbsMass_le
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    let M := layout.middleBits
    layout.physicalHighDictionaryAbsMass source hn plan position i j run ≤
      (Nat.lcmUpto (2*M) : ℤ)*((12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))) := by
  intro M
  have hBand (side : Bool) (good : Finset (WalshBandBlock M k))
      (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
      (band : ℕ) (Q : WalshBandBlock M k) n f a :
      |layout.physicalWalshBand side source good order band Q n f a| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one side source good order band Q n f a with h | h <;> simp [h]
  unfold physicalHighDictionaryAbsMass
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply selectorHighFilteredDictionary_absMass_le
  · positivity
  · exact (selectorHighRegionalSourceGatedOperands_abs_le _ _ _ _ _ _ _ _ _ _ _ i j run
      (hBand false _ _ _) (hBand true _ _ _)).1
  · exact (selectorHighRegionalSourceGatedOperands_abs_le _ _ _ _ _ _ _ _ _ _ _ i j run
      (hBand false _ _ _) (hBand true _ _ _)).2

/-- One physical request/run cell has a single word budget covering
the absolute contributions from all source-gated shift pairs. -/
theorem oracleLightPhysicalHighDictionaryAbsMass_word
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      (∑ i, ∑ j, layout.physicalHighDictionaryAbsMass source hn plan position i j run) ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight
  let L := Nat.log 2 x.n+1
  change 3*M ≤ L at hMiddle
  have hML : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hML,Nat.cast_nonneg (α := ℝ) L]
  have hDim : M+k ≤ 4*L := by unfold k; omega
  let B : ℤ := (12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))
  calc
    _ ≤ ∑ _i : Fin plan.shiftsL.length, ∑ _j : Fin plan.shiftsR.length,
        (Nat.lcmUpto (2*M) : ℤ)*B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact layout.physicalHighDictionaryAbsMass_le source hn plan position i j run
    _ = (Nat.lcmUpto (2*M) : ℤ)*plan.shiftsL.length*plan.shiftsR.length*B := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := selectorHighDictionary_absMass_word hn hMiddle hDim hLeft hRight

section

open ThreeSumApsp

/-- The mass of the scheduled tiles is bounded by the full physical
dictionary mass, using the same buckets as the native dispatcher. -/
theorem oracleLightPhysicalHighSortedMass_word
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index tiles : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (shift : ℕ → ℕ) (mass : Fin tiles → ℤ) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ i < tiles, shift i < plan.shiftsL.length*plan.shiftsR.length) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
      (∑ j : Fin (cntEq shift (finProdFinEquiv p).val tiles),
        mass (selectorHighShiftBucketEquiv shift tiles (finProdFinEquiv p).val j).val) ≤
      layout.physicalHighDictionaryAbsMass source hn plan position p.1 p.2 run) →
    (∑ i, mass i) ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight hShift hMass
  let cost (q : ℕ) := ∑ j : Fin (cntEq shift q tiles),
    mass (selectorHighShiftBucketEquiv shift tiles q j).val
  calc
    (∑ i, mass i) = ∑ q ∈ Finset.range (plan.shiftsL.length*plan.shiftsR.length), cost q :=
      (selectorHighShiftBuckets_sum shift tiles _ mass hShift).symm
    _ = ∑ q : Fin (plan.shiftsL.length*plan.shiftsR.length), cost q.val :=
      (Fin.sum_univ_eq_sum_range cost _).symm
    _ = ∑ p : Fin plan.shiftsL.length × Fin plan.shiftsR.length, cost (finProdFinEquiv p).val :=
      (finProdFinEquiv.sum_comp (fun q : Fin (plan.shiftsL.length*plan.shiftsR.length) => cost q.val)).symm
    _ ≤ ∑ p : Fin plan.shiftsL.length × Fin plan.shiftsR.length,
          layout.physicalHighDictionaryAbsMass source hn plan position p.1 p.2 run :=
      Finset.sum_le_sum fun p _ => hMass p
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact oracleLightPhysicalHighDictionaryAbsMass_word hp hn source run hMiddle plan position hLeft hRight

/-- Turn routed row coverage into the word bound for a particular tile
in the sorted physical sweep. -/
theorem oracleLightPhysicalHighSortedTile_word
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index tiles width groups w : ℕ}
    [NeZero x.p] {Region : Type*} (S : Setting w) (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (shift : ℕ → ℕ) (mass value : Fin tiles → ℤ) (hValue : ∀ i, |value i| ≤ mass i) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ i < tiles, shift i < plan.shiftsL.length*plan.shiftsR.length) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
      let q := (finProdFinEquiv p).val
      ∃ (route : Fin width → Finset (Fin groups))
        (count : Fin (cntEq shift q tiles) → ℕ)
        (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
        (z : Fin width) (coefficient : ↥(route z) → ℤ),
        (∀ j, mass (selectorHighShiftBucketEquiv shift tiles q j).val =
          ∑ g : ↥(selectorHighCoverageRoute route cover j z),
            |coefficient (selectorHighCoverageInclusion route cover j z g)|) ∧
        (∑ g, |coefficient g|) ≤
          layout.physicalHighDictionaryAbsMass source hn plan position p.1 p.2 run) →
    ∀ (q : ℕ) (j : Fin (cntEq shift q tiles)) (current : BitVec w),
      current = BitVec.ofInt w
        ((∑ i : Fin tiles with shift i.val < q, value i) +
          ∑ b ∈ Finset.range j.val,
            if hb : b < cntEq shift q tiles then value (selectorHighShiftBucketEquiv shift tiles q ⟨b,hb⟩).val else 0) →
      |current.toInt|+mass (selectorHighShiftBucketEquiv shift tiles q j).val ≤ S.lim.word := by
  intro layout M k plan position hLeft hRight hShift hCoverage q j current hCurrent
  have hTotal := oracleLightPhysicalHighSortedMass_word hp hn source run hMiddle shift mass
    plan position hLeft hRight hShift (by
      intro p
      obtain ⟨route,count,cover,z,coefficient,hTile,hMass⟩ := hCoverage p
      exact (Finset.sum_congr rfl (fun j _ => hTile j)).trans_le
        ((selectorHighCoverage_sum_coefficients route cover z (fun g => |coefficient g|)).trans_le hMass))
  apply selectorHighSortedTile_word S shift value mass (0 : BitVec w) current j hValue
  · simpa using hTotal.trans hWord
  · simpa using hCurrent

end

/-- The signed physical contribution is dominated by its absolute dictionary mass. -/
theorem OraclePackedLayout.physicalHighDictionaryNumerator_abs_le_mass
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    |layout.physicalHighDictionaryNumerator source hn plan position i j run true true| ≤
      layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  unfold physicalHighDictionaryNumerator selectorHighCachedRegionalDictionaryNumerator physicalHighDictionaryAbsMass
  dsimp only
  rw [(highWalshQuery_sharedCounts position _ _ _ _ _ _).1,abs_mul,
    abs_of_nonneg (show (0 : ℤ) ≤ Nat.lcmUpto (2*layout.middleBits) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.abs_sum_le_sum_abs _ _

/-- Completed shifts plus any part of the current shift stay inside the
same physical word bound, even when completed shifts cancel. -/
theorem oracleLightPhysicalHighDictionary_prefixWord
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
        (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length) (charge : ℤ),
      current ∉ done →
      charge ≤ layout.physicalHighDictionaryAbsMass source hn plan position current.1 current.2 run →
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true|+
        charge ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight done current charge hFresh hCharge
  let mass (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
    layout.physicalHighDictionaryAbsMass source hn plan position p.1 p.2 run
  have hNonneg (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) : 0 ≤ mass p :=
    (abs_nonneg _).trans (layout.physicalHighDictionaryNumerator_abs_le_mass source hn plan position p.1 p.2 run)
  have hCompleted :
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true| ≤
        ∑ p ∈ done, mass p :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
      layout.physicalHighDictionaryNumerator_abs_le_mass source hn plan position p.1 p.2 run)
  calc
    _ ≤ (∑ p ∈ done, mass p)+mass current := add_le_add hCompleted hCharge
    _ = ∑ p ∈ insert current done, mass p := by rw [Finset.sum_insert hFresh,add_comm]
    _ ≤ ∑ p, mass p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hNonneg p)
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact oracleLightPhysicalHighDictionaryAbsMass_word hp hn source run hMiddle plan position hLeft hRight

/-- Convert the absolute mass of all scheduled rows into a word bound
for any tile, including the contribution of previously completed shifts. -/
theorem oracleLightPhysicalHighDictionary_tileWord
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
        (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
      ∀ {Row : Type} (allRows tile : Finset Row) (rowValue : Row → ℤ),
      current ∉ done → tile ⊆ allRows →
      (∑ r ∈ allRows, |rowValue r|) ≤ layout.physicalHighDictionaryAbsMass source hn plan position current.1 current.2 run →
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true|+
        (∑ r ∈ tile, |rowValue r|) ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight done current Row allRows tile rowValue
    hFresh hTile hMass
  apply oracleLightPhysicalHighDictionary_prefixWord hp hn source run hMiddle plan position
    hLeft hRight done current _ hFresh
  exact (Finset.sum_le_sum_of_subset_of_nonneg hTile (fun _ _ _ => abs_nonneg _)).trans hMass

/-- Bound the native tile accumulator using the published redistributed bank. -/
theorem oracleLightPhysicalHighRankMajor_tileWord
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index : ℕ} [NeZero x.p] {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done → a ≤ selectorLowFullFoldCutoff M →
    ∀ (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog M k)),
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR current.1 current.2 run
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun (b : {x // AlignedBaseWithinCaps sites cap x}) (tag : Tag) (c : Job) => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    let rowValue (g : ↥(route q)) : ℤ :=
      alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col
    ∀ (tile : Finset ↥(route q)),
      Int.le
        (Int.add (abs (done.sum fun p =>
          layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true))
          (tile.sum fun g => abs (rowValue g)))
        (((2 : ℤ) * (x.n : ℤ)) ^ (132 : ℕ)) := by
  intro layout M k plan position hShiftsL hShiftsR done current hFresh hat QL QR
    good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight query operands observe
    hc copied key route request select owner hCopy hSelect hRoute count rank seed value hTable rowValue tile
  have hMass := layout.physicalHighRankMajor_ownerAbsMass source hn plan position current.1 current.2
    run QL QR sites cap a hat mem base jobs jobIndex q col hLeft hRight
    hc copied key route request select owner hCopy hSelect hRoute hTable
  exact oracleLightPhysicalHighDictionary_tileWord (I := I) (index := index)
    hp hn source run hMiddle plan position hShiftsL hShiftsR done current (route q).attach tile
    rowValue hFresh (fun g _ => Finset.mem_attach (route q) g) hMass

/-- Supply the packed dispatcher with the physical mass bound for one
shift, including the signed prefix left by earlier shifts. -/
theorem oracleLightPhysicalHighPackedShift_word
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w groups : ℕ} (S : Setting w) (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (hi : ℕ) (initial : ℤ → BitVec w)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hMiddle : ∀ q : Fin x.len,
      3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done →
    ∀ (route : Fin (x.len*runs) → Finset (Fin groups))
      (coefficient : ∀ z, ↥(route z) → ℤ),
    (∀ (q : Fin x.len) (r : Fin runs),
      initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) = BitVec.ofInt w
        (∑ p ∈ done, (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator
          source hn plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true)) →
    (∀ (q : Fin x.len) (r : Fin runs),
      (∑ g : ↥(route (finProdFinEquiv (q,r))), |coefficient (finProdFinEquiv (q,r)) g|) ≤
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass
          source hn plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) →
    ∀ z : Fin (x.len*runs), |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(route z), |coefficient z g| ≤ S.lim.word := by
  intro M k runs plan position hL hR done current hFresh route coefficient hInitial hMass z
  obtain ⟨⟨q,r⟩,rfl⟩ := finProdFinEquiv.surjective z
  let run : ℤ := (r.val : ℤ)-((M+k : ℕ) : ℤ)
  let layout := oracleUnitPackedLayout x q.val hp
  let prior := ∑ p ∈ done, layout.physicalHighDictionaryNumerator
    source hn plan position p.1 p.2 run true true
  let charge := ∑ g : ↥(route (finProdFinEquiv (q,r))), |coefficient (finProdFinEquiv (q,r)) g|
  have hCharge : 0 ≤ charge := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBound : |prior|+charge ≤ S.lim.word :=
    (oracleLightPhysicalHighDictionary_prefixWord hp hn source run (hMiddle q) plan position
      hL hR done current charge hFresh (hMass q r)).trans hWord
  have hPrior : |prior| ≤ S.lim.word := (le_add_of_nonneg_right hCharge).trans hBound
  rw [show initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) = wd w prior from hInitial q r,
    ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hPrior)]
  exact hBound

/-- Bound a tile's subset of routed owner rows by the physical word
budget after any set of earlier shift pairs has completed. -/
theorem oracleLightPhysicalHighOwnerRows_word
    {I G Q Tag Job : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {K : G → Type*} [∀ g, Fintype (K g)] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (copied : G → (I → Option (Bool × Bool)) → Prop)
    (key : ∀ g, (I → Option (Bool × Bool)) → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : (I → Option (Bool × Bool)) → Tag → Job → ℤ)
    (incident : Q → (I → Option (Bool × Bool)) → Prop)
    (owner : Q → (I → Option (Bool × Bool)) → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) (tile : Finset ↥(route q)) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
        (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
      current ∉ done →
      (∀ b, incident q b → value b (request q) j =
        layout.physicalHighDictionaryLeafValue source hn plan position current.1 current.2 run b) →
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true|+
        ∑ g ∈ tile, |alignedOwnerCoefficientProduct copied key route request select
          value g.val (request q) ⟨q,g.property,rfl⟩ j| ≤ (2*x.n : ℤ)^132 := by
  classical
  intro layout M k plan position hLeft hRight done current hFresh hValue
  apply oracleLightPhysicalHighDictionary_tileWord hp hn source run hMiddle plan position
    hLeft hRight done current (route q).attach tile
    (fun g => alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j) hFresh
    (fun g _ => Finset.mem_attach (route q) g)
  calc
    _ ≤ ∑ b, if incident q b then |value b (request q) j| else 0 :=
      selectorHighOwnerCoefficient_absMass copied key route request select value incident owner hcopy hselect hroute q j
    _ ≤ ∑ b, |layout.physicalHighDictionaryLeafValue source hn plan position current.1 current.2 run b| := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : incident q b
      · simp [hb,hValue b hb]
      · simpa only [if_neg hb] using
          abs_nonneg (layout.physicalHighDictionaryLeafValue source hn plan position current.1 current.2 run b)
    _ = _ := (layout.physicalHighDictionaryAbsMass_eq_leafSum source hn plan position current.1 current.2 run).symm

theorem OraclePackedLayout.physicalHighDictionaryNumerator_eq
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    layout.physicalHighDictionaryNumerator source hn plan position i j run phaseMasks sourceGates =
      (Nat.lcmUpto (2*layout.middleBits) : ℤ)*highRunNumerator
        (layout.physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates)
        (selectorLowFullFoldCutoff layout.middleBits) := by
  unfold OraclePackedLayout.physicalHighDictionaryNumerator OraclePackedLayout.physicalFullFoldRunFactors
  dsimp only
  exact selectorHighCachedRegionalDictionaryNumerator_eq position _ _ _ _ _ _ _ _ _ _ _
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run _ phaseMasks sourceGates

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Decode the physical high output at the exact request-major address
used by the slab finisher. The rounded physical word bound discharges
the signed decoding guard uniformly across translation passes. -/
theorem oracleLightPhysicalHighSlab_accumulate
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {fr w : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n)
    (hw : 0 < w) (hWord : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (hi : ℕ) (state : ℕ → ℤ → BitVec w) (total : ℕ → ℕ)
    (jobs : ℕ → ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let addr (q : Fin x.len) (r : Fin runs) := hi+q.val*runs+r.val
    let high (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin runs) :=
      highRunNumerator ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) phaseMasks sourceGates) (selectorLowFullFoldCutoff M)
    (∀ b < pairs, ∀ z ∈ tracked, state (b+1) z =
      state b z + BitVec.ofInt w (∑ j ∈ Finset.range (total b), (jobs b j).contribution z)) →
    (∀ q r, state 0 (addr q r) = 0) →
    (∀ q r, (addr q r : ℤ) ∈ tracked) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) q r,
      let b := (finProdFinEquiv p).val
      (∑ j ∈ Finset.range (total b), (jobs b j).contribution (addr q r)) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position
          p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) phaseMasks sourceGates) →
    ∀ q r, (state pairs (addr q r)).toInt =
      (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high q i j r := by
  intro M k runs good Γ plan position hMiddle hLeft hRight hCoverL hCoverR pairs addr high hStep hZero hTrack hPass
  have hAddr (q : Fin x.len) (r : Fin runs) :
      selectorHighSignedRunTarget hi (q,r) = (addr q r : ℤ) := by
    unfold selectorHighSignedRunTarget selectorHighCountRunCell
    rw [selectorTranslatedRunRank_val]
    simp [addr, runs, Nat.add_assoc]
  have hFit (q : Fin x.len) (r : Fin runs) :
      |(Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high q i j r| < (2 : ℤ)^(w-1) :=
    ((oracleLightPhysicalCollapsedRunCells_abs_le hp hn hPre hSmall phaseMasks sourceGates plan hMiddle hLeft hRight
      hCoverL hCoverR q ((r.val : ℤ)-((M+k : ℕ) : ℤ))).2).trans_lt hWord
  have h := selectorHighScatter_accumulate_signedRun hi state total jobs tracked high hw hStep
    (fun q r => (hAddr q r).symm ▸ hZero q r) (fun q r => (hAddr q r).symm ▸ hTrack q r)
    (fun p q r => (hAddr q r).symm ▸ (hPass p q r).trans
      ((oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator_eq source hn plan position
        p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) phaseMasks sourceGates)) hFit
  intro q r
  simpa only [hAddr] using h q r

/-- Clear the shared signed-run slab once at entry to the shift sweep. -/
def selectorHighSignedRunZeroBody (pFill : ℕ) : Stmt :=
  .call pFill [v 0,v 1 *' v 2,k 0] 0

theorem selectorHighSignedRunZero_meets {lim : Limits} {P : Program}
    {d entry pFill base requests runs : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighSignedRunZeroBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hSpace : base+requests*runs ≤ lim.space)
    (hDepth : d < lim.depth) :
    Meets lim P entry d [base,requests,runs] μ (fillTime (requests*runs)+15)
      (fun _ out => (∀ z, base ≤ z → z < base+requests*runs → out z = 0) ∧
        SameOutside μ out base (requests*runs)) := by
  have hWord : ((requests*runs : ℕ) : ℤ) ≤ lim.word := by omega
  have hMul : (requests : ℤ)*runs ≤ lim.word := by exact_mod_cast hWord
  have hRun := fill_meets (d := d+1) (x := 0) (μ := μ) hFill hw hSpace
  apply Meets.of_body he
  unfold selectorHighSignedRunZeroBody
  refine Ends.callTo hRun ?_ (by light_side [Nat.cast_mul]) hDepth (by light_time)
  rintro _ out ⟨hSeg,hFrame⟩
  refine ⟨?_,hFrame⟩
  intro z hBase hSpan
  have hIdx : z-base < requests*runs := by omega
  have hRead := hSeg (z-base) (by simpa using hIdx)
  change out (base+(z-base)) = _ at hRead
  simpa [Nat.add_sub_of_le hBase] using hRead

theorem selectorHighSignedRunZero_initialized {lim : Limits} {P : Program}
    {d pFill base requests runs time : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hFill : P[pFill]? = some fillBody)
    (hRun : Exec lim P d (selectorHighSignedRunZeroBody pFill) ⟨frame [base,requests,runs],μ⟩ out time) :
    ∃ live, OracleNativeInitializedExec lim P d (selectorHighSignedRunZeroBody pFill)
      ⟨frame [base,requests,runs],μ⟩ out time ready live ∧
      ∀ i : ℤ, 0 ≤ i → i < (requests : ℤ)*runs → (base : ℤ)+i ∈ live := by
  unfold selectorHighSignedRunZeroBody at hRun ⊢
  obtain ⟨live,hSteps,hSpan⟩ := oracleLightFillCall_initialized (r := ready) hFill hRun
    (by simp [OracleNativeExpressionReads])
  exact ⟨live,hSteps,by simpa [Expr.val,Op.eval,frame] using hSpan⟩

/-- Clear the high slab once, then accumulate all linked shift-pair passes. -/
def oracleLightHighNativeSlabBody (pZero pSweep : ℕ) : Stmt :=
  .call pZero [v 2,v 3,v 4] 5 ;;
  .call pSweep [v 0,v 1,v 2] 0

theorem oracleLightHighNativeSlab_initialized
    {lim : Limits} {P : Program} {d t pZero pSweep pFill pPass ctx passes hi requests runs : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {passBody : Stmt}
    (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hZero : P[pZero]? = some (selectorHighSignedRunZeroBody pFill))
    (hSweep : P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass))
    (hFill : P[pFill]? = some fillBody) (hPass : P[pPass]? = some passBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFit : hi+requests*runs ≤ lim.space)
    (hDepth : d+1 < lim.depth)
    (hKeep : ∀ z, keep z → Outside hi (requests*runs) z)
    (hFirst : ∀ mem live, r ⊆ live → (∀ z, Outside hi (requests*runs) z → mem z = μ z) →
      OracleWalshInitializedRange live hi (requests*runs : ℕ) → Ready 0 mem live)
    (hRun : Exec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
      ⟨frame [ctx,passes,hi,requests,runs],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ (mem : ℕ → ℤ) after work live,
      Ready j mem live → OracleWalshInitializedRange live hi (requests*runs : ℕ) →
      Exec lim P (d+2) passBody ⟨frame [ctx,j,hi],mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) passBody
        ⟨frame [ctx,j,hi],mem⟩ after work live ready ∧ Ready (j+1) after.mem ready ∧
        (∀ z < requests*runs, after.mem (hi+z) = mem (hi+z)+value j z) ∧
        (∀ z, keep z → after.mem z = mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
      ⟨frame [ctx,passes,hi,requests,runs],μ⟩ out t r ready ∧
      Ready passes out.mem ready ∧ OracleWalshInitializedRange ready hi (requests*runs : ℕ) ∧
      (∀ z < requests*runs, out.mem (hi+z) = ∑ j ∈ Finset.range passes, value j z) ∧
      (∀ z, keep z → out.mem z = μ z) := by
  unfold oracleLightHighNativeSlabBody at hRun ⊢
  cases hRun with | seq first second =>
  cases first with | @call _ _ mid _ _ _ _ zeroWork hArgs hCode hCallDepth first =>
  rw [hZero,Option.some.injEq] at hCode
  subst_vars
  have hRunZero : Exec lim P (d+1) (selectorHighSignedRunZeroBody pFill)
      ⟨frame [hi,requests,runs],μ⟩ mid zeroWork := first
  obtain ⟨live,hZeroTrack,hZeroSpan⟩ := selectorHighSignedRunZero_initialized (ready := r) hFill hRunZero
  obtain ⟨code,hCode,ref,_,hExec,_,hZeroValues,hZeroFrame⟩ :=
    selectorHighSignedRunZero_meets (d := d+1) (μ := μ) hZero hFill hSpace hFit hDepth
  rw [hZero,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRunZero hExec
  have hSpan : OracleWalshInitializedRange live hi (requests*runs : ℕ) := by
    simpa only [OracleWalshInitializedRange,Nat.cast_mul] using hZeroSpan
  cases second with | @call _ _ last _ _ _ _ sweepWork hArgs' hCode hCallDepth' second =>
  rw [hSweep,Option.some.injEq] at hCode
  subst_vars
  have hRunSweep : Exec lim P (d+1) (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],mid.mem⟩ last sweepWork := by
    simpa [frame,Expr.val,Function.update_of_ne] using second
  obtain ⟨ready,hSweepTrack,hReady,hLive,hValues,hFrame⟩ :=
    oracleLightHighNativeShiftSweep_initialized value keep Ready hPass
      (hFirst _ _ hZeroTrack.keeps hZeroFrame hSpan) hSpan hRunSweep hStep
  refine ⟨ready,.seq (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads])
    hZero hCallDepth hZeroTrack)
    (.call (σ' := last) hArgs' (by simp [OracleNativeExpressionReads]) hSweep hCallDepth'
      (by simpa [frame,Expr.val,Function.update_of_ne] using hSweepTrack)),hReady,hLive,?_,?_⟩
  · intro z hz
    rw [hValues z hz,hZeroValues _ (by omega) (by omega),zero_add]
  · intro z hz
    exact (hFrame z hz).trans (hZeroFrame z (hKeep z hz))

/-- Bound the slab clock including the single initialization of every cell. -/
theorem oracleLightHighNativeSlab_time
    {lim : Limits} {P : Program} {d t pZero pSweep pFill pPass ctx passes hi requests runs : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {passBody : Stmt}
    (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop) (fuel : ℕ → ℕ)
    (hZero : P[pZero]? = some (selectorHighSignedRunZeroBody pFill))
    (hSweep : P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass))
    (hFill : P[pFill]? = some fillBody) (hPass : P[pPass]? = some passBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFit : hi+requests*runs ≤ lim.space)
    (hDepth : d+1 < lim.depth)
    (hFirst : ∀ mem live, r ⊆ live → (∀ z, Outside hi (requests*runs) z → mem z = μ z) →
      OracleWalshInitializedRange live hi (requests*runs : ℕ) → Ready 0 mem live)
    (hRun : Exec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
      ⟨frame [ctx,passes,hi,requests,runs],μ⟩ out t)
    (hStep : ∀ j < passes, ∀ mem after work live, Ready j mem live →
      OracleWalshInitializedRange live hi (requests*runs : ℕ) →
      Exec lim P (d+2) passBody ⟨frame [ctx,j,hi],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+2) passBody
        ⟨frame [ctx,j,hi],mem⟩ after work live next ∧
        Ready (j+1) after.mem next ∧ work ≤ fuel j) :
    t ≤ fillTime (requests*runs)+31 + ∑ j ∈ Finset.range passes, (13+fuel j) := by
  unfold oracleLightHighNativeSlabBody at hRun
  cases hRun with | seq first second =>
  cases first with | @call _ _ mid _ _ _ _ zeroWork hArgs hCode hCallDepth first =>
  rw [hZero,Option.some.injEq] at hCode
  subst_vars
  have hRunZero : Exec lim P (d+1) (selectorHighSignedRunZeroBody pFill)
      ⟨frame [hi,requests,runs],μ⟩ mid zeroWork := first
  obtain ⟨live,hZeroTrack,hZeroSpan⟩ := selectorHighSignedRunZero_initialized (ready := r) hFill hRunZero
  obtain ⟨code,hCode,ref,hCost,hExec,_,_,hZeroFrame⟩ :=
    selectorHighSignedRunZero_meets (d := d+1) (μ := μ) hZero hFill hSpace hFit hDepth
  rw [hZero,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRunZero hExec
  have hSpan : OracleWalshInitializedRange live hi (requests*runs : ℕ) := by
    simpa only [OracleWalshInitializedRange,Nat.cast_mul] using hZeroSpan
  cases second with | @call _ _ last _ _ _ _ sweepWork hArgs' hCode hCallDepth' second =>
  rw [hSweep,Option.some.injEq] at hCode
  subst_vars
  have hRunSweep : Exec lim P (d+1) (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [ctx,passes,hi],mid.mem⟩ last sweepWork := by
    simpa [frame,Expr.val,Function.update_of_ne] using second
  let Inv j mem := ∃ live, Ready j mem live ∧ OracleWalshInitializedRange live hi (requests*runs : ℕ)
  have hInitial : Inv 0 mid.mem := ⟨live,hFirst _ _ hZeroTrack.keeps hZeroFrame hSpan,hSpan⟩
  have hSweepCost := oracleLightHighNativeShiftSweep_time Inv fuel hPass hInitial hRunSweep (by
    rintro j hj mem after work ⟨known,hReady,hSpan⟩ hExec
    obtain ⟨next,hTrack,hNext,hCost⟩ := hStep j hj mem after work known hReady hSpan hExec
    exact ⟨hCost,next,hNext,hSpan.mono hTrack.keeps⟩)
  change (5+zeroWork)+(5+sweepWork) ≤ _
  omega

/-- The native high slab has one signed-run window per block-major
request. Clearing it costs one logarithmic factor over the request count. -/
theorem oracleLightHighNativeSlabFill_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OracleInst) (hp : 0 < x.p),
      1 ≤ x.n → x.s = fullFoldWitnessBlock x.n →
      3*(oracleUnitPackedLayout x 0 hp).middleBits ≤ Nat.log 2 x.n+1 →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      ((fillTime (x.len*(2*(M+k)+1))+31 : ℕ) : ℝ) ≤
        C*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent+δ) := by
  obtain ⟨A,hA,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow
    1 2 1 1 1 δ (by decide) (by norm_num) hδ
  refine ⟨234*A+37,by positivity,?_⟩
  intro x hp hn hs hMiddle M k
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < x.n := zero_lt_one.trans_le hnR
  have hCap : (x.n : ℝ) ≤ (x.n : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
  have hScalar : Nat.log 2 x.n+1 ≤
      selectorTensorPreparedScalarCoeff 1 2 1 1 (Nat.log 2 x.n).succ := by
    simp only [selectorTensorPreparedScalarCoeff]
    omega
  have hLog : ((Nat.log 2 x.n+1 : ℕ) : ℝ) ≤ A*(x.n : ℝ)^δ :=
    (Nat.cast_le.mpr hScalar).trans (hCoeff _ _ hnR (by omega) hCap)
  have hMiddle' : 3*M ≤ Nat.log 2 x.n+1 := hMiddle
  have hMiddleR : 3*(M : ℝ) ≤ ((Nat.log 2 x.n+1 : ℕ) : ℝ) := by exact_mod_cast hMiddle'
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*(Nat.log 2 x.n+1) := by
    apply Nat.ceil_le.mpr
    push_cast at hMiddleR ⊢
    linarith only [hMiddleR,Nat.cast_nonneg (α := ℝ) M]
  have hRuns : 2*(M+k)+1 ≤ 9*(Nat.log 2 x.n+1) := by
    unfold k
    omega
  have hRunsR : ((2*(M+k)+1 : ℕ) : ℝ) ≤ 9*(A*(x.n : ℝ)^δ) :=
    (show ((2*(M+k)+1 : ℕ) : ℝ) ≤ 9*((Nat.log 2 x.n+1 : ℕ) : ℝ) by
      exact_mod_cast hRuns).trans (mul_le_mul_of_nonneg_left hLog (by norm_num))
  have hLen : (x.len : ℝ) ≤ 2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have heq : x.len = walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n := by
      unfold OracleInst.len walshNativeBlockCount
      rw [hs,mul_assoc]
    rw [heq]
    exact selectorWitnessBlockMajorRequests_le hn
  have hPhase : 0 ≤ 3-fullFoldWitnessBlockExponent+δ := by
    norm_num [fullFoldWitnessBlockExponent]
    linarith
  have hOne : 1 ≤ (x.n : ℝ)^(3-fullFoldWitnessBlockExponent+δ) :=
    Real.one_le_rpow hnR hPhase
  have hProduct := mul_le_mul hLen hRunsR (by positivity) (by positivity)
  have hWidth : (x.len : ℝ)*((2*(M+k)+1 : ℕ) : ℝ) ≤
      18*A*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent+δ) := by
    refine hProduct.trans_eq ?_
    rw [Real.rpow_add hnPos]
    ring
  change (((13*(x.len*(2*(M+k)+1))+6)+31 : ℕ) : ℝ) ≤ _
  push_cast at hWidth ⊢
  nlinarith only [hWidth,hOne]

/-- The native high slab fits the tile exponent whenever that exponent
also covers the block-major initialization with its logarithmic window. -/
theorem oracleLightHighNativeCleanedSlab_le {w : ℕ} (S : Setting w) (cover passOverhead : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {lim : Limits} {P : Program}
      {d t pZero pSweep pFill pPass ctx passes hi : ℕ}
      {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {passBody : Stmt}
      (x : OracleInst) (hp : 0 < x.p)
      (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop) (tiles : ℕ → ℕ) (budget C : ℝ),
      1 ≤ x.n → x.s = fullFoldWitnessBlock x.n →
      3*(oracleUnitPackedLayout x 0 hp).middleBits ≤ Nat.log 2 x.n+1 →
      3-fullFoldWitnessBlockExponent+1/1000 ≤ budget →
      passes ≤ cover*(Nat.log 2 x.n+1)^2 →
      (∑ q ∈ Finset.range passes, (tiles q : ℝ)) ≤ C*(x.n : ℝ)^budget →
      P[pZero]? = some (selectorHighSignedRunZeroBody pFill) →
      P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass) →
      P[pFill]? = some fillBody → P[pPass]? = some passBody →
      (lim.space : ℤ) ≤ lim.word → d+1 < lim.depth →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let runs := 2*(M+k)+1
      hi+x.len*runs ≤ lim.space →
      (∀ mem live, r ⊆ live → (∀ z, Outside hi (x.len*runs) z → mem z = μ z) →
        OracleWalshInitializedRange live hi (x.len*runs : ℕ) → Ready 0 mem live) →
      Exec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
        ⟨frame [ctx,passes,hi,x.len,runs],μ⟩ out t →
      (∀ j < passes, ∀ mem after work live, Ready j mem live →
        OracleWalshInitializedRange live hi (x.len*runs : ℕ) →
        Exec lim P (d+2) passBody ⟨frame [ctx,j,hi],mem⟩ after work →
        ∃ next, OracleNativeInitializedExec lim P (d+2) passBody
          ⟨frame [ctx,j,hi],mem⟩ after work live next ∧
          Ready (j+1) after.mem next ∧ work ≤ passOverhead+(7+stepsPerStep S.disp*81)+tiles j) →
      (t : ℝ) ≤ (K+C)*(x.n : ℝ)^budget := by
  obtain ⟨A,hA,hFillRate⟩ := oracleLightHighNativeSlabFill_le (1/1000) (by norm_num)
  obtain ⟨B,hB,hShiftRate⟩ := selectorHighCleanedShiftTotal_le S cover (13+passOverhead) 1 (1/1000)
    (by norm_num) (by norm_num)
  refine ⟨A+B,by positivity,?_⟩
  intro lim P d t pZero pSweep pFill pPass ctx passes hi μ out r passBody x hp
    Ready tiles budget C hn hs hMiddle hBudget hCount hTiles hZero hSweep hFill hPass
    hSpace hDepth M k runs hFit hFirst hRun hStep
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hExponent : (1/1000 : ℝ) ≤ budget := by
    norm_num [fullFoldWitnessBlockExponent] at hBudget
    linarith
  have hClock := oracleLightHighNativeSlab_time Ready (fun q => passOverhead+(7+stepsPerStep S.disp*81)+tiles q)
    hZero hSweep hFill hPass hSpace hFit hDepth hFirst hRun hStep
  have hClockR : (t : ℝ) ≤ ((fillTime (x.len*runs)+31 : ℕ) : ℝ) +
      ∑ q ∈ Finset.range passes, ((13+passOverhead+(7+stepsPerStep S.disp*81)+tiles q : ℕ) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_assoc] using hClock)
  have hFillBound : ((fillTime (x.len*runs)+31 : ℕ) : ℝ) ≤ A*(x.n : ℝ)^budget :=
    (hFillRate x hp hn hs hMiddle).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hBudget) hA)
  have hShifts := hShiftRate x.n budget C x.n passes tiles hnR (by omega)
    (by rw [Real.rpow_one]) hExponent hCount hTiles
  exact hClockR.trans (by
    convert add_le_add hFillBound hShifts using 1
    ring)

/-- One shift pass contributes exactly its matching original request.
The source index is the shift-local flat signed-run ordinal. -/
theorem selectorHighScatter_oneShift_lcmSum
    {w total requests groups dim H : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (hi : ℕ) (rowValue : (x : Fin (requests*(2*dim+1))) → ↥(route x) → ℤ)
    (high : Fin requests → Fin (2*dim+1) → ℤ)
    (hTarget : ∀ r, r.target = selectorHighSignedRunTarget hi
      (finProdFinEquiv.symm ((ownerRouteIncidencePairEquiv route) (scheduled r)).1))
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hReadout : ∀ q r,
      (∑ g : ↥(route (finProdFinEquiv (q,r))), rowValue (finProdFinEquiv (q,r)) g) =
        (Nat.lcmUpto H : ℤ) * high q r)
    (q : Fin requests) (r : Fin (2*dim+1)) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (selectorHighSignedRunTarget hi (q,r))) =
      (Nat.lcmUpto H : ℤ)*high q r := by
  classical
  let target (x : Fin (requests*(2*dim+1))) :=
    selectorHighSignedRunTarget hi ((finProdFinEquiv (m := requests) (n := 2*dim+1)).symm x)
  let z := selectorHighSignedRunTarget hi (q,r)
  let x := finProdFinEquiv (q,r)
  let point : {u // target u = z} := ⟨x,by
    change selectorHighSignedRunTarget hi (finProdFinEquiv.symm (finProdFinEquiv (q,r))) =
      selectorHighSignedRunTarget hi (q,r)
    rw [Equiv.symm_apply_apply]⟩
  let : Unique {u // target u = z} := ⟨⟨point⟩,fun u => by
    apply Subtype.ext
    exact ((selectorHighSignedRunTarget_injective hi).comp finProdFinEquiv.symm.injective)
      (u.property.trans point.property.symm)⟩
  rw [selectorHighScatter_sum_ownerCSR jobs route scheduled target rowValue hTarget hValue z,
    Fintype.sum_unique]
  exact hReadout q r

/-- Immutable slab cells survive per-job preparation. The raw dispatcher
therefore adds its contribution to the incoming slab, even after a
previous shift batch has already populated it. -/
theorem selectorHighScatter_dispatch_step {w total : ℕ} {S : Setting w}
    {d pos stack : ℕ} {body : Stmt} {σ : State}
    {initial mid next : ℤ → BitVec w} (jobs : ℕ → SelectorTileScheduledJob w)
    (tracked : Set ℤ) (immutable : Set ℕ)
    (hStart : Start S d body σ pos stack initial)
    (hTrack : ∀ z ∈ tracked, Limits.Addr S.lim z ∧ z.toNat ∈ immutable)
    (hMid : ∀ z, Limits.Addr S.lim z → z.toNat ∈ immutable →
      mid z = BitVec.ofInt w (σ.mem z.toNat))
    (hEffect : ∀ z ∈ tracked, next z = mid z +
      BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z)) :
    ∀ z ∈ tracked, next z = initial z +
      BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z) := by
  intro z hz
  obtain ⟨ha,hi⟩ := hTrack z hz
  rw [hEffect z hz,hMid z ha hi,hStart.toFramed.rel.read ha]

/-- The physical ID writer and selected matrix entries certify the canonical
coverage used by the staged dispatcher, at the same flat slab offsets. -/
theorem selectorHighPackedCoverage_fromRoute
    {w total width groups : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (route : Fin width → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : ∀ z, ↥(route z) → ℤ)
    {lim : Limits} (mem : Fin total → ℕ → ℤ)
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hValue : ∀ r, r.value = rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2) :
    let cover := scheduled.trans (ownerRouteIncidencePairEquiv route)
    ∀ t : Fin total, ∀ k : Fin (jobs t.val).b.count,
      let owner := cover ⟨t,k⟩
      (jobs t.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs t.val).A*(jobs t.val).B) ((jobs t.val).rows k.val) ((jobs t.val).cols k.val) =
        rowValue owner.1 owner.2 := by
  intro cover t k
  have hRecord := congrArg Prod.fst (ownerRouteIncidencePairEquiv_record route (scheduled ⟨t,k⟩))
  simp only [selectorHighOwnerCSRRankPair,dif_pos (scheduled ⟨t,k⟩).isLt] at hRecord
  have hRequest : ((ownerRouteIncidenceVector route).get (scheduled ⟨t,k⟩)).1 =
      (cover ⟨t,k⟩).1 := Fin.ext hRecord
  refine ⟨?_,hValue ⟨t,k⟩⟩
  rw [← hRequest,← hRouted ⟨t,k⟩]
  exact ((hReady t).1 k.val k.isLt).2.symm

/-- Instantiate the shared-slab target from the real route writer's
emitted ID memory and the same CSR occurrence assigned by the manifest. -/
theorem selectorHighScatter_oneShift_fromRoute
    {w total requests groups dim H : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (hi : ℕ) (rowValue : (x : Fin (requests*(2*dim+1))) → ↥(route x) → ℤ)
    (high : Fin requests → Fin (2*dim+1) → ℤ)
    {lim : Limits} (mem : Fin total → ℕ → ℤ)
    (hBase : ∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ))
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hReadout : ∀ q r,
      (∑ g : ↥(route (finProdFinEquiv (q,r))), rowValue (finProdFinEquiv (q,r)) g) =
        (Nat.lcmUpto H : ℤ) * high q r)
    (q : Fin requests) (r : Fin (2*dim+1)) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (selectorHighSignedRunTarget hi (q,r))) =
      (Nat.lcmUpto H : ℤ)*high q r := by
  refine selectorHighScatter_oneShift_lcmSum jobs route scheduled hi rowValue high ?_ hValue hReadout q r
  intro row
  have hRecord := congrArg Prod.fst (ownerRouteIncidencePairEquiv_record route (scheduled row))
  simp only [selectorHighOwnerCSRRankPair,dif_pos (scheduled row).isLt] at hRecord
  have hRequest :
      ((ownerRouteIncidenceVector route).get (scheduled row)).1 =
        ((ownerRouteIncidencePairEquiv route) (scheduled row)).1 := Fin.ext hRecord
  rw [← hRequest]
  exact selectorHighJobRouteReady_signedRunTarget jobs hi route scheduled mem hBase hReady hRouted row

/-- The emitted route IDs and the owner readout give the physical
dictionary contribution at the accumulator's request-major address. -/
theorem oracleLightPhysicalHighDictionaryPass_fromRoute
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {w total groups : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
      (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
      (jobs : ℕ → SelectorTileScheduledJob w)
      (route : Fin (x.len*runs) → Finset (Fin groups))
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (hi : ℕ) (rowValue : (r : Fin (x.len*runs)) → ↥(route r) → ℤ)
      (lim : Limits) (mem : Fin total → ℕ → ℤ),
    let observe (q : Fin x.len) (r : Fin runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) phaseMasks sourceGates
    (∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ)) →
    (∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t)) →
    (∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ)) →
    (∀ r, r.value = rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2) →
    (∀ q r, (∑ g ∈ (route (finProdFinEquiv (q,r))).attach, rowValue (finProdFinEquiv (q,r)) g) =
      observe q r) →
    ∀ (q : Fin x.len) (r : Fin runs),
      (∑ b ∈ Finset.range total, (jobs b).contribution ((hi+q.val*runs+r.val : ℕ) : ℤ)) =
        observe q r := by
  intro M k runs plan position i j jobs route scheduled hi rowValue lim mem observe
    hBase hReady hRouted hValue hReadout q r
  have hAddr : selectorHighSignedRunTarget hi (q,r) = ((hi+q.val*runs+r.val : ℕ) : ℤ) := by
    unfold selectorHighSignedRunTarget selectorHighCountRunCell
    rw [selectorTranslatedRunRank_val]
    simp [runs,Nat.add_assoc]
  have h := selectorHighScatter_oneShift_fromRoute (H := 0) jobs route scheduled hi rowValue
    observe mem hBase hReady hRouted hValue (fun q r => by
      simpa only [Finset.attach_eq_univ, walshRedistribution_lcm_zero, Nat.cast_one, one_mul]
        using hReadout q r) q r
  simpa only [hAddr, walshRedistribution_lcm_zero, Nat.cast_one, one_mul] using h

set_option maxHeartbeats 1000000 in
/-- Execute the packed physical shift and extend the completed-shift slab invariant. -/
theorem oracleLightPhysicalHighPackedShift_dispatch
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi groups base total tail : ℕ}
    {allowed : ℕ → Bool}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hMiddle : ∀ q : Fin x.len,
      3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let width := x.len*runs
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done →
    ∀ (jobs : ℕ → SelectorTileScheduledJob w) (rows desc record : ℕ → ℕ)
      (route : Fin width → Finset (Fin groups))
      (coefficient : ∀ z, ↥(route z) → ℤ)
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (routeMem : Fin total → ℕ → ℤ),
    ∀ (keep : ℕ → Prop)
    (hKeep : ∀ a, keep a → 81 ≤ a) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hCursor : SelectorTileBatchDispatchCursor initial base total 0)
    (hInit : ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
      Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack initial ∧
      (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim)
    (hLayout : ∀ j < total, SelectorHighPackedTilePlacement S (jobs j) (rows j) (desc j)
      (record j) hi width keep)
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep z.toNat)
    (hArgs : ∀ j < total, ∀ k : Fin 6,
      initial ((record j+k.val : ℕ) : ℤ) = BitVec.ofInt w
        ([rows j,desc j,(jobs j).ids.toNat,(jobs j).b.results.toNat,(jobs j).b.count,hi] : List ℤ)[k.val])
    (hRouteReady : ∀ j : Fin total, SelectorHighJobRouteReady (jobs j.val) S.lim (routeMem j))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      routeMem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hValue : ∀ r, r.value =
      coefficient ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (initialized : Set ℤ)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack initialized)
    (hZero : cZERO ∈ initialized) (hNeg : cNEG ∈ initialized)
    (hMailbox : (64 : ℤ) ∈ initialized)
    (hSlabLive : OracleWalshInitializedRange initialized hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange initialized (record j) 6 ∧
      OracleWalshInitializedRange initialized (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange initialized (jobs j).b.results.toNat (jobs j).b.count)
    ,
    let observe (q : Fin x.len) (r : Fin runs) (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ q r, initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ p ∈ done, observe q r p)) →
    (∀ q r, (∑ g : ↥(route (finProdFinEquiv (q,r))), |coefficient (finProdFinEquiv (q,r)) g|) ≤
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn plan position
        current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) →
    (∀ q r, (∑ g : ↥(route (finProdFinEquiv (q,r))), coefficient (finProdFinEquiv (q,r)) g) =
      observe q r current) →
    let kernel := selectorHighStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighStagedTileFuel S (jobs j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    ∃ out slack, slack ≤ budget ∧
      EndStatement.exec S.code (tail+2+budget) before.length initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ (q : Fin x.len) (r : Fin runs), out ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ insert current done, observe q r p)) ∧
      (∀ a, keep a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  classical
  intro M k runs width plan position hLeft hRight done current hFresh jobs rows desc record
    route coefficient scheduled routeMem keep hKeep hHi hBase hRows hSpace hw hTop hCursor hInit
    hLayout hInput hInputKeep hArgs hRouteReady hRouted hValue hProc hCalls hDescCode hEntry
    hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth initialized hFrame hZero hNeg
    hMailbox hSlabLive hTileLive observe hInitial hMass hReadout kernel code hCode hBelow requests coreFuel budget
  have hWordMass := oracleLightPhysicalHighPackedShift_word S hp hn source hi initial hWord hMiddle
    plan position hLeft hRight done current hFresh route coefficient hInitial hMass
  have hRoute := selectorHighPackedCoverage_fromRoute jobs route scheduled coefficient routeMem
    hRouteReady hRouted hValue
  obtain ⟨out,slack,hSlack,hRun,hValues,hKeep',hCursor',hFinal⟩ :=
    selectorHighCompiledPackedTiles S (d := d) (tail := tail) before after initial jobs rows desc record
      route coefficient (scheduled.trans (ownerRouteIncidencePairEquiv route)) keep hKeep hHi hBase
      hRows hSpace hw hTop hCursor hInit hLayout hInput hInputKeep hArgs hRoute hProc hCalls
      hDescCode hEntry hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth
      initialized hFrame hZero hNeg hMailbox hSlabLive hTileLive hWordMass hCode hBelow
  refine ⟨out,slack,hSlack,hRun,?_,hKeep',hCursor',hFinal⟩
  intro q r
  have hAddr : (hi+q.val*runs+r.val : ℕ) = hi+(finProdFinEquiv (q,r)).val := by
    change _ = hi+(r.val+runs*q.val)
    rw [Nat.mul_comm]
    omega
  rw [hAddr,hValues,hInitial,hReadout,← BitVec.ofInt_add,Finset.sum_insert hFresh,add_comm]

open Classical in
/-- A prepared tile's actual requested matrix entry is its owner
coefficient contraction. The left selector vanishes on padding. -/
theorem selectorHighScheduledRow_ownerValue
    {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (r : SelectorScheduledRow (total := total) jobs)
    {B G Q Tag Job : Type*} {K : G → Type*}
    [Fintype B] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (q : Q) (g : ↥(route q)) (c : Job)
    (inner : K g.val ↪ (Fin (jobs r.1.val).p.depth → Fin (jobs r.1.val).p.inner))
    (hLeft : ∀ k, (jobs r.1.val).A ((jobs r.1.val).rows r.2.val) (inner k) =
      if select q g.val k then 1 else 0)
    (hPad : ∀ k ∉ Set.range inner, (jobs r.1.val).A ((jobs r.1.val).rows r.2.val) k = 0)
    (hRight : ∀ k, (jobs r.1.val).B (inner k) ((jobs r.1.val).cols r.2.val) =
      alignedCompressedOwnerValue copied key (fun b => value b (request q) c) g.val k) :
    r.value = alignedOwnerCoefficientProduct copied key route request select value g.val
      (request q) ⟨q,g.property,rfl⟩ c := by
  let left : Matrix {u // g.val ∈ route u ∧ request u = request q} (K g.val) ℤ :=
    fun u k => if select u.val g.val k then 1 else 0
  let right : Matrix (K g.val) Job ℤ :=
    fun k j => alignedCompressedOwnerValue copied key (fun b => value b (request q) j) g.val k
  let row : {u // g.val ∈ route u ∧ request u = request q} := ⟨q,g.property,rfl⟩
  change ((jobs r.1.val).A * (jobs r.1.val).B) ((jobs r.1.val).rows r.2.val)
    ((jobs r.1.val).cols r.2.val) = (left * right) row c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective inner inner.injective
  · intro k hk
    rw [hPad k hk,zero_mul]
  · intro k
    rw [hLeft k,hRight k]

/-- Check that each nonprivate query letter agrees with the
representative. A zero query letter permits any representative letter. -/
def selectorHighRepresentativeCompatibilityBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 2) (
    .ite (M (v 0 +' v 4) =' k 0) .skip
      (.ite (M (v 0 +' v 4) =' M (v 1 +' v 4)) .skip (.set 3 (k 0)))) ;;
  .set 0 (v 3)

theorem selectorHighRepresentativeCompatibility_meets
    {lim : Limits} {P : Program} {d entry query base width : ℕ} {μ : ℕ → ℤ}
    (q b : ℕ → ℤ)
    (he : P[entry]? = some selectorHighRepresentativeCompatibilityBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hQuery : query+width ≤ lim.space) (hBase : base+width ≤ lim.space)
    (hQData : ∀ i < width, μ (query+i) = q i ∧ |q i| ≤ lim.word)
    (hBData : ∀ i < width, μ (base+i) = b i ∧ |b i| ≤ lim.word) :
    Meets lim P entry d [query,base,width] μ (32*width+12)
      (fun ret out => ret = (if ∀ i < width, q i = 0 ∨ q i = b i then 1 else 0) ∧ out = μ) := by
  classical
  let valid (n : ℕ) := ∀ i < n, q i = 0 ∨ q i = b i
  let flag (n : ℕ) : ℤ := if valid n then 1 else 0
  let args (n : ℕ) : List ℤ := [query,base,width,flag n,n]
  let Inv (n : ℕ) (s : State) := s = ⟨frame (args n),μ⟩
  have hFlag (i : ℕ) : |flag i| ≤ lim.word := by unfold flag; split <;> simp <;> omega
  have hNext (i : ℕ) : valid (i+1) ↔ valid i ∧ (q i = 0 ∨ q i = b i) := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
    · rintro ⟨h,hNew⟩ j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hLt
      · exact hNew
      · exact h j hLt
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighRepresentativeCompatibilityBody
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := 32*width+6) (Ends.for (i := 4) (hi := v 2) (T := 32*width+6) (Q := Inv width) Inv width 24 ?_ ?_ ?_ ?_
    (hWidth) (by change width*32+6 ≤ 32*width+6; omega)) ?_ ?_
  · change Inv 0 ⟨Function.update (frame (setLocal [↑query,↑base,↑width] 3 1)) 4 0, μ⟩
    unfold Inv
    rw [update_frame_setLocal]
    simp [args,flag,valid,setLocal]
  · intro i _ hi _ h
    cases h
    have hQAddr : ((query : ℤ)+i).toNat = query+i := by omega
    have hBAddr : ((base : ℤ)+i).toNat = base+i := by omega
    obtain ⟨hQ,hQFit⟩ := hQData i hi
    obtain ⟨hB,hBFit⟩ := hBData i hi
    refine Ends.iteLast ?_ ?_ (by light_side [args,hQAddr,hQ]) (by light_time)
    · intro h
      have hz : q i = 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval,hQAddr,hQ] using h
      have hSame : flag (i+1) = flag i := by simp only [flag,hNext,hz,true_or,and_true]
      exact Ends.skip (by simp [Inv,args,hSame,setLocal,update_frame_setLocal])
    · intro h
      have hnz : q i ≠ 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval,hQAddr,hQ] using h
      refine Ends.iteLast ?_ ?_ (by light_side [args,hQAddr,hQ,hBAddr,hB]) (by light_time)
      · intro hEq
        have he : q i = b i := by simpa [args,Cond.Holds,Expr.val,Op.eval,hQAddr,hBAddr,hQ,hB] using hEq
        have hSame : flag (i+1) = flag i := by simp only [flag,hNext,he,or_true,and_true]
        exact Ends.skip (by simp [Inv,args,hSame,setLocal,update_frame_setLocal])
      · intro hEq
        have he : q i ≠ b i := by simpa [args,Cond.Holds,Expr.val,Op.eval,hQAddr,hBAddr,hQ,hB] using hEq
        have hZero : flag (i+1) = 0 := by simp [flag,hNext,hnz,he]
        exact Ends.setTo 0 (by simp [Inv,args,hZero,setLocal,update_frame_setLocal])
          (by light_side) (by light_time)
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    cases h
    light_side [args]
  · intro s h
    cases h
    exact Ends.setTo (flag width) ⟨rfl,rfl⟩ (by light_side [args,hFlag]) (by light_time)
  · norm_num [Expr.cost]; omega

/-- Test compatibility, the exact number of resolved private sites, and
then the owner selected for this representative. -/
def selectorHighRepresentativeGateBody (pCompatible pOwner : ℕ) : Stmt :=
  .call pCompatible [v 0,v 1,v 2] 8 ;;
  .ite (v 8 =' k 0) (.set 0 (k 0)) (
    .ite (v 3 -' v 4 =' v 5)
      (.call pOwner [v 0,v 1,v 6] 8 ;;
        .ite (v 8 =' v 7) (.set 0 (k 1)) (.set 0 (k 0)))
      (.set 0 (k 0)))

theorem selectorHighRepresentativeGate_meets
    {lim : Limits} {P : Program}
    {d entry pCompatible pOwner query base width qPrivate bPrivate order ctx expected ownerTick : ℕ}
    {μ : ℕ → ℤ} {compatible : Prop} [Decidable compatible] (owner : ℤ)
    (he : P[entry]? = some (selectorHighRepresentativeGateBody pCompatible pOwner))
    (hDepth : d < lim.depth) (hOne : 1 ≤ lim.word)
    (_hQ : (query : ℤ) ≤ lim.word) (_hB : (base : ℤ) ≤ lim.word) (_hWidth : (width : ℤ) ≤ lim.word)
    (hQP : (qPrivate : ℤ) ≤ lim.word) (hBP : (bPrivate : ℤ) ≤ lim.word)
    (_hOrder : (order : ℤ) ≤ lim.word)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (_hExpected : (expected : ℤ) ≤ lim.word)
    (hCompatible : Meets lim P pCompatible (d+1) [query,base,width] μ (32*width+12)
      (fun ret out => ret = (if compatible then 1 else 0) ∧ out = μ))
    (hOwner : compatible → qPrivate = bPrivate+order →
      Meets lim P pOwner (d+1) [query,base,ctx] μ ownerTick
        (fun ret out => ret = owner ∧ |owner| ≤ lim.word ∧ out = μ)) :
    Meets lim P entry d [query,base,width,qPrivate,bPrivate,order,ctx,expected] μ
      (32*width+ownerTick+60)
      (fun ret out => ret = (if compatible ∧ qPrivate = bPrivate+order ∧ owner = expected then 1 else 0)
        ∧ out = μ) := by
  have hDiff : |((qPrivate : ℤ)-bPrivate)| ≤ lim.word := by rw [abs_le]; omega
  apply Meets.of_body he
  unfold selectorHighRepresentativeGateBody
  light_call hCompatible with ret mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  refine Ends.iteLast ?_ ?_ (by split <;> light_side) (by light_time)
  · intro h
    have hn : ¬ compatible := by simpa [Cond.Holds,Expr.val,setLocal] using h
    exact Ends.setTo 0 ⟨by simp [hn],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hc : compatible := by simpa [Cond.Holds,Expr.val,setLocal] using h
    refine Ends.iteLast ?_ ?_ (by light_side [setLocal]) (by light_time)
    · intro h
      have heq : qPrivate = bPrivate+order := by
        have hx : ((qPrivate : ℤ)-bPrivate) = order := by
          simpa [Cond.Holds,Expr.val,Op.eval,setLocal] using h
        omega
      have hOwnerCall := hOwner hc heq
      light_call hOwnerCall with ret mid hPost
      obtain ⟨rfl,hOwnerWord,rfl⟩ := hPost
      refine Ends.iteLast ?_ ?_ (by light_side [setLocal]) (by light_time)
      · intro h
        have hSame : ret = expected := by simpa [Cond.Holds,Expr.val,setLocal] using h
        exact Ends.setTo 1 ⟨by simp [hc,heq,hSame],rfl⟩ (by light_side) (by light_time)
      · intro h
        have hNe : ret ≠ expected := by simpa [Cond.Holds,Expr.val,setLocal] using h
        exact Ends.setTo 0 ⟨by simp [hc,heq,hNe],rfl⟩ (by light_side) (by light_time)
    · intro h
      have hne : qPrivate ≠ bPrivate+order := by
        have hx : ((qPrivate : ℤ)-bPrivate) ≠ order := by
          simpa [Cond.Holds,Expr.val,Op.eval,setLocal] using h
        omega
      exact Ends.setTo 0 ⟨by simp [hne],rfl⟩ (by light_side) (by light_time)

theorem selectorHighAnchorLetterCode_injective : Function.Injective selectorHighAnchorLetterCode := by
  intro a b h
  cases a with
  | none => exact ((selectorHighAnchorLetterCode_eq_zero b).mp h.symm).symm
  | some a =>
    cases b with
    | none => exact (selectorHighAnchorLetterCode_eq_zero _).mp h
    | some b =>
      have hab : (finProdFinEquiv (finTwoEquiv.symm a.1,finTwoEquiv.symm a.2)).val =
          (finProdFinEquiv (finTwoEquiv.symm b.1,finTwoEquiv.symm b.2)).val := by
        simp only [selectorHighAnchorLetterCode] at h
        omega
      have hp := finProdFinEquiv.injective (Fin.ext hab)
      exact congrArg some (Prod.ext
        (finTwoEquiv.symm.injective (congrArg Prod.fst hp))
        (finTwoEquiv.symm.injective (congrArg Prod.snd hp)))

/-- The two arithmetic checks used by the gate characterize a
descendant at the requested number of newly resolved sites. -/
theorem selectorHighRepresentativeOrder_iff {I : Type*} [Fintype I] [DecidableEq I]
    (q b : I → Option (Bool × Bool)) (order : ℕ) :
    ((∀ i, selectorHighAnchorLetterCode (q i) = 0 ∨
      selectorHighAnchorLetterCode (q i) = selectorHighAnchorLetterCode (b i)) ∧
      (alignedBasePrivateSites q).card = (alignedBasePrivateSites b).card+order) ↔
    AlignedDescends q b ∧ ((alignedBasePrivateSites q) \ alignedBasePrivateSites b).card = order := by
  have hc : (∀ i, selectorHighAnchorLetterCode (q i) = 0 ∨
      selectorHighAnchorLetterCode (q i) = selectorHighAnchorLetterCode (b i)) ↔ AlignedDescends q b := by
    constructor
    · intro h i label hq
      rcases h i with h0 | he
      · have := (selectorHighAnchorLetterCode_eq_zero _).mp h0
        simp [hq] at this
      · rw [← selectorHighAnchorLetterCode_injective he]
        exact hq
    · intro h i
      cases he : q i with
      | none => exact Or.inl ((selectorHighAnchorLetterCode_eq_zero _).mpr rfl)
      | some p => exact Or.inr (congrArg selectorHighAnchorLetterCode (h i p he).symm)
  rw [hc]
  constructor
  · rintro ⟨h,hCount⟩
    rw [Finset.card_sdiff_of_subset (alignedDescends_private_subset h),hCount,Nat.add_sub_cancel_left]
    exact ⟨h,rfl⟩
  · rintro ⟨h,hCount⟩
    refine ⟨h,?_⟩
    rw [Finset.card_sdiff_of_subset (alignedDescends_private_subset h)] at hCount
    have hSub := Finset.card_le_card (alignedDescends_private_subset h)
    omega

/-- The packed gate's letter and private-count tests recognize precisely the
anchor range used by the rank-major readout. -/
theorem selectorHighRepresentativeOrder_iff_mem_range
    {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base}) :
    ((∀ i, selectorHighAnchorLetterCode (query i) = 0 ∨
      selectorHighAnchorLetterCode (query i) = selectorHighAnchorLetterCode (base.val i)) ∧
      (alignedBasePrivateSites query).card = (alignedBasePrivateSites base.val).card+order) ↔
    base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) := by
  rw [selectorHighRepresentativeOrder_iff, alignedAnchorCappedBase_mem_range]
  have hcompl (word : I → Option (Bool × Bool)) :
      ordinaryLeafSites word = (alignedBasePrivateSites word)ᶜ := by
    ext i
    cases h : word i <;> simp [ordinaryLeafSites, alignedBasePrivateSites, h]
  constructor <;> rintro ⟨hDesc, hCount⟩ <;> refine ⟨hDesc, ?_⟩
  · rw [hcompl base.val, hcompl query, Finset.card_compl, Finset.card_compl]
    rw [Finset.card_sdiff_of_subset (alignedDescends_private_subset hDesc)] at hCount
    have hq := Finset.card_le_univ (alignedBasePrivateSites query)
    have hsub := Finset.card_le_card (alignedDescends_private_subset hDesc)
    omega
  · rw [hcompl base.val, hcompl query, Finset.card_compl, Finset.card_compl] at hCount
    rw [Finset.card_sdiff_of_subset (alignedDescends_private_subset hDesc)]
    have hq := Finset.card_le_univ (alignedBasePrivateSites query)
    have hsub := Finset.card_le_card (alignedDescends_private_subset hDesc)
    omega

/-- Cache the base-five index in the word immediately before the letters. -/
def selectorHighOwnerWordCacheBody (pPack : ℕ) : Stmt :=
  .call pPack [v 1,k 5,v 0] 2 ;;
  .store (v 0 -' k 1) (v 2)

theorem selectorHighOwnerWordCache_meets {lim : Limits} {P : Program}
    {d entry pPack src size : ℕ} {μ : ℕ → ℤ}
    (word : Fin size → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : 0 < src) (hFit : src+size ≤ lim.space)
    (hFive : 5 ≤ lim.word) (hCap : ((5^size : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin size, μ (src+i.val) = selectorHighAnchorLetterCode (word i)) :
    Meets lim P entry d [src,size] μ (50*size+65) (fun _ out =>
      out = Function.update μ (src-1) ((selectorHighOwnerWordEquiv size word).val : ℤ)) := by
  let letter : Fin 5 ≃ Option (Bool × Bool) :=
    (finSuccEquiv 4).trans (Equiv.optionCongr
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
  let digit := letter.symm ∘ word
  have hLetter (a : Option (Bool × Bool)) :
      ((letter.symm a).val : ℤ) = selectorHighAnchorLetterCode a := by
    cases a with
    | none => decide
    | some a =>
      obtain ⟨l,r⟩ := a
      cases l <;> cases r <;> decide
  have hDigits (i : Fin size) : μ (src+i.val) = ((digit i).val : ℤ) :=
    (hData i).trans (hLetter (word i)).symm
  have hRank : (finFunctionFinEquiv digit).val = (selectorHighOwnerWordEquiv size word).val := rfl
  have hVal : ((selectorHighOwnerWordEquiv size word).val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (selectorHighOwnerWordEquiv size word).isLt.le).trans hCap
  have hAddr : ((src : ℤ)-1).toNat = src-1 := by omega
  have hRun := selectorHighZetaPackDigits_meets (d := d+1) digit hPack hFit hSpace
    (by decide) hFive (by omega) hCap hDigits
  apply Meets.of_body he
  unfold selectorHighOwnerWordCacheBody
  light_call hRun with ret mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_store (src-1) ((selectorHighOwnerWordEquiv size word).val : ℤ) using hAddr,hRank
  rfl

/-- The cached rank word is initialized once all letters are readable. -/
theorem selectorHighOwnerWordCache_initialized {lim : Limits} {P : Program}
    {d t pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hRun : Exec lim P d (selectorHighOwnerWordCacheBody pPack) a b t)
    (hLetters : oracleLightDenseSpan ready (a.loc 0) (a.loc 1)) :
    OracleNativeInitializedExec lim P d (selectorHighOwnerWordCacheBody pPack)
      a b t ready (insert (a.loc 0-1) ready) := by
  unfold selectorHighOwnerWordCacheBody at hRun ⊢
  cases hRun with | seq hCall hStore =>
  cases hCall with | call hArgs hCode hDepth hExec =>
  rw [hPack,Option.some.injEq] at hCode
  cases hCode
  have hTrack := oracleLightHighZetaPackDigits_initialized hExec
    (by simpa [frame,Expr.val] using hLetters)
  cases hStore with | store hAddr hValue hDst =>
  exact .seq (.call hArgs (by simp [OracleNativeExpressionReads]) hPack hDepth hTrack)
    (by simpa [Expr.val,Op.eval,Function.update_of_ne] using
      (OracleNativeInitializedExec.store hAddr hValue hDst (by trivial) (by trivial) :
        OracleNativeInitializedExec lim P d _ _ _ _ ready _))

/-- Cache each scheduled word's rank using a directory of word pointers
and lengths. -/
def selectorHighOwnerWordCacheBatchBody (pCache : ℕ) : Stmt :=
  .for 3 (v 0) (.call pCache [M (v 1 +' v 3),M (v 2 +' v 3)] 4) ;;
  .set 0 (k 0)

theorem selectorHighOwnerWordCacheBatch_meets {lim : Limits} {P : Program}
    {d entry pCache pPack count ptr widths maxWidth : ℕ} {μ : ℕ → ℤ}
    (src size : ℕ → ℕ) (word : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerWordCacheBatchBody pCache))
    (hCache : P[pCache]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFive : 5 ≤ lim.word) (hPtr : ptr+count ≤ lim.space) (hWidths : widths+count ≤ lim.space)
    (hSrc : ∀ i < count, 0 < src i ∧ src i+size i ≤ lim.space)
    (hSize : ∀ i < count, size i ≤ maxWidth ∧ ((5^size i : ℕ) : ℤ) ≤ lim.word)
    (hDirs : ∀ i < count, μ (ptr+i) = src i ∧ μ (widths+i) = size i)
    (hData : ∀ i < count, ∀ j : Fin (size i),
      μ (src i+j.val) = selectorHighAnchorLetterCode (word i j))
    (hSep : ∀ i < count, ∀ j < count,
      src j-1 ≠ ptr+i ∧ src j-1 ≠ widths+i ∧ Outside (src i) (size i) (src j-1))
    (hDistinct : ∀ i < count, ∀ j < i, src j-1 ≠ src i-1) :
    Meets lim P entry d [count,ptr,widths] μ (count*(50*maxWidth+100)+20) (fun _ out =>
      (∀ i < count, out (src i-1) = ((selectorHighOwnerWordEquiv (size i) (word i)).val : ℤ)) ∧
      ∀ z, (∀ i < count, z ≠ src i-1) → out z = μ z) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, mem (src i-1) = ((selectorHighOwnerWordEquiv (size i) (word i)).val : ℤ)) ∧
    ∀ z, (∀ i < n, z ≠ src i-1) → mem z = μ z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerWordCacheBatchBody
  refine Ends.next (count*(50*maxWidth+100)+10)
    (Ends.forScratch [4] Inv count (50*maxWidth+90)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hPos,hFit⟩ := hSrc i hi
    obtain ⟨hW,hCap⟩ := hSize i hi
    have hReadP := (hInv.2 (ptr+i)
      (fun j hj => (hSep i hi j (by omega)).1.symm)).trans (hDirs i hi).1
    have hReadW := (hInv.2 (widths+i)
      (fun j hj => (hSep i hi j (by omega)).2.1.symm)).trans (hDirs i hi).2
    have hLetters (j : Fin (size i)) :
        mem (src i+j.val) = selectorHighAnchorLetterCode (word i j) := by
      rw [hInv.2 (src i+j.val) ?_]
      · exact hData i hi j
      · intro k hk
        have hOutside := (hSep i hi k (by omega)).2.2
        have hJ := j.isLt
        unfold Outside at hOutside
        omega
    have hAddrP : ((ptr : ℤ)+i).toNat = ptr+i := by omega
    have hAddrW : ((widths : ℤ)+i).toNat = widths+i := by omega
    have hCall := selectorHighOwnerWordCache_meets (d := d+1) (word i) hCache hPack
      hDepth hSpace hPos hFit hFive hCap hLetters
    refine Ends.callTo hCall ?_ (by light_side [hAddrP,hAddrW,hReadP,hReadW])
      (by omega) (by light_time)
    intro _ out hOut
    subst out
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hPrev
      · exact Function.update_self ..
      · simpa only [Function.update_of_ne (hDistinct i hi j hPrev)] using hInv.1 j hPrev
    · intro z hz
      simpa only [Function.update_of_ne (hz i (Nat.lt_succ_self i))] using
        hInv.2 z (fun j hj => hz j (Nat.lt_succ_of_lt hj))
  · intro _ _ h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count
      (show 1+(50*maxWidth+90)+7 ≤ 50*maxWidth+100 by omega)
    omega
  · omega

private theorem ownerPackDigits_mem_eq {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} (h : Exec lim P d selectorHighZetaPackDigitsBody a b t) :
    b.mem = a.mem := by
  have loop {dep time : ℕ} {s : Stmt} {first last : State}
      (he : Exec lim P dep s first last time)
      (hCode : s = .while (v 5 <' v 0)
        ((.set 3 (v 3 +' v 4 *' M (v 2 +' v 5)) ;; .set 4 (v 4 *' v 1)) ;;
          .set 5 (v 5 +' k 1))) : last.mem = first.mem := by
    induction he with
    | whileFalse => rfl
    | whileTrue _ _ hStep _ _ ih =>
      cases hCode
      cases hStep with | seq hRound hInc =>
      cases hRound with | seq hAcc hPow =>
      cases hAcc
      cases hPow
      cases hInc
      exact ih rfl
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorHighZetaPackDigitsBody at h
  cases h with | seq hZero hTail =>
  cases hZero
  cases hTail with | seq hOne hTail =>
  cases hOne
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx
  cases hRet
  have hMem := loop hLoop rfl
  exact hMem

private theorem ownerWordCache_mem_keep {lim : Limits} {P : Program}
    {d t pPack : ℕ} {a b : State}
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighOwnerWordCacheBody pPack) a b t)
    {i : ℕ} (hi : i ≠ (a.loc 0-1).toNat) : b.mem i = a.mem i := by
  unfold selectorHighOwnerWordCacheBody at h
  cases h with | seq hCall hStore =>
  cases hCall with | call _ hCode _ hSub =>
  rw [hPack,Option.some.injEq] at hCode
  cases hCode
  cases hStore
  dsimp only
  rw [Function.update_of_ne (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hi)]
  exact congrFun (ownerPackDigits_mem_eq hSub) i

/-- The pointer and length arrays remain readable throughout the batch.
Each scheduled cache address is initialized when its call returns. -/
theorem selectorHighOwnerWordCacheBatch_initialized {lim : Limits} {P : Program}
    {d t pCache pPack count ptr widths : ℕ} {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (src size : ℕ → ℕ)
    (hCache : P[pCache]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hRun : Exec lim P d (selectorHighOwnerWordCacheBatchBody pCache)
      ⟨frame [count,ptr,widths],μ⟩ out t)
    (hPtr : oracleLightDenseSpan live ptr count) (hWidths : oracleLightDenseSpan live widths count)
    (hLoad : ∀ i < count, μ (ptr+i) = (src i : ℤ) ∧ μ (widths+i) = (size i : ℤ))
    (hLetters : ∀ i < count, oracleLightDenseSpan live (src i) (size i))
    (hSep : ∀ i < count, ∀ j < count,
      src j-1 ≠ ptr+i ∧ src j-1 ≠ widths+i) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighOwnerWordCacheBatchBody pCache)
      ⟨frame [count,ptr,widths],μ⟩ out t live ready ∧
      ∀ i < count, (src i : ℤ)-1 ∈ ready := by
  let Inv (n : ℕ) (s : State) (r : Set ℤ) :=
    s.loc 0 = (count : ℤ) ∧ s.loc 1 = (ptr : ℤ) ∧ s.loc 2 = (widths : ℤ) ∧
    s.loc 3 = (n : ℤ) ∧ live ⊆ r ∧
    (∀ i < n, (src i : ℤ)-1 ∈ r) ∧
    ∀ i < count, s.mem (ptr+i) = (src i : ℤ) ∧ s.mem (widths+i) = (size i : ℤ)
  unfold selectorHighOwnerWordCacheBatchBody at hRun ⊢
  cases hRun with | seq hLoop hRet =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrace,hFinal⟩ := oracleNativeFor_initialized _ _ Inv hLoop
    ⟨rfl,rfl,rfl,rfl,Set.Subset.rfl,by simp,hLoad⟩
    (fun _ _ _ h => ⟨h.2.2.2.1,h.1,trivial⟩) (by
      intro i hi a b work r hInv hStep
      obtain ⟨h0,h1,h2,h3,hSub,hPrefix,hDir⟩ := hInv
      obtain ⟨hSrc,hSize⟩ := hDir i hi
      have hP : ((ptr : ℤ)+i).toNat = ptr+i := by omega
      have hW : ((widths : ℤ)+i).toNat = widths+i := by omega
      cases hStep with | @call _ _ after _ _ _ _ subWork hArgs hEntry hDepth hExec =>
      rw [hCache,Option.some.injEq] at hEntry
      cases hEntry
      have hExec' : Exec lim P (d+1) (selectorHighOwnerWordCacheBody pPack)
          ⟨frame [src i,size i],a.mem⟩ after subWork := by
        simpa [Expr.val,Op.eval,h1,h2,h3,hP,hW,hSrc,hSize] using hExec
      have hLocal : oracleLightDenseSpan r (src i) (size i) :=
        fun j hj hj' => hSub (hLetters i hi j hj hj')
      have hTrack := selectorHighOwnerWordCache_initialized hPack hExec'
        (by simpa [frame] using hLocal)
      have hTrace' : OracleNativeInitializedExec lim P (d+1) (selectorHighOwnerWordCacheBody pPack)
          ⟨frame [src i,size i],a.mem⟩ after subWork r (insert ((src i : ℤ)-1) r) := by
        simpa [frame] using hTrack
      refine ⟨insert ((src i : ℤ)-1) r,.call (σ' := after) hArgs ?_ hCache hDepth ?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl
        · exact ⟨by simp [OracleNativeExpressionReads],by simpa [Expr.val,Op.eval,h1,h3] using hSub (hPtr i (by omega) (by omega))⟩
        · exact ⟨by simp [OracleNativeExpressionReads],by simpa [Expr.val,Op.eval,h2,h3] using hSub (hWidths i (by omega) (by omega))⟩
      · simpa [Expr.val,Op.eval,h1,h2,h3,hP,hW,hSrc,hSize] using hTrace'
      · simpa [Function.update_of_ne] using h0
      · simpa [Function.update_of_ne] using h1
      · simpa [Function.update_of_ne] using h2
      · simp [Expr.val,Op.eval,Function.update_of_ne,h3]
      · exact fun _ hz => Set.mem_insert_of_mem _ (hSub hz)
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hLt
        · exact Set.mem_insert ..
        · exact Set.mem_insert_of_mem _ (hPrefix j hLt)
      · intro j hj
        have hAddr : ((src i : ℤ)-1).toNat = src i-1 := by omega
        obtain ⟨hp,hw⟩ := hDir j hj
        obtain ⟨hsp,hsw⟩ := hSep j hj i hi
        refine ⟨?_,?_⟩
        · rw [← hp]
          apply ownerWordCache_mem_keep hPack hExec'
          simpa [frame,hAddr] using hsp.symm
        · rw [← hw]
          apply ownerWordCache_mem_keep hPack hExec'
          simpa [frame,hAddr] using hsw.symm)
  exact ⟨ready,.seq hTrace (.set hRet (by trivial)),hFinal.2.2.2.2.2.1⟩

/-- Each packed block has one cache cell followed by its letters. -/
def selectorHighOwnerPackedOffset (size : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (size j+1)

theorem selectorHighOwnerPackedOffset_succ (size : ℕ → ℕ) (i : ℕ) :
    selectorHighOwnerPackedOffset size (i+1) = selectorHighOwnerPackedOffset size i+size i+1 := by
  unfold selectorHighOwnerPackedOffset
  rw [Finset.sum_range_succ, Nat.add_assoc]

theorem selectorHighOwnerPackedOffset_mono (size : ℕ → ℕ) :
    Monotone (selectorHighOwnerPackedOffset size) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hab)

theorem selectorHighOwnerPackedOffset_block_le (size : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    selectorHighOwnerPackedOffset size i+size i+1 ≤ selectorHighOwnerPackedOffset size j := by
  rw [← selectorHighOwnerPackedOffset_succ]
  exact selectorHighOwnerPackedOffset_mono size h

/-- A compact arena discharges all cache/directory and cache/letter
separation obligations of the batch, including empty blocks. -/
theorem selectorHighOwnerWordCacheBatch_packed_meets {lim : Limits} {P : Program}
    {d entry pCache pPack count ptr widths arena maxWidth : ℕ} {μ : ℕ → ℤ}
    (size : ℕ → ℕ) (word : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerWordCacheBatchBody pCache))
    (hCache : P[pCache]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFive : 5 ≤ lim.word) (hPtr : ptr+count ≤ lim.space) (hWidths : widths+count ≤ lim.space)
    (hFit : arena+selectorHighOwnerPackedOffset size count ≤ lim.space)
    (hPtrApart : Apart arena (selectorHighOwnerPackedOffset size count) ptr count)
    (hWidthsApart : Apart arena (selectorHighOwnerPackedOffset size count) widths count)
    (hSize : ∀ i < count, size i ≤ maxWidth ∧ ((5^size i : ℕ) : ℤ) ≤ lim.word)
    (hDirs : ∀ i < count, μ (ptr+i) = (arena+selectorHighOwnerPackedOffset size i+1 : ℕ) ∧
      μ (widths+i) = size i)
    (hData : ∀ i < count, ∀ j : Fin (size i),
      μ (arena+selectorHighOwnerPackedOffset size i+1+j.val) = selectorHighAnchorLetterCode (word i j)) :
    Meets lim P entry d [count,ptr,widths] μ (count*(50*maxWidth+100)+20) (fun _ out =>
      (∀ i < count, out (arena+selectorHighOwnerPackedOffset size i) =
        ((selectorHighOwnerWordEquiv (size i) (word i)).val : ℤ)) ∧
      ∀ z, (∀ i < count, z ≠ arena+selectorHighOwnerPackedOffset size i) → out z = μ z) := by
  simpa only [Nat.add_sub_cancel] using
    (selectorHighOwnerWordCacheBatch_meets
      (fun i => arena+selectorHighOwnerPackedOffset size i+1) size word
      he hCache hPack hDepth hSpace hFive hPtr hWidths
      (fun i hi => by
        have h := selectorHighOwnerPackedOffset_block_le size hi
        exact ⟨by omega,by omega⟩)
      hSize hDirs hData
      (fun i hi j hj => by
        have hJ := selectorHighOwnerPackedOffset_block_le size hj
        simp only [Nat.add_sub_cancel]
        refine ⟨?_,?_,?_⟩
        · unfold Apart at hPtrApart
          omega
        · unfold Apart at hWidthsApart
          omega
        · unfold Outside
          rcases Nat.lt_or_ge i j with hij | hji
          · have h := selectorHighOwnerPackedOffset_block_le size hij
            omega
          · have h := selectorHighOwnerPackedOffset_mono size hji
            omega)
      (fun i _ j hj => by
        have h := selectorHighOwnerPackedOffset_block_le size hj
        omega))

/-- Generate the packed word pointers from their lengths in one pass. -/
def selectorHighOwnerPackedDirectoryBody : Stmt :=
  .set 4 (v 3 +' k 1) ;;
  .for 5 (v 0) (
    .store (v 1 +' v 5) (v 4) ;;
    .set 4 (v 4 +' (M (v 2 +' v 5) +' k 1)))

theorem selectorHighOwnerPackedDirectory_meets {lim : Limits} {P : Program}
    {d entry count ptr widths arena : ℕ} {μ : ℕ → ℤ}
    (size : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerPackedDirectoryBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPtr : ptr+count ≤ lim.space) (hWidths : widths+count ≤ lim.space)
    (hFit : ((arena+selectorHighOwnerPackedOffset size count+1 : ℕ) : ℤ) ≤ lim.word)
    (hSeparate : Apart ptr count widths count)
    (hSize : ∀ i < count, μ (widths+i) = (size i : ℤ)) :
    Meets lim P entry d [count,ptr,widths,arena] μ (50*count+30)
      (fun _ out => SameOutside μ out ptr count ∧
        ∀ i < count, out (ptr+i) = (arena+selectorHighOwnerPackedOffset size i+1 : ℕ)) := by
  let cursor (i : ℕ) := arena+selectorHighOwnerPackedOffset size i+1
  let args (i : ℕ) : List ℤ := [count,ptr,widths,arena,cursor i,i]
  let Inv (i : ℕ) (s : State) := s.loc = frame (args i) ∧
    SameOutside μ s.mem ptr count ∧ ∀ j < i, s.mem (ptr+j) = (cursor j : ℤ)
  have hC (i : ℕ) (hi : i ≤ count) : (cursor i : ℤ) ≤ lim.word := by
    have h := selectorHighOwnerPackedOffset_mono size hi
    dsimp [cursor]
    omega
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hZero : cursor 0 = arena+1 := by simp [cursor,selectorHighOwnerPackedOffset]
  have hOne : 1 ≤ lim.word := by have := hC 0 (Nat.zero_le _); omega
  apply Meets.of_body he
  unfold selectorHighOwnerPackedDirectoryBody
  light_set ((arena : ℤ)+1)
  refine Ends.for (Q := fun s => SameOutside μ s.mem ptr count ∧
    ∀ i < count, s.mem (ptr+i) = (cursor i : ℤ)) Inv count 40 ?_ ?_ ?_ ?_ hCount ?_
  · refine ⟨?_,SameOutside.refl,by simp⟩
    simp [args,hZero,update_frame_setLocal,setLocal]
  · intro i s hi _ h
    obtain ⟨hLoc,hKeep,hPrev⟩ := h
    cases s with
    | mk loc mem =>
      dsimp only at hLoc hKeep hPrev
      subst loc
      have hOutside : Outside ptr count (widths+i) := by
        unfold Outside Apart at *
        omega
      have hRead := (hKeep _ hOutside).trans (hSize i hi)
      have hReadAfter :
          (Function.update mem (ptr+i) (cursor i : ℤ)) (widths+i) = (size i : ℤ) := by
        rw [Function.update_of_ne]
        · exact hRead
        · unfold Outside at hOutside
          omega
      have hAddrP : ((ptr : ℤ)+i).toNat = ptr+i := by omega
      have hAddrW : ((widths : ℤ)+i).toNat = widths+i := by omega
      have hCur := hC i hi.le
      have hNext := hC (i+1) (by omega)
      have hStep : cursor (i+1) = cursor i+(size i+1) := by
        simp only [cursor,selectorHighOwnerPackedOffset_succ]
        omega
      have hStepZ : (cursor (i+1) : ℤ) = (cursor i : ℤ)+(size i+1) := by exact_mod_cast hStep
      have hRawSize : (size i : ℤ)+1 ≤ lim.word := by omega
      light_store (ptr+i) (cursor i : ℤ) using args,hAddrP
      refine Ends.setTo (cursor (i+1) : ℤ) ?_
        (by light_side [args,hAddrW,hReadAfter,hStepZ]) (by light_time)
      refine ⟨?_,?_,?_,?_⟩
      · simp [args]
      · simp [args,update_frame_setLocal,setLocal]
      · intro z hz
        have hNe : z ≠ ptr+i := by unfold Outside at hz; omega
        simpa only [Function.update_of_ne hNe] using hKeep z hz
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hLt
        · exact Function.update_self ..
        · simpa only [Function.update_of_ne (show ptr+j ≠ ptr+i by omega)] using hPrev j hLt
  · intro _ _ h
    exact h.2
  · intro i s _ _ h
    have hLoc := h.1
    light_side [args,hLoc]
  · light_time

/-- Copy contiguous aligned letters into the owner arena, reserving one
cache cell per block. Lengths are read in the shared block order. -/
def selectorHighOwnerPackedCopyBody (pCopy : ℕ) : Stmt :=
  .set 5 (v 1) ;;
  .set 6 (v 2 +' k 1) ;;
  .for 7 (v 0) (
    .set 8 (M (v 3 +' v 7)) ;;
    .call pCopy [v 5,v 6,v 8] 9 ;;
    .set 5 (v 5 +' v 8) ;;
    .set 6 (v 6 +' (v 8 +' k 1)))

theorem selectorHighOwnerPackedCopy_meets {lim : Limits} {P : Program}
    {d entry pCopy count source arena widths maxWidth : ℕ} {μ : ℕ → ℤ}
    (size : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerPackedCopyBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidths : widths+count ≤ lim.space)
    (hArena : arena+selectorHighOwnerPackedOffset size count+1 ≤ lim.space)
    (hSource : source+(∑ j ∈ Finset.range count, size j) ≤ lim.space)
    (hApart : Apart source (∑ j ∈ Finset.range count, size j)
      arena (selectorHighOwnerPackedOffset size count))
    (hWidthApart : Apart arena (selectorHighOwnerPackedOffset size count) widths count)
    (hLength : ∀ i < count, μ (widths+i) = (size i : ℤ) ∧ size i ≤ maxWidth) :
    Meets lim P entry d [count,source,arena,widths] μ (count*(16*maxWidth+95)+40)
      (fun _ out => SameOutside μ out arena (selectorHighOwnerPackedOffset size count) ∧
        ∀ i < count, ∀ j < size i,
          out (arena+selectorHighOwnerPackedOffset size i+1+j) =
            μ (source+(∑ k ∈ Finset.range i, size k)+j)) := by
  let raw (i : ℕ) := source+(∑ j ∈ Finset.range i, size j)
  let dst (i : ℕ) := arena+selectorHighOwnerPackedOffset size i+1
  have hRawStep (i : ℕ) : raw (i+1) = raw i+size i := by
    simp [raw,Finset.sum_range_succ,Nat.add_assoc]
  have hDstStep (i : ℕ) : dst (i+1) = dst i+(size i+1) := by
    simp only [dst,selectorHighOwnerPackedOffset_succ]
    omega
  have hRaw (i : ℕ) (hi : i ≤ count) : raw i ≤ lim.space := by
    have hSum := Finset.sum_le_sum_of_subset (f := size) (Finset.range_subset_range.mpr hi)
    dsimp [raw]
    omega
  have hDst (i : ℕ) (hi : i ≤ count) : dst i ≤ lim.space := by
    have h := selectorHighOwnerPackedOffset_mono size hi
    dsimp [dst]
    omega
  let args (i : ℕ) (len ret : ℤ) : List ℤ := [count,source,arena,widths,0,raw i,dst i,i,len,ret]
  let Inv (i : ℕ) (s : State) :=
    (∃ len ret, s.loc = frame (args i len ret)) ∧
    SameOutside μ s.mem arena (selectorHighOwnerPackedOffset size count) ∧
    ∀ k < i, ∀ j < size k, s.mem (dst k+j) = μ (raw k+j)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hOne : 1 ≤ lim.word := by omega
  have hSourceWord : (source : ℤ) ≤ lim.word := by omega
  have hFirst : (dst 0 : ℤ) ≤ lim.word := by have := hDst 0 (Nat.zero_le _); omega
  apply Meets.of_body he
  unfold selectorHighOwnerPackedCopyBody
  light_set (source : ℤ)
  light_set ((arena : ℤ)+1)
  refine Ends.for (Q := fun s => SameOutside μ s.mem arena (selectorHighOwnerPackedOffset size count) ∧
    ∀ k < count, ∀ j < size k, s.mem (dst k+j) = μ (raw k+j))
    Inv count (16*maxWidth+85) ?_ ?_ ?_ ?_ hCount ?_
  · refine ⟨⟨0,0,?_⟩,SameOutside.refl,by simp⟩
    simp only [args, raw, dst, selectorHighOwnerPackedOffset, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,update_frame_setLocal,setLocal]
    exact (frame_append_zeros [(count : ℤ),source,arena,widths,0,source,(arena : ℤ)+1,0] 2).symm
  · intro i s hi _ h
    obtain ⟨⟨len,ret,hLoc⟩,hKeep,hPrev⟩ := h
    cases s with
    | mk loc mem =>
      dsimp only at hLoc hKeep hPrev
      subst loc
      have hBound := selectorHighOwnerPackedOffset_block_le size hi
      have hRF := hRaw (i+1) (by omega)
      have hDF := hDst (i+1) (by omega)
      rw [hRawStep] at hRF
      rw [hDstStep] at hDF
      have hLenWord : (size i : ℤ)+1 ≤ lim.word := by omega
      have hSrcWord : (raw i : ℤ) ≤ lim.word := by omega
      have hDstWord : (dst i : ℤ) ≤ lim.word := by omega
      have hWidthOutside : Outside arena (selectorHighOwnerPackedOffset size count) (widths+i) := by
        unfold Outside Apart at *
        omega
      have hRead := (hKeep _ hWidthOutside).trans (hLength i hi).1
      have hAddr : ((widths : ℤ)+i).toNat = widths+i := by omega
      have hRawIn : source ≤ raw i := by dsimp [raw]; omega
      have hRawEnd : raw i+size i ≤ source+(∑ j ∈ Finset.range count, size j) := by
        have hSum := Finset.sum_le_sum_of_subset (f := size)
          (Finset.range_subset_range.mpr (show i+1 ≤ count by omega))
        rw [Finset.sum_range_succ] at hSum
        dsimp [raw]
        omega
      have hCopySep : Apart (raw i) (size i) (dst i) (size i) := by
        unfold Apart at hApart ⊢
        dsimp [dst]
        omega
      have hRun := copy_meets (d := d+1) (μ := mem) hCopy hSpace hRF
        (show dst i+size i ≤ lim.space by omega) hCopySep
      have hRZ : (raw (i+1) : ℤ) = (raw i : ℤ)+size i := by exact_mod_cast hRawStep i
      have hDZ : (dst (i+1) : ℤ) = (dst i : ℤ)+(size i+1) := by exact_mod_cast hDstStep i
      have hRNext : (raw (i+1) : ℤ) ≤ lim.word := by omega
      have hDNext : (dst (i+1) : ℤ) ≤ lim.word := by omega
      have hCost := (hLength i hi).2
      light_set (size i : ℤ) using args,hAddr,hRead
      light_call hRun using args with r out hPost
      obtain ⟨hMoved,hFrame⟩ := hPost
      light_set (raw (i+1) : ℤ) using args,hRZ
      refine Ends.setTo (dst (i+1) : ℤ) ?_ (by light_side [args,hDZ]) (by light_time)
      refine ⟨by simp [args],⟨size i,r,?_⟩,?_,?_⟩
      · simp [args,update_frame_setLocal,setLocal]
      · intro z hz
        refine (hFrame z ?_).trans (hKeep z hz)
        unfold Outside at *
        dsimp [dst]
        omega
      · intro k hk j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hOld
        · refine (hMoved j hj).trans (hKeep _ ?_)
          unfold Outside Apart at *
          omega
        · have hOldBound := selectorHighOwnerPackedOffset_block_le size hOld
          refine (hFrame _ ?_).trans (hPrev k hOld j hj)
          unfold Outside
          dsimp [dst]
          omega
  · intro _ _ h
    exact h.2
  · intro i s _ _ h
    obtain ⟨⟨len,ret,hLoc⟩,_,_⟩ := h
    light_side [args,hLoc]
  · light_time

/-- Build the pointer directory and immediately consume it to cache the
ranks of the compact block arena. -/
def selectorHighOwnerPackedPrepareBody (pDirectory pBatch : ℕ) : Stmt :=
  .call pDirectory [v 0,v 1,v 2,v 3] 4 ;;
  .call pBatch [v 0,v 1,v 2] 0

theorem selectorHighOwnerPackedPrepare_meets {lim : Limits} {P : Program}
    {d entry pDirectory pBatch pCache pPack count ptr widths arena maxWidth : ℕ} {μ : ℕ → ℤ}
    (size : ℕ → ℕ) (word : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerPackedPrepareBody pDirectory pBatch))
    (hDir : P[pDirectory]? = some selectorHighOwnerPackedDirectoryBody)
    (hBatch : P[pBatch]? = some (selectorHighOwnerWordCacheBatchBody pCache))
    (hCache : P[pCache]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFive : 5 ≤ lim.word) (hPtr : ptr+count ≤ lim.space) (hWidths : widths+count ≤ lim.space)
    (hFit : arena+selectorHighOwnerPackedOffset size count ≤ lim.space)
    (hCursor : ((arena+selectorHighOwnerPackedOffset size count+1 : ℕ) : ℤ) ≤ lim.word)
    (hPtrApart : Apart arena (selectorHighOwnerPackedOffset size count) ptr count)
    (hWidthsApart : Apart arena (selectorHighOwnerPackedOffset size count) widths count)
    (hSeparate : Apart ptr count widths count)
    (hSize : ∀ i < count, size i ≤ maxWidth ∧ ((5^size i : ℕ) : ℤ) ≤ lim.word)
    (hLengths : ∀ i < count, μ (widths+i) = (size i : ℤ))
    (hData : ∀ i < count, ∀ j : Fin (size i),
      μ (arena+selectorHighOwnerPackedOffset size i+1+j.val) = selectorHighAnchorLetterCode (word i j)) :
    Meets lim P entry d [count,ptr,widths,arena] μ (count*(50*maxWidth+150)+75) (fun _ out =>
      (∀ i < count, out (arena+selectorHighOwnerPackedOffset size i) =
        ((selectorHighOwnerWordEquiv (size i) (word i)).val : ℤ)) ∧
      (∀ i < count, out (ptr+i) = (arena+selectorHighOwnerPackedOffset size i+1 : ℕ)) ∧
      ∀ z, Outside ptr count z →
        (∀ i < count, z ≠ arena+selectorHighOwnerPackedOffset size i) → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorHighOwnerPackedPrepareBody
  have hDirectory := selectorHighOwnerPackedDirectory_meets (d := d+1)
    size hDir hSpace hPtr hWidths hCursor hSeparate hLengths
  light_call hDirectory with ret mid hPost
  obtain ⟨hKeep,hPointers⟩ := hPost
  have hDirs (i : ℕ) (hi : i < count) :
      mid (ptr+i) = (arena+selectorHighOwnerPackedOffset size i+1 : ℕ) ∧
      mid (widths+i) = (size i : ℤ) := by
    refine ⟨hPointers i hi, (hKeep _ ?_).trans (hLengths i hi)⟩
    unfold Outside Apart at *
    omega
  have hLetters (i : ℕ) (hi : i < count) (j : Fin (size i)) :
      mid (arena+selectorHighOwnerPackedOffset size i+1+j.val) =
        selectorHighAnchorLetterCode (word i j) := by
    refine (hKeep _ ?_).trans (hData i hi j)
    have hBlock := selectorHighOwnerPackedOffset_block_le size hi
    have hJ := j.isLt
    unfold Outside Apart at *
    omega
  have hRun := selectorHighOwnerWordCacheBatch_packed_meets (d := d+1)
    size word hBatch hCache hPack (by omega) hSpace hFive hPtr hWidths
    hFit hPtrApart hWidthsApart hSize hDirs hLetters
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hResult,hFrame⟩
  refine ⟨hResult,?_,fun z hz hNe => (hFrame z hNe).trans (hKeep z hz)⟩
  intro i hi
  refine (hFrame _ ?_).trans (hPointers i hi)
  intro j hj
  have hBlock := selectorHighOwnerPackedOffset_block_le size hj
  unfold Apart at hPtrApart
  omega

/-- Prepare the owner lookup directly from a contiguous aligned word. -/
def selectorHighOwnerPackedFromRawBody (pMove pPrepare : ℕ) : Stmt :=
  .call pMove [v 0,v 4,v 3,v 2] 5 ;;
  .call pPrepare [v 0,v 1,v 2,v 3] 0

theorem selectorHighOwnerPackedFromRaw_meets {lim : Limits} {P : Program}
    {d entry pMove pCopy pPrepare pDirectory pBatch pCache pPack
      count ptr widths arena source maxWidth : ℕ} {μ : ℕ → ℤ}
    (size : ℕ → ℕ) (word : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerPackedFromRawBody pMove pPrepare))
    (hMove : P[pMove]? = some (selectorHighOwnerPackedCopyBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hPrepare : P[pPrepare]? = some (selectorHighOwnerPackedPrepareBody pDirectory pBatch))
    (hDir : P[pDirectory]? = some selectorHighOwnerPackedDirectoryBody)
    (hBatch : P[pBatch]? = some (selectorHighOwnerWordCacheBatchBody pCache))
    (hCache : P[pCache]? = some (selectorHighOwnerWordCacheBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFive : 5 ≤ lim.word) (hPtr : ptr+count ≤ lim.space) (hWidths : widths+count ≤ lim.space)
    (hFit : arena+selectorHighOwnerPackedOffset size count+1 ≤ lim.space)
    (hSource : source+(∑ j ∈ Finset.range count, size j) ≤ lim.space)
    (hSourceApart : Apart source (∑ j ∈ Finset.range count, size j)
      arena (selectorHighOwnerPackedOffset size count))
    (hPtrApart : Apart arena (selectorHighOwnerPackedOffset size count) ptr count)
    (hRawApart : Apart source (∑ j ∈ Finset.range count, size j) ptr count)
    (hWidthsApart : Apart arena (selectorHighOwnerPackedOffset size count) widths count)
    (hSeparate : Apart ptr count widths count)
    (hSize : ∀ i < count, size i ≤ maxWidth ∧ ((5^size i : ℕ) : ℤ) ≤ lim.word)
    (hLengths : ∀ i < count, μ (widths+i) = (size i : ℤ))
    (hData : ∀ i < count, ∀ j : Fin (size i),
      μ (source+(∑ k ∈ Finset.range i, size k)+j.val) = selectorHighAnchorLetterCode (word i j)) :
    Meets lim P entry d [count,ptr,widths,arena,source] μ (count*(66*maxWidth+245)+145)
      (fun _ out =>
        (∀ i < count, out (arena+selectorHighOwnerPackedOffset size i) =
          ((selectorHighOwnerWordEquiv (size i) (word i)).val : ℤ) ∧
          out (ptr+i) = (arena+selectorHighOwnerPackedOffset size i+1 : ℕ) ∧
          ∀ j : Fin (size i), out (arena+selectorHighOwnerPackedOffset size i+1+j.val) =
            selectorHighAnchorLetterCode (word i j)) ∧
        (∀ z, Outside ptr count z → Outside arena (selectorHighOwnerPackedOffset size count) z →
          out z = μ z) ∧
        ∀ j < (∑ k ∈ Finset.range count, size k), out (source+j) = μ (source+j)) := by
  apply Meets.of_body he
  unfold selectorHighOwnerPackedFromRawBody
  have hRun := selectorHighOwnerPackedCopy_meets (d := d+1) size hMove hCopy
    (by omega) hSpace hWidths hFit hSource hSourceApart hWidthsApart
    (fun i hi => ⟨hLengths i hi,(hSize i hi).1⟩)
  light_call hRun with ret mid hPost
  obtain ⟨hKeep,hMoved⟩ := hPost
  have hLen (i : ℕ) (hi : i < count) : mid (widths+i) = (size i : ℤ) := by
    refine (hKeep _ ?_).trans (hLengths i hi)
    unfold Apart Outside at *
    omega
  have hLetters (i : ℕ) (hi : i < count) (j : Fin (size i)) :
      mid (arena+selectorHighOwnerPackedOffset size i+1+j.val) =
        selectorHighAnchorLetterCode (word i j) :=
    (hMoved i hi j.val j.isLt).trans (hData i hi j)
  have hNext := selectorHighOwnerPackedPrepare_meets (d := d+1) size word
    hPrepare hDir hBatch hCache hPack (by omega) hSpace hFive hPtr hWidths (by omega)
    (by omega) hPtrApart hWidthsApart hSeparate hSize hLen hLetters
  refine Ends.callTo hNext ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hRank,hPointer,hFrame⟩
  have hUnchanged (z : ℕ) (hZPtr : Outside ptr count z)
      (hZArena : Outside arena (selectorHighOwnerPackedOffset size count) z) : out z = μ z := by
    refine (hFrame z hZPtr ?_).trans (hKeep z hZArena)
    intro i hi
    have hBlock := selectorHighOwnerPackedOffset_block_le size hi
    unfold Outside at hZArena
    omega
  refine ⟨?_,hUnchanged,?_⟩
  · intro i hi
    refine ⟨hRank i hi,hPointer i hi,?_⟩
    intro j
    refine (hFrame _ ?_ ?_).trans (hLetters i hi j)
    · have hBlock := selectorHighOwnerPackedOffset_block_le size hi
      have hJ := j.isLt
      unfold Apart Outside at *
      omega
    · intro k _
      rcases Nat.lt_or_ge i k with hLt | hLe
      · have hBlock := selectorHighOwnerPackedOffset_block_le size hLt
        have hJ := j.isLt
        omega
      · have hOff := selectorHighOwnerPackedOffset_mono size hLe
        omega
  · intro j hj
    apply hUnchanged
    · unfold Apart Outside at *
      omega
    · unfold Apart Outside at *
      omega

private def selectorHighOwnerBlockDescriptorExprs : List Expr :=
  [v 3 -' v 1, v 4 -' v 2, v 5, v 6]

/-- The gate keeps its raw word pointers. Each owner descriptor holds
the offsets from those pointers to the packed local words. -/
def selectorHighOwnerBlockDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerBlockDescriptorExprs

theorem selectorHighOwnerBlockDescriptor_meets {lim : Limits} {P : Program}
    {d entry dst query base qBlock bBlock localCtx radix : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighOwnerBlockDescriptorBody)
    (hDst : dst+4 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hQ : query ≤ qBlock) (hB : base ≤ bBlock)
    (hQBlock : (qBlock : ℤ) ≤ lim.word) (hBBlock : (bBlock : ℤ) ≤ lim.word)
    (_hLocal : (localCtx : ℤ) ≤ lim.word) (_hRadix : (radix : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,query,base,qBlock,bBlock,localCtx,radix] μ 60 (fun _ out =>
      Seg out dst [(qBlock-query : ℕ),(bBlock-base : ℕ),localCtx,radix] ∧
      SameOutside μ out dst 4) := by
  let loc : List ℤ := [dst,query,base,qBlock,bBlock,localCtx,radix]
  let words : List ℤ := [(qBlock-query : ℕ),(bBlock-base : ℕ),localCtx,radix]
  have hQZ : (qBlock : ℤ)-query = (qBlock-query : ℕ) := by omega
  have hBZ : (bBlock : ℤ)-base = (bBlock-base : ℕ) := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerBlockDescriptorBody
  have hRun := selectorArenaEmit_ends (P := P) (d := d) loc (v 0) dst 0
    selectorHighOwnerBlockDescriptorExprs words μ rfl
    (by simpa [selectorHighOwnerBlockDescriptorExprs] using hDst)
    hSpace (fun mem => by light_side [loc]) ?_
  · exact hRun.mono (by decide) (fun _ h => by
      simpa [selectorHighOwnerBlockDescriptorExprs,words] using h)
  · intro i hi mem
    have hi' : i < 4 := hi
    interval_cases i <;>
      light_side [selectorHighOwnerBlockDescriptorExprs,loc,words,hQZ,hBZ]

/-- Read the packed word directories and emit the block descriptors
consumed by the native owner callback. -/
def selectorHighOwnerBlockDescriptorBatchBody (pRow : ℕ) : Stmt :=
  .for 8 (v 0) (.call pRow [
    v 1 +' k 4 *' v 8,v 2,v 3,M (v 4 +' v 8),M (v 5 +' v 8),M (v 6 +' v 8),M (v 7 +' v 8)] 9) ;;
  .set 0 (k 0)

theorem selectorHighOwnerBlockDescriptorBatch_meets {lim : Limits} {P : Program}
    {d entry pRow blocks dst query base qDir bDir ctxDir radixDir : ℕ} {μ : ℕ → ℤ}
    (qBlock bBlock localCtx radix : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerBlockDescriptorBatchBody pRow))
    (hRow : P[pRow]? = some selectorHighOwnerBlockDescriptorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hDst : dst+4*blocks ≤ lim.space)
    (hQDir : qDir+blocks ≤ lim.space) (hBDir : bDir+blocks ≤ lim.space)
    (hCtxDir : ctxDir+blocks ≤ lim.space) (hRadixDir : radixDir+blocks ≤ lim.space)
    (hQS : Apart dst (4*blocks) qDir blocks) (hBS : Apart dst (4*blocks) bDir blocks)
    (hCS : Apart dst (4*blocks) ctxDir blocks) (hRS : Apart dst (4*blocks) radixDir blocks)
    (hLoad : ∀ i < blocks, μ (qDir+i) = qBlock i ∧ μ (bDir+i) = bBlock i ∧
      μ (ctxDir+i) = localCtx i ∧ μ (radixDir+i) = radix i)
    (hQ : ∀ i < blocks, query ≤ qBlock i ∧ (qBlock i : ℤ) ≤ lim.word)
    (hB : ∀ i < blocks, base ≤ bBlock i ∧ (bBlock i : ℤ) ≤ lim.word)
    (hLocal : ∀ i < blocks, (localCtx i : ℤ) ≤ lim.word)
    (hRadix : ∀ i < blocks, (radix i : ℤ) ≤ lim.word) :
    Meets lim P entry d [blocks,dst,query,base,qDir,bDir,ctxDir,radixDir] μ (125*blocks+20)
      (fun _ out => SameOutside μ out dst (4*blocks) ∧ ∀ i < blocks,
        out (dst+4*i) = (qBlock i-query : ℕ) ∧ out (dst+4*i+1) = (bBlock i-base : ℕ) ∧
        out (dst+4*i+2) = localCtx i ∧ out (dst+4*i+3) = radix i) := by
  let words (i : ℕ) : List ℤ := [(qBlock i-query : ℕ),(bBlock i-base : ℕ),localCtx i,radix i]
  let Inv (i : ℕ) (mem : ℕ → ℤ) := SameOutside μ mem dst (4*blocks) ∧
    ∀ j < i, Seg mem (dst+4*j) (words j)
  have hCount : (blocks : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerBlockDescriptorBatchBody
  refine Ends.next (125*blocks+10)
    (Ends.forScratch [9] Inv blocks 115 ⟨SameOutside.refl,by simp⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hLQ,hLB,hLC,hLR⟩ := hLoad i hi
    obtain ⟨hQle,hQw⟩ := hQ i hi
    obtain ⟨hBle,hBw⟩ := hB i hi
    have hReadQ := (hInv.1 (qDir+i) (by unfold Apart Outside at *; omega)).trans hLQ
    have hReadB := (hInv.1 (bDir+i) (by unfold Apart Outside at *; omega)).trans hLB
    have hReadC := (hInv.1 (ctxDir+i) (by unfold Apart Outside at *; omega)).trans hLC
    have hReadR := (hInv.1 (radixDir+i) (by unfold Apart Outside at *; omega)).trans hLR
    have hAddrQ : ((qDir : ℤ)+i).toNat = qDir+i := by omega
    have hAddrB : ((bDir : ℤ)+i).toNat = bDir+i := by omega
    have hAddrC : ((ctxDir : ℤ)+i).toNat = ctxDir+i := by omega
    have hAddrR : ((radixDir : ℤ)+i).toNat = radixDir+i := by omega
    have hMul : (4 : ℤ)*i ≤ lim.word := by omega
    have hMulPos : 0 ≤ (4 : ℤ)*i := by positivity
    have hRun := selectorHighOwnerBlockDescriptor_meets (d := d+1) (μ := mem) hRow
      (show dst+4*i+4 ≤ lim.space by omega) hSpace hQle hBle hQw hBw (hLocal i hi) (hRadix i hi)
    refine Ends.callTo hRun ?_
      (by light_side [hAddrQ,hAddrB,hAddrC,hAddrR,hReadQ,hReadB,hReadC,hReadR,
        Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    intro _ out ⟨hSeg,hKeep⟩
    refine ⟨?_,?_⟩
    · intro z hz
      exact (hKeep _ (by unfold Outside at *; omega)).trans (hInv.1 z hz)
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hLt
      · exact hSeg
      · apply (hInv.2 j hLt).congr
        intro k hk
        have hk' : k < 4 := hk
        exact hKeep _ (by unfold Outside; omega)
  · intro _ _ h
    refine Ends.setTo 0 ⟨h.1,?_⟩ (by light_side) (by light_time)
    intro i hi
    have hs := h.2 i hi
    exact ⟨by simpa [words] using hs 0 (by simp [words]),
      by simpa [words] using hs 1 (by simp [words]),
      by simpa [words] using hs 2 (by simp [words]),
      by simpa [words] using hs 3 (by simp [words])⟩
  · intro
    light_side
  · light_time
  · omega

/-- Compute the group code using the populated local owner tables, with
one read-only lookup per block. -/
theorem selectorHighBlockOwnerTables_meets {lim : Limits} {P : Program}
    {d entry pLocal pLookup blocks q b ctx : ℕ} {μ : ℕ → ℤ}
    (size qOffset bOffset localCtx table radix : ℕ → ℕ)
    (profile : ∀ i, AlignedLocalOwnerProfile (Fin (size i)))
    (query base : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighBlockOwnerBody pLocal blocks))
    (hLocalCode : P[pLocal]? = some (selectorHighOwnerContextLookupBody pLookup))
    (hLookup : P[pLookup]? = some selectorHighOwnerTableLookupBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCtx : ctx+4*blocks ≤ lim.space)
    (hDescriptors : ∀ i < blocks, μ (ctx+4*i) = qOffset i ∧
      μ (ctx+4*i+1) = bOffset i ∧ μ (ctx+4*i+2) = localCtx i ∧
      μ (ctx+4*i+3) = radix i)
    (hPointers : ∀ i < blocks, 0 < q+qOffset i ∧ q+qOffset i ≤ lim.space ∧
      0 < b+bOffset i ∧ b+bOffset i ≤ lim.space ∧ localCtx i+2 ≤ lim.space)
    (hInputs : ∀ i < blocks,
      μ (q+qOffset i-1) = ((selectorHighOwnerWordEquiv (size i)) (query i)).val ∧
      μ (b+bOffset i-1) = ((selectorHighOwnerWordEquiv (size i)) (base i)).val ∧
      μ (localCtx i) = (5^size i : ℕ) ∧ μ (localCtx i+1) = (table i : ℤ))
    (hTable : ∀ i < blocks, table i+(5^size i)^2 ≤ lim.space)
    (hLoad : ∀ i < blocks, ∀ u v : Fin (5^size i),
      let word := (selectorHighOwnerWordEquiv (size i)).symm
      μ (table i+u.val*5^size i+v.val) =
        (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ∧
      (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ≤ lim.word)
    (hDigit : ∀ i < blocks,
      selectorHighOwnerReturnCode ((profile i).owner (query i) (base i)) < radix i)
    (hRadix : ∀ i < blocks, (radix i : ℤ) ≤ lim.word)
    (hBound : ∀ n ≤ blocks, ((∏ i ∈ Finset.range n, radix i : ℕ) : ℤ) ≤ lim.word) :
    let digit := fun i => selectorHighOwnerReturnCode ((profile i).owner (query i) (base i))
    Meets lim P entry d [q,b,ctx] μ (blocks*142+50)
      (fun ret out => ret = selectorHighBlockOwnerCode radix digit blocks ∧
        |ret| ≤ lim.word ∧ out = μ) := by
  intro digit
  have hWords (i : ℕ) (hi : i < blocks) :
      ((q+qOffset i : ℕ) : ℤ) ≤ lim.word ∧ ((b+bOffset i : ℕ) : ℤ) ≤ lim.word ∧
      (localCtx i : ℤ) ≤ lim.word ∧ (radix i : ℤ) ≤ lim.word := by
    obtain ⟨_,hQ,_,hB,hL⟩ := hPointers i hi
    exact ⟨by omega,by omega,by omega,hRadix i hi⟩
  have hLocal (i : ℕ) (hi : i < blocks) : Meets lim P pLocal (d+1)
      [q+qOffset i,b+bOffset i,localCtx i] μ 42
      (fun ret out => ret = digit i ∧ out = μ) := by
    obtain ⟨hq,hQ,hb,hB,hL⟩ := hPointers i hi
    obtain ⟨hQC,hBC,hW,hP⟩ := hInputs i hi
    obtain ⟨body,hBody,out,time,hRun,hTime,hRet,_,hMem⟩ :=
      selectorHighOwnerContextLookup_meets (profile i) (query i) (base i)
        hLocalCode hLookup hDepth hSpace hq hb hQ hB hL hQC hBC hW hP (hTable i hi) (hLoad i hi)
    exact ⟨body,hBody,out,time,hRun,hTime,hRet,hMem⟩
  obtain ⟨body,hBody,out,time,hRun,hTime,hRet,hMem⟩ :=
    selectorHighBlockOwner_meets qOffset bOffset localCtx radix digit he
      (by omega) hSpace hBlocks hFour hCtx hDescriptors hWords hDigit hBound hLocal
  refine ⟨body,hBody,out,time,hRun,hTime,hRet,?_,hMem⟩
  rw [hRet,abs_of_nonneg (by positivity)]
  have hFit := selectorHighBlockOwnerCode_lt radix digit blocks hDigit
  exact le_trans (by exact_mod_cast hFit.le) (hBound blocks le_rfl)

/-- When each packed arena follows its original raw word, all query/base
pairs of the same shape can use one block descriptor table. -/
theorem selectorHighBlockOwnerPackedTables_meets {lim : Limits} {P : Program}
    {d entry pLocal pLookup blocks q b ctx : ℕ} {μ : ℕ → ℤ}
    (size localCtx table radix : ℕ → ℕ)
    (profile : ∀ i, AlignedLocalOwnerProfile (Fin (size i)))
    (query base : ∀ i, Fin (size i) → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighBlockOwnerBody pLocal blocks))
    (hLocalCode : P[pLocal]? = some (selectorHighOwnerContextLookupBody pLookup))
    (hLookup : P[pLookup]? = some selectorHighOwnerTableLookupBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCtx : ctx+4*blocks ≤ lim.space)
    (hQFit : q+(∑ j ∈ Finset.range blocks, size j)+
      selectorHighOwnerPackedOffset size blocks ≤ lim.space)
    (hBFit : b+(∑ j ∈ Finset.range blocks, size j)+
      selectorHighOwnerPackedOffset size blocks ≤ lim.space)
    (hDescriptors : ∀ i < blocks,
      let offset := (∑ j ∈ Finset.range blocks, size j)+selectorHighOwnerPackedOffset size i+1
      μ (ctx+4*i) = (offset : ℤ) ∧ μ (ctx+4*i+1) = (offset : ℤ) ∧
      μ (ctx+4*i+2) = localCtx i ∧ μ (ctx+4*i+3) = radix i)
    (hLocalFit : ∀ i < blocks, localCtx i+2 ≤ lim.space)
    (hCached : ∀ i < blocks,
      let header := (∑ j ∈ Finset.range blocks, size j)+selectorHighOwnerPackedOffset size i
      μ (q+header) = ((selectorHighOwnerWordEquiv (size i)) (query i)).val ∧
      μ (b+header) = ((selectorHighOwnerWordEquiv (size i)) (base i)).val)
    (hContext : ∀ i < blocks, μ (localCtx i) = (5^size i : ℕ) ∧
      μ (localCtx i+1) = (table i : ℤ))
    (hTable : ∀ i < blocks, table i+(5^size i)^2 ≤ lim.space)
    (hLoad : ∀ i < blocks, ∀ u v : Fin (5^size i),
      let word := (selectorHighOwnerWordEquiv (size i)).symm
      μ (table i+u.val*5^size i+v.val) =
        (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ∧
      (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ≤ lim.word)
    (hDigit : ∀ i < blocks,
      selectorHighOwnerReturnCode ((profile i).owner (query i) (base i)) < radix i)
    (hRadix : ∀ i < blocks, (radix i : ℤ) ≤ lim.word)
    (hBound : ∀ n ≤ blocks, ((∏ i ∈ Finset.range n, radix i : ℕ) : ℤ) ≤ lim.word) :
    let digit := fun i => selectorHighOwnerReturnCode ((profile i).owner (query i) (base i))
    Meets lim P entry d [q,b,ctx] μ (blocks*142+50)
      (fun ret out => ret = selectorHighBlockOwnerCode radix digit blocks ∧
        |ret| ≤ lim.word ∧ out = μ) := by
  let offset (i : ℕ) := (∑ j ∈ Finset.range blocks, size j)+
    selectorHighOwnerPackedOffset size i+1
  refine selectorHighBlockOwnerTables_meets size offset offset localCtx table radix
    profile query base he hLocalCode hLookup hDepth hSpace hBlocks hFour hCtx hDescriptors
    ?_ ?_ hTable hLoad hDigit hRadix hBound
  · intro i hi
    have hBlock := selectorHighOwnerPackedOffset_block_le size hi
    dsimp [offset]
    exact ⟨by omega,by omega,by omega,by omega,hLocalFit i hi⟩
  · intro i hi
    have hQ : q+offset i-1 = q+((∑ j ∈ Finset.range blocks, size j)+
        selectorHighOwnerPackedOffset size i) := by dsimp [offset]
    have hB : b+offset i-1 = b+((∑ j ∈ Finset.range blocks, size j)+
        selectorHighOwnerPackedOffset size i) := by dsimp [offset]
    rw [hQ,hB]
    exact ⟨(hCached i hi).1,(hCached i hi).2,(hContext i hi).1,(hContext i hi).2⟩

/-- Extend the owner digits by zero beyond the block count so the same code
can be used by a Nat-indexed native loop. -/
def selectorHighRoutedOwnerDigits {blocks : ℕ} {maskCount : Fin blocks → ℕ}
    (owner : ∀ b, Σ _ : Fin (maskCount b), ℕ) (i : ℕ) : ℕ :=
  if h : i < blocks then
    selectorHighOwnerReturnCode (some ((owner ⟨i,h⟩).1,(owner ⟨i,h⟩).2))
  else 0

/-- The gate can compare a single word to identify a bounded routed owner. -/
def selectorHighRoutedOwnerEmbedding {blocks : ℕ} {maskCount : Fin blocks → ℕ}
    (radix : ℕ → ℕ) :
    {owner : ∀ b, Σ _ : Fin (maskCount b), ℕ //
      ∀ i < blocks, selectorHighRoutedOwnerDigits owner i < radix i} ↪ ℕ where
  toFun owner := selectorHighBlockOwnerCode radix (selectorHighRoutedOwnerDigits owner.val) blocks
  inj' := by
    intro a b h
    have he := selectorHighBlockOwnerCode_injective radix
      (selectorHighRoutedOwnerDigits a.val) (selectorHighRoutedOwnerDigits b.val)
      blocks a.property b.property h
    apply Subtype.ext
    funext i
    have hd := he i.val i.isLt
    simp only [selectorHighRoutedOwnerDigits, dif_pos i.isLt] at hd
    have hp := Option.some.inj (selectorHighOwnerReturnCode_injective hd)
    exact congrArg (fun x : Fin (maskCount i) × ℕ =>
      (⟨x.1,x.2⟩ : Σ _ : Fin (maskCount i), ℕ)) hp

/-- A canonical tuple supplied by the profile route has exactly the digits
computed by the local owner tables. -/
theorem selectorHighRoutedOwnerDigits_of_incidence
    {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b))
    (query base : ∀ b, I b → Option (Bool × Bool))
    (incidence : ∀ b, (query b,base b) ∈ (profiles b).incidences) :
    ∃ owner ∈ prepareProfiledBlockRoutes profiles query, ∀ i : Fin blocks,
      selectorHighRoutedOwnerDigits owner i.val =
        selectorHighOwnerReturnCode ((profiles i).owner (query i) (base i)) := by
  obtain ⟨_,owner,hRoute,hOwner⟩ := prepareProfiledBlockRoutes_correct profiles query base
    incidence (fun b => ((profiles b).route (query b)).card) (fun _ => le_rfl)
  refine ⟨owner,hRoute,fun i => ?_⟩
  have hi := hOwner i
  rw [AlignedLocalOwnerProfile.prepareOwner_eq] at hi
  simp only [selectorHighRoutedOwnerDigits, dif_pos i.isLt, hi]

/-- The encoded native owner is a routed group and its code identifies that
group among all bounded tuples. -/
theorem selectorHighRoutedOwnerEmbedding_of_incidence
    {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b))
    (query base : ∀ b, I b → Option (Bool × Bool))
    (incidence : ∀ b, (query b,base b) ∈ (profiles b).incidences)
    (radix digit : ℕ → ℕ)
    (hDigit : ∀ b : Fin blocks,
      digit b.val = selectorHighOwnerReturnCode ((profiles b).owner (query b) (base b)))
    (hBound : ∀ i < blocks, digit i < radix i) :
    ∃ owner : {owner : ∀ b, Σ _ : Fin (2^Fintype.card (I b)), ℕ //
      ∀ i < blocks, selectorHighRoutedOwnerDigits owner i < radix i},
      owner.val ∈ prepareProfiledBlockRoutes profiles query ∧
      selectorHighRoutedOwnerEmbedding radix owner = selectorHighBlockOwnerCode radix digit blocks := by
  obtain ⟨owner,hRoute,hOwner⟩ :=
    selectorHighRoutedOwnerDigits_of_incidence profiles query base incidence
  have hAgree (i : ℕ) (hi : i < blocks) : selectorHighRoutedOwnerDigits owner i = digit i :=
    (hOwner ⟨i,hi⟩).trans (hDigit ⟨i,hi⟩).symm
  refine ⟨⟨owner,fun i hi => (hAgree i hi).symm ▸ hBound i hi⟩,hRoute,?_⟩
  change selectorHighBlockOwnerCode radix (selectorHighRoutedOwnerDigits owner) blocks =
    selectorHighBlockOwnerCode radix digit blocks
  suffices ∀ n ≤ blocks,
      selectorHighBlockOwnerCode radix (selectorHighRoutedOwnerDigits owner) n =
        selectorHighBlockOwnerCode radix digit n from this blocks le_rfl
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [selectorHighBlockOwnerCode, selectorHighBlockOwnerCode,
      ih (Nat.le_of_succ_le hn), hAgree n (Nat.lt_of_succ_le hn)]

/-- Interpret a representative gate's return as the selection bit required
by the routed readout. The owner procedure returns the encoded group ID. -/
theorem selectorHighRepresentativeGate_readout_meets
    {I G Group : Type*} [Fintype I] [DecidableEq I]
    {lim : Limits} {P : Program}
    {d entry pCompatible pOwner queryAddr baseAddr width ctx ownerTick : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base})
    (encode : Group ↪ ℕ) (owner group : Group) (selected : Bool)
    (hSelect : selected = true ↔
      base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧ owner = group)
    (he : P[entry]? = some (selectorHighRepresentativeGateBody pCompatible pOwner))
    (hDepth : d < lim.depth) (hOne : 1 ≤ lim.word)
    (hQ : (queryAddr : ℤ) ≤ lim.word) (hB : (baseAddr : ℤ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word)
    (hQP : ((alignedBasePrivateSites query).card : ℤ) ≤ lim.word)
    (hBP : ((alignedBasePrivateSites base.val).card : ℤ) ≤ lim.word)
    (hOrder : (order : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hExpected : (encode group : ℤ) ≤ lim.word)
    [Decidable (∀ i, selectorHighAnchorLetterCode (query i) = 0 ∨
      selectorHighAnchorLetterCode (query i) = selectorHighAnchorLetterCode (base.val i))]
    (hCompatible : Meets lim P pCompatible (d+1) [queryAddr,baseAddr,width] μ (32*width+12)
      (fun ret out => ret = (if ∀ i, selectorHighAnchorLetterCode (query i) = 0 ∨
        selectorHighAnchorLetterCode (query i) = selectorHighAnchorLetterCode (base.val i)
        then 1 else 0) ∧ out = μ))
    (hOwner : base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) →
      Meets lim P pOwner (d+1) [queryAddr,baseAddr,ctx] μ ownerTick
        (fun ret out => ret = (encode owner : ℤ) ∧ |(encode owner : ℤ)| ≤ lim.word ∧ out = μ)) :
    Meets lim P entry d [queryAddr,baseAddr,width,(alignedBasePrivateSites query).card,
      (alignedBasePrivateSites base.val).card,order,ctx,encode group] μ
      (32*width+ownerTick+60)
      (fun ret out => ret = (if selected then 1 else 0) ∧ out = μ) := by
  have hRange := selectorHighRepresentativeOrder_iff_mem_range sites cap query order hc base
  obtain ⟨body,hBody,out,time,hRun,hTime,hVal,hMem⟩ :=
    selectorHighRepresentativeGate_meets (encode owner : ℤ) he hDepth hOne hQ hB hWidth
      hQP hBP hOrder hCtx hExpected hCompatible (fun hC hN => hOwner (hRange.mp ⟨hC,hN⟩))
  refine ⟨body,hBody,out,time,hRun,hTime,?_,hMem⟩
  have hOwnerEq : (encode owner : ℤ) = (encode group : ℤ) ↔ owner = group := by
    simp [encode.injective.eq_iff]
  rw [hVal]
  split_ifs with h h' <;> try rfl
  · exfalso
    exact h' (hSelect.mpr ⟨hRange.mp ⟨h.1,h.2.1⟩,hOwnerEq.mp h.2.2⟩)
  · exfalso
    rename_i hSelected
    obtain ⟨hIn,hSame⟩ := hSelect.mp hSelected
    obtain ⟨hC,hN⟩ := hRange.mpr hIn
    exact h ⟨hC,hN,hOwnerEq.mpr hSame⟩

/-- Connect the native compatibility scan to the raw aligned word in the
gate record. The owner callback can use the separately prepared cache. -/
theorem selectorHighRepresentativeGate_rawReadout_meets
    {I G Group : Type*} [Fintype I] [DecidableEq I]
    {lim : Limits} {P : Program}
    {d entry pCompatible pOwner queryAddr baseAddr width ctx ownerTick : ℕ}
    {μ : ℕ → ℤ}
    (position : Fin width ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base})
    (encode : Group ↪ ℕ) (owner group : Group) (selected : Bool)
    (hSelect : selected = true ↔
      base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧ owner = group)
    (he : P[entry]? = some (selectorHighRepresentativeGateBody pCompatible pOwner))
    (hScan : P[pCompatible]? = some selectorHighRepresentativeCompatibilityBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hQFit : queryAddr+width ≤ lim.space) (hBFit : baseAddr+width ≤ lim.space)
    (hOrder : (order : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hExpected : (encode group : ℤ) ≤ lim.word)
    (hQData : ∀ i : Fin width, μ (queryAddr+i.val) = selectorHighAnchorLetterCode (query (position i)))
    (hBData : ∀ i : Fin width, μ (baseAddr+i.val) = selectorHighAnchorLetterCode (base.val (position i)))
    (hOwner : base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) →
      Meets lim P pOwner (d+1) [queryAddr,baseAddr,ctx] μ ownerTick
        (fun ret out => ret = (encode owner : ℤ) ∧ |(encode owner : ℤ)| ≤ lim.word ∧ out = μ)) :
    Meets lim P entry d [queryAddr,baseAddr,width,(alignedBasePrivateSites query).card,
      (alignedBasePrivateSites base.val).card,order,ctx,encode group] μ
      (32*width+ownerTick+60)
      (fun ret out => ret = (if selected then 1 else 0) ∧ out = μ) := by
  classical
  let q (i : ℕ) := if hi : i < width then selectorHighAnchorLetterCode (query (position ⟨i,hi⟩)) else 0
  let b (i : ℕ) := if hi : i < width then selectorHighAnchorLetterCode (base.val (position ⟨i,hi⟩)) else 0
  have hQ (i : ℕ) (hi : i < width) : μ (queryAddr+i) = q i ∧ |q i| ≤ lim.word := by
    have h := selectorHighDictionaryLetter_code_bounds (query (position ⟨i,hi⟩))
    simp only [q,dif_pos hi]
    exact ⟨hQData ⟨i,hi⟩,by rw [abs_of_nonneg h.1]; omega⟩
  have hB (i : ℕ) (hi : i < width) : μ (baseAddr+i) = b i ∧ |b i| ≤ lim.word := by
    have h := selectorHighDictionaryLetter_code_bounds (base.val (position ⟨i,hi⟩))
    simp only [b,dif_pos hi]
    exact ⟨hBData ⟨i,hi⟩,by rw [abs_of_nonneg h.1]; omega⟩
  have hTest : (∀ i < width, q i = 0 ∨ q i = b i) ↔
      (∀ j, selectorHighAnchorLetterCode (query j) = 0 ∨
        selectorHighAnchorLetterCode (query j) = selectorHighAnchorLetterCode (base.val j)) := by
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := position.surjective j
      simpa only [q,b,dif_pos i.isLt] using h i.val i.isLt
    · intro h i hi
      simpa only [q,b,dif_pos hi] using h (position ⟨i,hi⟩)
  have hCard : Fintype.card I = width := by
    simpa using (Fintype.card_congr position).symm
  have hPQ := Finset.card_le_univ (alignedBasePrivateSites query)
  have hPB := Finset.card_le_univ (alignedBasePrivateSites base.val)
  rw [hCard] at hPQ hPB
  refine selectorHighRepresentativeGate_readout_meets sites cap query order hc base encode owner
    group selected hSelect he hDepth (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hOrder hCtx hExpected ?_ hOwner
  have hRun := selectorHighRepresentativeCompatibility_meets (d := d+1)
    q b hScan hSpace (by omega) hQFit hBFit hQ hB
  exact hRun.mono le_rfl (fun _ _ h => by simpa only [hTest] using h)

private theorem profiledOwner_success_safe {I : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I)
    (query base : I → Option (Bool × Bool))
    (g : Σ _ : Fin (2^Fintype.card I), ℕ)
    (h : p.prepareOwner query base = some (g.1,g.2)) :
    let mask := (alignedMaskCode (I := I)).symm g.1
    let owner := alignedIndexedOwnerWord mask g.2
    alignedBasePrivateSites owner = mask ∧ AlignedOwnerHiddenSafe query owner base := by
  rw [AlignedLocalOwnerProfile.prepareOwner_eq,AlignedLocalOwnerProfile.owner_eq_canonicalEligible] at h
  have hs := (alignedCanonicalOwner_eq_iff (p.eligibleMasks query base)
    (p.eligibleLabels query base) g.1 g.2).mp h
  have hMask := hs.1.1
  unfold AlignedLocalOwnerProfile.eligibleMasks at hMask
  let _ : DecidablePred (fun m : Fin (2^Fintype.card I) =>
      AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base)
        ((alignedMaskCode (I := I)).symm m) p.remove p.add) := fun _ => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  have hm := (Finset.mem_filter.mp hMask).2
  have hLabel := hs.2.1
  unfold AlignedLocalOwnerProfile.eligibleLabels at hLabel
  have hl := (Finset.mem_filter.mp hLabel).2.1
  dsimp only
  refine ⟨hl,?_⟩
  rw [← hl] at hm
  exact alignedOwnerHiddenSafe_of_private_subset query _ base hm.1

private theorem profiledOwner_prepare_congr {I : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I)
    (query b c : I → Option (Bool × Bool))
    (g : Σ _ : Fin (2^Fintype.card I), ℕ)
    (hkey : alignedOwnerCompressionKey (alignedIndexedOwnerWord (alignedMaskCode.symm g.1) g.2) b =
      alignedOwnerCompressionKey (alignedIndexedOwnerWord (alignedMaskCode.symm g.1) g.2) c)
    (h : p.prepareOwner query b = some (g.1,g.2)) :
    p.prepareOwner query c = some (g.1,g.2) := by
  have hm := (profiledOwner_success_safe p query b g h).1
  rw [AlignedLocalOwnerProfile.prepareOwner_eq] at h ⊢
  exact (alignedProfiledSampleOwner_iff_of_key alignedMaskCode.symm
    (fun m => alignedIndexedOwnerWord (alignedMaskCode.symm m))
    p.sampleMasks p.sampleLabels query b c p.remove p.add p.privateChanges p.ordinaryChanges
    g.1 g.2 hm hkey).mp h

/-- A group representative has the same gate predicate as every base
with the same compressed key. A successful local owner test implies
the hidden-label safety required to transfer anchor membership. -/
theorem selectorHighProfiledRouteFiber_iff
    {I G : Type*} [Fintype I] [DecidableEq I]
    {blocks : ℕ} {J : Fin blocks → Type*}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    (partition : I ≃ (i : Fin blocks) × J i)
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (b c : {base // AlignedBaseWithinCaps sites cap base})
    (profiles : ∀ i, AlignedLocalOwnerProfile (J i))
    (group : ∀ i, Σ _ : Fin (2^Fintype.card (J i)), ℕ) :
    let ownerWord := fun x : I =>
      let j := partition x
      alignedIndexedOwnerWord (alignedMaskCode.symm (group j.1).1) (group j.1).2 j.2
    let localWord := fun (w : I → Option (Bool × Bool)) (i : Fin blocks) (j : J i) =>
      w (partition.symm ⟨i,j⟩)
    alignedOwnerCompressionKey ownerWord b.val = alignedOwnerCompressionKey ownerWord c.val →
    ((b ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧
        ∀ i, (profiles i).prepareOwner (localWord query i) (localWord b.val i) =
          some ((group i).1,(group i).2)) ↔
    (c ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧
        ∀ i, (profiles i).prepareOwner (localWord query i) (localWord c.val i) =
          some ((group i).1,(group i).2))) := by
  intro ownerWord localWord hkey
  have hOwner (i : Fin blocks) (j : J i) :
      ownerWord (partition.symm ⟨i,j⟩) =
        alignedIndexedOwnerWord (alignedMaskCode.symm (group i).1) (group i).2 j := by
    dsimp only [ownerWord]
    rw [partition.apply_symm_apply]
  have step (u v : {base // AlignedBaseWithinCaps sites cap base})
      (hk : alignedOwnerCompressionKey ownerWord u.val = alignedOwnerCompressionKey ownerWord v.val)
      (hAnchor : u ∈ Set.range (alignedAnchorCappedBase sites cap query order hc))
      (hMatches : ∀ i, (profiles i).prepareOwner (localWord query i) (localWord u.val i) =
        some ((group i).1,(group i).2)) :
      v ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧
        ∀ i, (profiles i).prepareOwner (localWord query i) (localWord v.val i) =
          some ((group i).1,(group i).2) := by
    have hSafe : AlignedOwnerHiddenSafe query ownerWord u.val := by
      intro x
      obtain ⟨⟨i,j⟩,rfl⟩ := partition.symm.surjective x
      simpa only [hOwner,localWord] using
        (profiledOwner_success_safe (profiles i) (localWord query i)
          (localWord u.val i) (group i) (hMatches i)).2 j
    refine ⟨((alignedAnchorCappedBase_safe_iff_of_key sites cap query ownerWord order hc u v hk).mp
      ⟨hSafe,hAnchor⟩).2,?_⟩
    intro i
    apply profiledOwner_prepare_congr (profiles i) (localWord query i)
      (localWord u.val i) (localWord v.val i) (group i) _ (hMatches i)
    apply Prod.ext
    · ext j
      change j ∈ alignedBasePrivateSites (localWord u.val i) ↔
        j ∈ alignedBasePrivateSites (localWord v.val i)
      simp only [alignedBasePrivateSites,Finset.mem_filter,Finset.mem_univ,true_and]
      have hm := Finset.ext_iff.mp (congrArg Prod.fst hk) (partition.symm ⟨i,j⟩)
      simpa only [alignedOwnerCompressionKey,alignedBasePrivateSites,Finset.mem_filter,Finset.mem_univ,true_and,localWord] using hm
    · funext j
      simpa only [alignedOwnerCompressionKey,localWord,hOwner] using
        congrFun (congrArg Prod.snd hk) (partition.symm ⟨i,j⟩)
  exact ⟨fun ⟨hA,hM⟩ => step b c hkey hA hM,fun ⟨hA,hM⟩ => step c b hkey.symm hA hM⟩

private theorem ownerPartition_card {I : Type*} [Fintype I] [DecidableEq I]
    {blocks : ℕ} {J : Fin blocks → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (partition : I ≃ (i : Fin blocks) × J i)
    (s : Finset I) (parts : ∀ i, Finset (J i))
    (hMem : ∀ i j, j ∈ parts i ↔ partition.symm ⟨i,j⟩ ∈ s) :
    s.card = ∑ i, (parts i).card := by
  classical
  have hMap : (Finset.univ.sigma parts).map partition.symm.toEmbedding = s := by
    ext x
    obtain ⟨⟨i,j⟩,rfl⟩ := partition.symm.surjective x
    simp [Finset.mem_sigma,hMem]
  rw [← hMap,Finset.card_map,Finset.card_sigma]

/-- Local owner matches imply membership in the global stored copy family.
The edit counts in that family are the sums of the local profile counts. -/
theorem selectorHighProfiledOwner_globalCopy
    {I : Type*} [Fintype I] [DecidableEq I]
    {blocks : ℕ} {J : Fin blocks → Type*}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    (partition : I ≃ (i : Fin blocks) × J i)
    (admit : Finset I → Prop) (query base : I → Option (Bool × Bool))
    (ha : admit (alignedBasePrivateSites base))
    (profiles : ∀ i, AlignedLocalOwnerProfile (J i))
    (group : ∀ i, Σ _ : Fin (2^Fintype.card (J i)), ℕ)
    (hMatch : ∀ i, (profiles i).prepareOwner
      (fun j => query (partition.symm ⟨i,j⟩))
      (fun j => base (partition.symm ⟨i,j⟩)) = some ((group i).1,(group i).2)) :
    let ownerWord := fun x : I =>
      let z := partition x
      alignedIndexedOwnerWord (alignedMaskCode.symm (group z.1).1) (group z.1).2 z.2
    AlignedOwnerCopyProfile admit ownerWord base
      (∑ i, (profiles i).remove) (∑ i, (profiles i).add)
      (∑ i, ((profiles i).privateChanges+(profiles i).ordinaryChanges)) := by
  intro ownerWord
  let q (i : Fin blocks) (j : J i) := query (partition.symm ⟨i,j⟩)
  let b (i : Fin blocks) (j : J i) := base (partition.symm ⟨i,j⟩)
  let o (i : Fin blocks) := alignedIndexedOwnerWord (alignedMaskCode.symm (group i).1) (group i).2
  have hOwner (i : Fin blocks) (j : J i) : ownerWord (partition.symm ⟨i,j⟩) = o i j := by
    dsimp only [ownerWord,o]
    rw [partition.apply_symm_apply]
  have hLocal (i : Fin blocks) :
      AlignedOwnerCopyProfile (fun _ => True) (o i) (b i) (profiles i).remove (profiles i).add
        ((profiles i).privateChanges+(profiles i).ordinaryChanges) := by
    have hi := hMatch i
    rw [AlignedLocalOwnerProfile.prepareOwner_eq] at hi
    have hp := alignedProfiledSampleOwner_copy alignedMaskCode.symm
      (fun m => alignedIndexedOwnerWord (alignedMaskCode.symm m))
      (profiles i).sampleMasks (profiles i).sampleLabels (q i) (b i)
      (profiles i).remove (profiles i).add (profiles i).privateChanges (profiles i).ordinaryChanges
      (fun _ => True) trivial (group i).1 (group i).2 hi
    exact (alignedOwnerCopies_spec _ _ _ _ _ _).mp hp.1
  refine ⟨ha,?_,?_,?_⟩
  · rw [ownerPartition_card partition _ (fun i => alignedBasePrivateSites (b i) \
      alignedBasePrivateSites (o i))]
    · exact Finset.sum_congr rfl (fun i _ => (hLocal i).2.1)
    · intro i j
      simp [alignedBasePrivateSites, b,hOwner]
  · rw [ownerPartition_card partition _ (fun i => alignedBasePrivateSites (o i) \
      alignedBasePrivateSites (b i))]
    · exact Finset.sum_congr rfl (fun i _ => (hLocal i).2.2.1)
    · intro i j
      simp [alignedBasePrivateSites,b,hOwner]
  · rw [ownerPartition_card partition _ (fun i =>
      alignedOwnerRelabelSites (fun _ => none) (o i) (b i) true)]
    · exact Finset.sum_congr rfl (fun i _ => (hLocal i).2.2.2)
    · intro i j
      simp [alignedOwnerRelabelSites,b,hOwner]

/-- Every admitted blockwise incidence is copied to an owner in the
prepared route, using the same ranked list as the coefficient batching. -/
theorem selectorHighProfiledRoute_copied
    {I G : Type*} [Fintype I] [LinearOrder I]
    {blocks width : ℕ} {J : Fin blocks → Type*}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    (partition : I ≃ (i : Fin blocks) × J i)
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width)
    (query : I → Option (Bool × Bool)) (base : {base // AlignedBaseWithinCaps sites cap base})
    (hAdmit : admit (alignedBasePrivateSites base.val))
    (profiles : ∀ i, AlignedLocalOwnerProfile (J i))
    (hIncidence : ∀ i, ((fun j => query (partition.symm ⟨i,j⟩)),
      (fun j => base.val (partition.symm ⟨i,j⟩))) ∈ (profiles i).incidences) :
    let q := fun (i : Fin blocks) (j : J i) => query (partition.symm ⟨i,j⟩)
    let b := fun (i : Fin blocks) (j : J i) => base.val (partition.symm ⟨i,j⟩)
    ∃ group ∈ prepareProfiledBlockRoutes profiles q,
      (∀ i, (profiles i).prepareOwner (q i) (b i) = some ((group i).1,(group i).2)) ∧
      let ownerWord := fun x : I =>
        let z := partition x
        alignedIndexedOwnerWord (alignedMaskCode.symm (group z.1).1) (group z.1).2 z.2
      base ∈ alignedOwnerCopyList sites cap admit ownerWord
        (∑ i, (profiles i).remove) (∑ i, (profiles i).add)
        (∑ i, ((profiles i).privateChanges+(profiles i).ordinaryChanges)) ha rank := by
  intro q b
  obtain ⟨_,group,hRouted,hMatch⟩ := prepareProfiledBlockRoutes_correct profiles q b
    hIncidence (fun i => ((profiles i).route (q i)).card) (fun _ => le_rfl)
  refine ⟨group,hRouted,hMatch,?_⟩
  apply (alignedOwnerCopyList_spec sites cap admit _ _ _ _ ha rank base).mpr
  exact selectorHighProfiledOwner_globalCopy partition admit query base.val hAdmit profiles group hMatch

open Classical in
/-- Feed the ranked copy lists and the per-block gate predicate into
the representative dictionary contract used by the physical readout. -/
theorem selectorHighProfiledReadout_contract
    {I G : Type*} [Fintype I] [LinearOrder I]
    {blocks width : ℕ} {J : Fin blocks → Type*}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    (partition : I ≃ (i : Fin blocks) × J i)
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (profiles : ∀ i, AlignedLocalOwnerProfile (J i))
    (groups : Finset (∀ i, Σ _ : Fin (2^Fintype.card (J i)), ℕ))
    (fallback : groups)
    (columns : groups → ℕ)
    (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (columns g))
    (test : groups → {base // AlignedBaseWithinCaps sites cap base} → Bool) :
    let q := fun (i : Fin blocks) (j : J i) => query (partition.symm ⟨i,j⟩)
    let target := Set.range (alignedAnchorCappedBase sites cap query order hc)
    let route := prepareProfiledBlockRoutes profiles q
    let ownerWord := fun (g : groups) (x : I) =>
      let z := partition x
      alignedIndexedOwnerWord (alignedMaskCode.symm (g.val z.1).1) (g.val z.1).2 z.2
    let copies := fun g => alignedOwnerCopyList sites cap admit (ownerWord g)
      (∑ i, (profiles i).remove) (∑ i, (profiles i).add)
      (∑ i, ((profiles i).privateChanges+(profiles i).ordinaryChanges)) ha rank
    let routed : Finset groups := Finset.univ.filter (fun g : groups => g.val ∈ route)
    let select := compressedOwnerSelector (fun g k =>
      (compressedRepresentativeTable (key g) (copies g))[k.val]) test
    (route ⊆ groups) →
    (∀ b ∈ target, admit (alignedBasePrivateSites b.val) ∧
      ∀ i, (q i,(fun j => b.val (partition.symm ⟨i,j⟩))) ∈ (profiles i).incidences) →
    (∀ g b c, b ∈ copies g → c ∈ copies g → key g b = key g c →
      alignedOwnerCompressionKey (ownerWord g) b.val = alignedOwnerCompressionKey (ownerWord g) c.val) →
    (∀ g b, b ∈ copies g → (test g b = true ↔ b ∈ target ∧
      ∀ i, (profiles i).prepareOwner (q i) (fun j => b.val (partition.symm ⟨i,j⟩)) =
        some ((g.val i).1,(g.val i).2))) →
    ∃ owner : {base // AlignedBaseWithinCaps sites cap base} → groups,
      (∀ b ∈ target, b ∈ copies (owner b)) ∧
      (∀ g b, b ∈ copies g → (select g (key g b) = true ↔ b ∈ target ∧ owner b = g)) ∧
      (∀ g k, select g k = true → g ∈ routed) := by
  intro q target route ownerWord copies routed select hGroups hIncident hKey hTest
  let Matches (g : groups) (b : {base // AlignedBaseWithinCaps sites cap base}) :=
    ∀ i, (profiles i).prepareOwner (q i) (fun j => b.val (partition.symm ⟨i,j⟩)) =
      some ((g.val i).1,(g.val i).2)
  have hExists (b : {base // AlignedBaseWithinCaps sites cap base}) (hb : b ∈ target) :
      ∃ g : groups, g ∈ routed ∧ b ∈ copies g ∧ Matches g b := by
    obtain ⟨hadm,hinc⟩ := hIncident b hb
    obtain ⟨g,hg,hMatch,hCopy⟩ := selectorHighProfiledRoute_copied partition
      sites cap admit ha rank query b hadm profiles hinc
    exact ⟨⟨g,hGroups hg⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,hCopy,hMatch⟩
  let owner (b : {base // AlignedBaseWithinCaps sites cap base}) :=
    if hb : b ∈ target then (hExists b hb).choose else fallback
  have hOwn (b : {base // AlignedBaseWithinCaps sites cap base}) (hb : b ∈ target) :
      owner b ∈ routed ∧ b ∈ copies (owner b) ∧ Matches (owner b) b := by
    simp only [owner,dif_pos hb]
    exact (hExists b hb).choose_spec
  have hUnique (b : {base // AlignedBaseWithinCaps sites cap base}) (g h : groups)
      (hg : Matches g b) (hh : Matches h b) : g = h := by
    apply Subtype.ext
    funext i
    have he := Option.some.inj ((hg i).symm.trans (hh i))
    exact congrArg (fun x : Fin (2^Fintype.card (J i)) × ℕ =>
      (⟨x.1,x.2⟩ : Σ _ : Fin (2^Fintype.card (J i)), ℕ)) he
  have hCopied (b : {base // AlignedBaseWithinCaps sites cap base}) (hb : b ∈ target) :
      b ∈ copies (owner b) := (hOwn b hb).2.1
  have hTestOwner (g : groups) (b : {base // AlignedBaseWithinCaps sites cap base})
      (hb : b ∈ copies g) : test g b = true ↔ b ∈ target ∧ owner b = g := by
    rw [hTest g b hb]
    exact ⟨fun ⟨ht,hm⟩ => ⟨ht,hUnique b (owner b) g (hOwn b ht).2.2 hm⟩,
      fun ⟨ht,he⟩ => ⟨ht,he ▸ (hOwn b ht).2.2⟩⟩
  have hFiber (g : groups) (b c : {base // AlignedBaseWithinCaps sites cap base})
      (hb : b ∈ copies g) (hc' : c ∈ copies g) (hk : key g b = key g c) :
      test g b = test g c := by
    apply Bool.eq_iff_iff.mpr
    rw [hTest g b hb,hTest g c hc']
    exact selectorHighProfiledRouteFiber_iff partition sites cap query order hc b c profiles g.val
      (hKey g b c hb hc' hk)
  exact ⟨owner,hCopied,compressedRepresentative_selector_contract columns copies key test
    (· ∈ target) owner routed hCopied (fun b hb => (hOwn b hb).1) hTestOwner hFiber⟩

set_option maxHeartbeats 1000000 in
/-- The representative gate recognizes the group chosen by the profiled
product route for an anchor-range base. -/
theorem selectorHighRepresentativeGate_profiledRoute_meets
    {I G : Type*} [Fintype I] [DecidableEq I]
    {lim : Limits} {P : Program}
    {d entry pCompatible pOwner pLocal pLookup blocks queryAddr baseAddr width ctx : ℕ}
    {μ : ℕ → ℤ}
    (position : Fin width ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) order,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv order).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base})
    (size localCtx table radix : ℕ → ℕ)
    (profile : ∀ i, AlignedLocalOwnerProfile (Fin (size i)))
    (qWord bWord : ∀ i, Fin (size i) → Option (Bool × Bool))
    (group : {u : ∀ i : Fin blocks, Σ _ : Fin (2^Fintype.card (Fin (size i.val))), ℕ //
      ∀ i < blocks, selectorHighRoutedOwnerDigits u i < radix i}) (selected : Bool)
    (hSelect : selected = true ↔
      base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) ∧
        ∀ i : Fin blocks, (profile i.val).prepareOwner (qWord i.val) (bWord i.val) =
          some ((group.val i).1,(group.val i).2))
    (he : P[entry]? = some (selectorHighRepresentativeGateBody pCompatible pOwner))
    (hScan : P[pCompatible]? = some selectorHighRepresentativeCompatibilityBody)
    (hOwnerCode : P[pOwner]? = some (selectorHighBlockOwnerBody pLocal blocks))
    (hLocalCode : P[pLocal]? = some (selectorHighOwnerContextLookupBody pLookup))
    (hLookup : P[pLookup]? = some selectorHighOwnerTableLookupBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hOrder : (order : ℤ) ≤ lim.word)
    (hQData : ∀ i : Fin width, μ (queryAddr+i.val) = selectorHighAnchorLetterCode (query (position i)))
    (hBData : ∀ i : Fin width, μ (baseAddr+i.val) = selectorHighAnchorLetterCode (base.val (position i)))
    (hWidth : width = ∑ j ∈ Finset.range blocks, size j)
    (hCtx : ctx+4*blocks ≤ lim.space)
    (hQPacked : queryAddr+width+selectorHighOwnerPackedOffset size blocks ≤ lim.space)
    (hBPacked : baseAddr+width+selectorHighOwnerPackedOffset size blocks ≤ lim.space)
    (hDescriptors : ∀ i < blocks,
      let offset := (∑ j ∈ Finset.range blocks, size j)+selectorHighOwnerPackedOffset size i+1
      μ (ctx+4*i) = (offset : ℤ) ∧ μ (ctx+4*i+1) = (offset : ℤ) ∧
      μ (ctx+4*i+2) = localCtx i ∧ μ (ctx+4*i+3) = radix i)
    (hLocalFit : ∀ i < blocks, localCtx i+2 ≤ lim.space)
    (hCached : ∀ i < blocks,
      let header := (∑ j ∈ Finset.range blocks, size j)+selectorHighOwnerPackedOffset size i
      μ (queryAddr+header) = ((selectorHighOwnerWordEquiv (size i)) (qWord i)).val ∧
      μ (baseAddr+header) = ((selectorHighOwnerWordEquiv (size i)) (bWord i)).val)
    (hContext : ∀ i < blocks, μ (localCtx i) = (5^size i : ℕ) ∧
      μ (localCtx i+1) = (table i : ℤ))
    (hTable : ∀ i < blocks, table i+(5^size i)^2 ≤ lim.space)
    (hLoad : ∀ i < blocks, ∀ u v : Fin (5^size i),
      let word := (selectorHighOwnerWordEquiv (size i)).symm
      μ (table i+u.val*5^size i+v.val) =
        (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ∧
      (selectorHighOwnerReturnCode ((profile i).prepareOwner (word u) (word v)) : ℤ) ≤ lim.word)
    (hRadix : ∀ i < blocks, (radix i : ℤ) ≤ lim.word)
    (hBound : ∀ n ≤ blocks, ((∏ i ∈ Finset.range n, radix i : ℕ) : ℤ) ≤ lim.word)
    (hIncidence : base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc) →
      ∀ i : Fin blocks, (qWord i.val,bWord i.val) ∈ (profile i.val).incidences)
    (hRouteBound : ∀ u ∈ prepareProfiledBlockRoutes (fun i : Fin blocks => profile i.val)
      (fun i => qWord i.val), ∀ i < blocks, selectorHighRoutedOwnerDigits u i < radix i) :
    Meets lim P entry d [queryAddr,baseAddr,width,(alignedBasePrivateSites query).card,
      (alignedBasePrivateSites base.val).card,order,ctx,selectorHighRoutedOwnerEmbedding radix group] μ
      (32*width+(blocks*142+50)+60)
      (fun ret out => ret = (if selected then 1 else 0) ∧ out = μ) := by
  classical
  let route := prepareProfiledBlockRoutes (fun i : Fin blocks => profile i.val) (fun i => qWord i.val)
  let Member := base ∈ Set.range (alignedAnchorCappedBase sites cap query order hc)
  let Matches (u : ∀ i : Fin blocks, Σ _ : Fin (2^Fintype.card (Fin (size i.val))), ℕ) :=
    ∀ i : Fin blocks, (profile i.val).prepareOwner (qWord i.val) (bWord i.val) = some ((u i).1,(u i).2)
  have hExists (hm : Member) :
      ∃ u : {u : ∀ i : Fin blocks, Σ _ : Fin (2^Fintype.card (Fin (size i.val))), ℕ //
        ∀ i < blocks, selectorHighRoutedOwnerDigits u i < radix i},
        u.val ∈ route ∧ Matches u.val := by
    obtain ⟨_,u,hu,hMatch⟩ := prepareProfiledBlockRoutes_correct
      (fun i : Fin blocks => profile i.val) (fun i => qWord i.val) (fun i => bWord i.val)
      (hIncidence hm) (fun i => ((profile i.val).route (qWord i.val)).card) (fun _ => le_rfl)
    exact ⟨⟨u,hRouteBound u hu⟩,hu,hMatch⟩
  generalize hOwner : (if hm : Member then (hExists hm).choose else group) = owner
  have hCanonical (hm : Member) : Matches owner.val := by
    rw [← hOwner, dif_pos hm]
    exact (hExists hm).choose_spec.2
  have hChosen (hm : Member) : Matches group.val ↔ owner = group := by
    constructor
    · intro hg
      apply Subtype.ext
      funext i
      have hh : some ((owner.val i).1,(owner.val i).2) =
          some ((group.val i).1,(group.val i).2) := (hCanonical hm i).symm.trans (hg i)
      have h := Option.some.inj hh
      exact congrArg (fun x : Fin (2^Fintype.card (Fin (size i.val))) × ℕ =>
        (⟨x.1,x.2⟩ : Σ _ : Fin (2^Fintype.card (Fin (size i.val))), ℕ)) h
    · intro h
      rw [← h]
      exact hCanonical hm
  have hSelected : selected = true ↔ Member ∧ owner = group := by
    rw [hSelect]
    exact ⟨fun ⟨hm,hg⟩ => ⟨hm,(hChosen hm).mp hg⟩,
      fun ⟨hm,heq⟩ => ⟨hm,(hChosen hm).mpr heq⟩⟩
  let encode := selectorHighRoutedOwnerEmbedding radix (blocks := blocks) (maskCount := fun i => 2^Fintype.card (Fin (size i.val)))
  have hExpected : (encode group : ℤ) ≤ lim.word := by
    have h := selectorHighBlockOwnerCode_lt radix (selectorHighRoutedOwnerDigits group.val) blocks
      group.property
    exact le_trans (by exact_mod_cast h.le) (hBound blocks le_rfl)
  refine selectorHighRepresentativeGate_rawReadout_meets position sites cap query order hc base
    encode owner group selected hSelected he hScan (by omega) hSpace hFour
    (by omega) (by omega) hOrder (by omega) hExpected hQData hBData ?_
  intro hMember
  let digit (i : ℕ) := selectorHighOwnerReturnCode ((profile i).owner (qWord i) (bWord i))
  have hAgree (i : ℕ) (hi : i < blocks) : selectorHighRoutedOwnerDigits owner.val i = digit i := by
    have h := hCanonical hMember ⟨i,hi⟩
    rw [AlignedLocalOwnerProfile.prepareOwner_eq] at h
    simp only [selectorHighRoutedOwnerDigits, dif_pos hi, digit, h]
  have hDigit (i : ℕ) (hi : i < blocks) : digit i < radix i := by
    rw [← hAgree i hi]
    exact owner.property i hi
  have hCode (n : ℕ) (hn : n ≤ blocks) :
      selectorHighBlockOwnerCode radix digit n =
        selectorHighBlockOwnerCode radix (selectorHighRoutedOwnerDigits owner.val) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [selectorHighBlockOwnerCode,selectorHighBlockOwnerCode,
        ih (Nat.le_of_succ_le hn),hAgree n (Nat.lt_of_succ_le hn)]
  have hID : selectorHighBlockOwnerCode radix digit blocks = encode owner := hCode blocks le_rfl
  have hOwned := selectorHighBlockOwnerPackedTables_meets (d := d+1)
    size localCtx table radix profile qWord bWord hOwnerCode hLocalCode hLookup hDepth hSpace
    (by omega) hFour hCtx (by omega) (by omega)
    hDescriptors hLocalFit hCached hContext hTable hLoad hDigit hRadix hBound
  exact hOwned.mono le_rfl (fun _ _ ⟨hRet,hBound,hMem⟩ => by
    change _ = (selectorHighBlockOwnerCode radix digit blocks : ℤ) at hRet
    rw [hID] at hRet
    exact ⟨hRet,hRet ▸ hBound,hMem⟩)

/-- Use the existing fixed-width argument reader for the eight fields
of a selector cell's representative check. -/
theorem selectorHighRepresentativeRecord_meets
    {lim : Limits} {P : Program} {d entry pGate ctx i tick : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (args : List ℤ)
    (he : P[entry]? = some (selectorHighCSRScheduleStepBody pGate 8))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 8 ≤ lim.word) (hFit : ctx+8*i+8 ≤ lim.space)
    (hLen : args.length = 8)
    (hData : ∀ j (hj : j < args.length), μ (ctx+8*i+j) = args[j])
    (hGate : Meets lim P pGate (d+1) args μ tick post) :
    Meets lim P entry d [ctx,i] μ (tick+44) post := by
  obtain ⟨body,hBody,out,time,hRun,hTime,hPost⟩ :=
    selectorHighCSRScheduleStep_meets (item := 0) (bucketSize := 0)
      args he hDepth hSpace hSmall hFit hLen hData hGate
  have hFrame : frame [(ctx : ℤ),i,0,0] = frame [(ctx : ℤ),i] := by
    exact frame_append_zeros [(ctx : ℤ),i] 2
  simp only [Nat.cast_zero, hFrame] at hRun
  exact ⟨body,hBody,out,time,hRun,hTime,hPost⟩

/-- The dense fill's callback reads only the initialized eight-word
record before entering the representative gate. -/
theorem selectorHighRepresentativeRecord_initialized
    {lim : Limits} {P : Program} {d t pGate ctx i : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {body : Stmt}
    (args : List ℤ) (hGate : P[pGate]? = some body)
    (hLen : args.length = 8)
    (hData : ∀ j (hj : j < args.length), μ (ctx+8*i+j) = args[j])
    (hLive : OracleWalshInitializedRange live (ctx+8*i) 8)
    (hRun : Exec lim P d (selectorHighCSRScheduleStepBody pGate 8)
      ⟨frame [ctx,i],μ⟩ out t)
    (hTrack : ∀ after work, Exec lim P (d+1) body ⟨frame args,μ⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body ⟨frame args,μ⟩ after work live next) :
    ∃ next, OracleNativeInitializedExec lim P d (selectorHighCSRScheduleStepBody pGate 8)
      ⟨frame [ctx,i],μ⟩ out t live next := by
  unfold selectorHighCSRScheduleStepBody at hRun ⊢
  cases hRun with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ after _ _ _ _ work hArgs hCode hDepth hBody =>
  rw [hGate,Option.some.injEq] at hCode
  cases hCode
  have hArgsEq : ((List.range 8).map (fun j => μ (ctx+8*i+j))) = args := by
    apply List.ext_getElem
    · simp [hLen]
    · intro j hj hj'
      simpa only [List.getElem_map,List.getElem_range] using hData j hj'
  have hVals :
      ((List.range 8).map (fun j : ℕ => μ (((ctx : ℤ)+8*i+(j : ℤ)).toNat))) = args := by
    rw [← hArgsEq]
    apply List.map_congr_left
    intro j _
    congr 1
  have hBody' : Exec lim P (d+1) body ⟨frame args,μ⟩ after work := by
    simpa [List.map_map,Function.comp_def,Expr.val,Op.eval,hVals] using hBody
  obtain ⟨next,hTrace⟩ := hTrack after work hBody'
  refine ⟨next,.seq (.set hSet (by trivial))
    (.call (σ' := after) hArgs ?_ hGate hDepth ?_)⟩
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have hJ := List.mem_range.mp hj
    have hCell := hLive (j : ℤ) (by positivity) (by exact_mod_cast hJ)
    exact ⟨by trivial,by simpa [Expr.val,Op.eval,Nat.cast_add,Nat.cast_mul] using hCell⟩
  · simpa [List.map_map,Function.comp_def,Expr.val,Op.eval,hVals] using hTrace

/-- Fill the allocated selector operand in address order, calling the
representative test once per cell. -/
def selectorHighDenseOwnerSelectorBody (pTest : ℕ) : Stmt :=
  .for 3 (v 1) (.call pTest [v 0,v 3] 4 ;; .store (v 2 +' v 3) (v 4))

theorem selectorHighDenseOwnerSelector_meets
    {lim : Limits} {P : Program} {d entry pTest ctx cells dst tick : ℕ}
    {μ : ℕ → ℤ} (selected : ℕ → Bool)
    (he : P[entry]? = some (selectorHighDenseOwnerSelectorBody pTest))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+cells ≤ lim.space)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d < lim.depth)
    (hTest : ∀ i < cells, ∀ mem, SameOutside μ mem dst cells →
      Meets lim P pTest (d+1) [ctx,i] mem tick
        (fun ret out => ret = (if selected i then 1 else 0) ∧ out = mem)) :
    Meets lim P entry d [ctx,cells,dst] μ (cells*(tick+20)+6) (fun _ out =>
      SameOutside μ out dst cells ∧
      ∀ i < cells, out (dst+i) = (if selected i then 1 else 0)) := by
  let Inv (j : ℕ) (mem : ℕ → ℤ) := SameOutside μ mem dst cells ∧
    ∀ i < j, mem (dst+i) = (if selected i then 1 else 0)
  apply Meets.of_body he
  unfold selectorHighDenseOwnerSelectorBody
  refine Ends.forScratch [4] Inv cells (tick+12) ⟨fun _ _ => rfl,by simp⟩ ?_ ?_ ?_
    (by simp) (by simp) (by omega) (by
      simp only [Expr.cost]
      have h := Nat.mul_le_mul_left cells (show 1+(tick+12)+7 ≤ tick+20 by omega)
      omega)
  · intro i loc mem hi ⟨hOutside,hWritten⟩
    have hAddr : ((dst : ℤ)+i).toNat = dst+i := by omega
    refine Ends.next (tick+4)
      (Ends.callTo (hTest i hi mem hOutside) ?_ ?_ hDepth (by light_time)) (by omega)
    · intro ret out ⟨hRet,hOut⟩
      subst out
      have hVal : |(if selected i then (1 : ℤ) else 0)| ≤ lim.word := by split <;> simp <;> omega
      light_store (dst+i) (if selected i then (1 : ℤ) else 0) using hAddr,hRet
      refine ⟨?_,?_⟩
      · intro z hz
        have hNe : z ≠ dst+i := by unfold Outside at hz; omega
        simpa only [Function.update_of_ne hNe] using hOutside z hz
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hLt
        · simp
        · simpa only [Function.update_of_ne (show dst+j ≠ dst+i by omega)] using hWritten j hLt
    · light_side
  · intro _ _ h
    exact h
  · intros
    light_side

/-- Fill the selector from contiguous eight-word gate records. The input records
are preserved because the destination range is disjoint from the record range. -/
theorem selectorHighDenseRepresentativeRecords_meets
    {lim : Limits} {P : Program} {d entry pTest pGate ctx cells dst tick : ℕ}
    {μ : ℕ → ℤ} (args : ℕ → List ℤ) (selected : ℕ → Bool)
    (he : P[entry]? = some (selectorHighDenseOwnerSelectorBody pTest))
    (hCode : P[pTest]? = some (selectorHighCSRScheduleStepBody pGate 8))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+cells ≤ lim.space)
    (hFit : ctx+8*cells ≤ lim.space)
    (hDisjoint : ctx+8*cells ≤ dst ∨ dst+cells ≤ ctx)
    (hSmall : 8 ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hLen : ∀ i < cells, (args i).length = 8)
    (hData : ∀ i < cells, ∀ j (hj : j < (args i).length),
      μ (ctx+8*i+j) = (args i)[j])
    (hGate : ∀ i < cells, ∀ mem, SameOutside μ mem dst cells →
      Meets lim P pGate (d+2) (args i) mem tick
        (fun ret out => ret = (if selected i then 1 else 0) ∧ out = mem)) :
    Meets lim P entry d [ctx,cells,dst] μ (cells*(tick+44+20)+6) (fun _ out =>
      SameOutside μ out dst cells ∧
      ∀ i < cells, out (dst+i) = (if selected i then 1 else 0)) := by
  have hCtx : (ctx : ℤ) ≤ lim.word := by
    exact le_trans (by exact_mod_cast (show ctx ≤ lim.space by omega)) hSpace
  refine selectorHighDenseOwnerSelector_meets selected he hSpace hDst hCtx
    (by omega) (by omega) ?_
  intro i hi mem hOutside
  refine selectorHighRepresentativeRecord_meets (args i) hCode hDepth hSpace hSmall
    (by omega) (hLen i hi) ?_ (hGate i hi mem hOutside)
  intro j hj
  have hJ : j < 8 := by simpa only [hLen i hi] using hj
  have hAddr : Outside dst cells (ctx+8*i+j) := by
    unfold Outside
    rcases hDisjoint with h | h <;> omega
  rw [hOutside _ hAddr]
  exact hData i hi j hj

theorem selectorHighDenseOwnerSelector_initialized
    {lim : Limits} {P : Program} {d t pTest ctx cells dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {body : Stmt}
    (hCode : P[pTest]? = some body)
    (hRun : Exec lim P d (selectorHighDenseOwnerSelectorBody pTest)
      ⟨frame [ctx,cells,dst],μ⟩ out t)
    (hTest : ∀ i < cells, ∀ mem after work r, live ⊆ r →
      Exec lim P (d+1) body ⟨frame [ctx,i],mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [ctx,i],mem⟩ after work r next) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighDenseOwnerSelectorBody pTest)
      ⟨frame [ctx,cells,dst],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready dst cells := by
  let Inv (j : ℕ) (s : State) (r : Set ℤ) :=
    s.loc 0 = (ctx : ℤ) ∧ s.loc 1 = (cells : ℤ) ∧ s.loc 2 = (dst : ℤ) ∧
    s.loc 3 = (j : ℤ) ∧ live ⊆ r ∧ OracleWalshInitializedRange r dst j
  unfold selectorHighDenseOwnerSelectorBody at hRun ⊢
  obtain ⟨ready,hTrace,hFinal⟩ := oracleNativeFor_initialized _ _ Inv hRun
    ⟨rfl,rfl,rfl,rfl,Set.Subset.rfl,by intro i hi hlo; omega⟩
    (fun _ _ _ h => ⟨h.2.2.2.1,h.2.1,trivial⟩) (by
      intro j hj a b work r hInv hStep
      obtain ⟨h0,h1,h2,h3,hSub,hPrefix⟩ := hInv
      cases hStep with | seq hCall hStore =>
      cases hCall with | @call _ _ after _ _ _ _ subWork hArgs hEntry hDepth hExec =>
      rw [hCode,Option.some.injEq] at hEntry
      cases hEntry
      obtain ⟨next,hTrace⟩ := hTest j hj a.mem after subWork r hSub
        (by simpa [Expr.val,h0,h3] using hExec)
      cases hStore with | store ha hv hf =>
      refine ⟨_,.seq (.call (σ' := after) hArgs (by simp [OracleNativeExpressionReads])
        hCode hDepth (by simpa [Expr.val,h0,h3] using hTrace))
        (.store ha hv hf (by trivial) (by trivial)),?_,?_,?_,?_,?_,?_⟩
      · simpa [Function.update_of_ne] using h0
      · simpa [Function.update_of_ne] using h1
      · simpa [Function.update_of_ne] using h2
      · simp [Expr.val,Op.eval,Function.update_of_ne,h3]
      · exact fun z hz => Set.mem_insert_of_mem _ (hTrace.keeps (hSub hz))
      · intro i hi hLt
        by_cases h : i < (j : ℤ)
        · exact Set.mem_insert_of_mem _ (hTrace.keeps (hPrefix i hi h))
        · have he : i = j := by omega
          simp [Expr.val,Function.update_of_ne,h2,h3,he])
  exact ⟨ready,hTrace,hFinal.2.2.2.2.2⟩

/-- An initialized record table and an initialization-safe gate suffice to
initialize the complete dense selector operand. -/
theorem selectorHighDenseRepresentativeRecords_initialized
    {lim : Limits} {P : Program} {d t pTest pGate ctx cells dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {gate : Stmt}
    (hCode : P[pTest]? = some (selectorHighCSRScheduleStepBody pGate 8))
    (hGate : P[pGate]? = some gate)
    (hRecords : OracleWalshInitializedRange live ctx (8 * cells))
    (hRun : Exec lim P d (selectorHighDenseOwnerSelectorBody pTest)
      ⟨frame [ctx,cells,dst],μ⟩ out t)
    (hTrack : ∀ i < cells, ∀ mem after work r, live ⊆ r →
      Exec lim P (d+2) gate
        ⟨frame ((List.range 8).map (fun j => mem (ctx+8*i+j))),mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+2) gate
        ⟨frame ((List.range 8).map (fun j => mem (ctx+8*i+j))),mem⟩ after work r next) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighDenseOwnerSelectorBody pTest)
      ⟨frame [ctx,cells,dst],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready dst cells := by
  refine selectorHighDenseOwnerSelector_initialized hCode hRun ?_
  intro i hi mem after work r hSub hExec
  let args := (List.range 8).map (fun j => mem (ctx+8*i+j))
  refine selectorHighRepresentativeRecord_initialized args hGate (by simp [args])
    ?_ ?_ hExec (hTrack i hi mem · · r hSub ·)
  · intro j hj
    simp [args]
  · intro j hjLow hjHigh
    have hOffset : 0 ≤ 8*(i : ℤ)+j := by omega
    have hBound : 8*(i : ℤ)+j < 8*(cells : ℤ) := by omega
    convert hSub (hRecords (8*(i : ℤ)+j) hOffset hBound) using 1 <;> ring

/-- Materialize the marks from the bucket's occurrence IDs and pack
the resulting selector operand in the same native procedure. -/
def selectorHighPairedSelectorBody (pPair pSelector : ℕ) : Stmt :=
  .call pPair [v 8,v 10,v 11,v 12,v 9,v 3,v 13] 14 ;;
  .call pSelector [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 0

/-- Charge the mark stream by its occurrence count, including repeated
keys, and the packed tensor by its rectangular extent. -/
theorem selectorHighPairedSelectorTime_eq (a b n count : ℕ) :
    selectorHighPairedMarksTime count+selectorHighSelectorInputTime a b n count+25 =
      selectorTensorMapGenerateTime a b n+115*count+58*((a*b)^n)+200 := by
  unfold selectorHighPairedMarksTime selectorHighSelectorInputTime selectorHighSelectorMarksTime
  omega

/-- Bound the length of a paired mark stream from its row/key fibers.
The fibers count occurrences, including repeated cells. -/
theorem selectorHighPairedMarks_count_le
    (rows inner depth count multiplicity : ℕ) (occurrence rowRank innerRank : ℕ → ℕ)
    (hRows : ∀ j < count, rowRank (occurrence j) < rows^depth)
    (hInner : ∀ j < count, innerRank (occurrence j) < inner^depth)
    (hMultiplicity : ∀ row < rows^depth, ∀ key < inner^depth,
      ((Finset.range count).filter (fun j =>
        rowRank (occurrence j) = row ∧ innerRank (occurrence j) = key)).card ≤ multiplicity) :
    count ≤ multiplicity*(rows*inner)^depth := by
  let pair (j : ℕ) := (rowRank (occurrence j),innerRank (occurrence j))
  let cells := (Finset.range (rows^depth)) ×ˢ (Finset.range (inner^depth))
  have hMap : Set.MapsTo pair ↑(Finset.range count) ↑cells := by
    intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hRows j (Finset.mem_range.mp hj)),
      Finset.mem_range.mpr (hInner j (Finset.mem_range.mp hj))⟩
  calc
    count = ∑ cell ∈ cells, ((Finset.range count).filter (fun j => pair j = cell)).card := by
      simpa only [Finset.card_range] using Finset.card_eq_sum_card_fiberwise hMap
    _ ≤ ∑ _cell ∈ cells, multiplicity := by
      apply Finset.sum_le_sum
      intro cell hc
      rcases cell with ⟨r,k⟩
      obtain ⟨hr,hk⟩ := Finset.mem_product.mp hc
      simpa [pair,Prod.mk.injEq] using
        hMultiplicity r (Finset.mem_range.mp hr) k (Finset.mem_range.mp hk)
    _ = _ := by simp [cells,Finset.card_product,mul_pow,Nat.mul_comm]

/-- The paired-mark left operand may repeat ranks. Charge its actual
occurrence count against the tile's rank volume. -/
theorem selectorHighPairedSchedule_stepTime_le {w : ℕ}
    (A : SelectorHighCSRScheduleABI) (J : SelectorTileScheduledJob w) (count multiplicity : ℕ)
    (hi : 0 < J.p.rows) (hk : 1 < J.p.inner) (hj : 0 < J.p.cols)
    (hDepth : 0 < J.p.depth)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank)
    (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hCount : count ≤ multiplicity*J.p.rank^J.p.depth) :
    A.stepTime J (selectorHighConcreteMetadataTime J)
      (selectorHighPairedMarksTime count+
        selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth count+25) ≤
      (selectorHighConcreteVisitCoeff A J.p.rows J.p.inner J.p.cols J.p.rank+(115*multiplicity+45))*
        (J.p.depth+1)*J.p.rank^J.p.depth := by
  let C := selectorHighConcreteVisitCoeff A J.p.rows J.p.inner J.p.cols J.p.rank
  let V := J.p.rank^J.p.depth
  let L := J.p.depth+1
  have hBase := selectorHighConcreteSchedule_stepTime_le A J 0 hi hk hj hDepth hLeft hRight (by omega)
  change _ ≤ C*L*V at hBase
  have hDiff : A.stepTime J (selectorHighConcreteMetadataTime J)
      (selectorHighPairedMarksTime count+
        selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth count+25) =
      A.stepTime J (selectorHighConcreteMetadataTime J)
        (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth 0)+115*count+45 := by
    unfold SelectorHighCSRScheduleABI.stepTime SelectorHighCSRScheduleABI.stageTime
      selectorLightJobPipelineTime selectorHighPairedMarksTime selectorHighSelectorInputTime
      selectorHighSelectorMarksTime
    ring
  have hV : 1 ≤ V := pow_pos ((Nat.mul_pos hi (by omega : 0 < J.p.inner)).trans_le hLeft) _
  have hL : 1 ≤ L := by unfold L; omega
  have hExtra : 115*count+45 ≤ (115*multiplicity+45)*L*V := by
    calc
      _ ≤ 115*(multiplicity*V)+45*V := add_le_add (Nat.mul_le_mul_left 115 hCount)
        (by simpa using Nat.mul_le_mul_left 45 hV)
      _ = (115*multiplicity+45)*V := by ring
      _ ≤ _ := Nat.mul_le_mul_right V (by simpa using Nat.mul_le_mul_left (115*multiplicity+45) hL)
  rw [hDiff,add_assoc]
  calc
    _ ≤ C*L*V+(115*multiplicity+45)*L*V := add_le_add hBase hExtra
    _ = _ := by change _ = (C+(115*multiplicity+45))*L*V; ring

section

open APSP.PriceCertificate

/-- Charge support traversal and loop setup to the same anchor inventory
as the callback, including order zero. -/
theorem selectorHighAnchorVisitTime_le (H order work : ℕ) (hOrder : order ≤ H) :
    selectorHighAnchorVisitTime H order work ≤
      (H.choose order*4^order)*(work+76*order+248) := by
  let Q := H.choose order
  let L := (4 : ℕ)^order
  have hQ : 1 ≤ Q := Nat.choose_pos hOrder
  have hL : 1 ≤ L := pow_pos (by decide : 0 < (4 : ℕ)) _
  have hQL : 1 ≤ Q*L := Nat.mul_pos hQ hL
  change 16*order+Q*(L*(work+18)+20+60*order+145)+65 ≤ _
  calc
    _ = Q*L*(work+18)+Q*(60*order+165)+(16*order+65) := by ring
    _ ≤ Q*L*(work+18)+Q*L*(60*order+165)+Q*L*(16*order+65) := by
      exact add_le_add (add_le_add le_rfl
        (Nat.mul_le_mul_right (60*order+165) (by simpa using Nat.mul_le_mul_left Q hL)))
        (by simpa using Nat.mul_le_mul_right (16*order+65) hQL)
    _ = _ := by change _ = Q*L*(work+76*order+248); ring

/-- Bound the complete native traversal from the query count, the
per-query anchor entropy, and the per-anchor callback allowance. -/
theorem selectorHighAnchorVisitBudget_le {ι : Type*}
    (visits : Finset ι) (privateSize order work : ι → ℕ) (n base rate loss C A : ℝ)
    (hn : 0 < n) (hA : 0 ≤ A)
    (hOrder : ∀ i ∈ visits, order i ≤ privateSize i)
    (hEntropy : ∀ i ∈ visits,
      selectionEntropy (privateSize i) (order i)+(order i : ℝ)*Real.log 4 ≤ rate*Real.log n)
    (hVisits : (visits.card : ℝ) ≤ C*n^base)
    (hWork : ∀ i ∈ visits, ((work i+76*order i+248 : ℕ) : ℝ) ≤ A*n^loss) :
    (∑ i ∈ visits, (selectorHighAnchorVisitTime (privateSize i) (order i) (work i) : ℝ)) ≤
      (A*C)*n^(base+rate+loss) := by
  have hInv := selectorHighAnchorInventory_le visits privateSize order n rate (C*n^base)
    hn hOrder hEntropy hVisits
  calc
    _ ≤ ∑ i ∈ visits, (A*n^loss)*(((privateSize i).choose (order i)*4^(order i) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := selectorHighAnchorVisitTime_le (privateSize i) (order i) (work i) (hOrder i hi)
      refine (show (selectorHighAnchorVisitTime (privateSize i) (order i) (work i) : ℝ) ≤
        (((privateSize i).choose (order i)*4^(order i)*(work i+76*order i+248) : ℕ) : ℝ)
        by exact_mod_cast h).trans ?_
      rw [Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hWork i hi) (by positivity)
    _ ≤ (A*n^loss)*((C*n^base)*n^rate) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by rw [Real.rpow_add hn,Real.rpow_add hn]; ring

end

/-- A bound that charges every block-major request for the full order
at the padded middle dimension already pays at least cubic work.
The query-specific schedule therefore needs a sharper inventory. -/
theorem oracleLightHighFullAnchorEnvelope_cubic
    (x : OracleInst) (hp : 0 < x.p) (hs : 0 < x.s) (H : ℕ)
    (hH : (oracleUnitPackedLayout x 0 hp).middleBits ≤ H) :
    x.n^3*x.p ≤ x.len*(H.choose H*4^H) := by
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let blocks := (x.n+x.s-1)/x.s
  have hBlocks : x.n ≤ blocks*x.s := by
    simpa only [blocks,Nat.ceilDiv_eq_add_pred_div] using
      (Nat.le_ceilDiv_mul (a := x.n) hs)
  have hScale : x.s*x.p ≤ 4^M := by
    exact Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) _
  calc
    x.n^3*x.p = (x.n*x.p)*(x.n*x.n) := by ring
    _ ≤ ((blocks*x.s)*x.p)*(x.n*x.n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBlocks)
    _ = x.len*(x.s*x.p) := by unfold OracleInst.len blocks; ring
    _ ≤ x.len*4^M := Nat.mul_le_mul_left _ hScale
    _ ≤ _ := by
      simp only [Nat.choose_self,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hH)

theorem oracleLightHighFullAnchorVisitEnvelope_cubic
    (x : OracleInst) (hp : 0 < x.p) (hs : 0 < x.s) (H work : ℕ)
    (hH : (oracleUnitPackedLayout x 0 hp).middleBits ≤ H) :
    x.n^3*x.p ≤ x.len*selectorHighAnchorVisitTime H H work := by
  refine (oracleLightHighFullAnchorEnvelope_cubic x hp hs H hH).trans
    (Nat.mul_le_mul_left _ ?_)
  simp only [Nat.choose_self,one_mul,selectorHighAnchorVisitTime,selectorHighAnchorLabelsTime]
  have h := Nat.le_mul_of_pos_right (4^H) (show 0 < work+18 by omega)
  omega

/-- The paired-mark stream adds exactly 115 visitor steps per anchor
occurrence over the same tile with an empty mark stream. -/
theorem selectorHighPairedSchedule_charge_eq {w : ℕ}
    (S : Setting w) (A : SelectorHighCSRScheduleABI) (J : SelectorTileScheduledJob w)
    (metaFuel count : ℕ) :
    J.cleanedShiftTileCharge S
      (A.stepTime J metaFuel (selectorHighPairedMarksTime count+
        selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth count+25)) =
    J.cleanedShiftTileCharge S
      (A.stepTime J metaFuel (selectorHighPairedMarksTime 0+
        selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth 0+25))+
      stepsPerStep S.disp*115*count := by
  unfold SelectorTileScheduledJob.cleanedShiftTileCharge
    SelectorHighCSRScheduleABI.stepTime SelectorHighCSRScheduleABI.stageTime
    selectorLightJobPipelineTime selectorHighPairedMarksTime selectorHighSelectorInputTime
    selectorHighSelectorMarksTime
  ring

/-- Separate the occurrence work from the fixed tensor stages. -/
theorem selectorHighPairedCharge_le_of_count {w tiles : ℕ}
    (S : Setting w) (A : SelectorHighCSRScheduleABI) (job : Fin tiles → SelectorTileScheduledJob w)
    (metaFuel count : Fin tiles → ℕ) (total : ℕ) (hCount : (∑ i, count i) ≤ total) :
    (∑ i, (job i).cleanedShiftTileCharge S (A.stepTime (job i) (metaFuel i)
      (selectorHighPairedMarksTime (count i)+
        selectorHighSelectorInputTime (job i).p.rows (job i).p.inner (job i).p.depth (count i)+25))) ≤
    (∑ i, (job i).cleanedShiftTileCharge S (A.stepTime (job i) (metaFuel i)
      (selectorHighPairedMarksTime 0+
        selectorHighSelectorInputTime (job i).p.rows (job i).p.inner (job i).p.depth 0+25)))+
    stepsPerStep S.disp*115*total := by
  conv_lhs =>
    arg 2
    intro i
    rw [selectorHighPairedSchedule_charge_eq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl (Nat.mul_le_mul_left _ hCount)

/-- Charge original anchor occurrences across tiles before projecting
to compressed keys, where marks may coincide. -/
theorem selectorHighPairedAnchorCharge_le
    {I : Type} [Fintype I] [DecidableEq I] {w tiles rows H : ℕ}
    (S : Setting w) (A : SelectorHighCSRScheduleABI) (job : Fin tiles → SelectorTileScheduledJob w)
    (metaFuel count : Fin tiles → ℕ) (query : Fin rows → I → Option (Bool × Bool)) (order : ℕ)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H)
    (assign : (Σ i : Fin tiles, Fin (count i)) →
      (Σ u, AlignedHighBoxKey (alignedBasePrivateSites (query u)) order))
    (hAssign : Function.Injective assign) :
    (∑ i, (job i).cleanedShiftTileCharge S (A.stepTime (job i) (metaFuel i)
      (selectorHighPairedMarksTime (count i)+
        selectorHighSelectorInputTime (job i).p.rows (job i).p.inner (job i).p.depth (count i)+25))) ≤
    (∑ i, (job i).cleanedShiftTileCharge S (A.stepTime (job i) (metaFuel i)
      (selectorHighPairedMarksTime 0+
        selectorHighSelectorInputTime (job i).p.rows (job i).p.inner (job i).p.depth 0+25)))+
    stepsPerStep S.disp*115*(rows*(H.choose order*4^order)) := by
  have hCount := Fintype.card_le_of_injective assign hAssign
  rw [selectorHighAnchorStream_card query order hH,Fintype.card_sigma] at hCount
  simp only [Fintype.card_fin] at hCount
  exact selectorHighPairedCharge_le_of_count S A job metaFuel count _ hCount

/-- Each valid emission counter of the native visitor belongs to one
query, one subset, and one labeling. Partition those counters by the
tile chosen at emission time. -/
def selectorHighAnchorTileCounters {rows H order tiles : ℕ}
    (destination : Fin rows × Fin (H.choose order) × Fin (4^order) → Option (Fin tiles))
    (i : Fin tiles) : Finset (Fin rows × Fin (H.choose order) × Fin (4^order)) :=
  Finset.univ.filter fun a => destination a = some i

theorem selectorHighAnchorTileCounters_disjoint {rows H order tiles : ℕ}
    (destination : Fin rows × Fin (H.choose order) × Fin (4^order) → Option (Fin tiles))
    {i j : Fin tiles} (h : i ≠ j) :
    Disjoint (selectorHighAnchorTileCounters destination i) (selectorHighAnchorTileCounters destination j) := by
  rw [Finset.disjoint_left]
  intro a hi hj
  exact h (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- Reindex the emitted stream by tile and local position. Sorting and
compression of the keys do not change the distinct counter identities. -/
theorem selectorHighAnchorTileCounters_index {rows H order tiles : ℕ}
    (destination : Fin rows × Fin (H.choose order) × Fin (4^order) → Option (Fin tiles))
    (count : Fin tiles → ℕ)
    (hCount : ∀ i, count i = (selectorHighAnchorTileCounters destination i).card) :
    ∃ assign : (Σ i : Fin tiles, Fin (count i)) →
      Fin rows × Fin (H.choose order) × Fin (4^order),
      Function.Injective assign ∧ ∀ a, destination (assign a) = some a.fst := by
  let tile (i : Fin tiles) : Fin (count i) ≃ ↥(selectorHighAnchorTileCounters destination i) :=
    (finCongr ((hCount i).trans (Fintype.card_coe _).symm)).trans (Fintype.equivFin _).symm
  let assign (a : Σ i : Fin tiles, Fin (count i)) := (tile a.fst a.snd).val
  have hDest (a : Σ i : Fin tiles, Fin (count i)) : destination (assign a) = some a.fst :=
    (Finset.mem_filter.mp (tile a.fst a.snd).property).2
  refine ⟨assign,?_,hDest⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ hab
  have hEq : i = j := Option.some.inj ((hDest ⟨i,a⟩).symm.trans (hab ▸ hDest ⟨j,b⟩))
  subst j
  exact congrArg (Sigma.mk i) ((tile i).injective (Subtype.ext hab))

theorem selectorHighAnchorTileCounters_total_le {rows H order tiles : ℕ}
    (destination : Fin rows × Fin (H.choose order) × Fin (4^order) → Option (Fin tiles))
    (count : Fin tiles → ℕ)
    (hCount : ∀ i, count i = (selectorHighAnchorTileCounters destination i).card) :
    (∑ i, count i) ≤ rows*(H.choose order*4^order) := by
  obtain ⟨assign,hInjective,_⟩ := selectorHighAnchorTileCounters_index destination count hCount
  have h := Fintype.card_le_of_injective assign hInjective
  simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using h

theorem selectorHighPairedSelector_meets {lim : Limits} {P : Program}
    {d entry pPair pSelector pMarks pTensor pGenerate pStage pRow pCopy pPack
      a b n count all bucket rows inners marks src table dst : ℕ}
    {μ : ℕ → ℤ} (occurrence row inner : ℕ → ℕ)
    (hEntry : P[entry]? = some (selectorHighPairedSelectorBody pPair pSelector))
    (hPair : P[pPair]? = some selectorHighPairedMarksBody)
    (hSelectorCode : P[pSelector]? = some (selectorHighSelectorInputBody pMarks pTensor))
    (hMarksCode : P[pMarks]? = some selectorHighSelectorMarksBody)
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+5 < lim.depth) (hOne : 1 ≤ lim.word) (ha : 0 < a) (hb : 0 < b)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hOcc : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all)
    (hRows : ∀ j < all, μ (rows+j) = (row j : ℤ))
    (hInners : ∀ j < all, μ (inners+j) = (inner j : ℤ))
    (hWord : ∀ j < all, ((row j*b^n+inner j : ℕ) : ℤ) ≤ lim.word)
    (hWidth : (b^n : ℕ) ≤ lim.word)
    (hBucket : bucket+count ≤ lim.space) (hRowsFit : rows+all ≤ lim.space)
    (hInnersFit : inners+all ≤ lim.space) (hMarks : marks+count ≤ lim.space)
    (hBucketSep : Apart marks count bucket count) (hRowsSep : Apart marks count rows all)
    (hInnersSep : Apart marks count inners all) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hSrc : src+(a*b)^n ≤ lim.space) (hTable : table+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hMarksSrc : Apart marks count src ((a*b)^n))
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hRank : ∀ i < count, row (occurrence i)*b^n+inner (occurrence i) < (a*b)^n) :
    let rank := fun i => row (occurrence i)*b^n+inner (occurrence i)
    let args : List ℤ := [n,a,b,(b^n : ℕ),src,table,((a*b)^n : ℕ),dst,count,marks]
    Meets lim P entry d (args++[(bucket : ℤ),rows,inners,all]) μ
      (selectorHighPairedMarksTime count+selectorHighSelectorInputTime a b n count+25)
      (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          if ∃ i < count, rank i = selectorTensorRowMajor word then 1 else 0) ∧
        ∀ z, Outside marks count z → Outside src ((a*b)^n) z → Outside table ((a*b)^n) z →
          Outside dst ((a*b)^n) z → out z = μ z) := by
  intro rank args
  have hPairRun := selectorHighPairedMarks_meets (d := d+1) occurrence row inner hPair
    hOcc hRows hInners hWord hWidth hBucket hRowsFit hInnersFit hMarks hBucketSep hRowsSep
    hInnersSep hSpace
  apply Meets.of_body hEntry
  unfold selectorHighPairedSelectorBody
  refine Ends.callToThen hPairRun ?_ ?_ (by omega) (by light_time)
  · intro ret mem hMem
    have hSelector := selectorHighSelectorInput_meets (d := d+1) rank
      hSelectorCode hMarksCode hTensor hGenerate hStage hRow hCopy hPack (by omega)
      hSpace hOne ha hb hN hA hB hMul hMarks hSrc hTable hDst hMarksSrc
      hSrcMap hDstMap hDstSrc hRank hMem.1
    refine Ends.callTo hSelector ?_ ?_ (by omega) (by light_time)
    · intro _ out ho
      exact ⟨ho.1,fun z hm hs ht hd => (ho.2 z hs ht hd).trans (hMem.2 z hm)⟩
    · light_side [args]
  · light_side [args]

open Classical in
/-- Install the paired selector as the left call of a CSR tile
preparation pipeline, preserving the descriptor and prior tiles. -/
theorem selectorHighPairedSelector_schedulePrepared
    {w : ℕ} {lim : Limits} {P : Program}
    {depth row metaFuel count marks src table bucket rows inners all
      pPair pSelector pMarks pTensor pGenerate pStage pRow pCopy pPack
      pCSR rightTensor rightGenerate rightStage rightRow rightCopy rightPack
      rowGroup rowPtr rowIDs rowTags bank jobs colGroup colPtr colIDs colTags
      rowTmp colTmp csrTable rightSrc rightMap ranks rlo rhi clo chi
      pAxis pTag pCompact pExpand pGatherRow pMaterialize pGatherMap pGatherPack : ℕ}
    (A : SelectorHighCSRScheduleABI) (J : SelectorTileScheduledJob w)
    (args : List ℤ) (μ : ℕ → ℤ) (saved : Set ℕ) (occurrence rowRank innerRank : ℕ → ℕ)
    (hPipeline : P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight
      A.discard A.metaArgs A.leftArgs A.rightArgs))
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hRowEnd : row+11 ≤ lim.space) (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hMetadata : Meets lim P A.pMeta (depth+1) (A.metaArgs.map (frame args)) μ metaFuel
      (fun _ out => J.LightDescriptorData lim out row ∧ ∀ z ∈ saved, out z = μ z))
    (rightValue : ℕ → ℕ → ℤ) (rightKeep : ℕ → Prop)
    (hRightArgs : A.rightArgs.map (frame args) =
      [(J.p.inner^J.p.depth : ℕ),(J.p.cols^J.p.depth : ℕ),
        rowGroup,rowPtr,rowIDs,rowTags,bank,jobs,colGroup,colPtr,colIDs,colTags,rowTmp,colTmp,
        csrTable,rightSrc,J.p.depth,J.p.inner,J.p.cols,rightMap,J.p.rightInput])
    (hRightCode : P[A.pRight]? = some (selectorHighCSRTensorInputBody pCSR rightTensor))
    (hRightTensor : P[rightTensor]? = some (selectorGenerateAndPackTensorOperandBody rightGenerate rightPack))
    (hRightGenerate : P[rightGenerate]? = some (selectorTensorMapGenerateBody rightStage))
    (hRightStage : P[rightStage]? = some (selectorTensorMapStageBody rightRow))
    (hRightRow : P[rightRow]? = some (selectorTensorMapRowBody rightCopy))
    (hRightCopy : P[rightCopy]? = some selectorTensorMapCopyBody)
    (hRightPack : P[rightPack]? = some selectorPackTileOperandBody)
    (hCols : 0 < J.p.cols) (hColsWord : (J.p.cols : ℤ) ≤ lim.word)
    (hRightMul : (J.p.rightWidth : ℤ) ≤ lim.word)
    (hRightMap : rightMap+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hRightSrc : rightSrc+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hRightSrcMap : Apart rightSrc (J.p.rightWidth^J.p.depth) rightMap (J.p.rightWidth^J.p.depth))
    (hRightDstMap : Apart J.p.rightInput (J.p.rightWidth^J.p.depth) rightMap (J.p.rightWidth^J.p.depth))
    (hRightDstSrc : Apart J.p.rightInput (J.p.rightWidth^J.p.depth) rightSrc (J.p.rightWidth^J.p.depth))
    (hRightWord : ∀ i < J.p.inner^J.p.depth, ∀ j < J.p.cols^J.p.depth, |rightValue i j| ≤ lim.word)
    (hRightValue : ∀ (u : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      rightValue (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val = J.B u v)
    (hRightFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved ∨
        (J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth) →
      rightKeep z ∧ Outside rightMap (J.p.rightWidth^J.p.depth) z ∧
        Outside J.p.rightInput (J.p.rightWidth^J.p.depth) z)
    (bankRowRank bankColRank : ℕ → ℕ)
    (hGatherCode : P[pCSR]? = some (selectorHighCSRInputsBody pAxis pCompact))
    (hAxis : P[pAxis]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hCompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hExpand : P[pExpand]? = some (selectorExpandTileTagsBody pGatherRow))
    (hGatherRow : P[pGatherRow]? = some selectorExpandTileTagRowBody)
    (hMat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pGatherMap pGatherPack))
    (hGatherMap : P[pGatherMap]? = some selectorTileOperandMapBody)
    (hGatherPack : P[pGatherPack]? = some selectorPackTileOperandBody)
    (hRLo : μ (rowPtr+rowGroup) = (rlo : ℤ)) (hRHi : μ (rowPtr+rowGroup+1) = (rhi : ℤ))
    (hCLo : μ (colPtr+colGroup) = (clo : ℤ)) (hCHi : μ (colPtr+colGroup+1) = (chi : ℤ))
    (hROrd : rlo ≤ rhi) (hCOrd : clo ≤ chi)
    (hPointerSep : Apart rowTags (J.p.inner^J.p.depth) (colPtr+colGroup) 2)
    (hTagSep : Apart rowTags (J.p.inner^J.p.depth) colTags (J.p.cols^J.p.depth))
    (hRowBank : Apart bank (ranks*jobs) rowTags (J.p.inner^J.p.depth))
    (hColBank : Apart bank (ranks*jobs) colTags (J.p.cols^J.p.depth))
    (hBank : bank+ranks*jobs+2 ≤ lim.space) (hJobs : jobs ≤ lim.space)
    (hRowRank : ∀ i < rhi-rlo, bankRowRank i < ranks)
    (hColRank : ∀ j < chi-clo, bankColRank j < jobs)
    (hRCap : rhi-rlo ≤ (J.p.inner^J.p.depth)) (hCCap : chi-clo ≤ (J.p.cols^J.p.depth))
    (hRPtr : rowPtr+rowGroup+2 ≤ lim.space) (hCPtr : colPtr+colGroup+2 ≤ lim.space)
    (hRIds : rowIDs+rhi ≤ lim.space) (hCIds : colIDs+chi ≤ lim.space)
    (hRIdsSep : Apart (rowIDs+rlo) (rhi-rlo) rowTags (J.p.inner^J.p.depth))
    (hCIdsSep : Apart (colIDs+clo) (chi-clo) colTags (J.p.cols^J.p.depth))
    (hCIdsKeep : Apart rowTags (J.p.inner^J.p.depth) (colIDs+clo) (chi-clo))
    (hRData : ∀ i < rhi-rlo, μ (rowIDs+rlo+i) = (bankRowRank i : ℤ))
    (hCData : ∀ i < chi-clo, μ (colIDs+clo+i) = (bankColRank i : ℤ))
    (hRowTagsFit : rowTags+(J.p.inner^J.p.depth) ≤ lim.space) (hColTagsFit : colTags+(J.p.cols^J.p.depth) ≤ lim.space)
    (hRowFit : rowTmp+(J.p.inner^J.p.depth)*(J.p.cols^J.p.depth) ≤ lim.space) (hColFit : colTmp+(J.p.inner^J.p.depth)*(J.p.cols^J.p.depth) ≤ lim.space)
    (hTableFit : csrTable+(J.p.inner^J.p.depth)*(J.p.cols^J.p.depth) ≤ lim.space)
    (hTmpSep : Apart rowTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) colTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hTmpRR : Apart rowTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) rowTags (J.p.inner^J.p.depth))
    (hTmpRC : Apart rowTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) colTags (J.p.cols^J.p.depth))
    (hTmpCR : Apart colTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) rowTags (J.p.inner^J.p.depth))
    (hTmpCC : Apart colTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) colTags (J.p.cols^J.p.depth))
    (hTableR : Apart csrTable ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) rowTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hTableC : Apart csrTable ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) colTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hDstTable : Apart rightSrc ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)) csrTable ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hTmpRowBank : Apart bank (ranks*jobs) rowTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hTmpColBank : Apart bank (ranks*jobs) colTmp ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hTableBank : Apart bank (ranks*jobs) csrTable ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hDstBank : Apart bank (ranks*jobs) rightSrc ((J.p.inner^J.p.depth)*(J.p.cols^J.p.depth)))
    (hValue : ∀ k < ranks*jobs, |μ (bank+k)| ≤ lim.word)
    (hBankValue : ∀ i < J.p.inner^J.p.depth, ∀ j < J.p.cols^J.p.depth,
      (if i < rhi-rlo ∧ j < chi-clo then μ (bank+jobs*bankRowRank i+bankColRank j) else 0) =
        rightValue i j)
    (hGatherSaved : (∀ k < 2, rowPtr+rowGroup+k ∈ saved) ∧
      (∀ k < 2, colPtr+colGroup+k ∈ saved) ∧
      (∀ i < rhi-rlo, rowIDs+rlo+i ∈ saved) ∧
      (∀ j < chi-clo, colIDs+clo+j ∈ saved) ∧
      (∀ k < ranks*jobs, bank+k ∈ saved))
    (hGatherFrame : ∀ z, rightKeep z →
      ∀ addr len, (addr,len) ∈ highCSRWorkspace (J.p.inner^J.p.depth) (J.p.cols^J.p.depth)
        rowTags colTags rowTmp colTmp csrTable rightSrc → Outside addr len z)
    (hLeftArgs : A.leftArgs.map (frame args) =
      [J.p.depth,J.p.rows,J.p.inner,(J.p.inner^J.p.depth : ℕ),src,table,
        (J.p.leftWidth^J.p.depth : ℕ),J.p.leftInput,count,marks,bucket,rows,inners,all])
    (hMatrix : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      selectorTraceReadMatrices J.A J.B (Sum.inl word) =
        if ∃ i < count, rowRank (occurrence i)*J.p.inner^J.p.depth+innerRank (occurrence i) =
          selectorTensorRowMajor word then 1 else 0)
    (hFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved →
      Outside marks count z ∧ Outside src (J.p.leftWidth^J.p.depth) z ∧
      Outside table (J.p.leftWidth^J.p.depth) z ∧ Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z)
    (hEntry : P[A.pLeft]? = some (selectorHighPairedSelectorBody pPair pSelector))
    (hPair : P[pPair]? = some selectorHighPairedMarksBody)
    (hSelectorCode : P[pSelector]? = some (selectorHighSelectorInputBody pMarks pTensor))
    (hMarksCode : P[pMarks]? = some selectorHighSelectorMarksBody)
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : depth+6 < lim.depth) (hOne : 1 ≤ lim.word) (ha : 0 < J.p.rows) (hb : 0 < J.p.inner)
    (hMul : ((J.p.rows*J.p.inner : ℕ) : ℤ) ≤ lim.word)
    (hOcc : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all)
    (hRows : ∀ j < all, μ (rows+j) = (rowRank j : ℤ))
    (hInners : ∀ j < all, μ (inners+j) = (innerRank j : ℤ))
    (hWord : ∀ j < all, ((rowRank j*J.p.inner^J.p.depth+innerRank j : ℕ) : ℤ) ≤ lim.word)
    (hWidth : (J.p.inner^J.p.depth : ℕ) ≤ lim.word)
    (hBucket : bucket+count ≤ lim.space) (hRowsFit : rows+all ≤ lim.space)
    (hInnersFit : inners+all ≤ lim.space) (hMarks : marks+count ≤ lim.space)
    (hBucketSep : Apart marks count bucket count) (hRowsSep : Apart marks count rows all)
    (hInnersSep : Apart marks count inners all) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hN : (J.p.depth : ℤ) ≤ lim.word) (hA : (J.p.rows : ℤ) ≤ lim.word) (hB : (J.p.inner : ℤ) ≤ lim.word)
    (hSrc : src+(J.p.rows*J.p.inner)^J.p.depth ≤ lim.space) (hTable : table+(J.p.rows*J.p.inner)^J.p.depth ≤ lim.space)
    (hMarksSrc : Apart marks count src ((J.p.rows*J.p.inner)^J.p.depth))
    (hSrcMap : Apart src ((J.p.rows*J.p.inner)^J.p.depth) table ((J.p.rows*J.p.inner)^J.p.depth))
    (hDstMap : Apart J.p.leftInput ((J.p.rows*J.p.inner)^J.p.depth) table ((J.p.rows*J.p.inner)^J.p.depth))
    (hDstSrc : Apart J.p.leftInput ((J.p.rows*J.p.inner)^J.p.depth) src ((J.p.rows*J.p.inner)^J.p.depth))
    (hRank : ∀ i < count, rowRank (occurrence i)*J.p.inner^J.p.depth+innerRank (occurrence i) < (J.p.rows*J.p.inner)^J.p.depth)
    (hSourceSaved : (∀ i < count, bucket+i ∈ saved) ∧
      (∀ j < all, rows+j ∈ saved) ∧ (∀ j < all, inners+j ∈ saved)) :
    let leftFuel := selectorHighPairedMarksTime count+
      selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth count+25
    Meets lim P A.pPipeline depth args μ (A.stageTime J metaFuel leftFuel)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = μ z) := by
  intro leftFuel
  let Preserved (mem : ℕ → ℤ) := ∀ z ∈ saved, mem z = μ z
  let Meta (mem : ℕ → ℤ) := J.LightDescriptorData lim mem row ∧ Preserved mem
  let Left (mem : ℕ → ℤ) := Meta mem ∧ ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
    mem (J.p.leftInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inl word)
  refine selectorLightJobPipeline_meets args A.metaArgs A.leftArgs A.rightArgs Meta Left _
    hPipeline (by omega) hL hR hMetadata ?_ ?_
  · rintro mem ⟨hDesc,hSaved⟩
    rw [hLeftArgs]
    have hRun := selectorHighPairedSelector_meets (d := depth+1)
      (a := J.p.rows) (b := J.p.inner) (n := J.p.depth) (dst := J.p.leftInput)
      (μ := mem) occurrence rowRank innerRank
      hEntry hPair hSelectorCode hMarksCode hTensor hGenerate hStage hRow hCopy hPack
      (by omega) hOne ha hb hMul
      (fun i hi => ⟨(hSaved _ (hSourceSaved.1 i hi)).trans (hOcc i hi).1,(hOcc i hi).2⟩)
      (fun j hj => (hSaved _ (hSourceSaved.2.1 j hj)).trans (hRows j hj))
      (fun j hj => (hSaved _ (hSourceSaved.2.2 j hj)).trans (hInners j hj))
      hWord hWidth hBucket hRowsFit hInnersFit hMarks hBucketSep hRowsSep hInnersSep
      hSpace hN hA hB hSrc hTable hLeftEnd hMarksSrc hSrcMap hDstMap hDstSrc hRank
    refine hRun.mono le_rfl ?_
    intro _ out hOut
    have hKeep (z : ℕ) (hz : J.LightDescriptorCell row z ∨ z ∈ saved) : out z = mem z := by
      obtain ⟨hm,hs,ht,hd⟩ := hFrame z hz
      exact hOut.2 z hm hs ht hd
    exact ⟨⟨hDesc.transport (fun z hz => hKeep z (Or.inl hz)),
      fun z hz => (hKeep z (Or.inr hz)).trans (hSaved z hz)⟩,
      fun word => (hOut.1 word).trans (hMatrix word).symm⟩
  · rintro mem ⟨⟨hDesc,hSaved⟩,hPacked⟩
    have hGatherFit : rightSrc+J.p.inner^J.p.depth*J.p.cols^J.p.depth ≤ lim.space := by
      simpa only [SelectorTileArena.rightWidth,mul_pow] using hRightSrc
    have hBankKeep (k : ℕ) (hk : k < ranks*jobs) := hSaved (bank+k) (hGatherSaved.2.2.2.2 k hk)
    have hGather := oracleLightHighCSRInputs_fromBank_frame_meets (d := depth+2)
      bankRowRank bankColRank hGatherCode hAxis hTag hCompact hExpand hGatherRow hMat hGatherMap
      hGatherPack (by omega) hSpace hOne
      ((hSaved _ (by simpa using hGatherSaved.1 0 (by decide))).trans hRLo)
      ((hSaved _ (hGatherSaved.1 1 (by decide))).trans hRHi)
      ((hSaved _ (by simpa using hGatherSaved.2.1 0 (by decide))).trans hCLo)
      ((hSaved _ (hGatherSaved.2.1 1 (by decide))).trans hCHi)
      hROrd hCOrd hPointerSep hTagSep hRowBank hColBank hBank hJobs hRowRank hColRank hRCap hCCap
      hRPtr hCPtr hRIds hCIds hRIdsSep hCIdsSep hCIdsKeep
      (fun i hi => (hSaved _ (hGatherSaved.2.2.1 i hi)).trans (hRData i hi))
      (fun j hj => (hSaved _ (hGatherSaved.2.2.2.1 j hj)).trans (hCData j hj))
      hRowTagsFit hColTagsFit hRowFit hColFit hTableFit hTmpSep hTmpRR hTmpRC hTmpCR hTmpCC
      hTableR hTableC hDstTable hGatherFit hTmpRowBank hTmpColBank hTableBank hDstBank
      (fun k hk => (hBankKeep k hk).symm ▸ hValue k hk)
    have hCSR := hGather.mono le_rfl (fun _ out hOut =>
      show (∀ i < J.p.inner^J.p.depth, ∀ j < J.p.cols^J.p.depth,
          out (rightSrc+(i*J.p.cols^J.p.depth+j)) = rightValue i j) ∧
          (∀ z, rightKeep z → out z = mem z) from by
        constructor
        · intro i hi j hj
          rw [hOut.1 i hi j hj, ← hBankValue i hi j hj]
          by_cases hLive : i < rhi-rlo ∧ j < chi-clo
          · rw [if_pos hLive, if_pos hLive, Nat.add_assoc]
            apply hBankKeep
            have hNext := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (hRowRank i hLive.1))
            rw [Nat.mul_succ, Nat.mul_comm jobs ranks] at hNext
            have hj' := hColRank j hLive.2
            omega
          · simp [hLive]
        · intro z hz
          have f := hGatherFrame z hz
          exact hOut.2 z (f _ _ (by simp [highCSRWorkspace])) (f _ _ (by simp [highCSRWorkspace]))
            (f _ _ (by simp [highCSRWorkspace])) (f _ _ (by simp [highCSRWorkspace]))
            (f _ _ (by simp [highCSRWorkspace])) (f _ _ (by simp [highCSRWorkspace])))
    have hRun := selectorHighCSRTensorInput_meets (d := depth+1)
      (dst := J.p.rightInput) (tensorMap := rightMap)
      rightValue rightKeep hRightCode hRightTensor hRightGenerate hRightStage hRightRow hRightCopy hRightPack
      (by omega) hSpace hb hCols hN hB hColsWord hRightMul hRightMap hRightSrc hRightEnd
      hRightSrcMap hRightDstMap hRightDstSrc hRightWord hCSR
    rw [hRightArgs]
    refine hRun.mono le_rfl ?_
    rintro _ out ⟨hR,hKeep⟩
    have hFrameKeep (z : ℕ) (hz : J.LightDescriptorCell row z ∨ z ∈ saved ∨
        (J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth)) : out z = mem z := by
      obtain ⟨hk,hm,hd⟩ := hRightFrame z hz
      exact hKeep z hk hm hd
    have hFinal := hDesc.transport (fun z hz => hFrameKeep z (Or.inl hz))
    refine ⟨⟨hFinal.rowData,hRowEnd,hFinal.metadata,hMetaEnd,hFinal.coefficients,
      hFinal.scatter,hScatterEnd,hLeftEnd,hRightEnd,?_,?_,hFinal.ids,hFinal.offsets⟩,
      fun z hz => (hFrameKeep z (Or.inr (Or.inl hz))).trans (hSaved z hz)⟩
    · intro word
      have hIdx := (finFunctionFinEquiv word).isLt
      rw [hFrameKeep _ (Or.inr (Or.inr ⟨by omega,by omega⟩)), hPacked word]
    · intro word
      exact (hR word).trans (hRightValue _ _)

/-- Keep the shift arguments in the caller's frame while the visitor
prepares its tiles, then put them in the packed sweep's entry slots. -/
def selectorHighVisitThenFrameBody (pVisit : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2,v 3] 8 ;;
  .set 1 (v 0) ;; .set 0 (v 4) ;; .set 2 (v 5) ;; .set 3 (v 6) ;; .set 4 (v 7) ;;
  .set 5 (k 0) ;; .set 6 (k 0) ;; .set 7 (k 0) ;; .set 8 (k 0)

/-- Prepare CSR tiles and retain the immutable context and bounds-table
destination for the cleaned dispatch prefix. -/
def selectorHighVisitThenCleanupFrameBody (pVisit : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2,v 3] 9 ;;
  .set 1 (v 0) ;; .set 0 (v 4) ;; .set 2 (v 5) ;; .set 4 (v 7) ;;
  .set 7 (v 3) ;; .set 3 (v 6) ;; .set 6 (v 7) ;; .set 5 (v 8) ;;
  .set 7 (k 0) ;; .set 8 (k 0) ;; .set 9 (k 0)

theorem selectorHighVisitThenCleanupFrame_ends
    {lim : Limits} {P : Program}
    {d pVisit total ptr ids ctx base rows desc hi bounds fuel : ℕ}
    {μ : ℕ → ℤ} {Ready : (ℕ → ℤ) → Prop}
    (hDepth : d < lim.depth) (hWord : 0 ≤ lim.word)
    (hVisit : Meets lim P pVisit (d+1) [total,ptr,ids,ctx] μ fuel (fun _ mem => Ready mem)) :
    Ends lim P d (selectorHighVisitThenCleanupFrameBody pVisit)
      ⟨frame [total,ptr,ids,ctx,base,rows,desc,hi,bounds],μ⟩ (fuel+40)
      (fun out => out.loc = frame [base,total,rows,desc,hi,bounds,ctx] ∧ Ready out.mem) := by
  unfold selectorHighVisitThenCleanupFrameBody
  refine Ends.callToThen hVisit ?_ (by light_side) hDepth (by light_time)
  intro ret mem hReady
  light_set (total : ℤ)
  light_set (base : ℤ)
  light_set (rows : ℤ)
  light_set (hi : ℤ)
  light_set (ctx : ℤ)
  light_set (desc : ℤ)
  light_set (ctx : ℤ)
  light_set (bounds : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.setTo 0 ⟨?_,hReady⟩ (by light_side) (by light_time)
  funext i
  simp only [update_frame_setLocal,setLocal,frame]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

theorem selectorHighVisitThenFrame_ends
    {lim : Limits} {P : Program} {d pVisit total ptr ids ctx base rows desc hi fuel : ℕ}
    {μ : ℕ → ℤ} {Ready : (ℕ → ℤ) → Prop}
    (hDepth : d < lim.depth) (hWord : 0 ≤ lim.word)
    (hVisit : Meets lim P pVisit (d+1) [total,ptr,ids,ctx] μ fuel (fun _ mem => Ready mem)) :
    Ends lim P d (selectorHighVisitThenFrameBody pVisit)
      ⟨frame [total,ptr,ids,ctx,base,rows,desc,hi],μ⟩ (fuel+30)
      (fun out => out.loc = frame [base,total,rows,desc,hi] ∧ Ready out.mem) := by
  unfold selectorHighVisitThenFrameBody
  refine Ends.callToThen hVisit ?_ (by light_side) hDepth (by light_time)
  intro ret mem hReady
  light_set (total : ℤ)
  light_set (base : ℤ)
  light_set (rows : ℤ)
  light_set (desc : ℤ)
  light_set (hi : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.setTo 0 ⟨?_,hReady⟩ (by light_side) (by light_time)
  funext i
  simp only [update_frame_setLocal, setLocal, frame]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

/-- Compile the CSR preparation visitor up to the next instruction, so
the packed high-shift dispatcher can consume the prepared records. -/
theorem selectorHighCSRSchedule_visit_meets
    {w : ℕ} (S : Setting w) {d entry pJob total ptr ids ctx base : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z)) :
    let work := fun j => A.stepTime (jobs j) (metaFuel j) (leftFuel j)
    Meets S.lim S.P entry (d+1) [total,ptr,ids,ctx] μ
      ((∑ j ∈ Finset.range total, (work j+80))+10)
      (fun _ out => (∀ z ∈ immutable, out z = μ z) ∧
        ∀ j < total, (jobs j).LightPrepared S.lim out (base+11*j)) := by
  intro work
  let Stable (mem : ℕ → ℤ) := ∀ z ∈ immutable, mem z = μ z
  let rows := fun j => base+11*j
  have hStep (j : ℕ) (hj : j < total) (mem : ℕ → ℤ) (hs : Stable mem) :
      Meets S.lim S.P pJob (d+2) [ctx,j,((ids+j : ℕ) : ℤ),1] mem (work j) (fun _ out =>
        Stable out ∧ (jobs j).LightPrepared S.lim out (rows j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (rows i) z → out z = mem z) := by
    have hFit : ctx+A.argc*j+A.argc ≤ S.lim.space := by
      have h := Nat.mul_le_mul_left A.argc (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at h
      omega
    have hRun := selectorHighCSRScheduleStep_meets (d := d+2) (item := ids+j) (bucketSize := 1)
      (args j) hJob hDepth hSpace hSmall hFit (hArgs j hj)
      (fun i hi => (hs _ (hArgData j hj i hi).1).trans (hArgData j hj i hi).2)
      (hTile j hj mem hs)
    refine hRun.mono le_rfl ?_
    rintro _ out ⟨hPrepared,hKeep⟩
    exact ⟨fun z hz => (hKeep z (Or.inl hz)).trans (hs z hz), hPrepared,
      fun i hi z hz => hKeep z (Or.inr ⟨i,hi,hz⟩)⟩
  exact selectorLightJobPipeline_visit_meets (d := d+1) jobs rows work Stable he (fun _ _ => rfl)
    (fun mem hs j hj => (hs _ (hPtr j hj).1).trans (hPtr j hj).2)
    hPtrFit hIdsFit hSpace (by omega) hStep

theorem selectorHighCSRSchedule_prepareCompiled
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base tileRows desc hi tail : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hStart : Start S d (selectorHighVisitThenFrameBody entry)
      ⟨frame [total,ptr,ids,ctx,base,tileRows,desc,hi],μ⟩ pos stack initial)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z)) :
    let work := fun j => A.stepTime (jobs j) (metaFuel j) (leftFuel j)
    let prepFuel := (∑ j ∈ Finset.range total, (work j+80))+10+30
    ∃ (mid : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧
      (∀ z ∈ immutable, out.mem z = μ z) ∧ Framed S.toSizes out stack mid ∧
      out.loc = frame [base,total,tileRows,desc,hi] ∧ out.Bounded S.lim ∧ (∀ z ∈ immutable, z < S.lim.space → mid (z : ℤ) = initial (z : ℤ)) ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (tail+stepsPerStep S.disp*prepFuel) pos initial =
        EndStatement.exec S.code (tail+slack) (pos+(selectorHighVisitThenFrameBody entry).size S.F) mid := by
  intro work prepFuel
  let Stable (mem : ℕ → ℤ) := ∀ z ∈ immutable, mem z = μ z
  let rows := fun j => base+11*j
  have hVisit := selectorHighCSRSchedule_visit_meets S (d := d) A jobs args metaFuel leftFuel
    immutable μ he hJob hPtrFit hIdsFit hSpace hDepth hSmall hArgsFit hPtr hArgs hArgData hTile
  have hEnds := selectorHighVisitThenFrame_ends (base := base) (rows := tileRows)
    (desc := desc) (hi := hi) (by omega) (by omega) hVisit
  obtain ⟨out,cost,hNative,hCost,hLoc,hStable,hReady⟩ := hEnds
  have hBound := hNative.bounded hStart.bounded
  obtain ⟨mid,last,slack,hSlack,⟨hLoc',hStable',hReady',hBound'⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail) S hStart
      (show Ends S.lim S.P d (selectorHighVisitThenFrameBody entry)
        ⟨frame [total,ptr,ids,ctx,base,tileRows,desc,hi],μ⟩ prepFuel
        (fun out => out.loc = frame [base,total,tileRows,desc,hi] ∧
          Stable out.mem ∧ (∀ j < total, (jobs j).LightPrepared S.lim out.mem (rows j)) ∧
          out.Bounded S.lim) from ⟨out,cost,hNative,hCost,hLoc,hStable,hReady,hBound⟩)
  refine ⟨mid,last,slack,hSlack,hStable',hFrame,hLoc',hBound',?_,?_,hExec⟩
  · intro z hz hFit
    rw [hFrame.rel.mem z hFit,hStart.rel.mem z hFit,hStable' z hz]
  · intro j hj
    simpa only [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using (hReady' j hj).raw hFrame

theorem selectorHighCSRSchedule_prepareCleanupCompiled
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base tileRows desc hi bounds tail : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hStart : Start S d (selectorHighVisitThenCleanupFrameBody entry)
      ⟨frame [total,ptr,ids,ctx,base,tileRows,desc,hi,bounds],μ⟩ pos stack initial)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z)) :
    let work := fun j => A.stepTime (jobs j) (metaFuel j) (leftFuel j)
    let prepFuel := (∑ j ∈ Finset.range total, (work j+80))+10+40
    ∃ (mid : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧
      (∀ z ∈ immutable, out.mem z = μ z) ∧ Framed S.toSizes out stack mid ∧
      out.loc = frame [base,total,tileRows,desc,hi,bounds,ctx] ∧ out.Bounded S.lim ∧ (∀ z ∈ immutable, z < S.lim.space → mid (z : ℤ) = initial (z : ℤ)) ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (tail+stepsPerStep S.disp*prepFuel) pos initial =
        EndStatement.exec S.code (tail+slack) (pos+(selectorHighVisitThenCleanupFrameBody entry).size S.F) mid := by
  intro work prepFuel
  let Stable (mem : ℕ → ℤ) := ∀ z ∈ immutable, mem z = μ z
  let rows := fun j => base+11*j
  have hVisit := selectorHighCSRSchedule_visit_meets S (d := d) A jobs args metaFuel leftFuel
    immutable μ he hJob hPtrFit hIdsFit hSpace hDepth hSmall hArgsFit hPtr hArgs hArgData hTile
  have hEnds := selectorHighVisitThenCleanupFrame_ends (base := base) (rows := tileRows)
    (desc := desc) (hi := hi) (bounds := bounds) (by omega) (by omega) hVisit
  obtain ⟨out,cost,hNative,hCost,hLoc,hStable,hReady⟩ := hEnds
  have hBound := hNative.bounded hStart.bounded
  obtain ⟨mid,last,slack,hSlack,⟨hLoc',hStable',hReady',hBound'⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := tail) S hStart
      (show Ends S.lim S.P d (selectorHighVisitThenCleanupFrameBody entry)
        ⟨frame [total,ptr,ids,ctx,base,tileRows,desc,hi,bounds],μ⟩ prepFuel
        (fun out => out.loc = frame [base,total,tileRows,desc,hi,bounds,ctx] ∧
          Stable out.mem ∧ (∀ j < total, (jobs j).LightPrepared S.lim out.mem (rows j)) ∧
          out.Bounded S.lim) from ⟨out,cost,hNative,hCost,hLoc,hStable,hReady,hBound⟩)
  refine ⟨mid,last,slack,hSlack,hStable',hFrame,hLoc',hBound',?_,?_,hExec⟩
  · intro z hz hFit
    rw [hFrame.rel.mem z hFit,hStart.rel.mem z hFit,hStable' z hz]
  · intro j hj
    simpa only [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using (hReady' j hj).raw hFrame

/-- Execute CSR preparation, bounds copying, companion preparation and
the cleaned dispatch as one compiled execution. -/
theorem selectorHighCompiledVisitAndDispatchCleanedTiles
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi width groups base total tail prepPos prepEntry pWrite pArgs pTail records bounds baseCell countCell rows desc copyPos pBounds cutField stopField ctx visitPos visitEntry pJob ptr ids : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w) (stop : ℕ → ℕ)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ) (immutable : Set ℕ)
    (hVisitEntry : S.P[visitEntry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hVisitStart : Start S d (selectorHighVisitThenCleanupFrameBody visitEntry)
      ⟨frame [total,ptr,ids,ctx,base,rows,desc,hi,bounds],μ⟩ visitPos stack initial)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z))
    (hCopyCode : CodeAt S.code copyPos
      (compileStmt S.toCodeLayout (selectorHighCleanupBoundsThenFrameBody pBounds) copyPos))
    (hCopyBelow : copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F ≤ S.disp)
    (hCopyWidth : (selectorHighCleanupBoundsThenFrameBody pBounds).width ≤ S.F)
    (hCopyPos : copyPos = visitPos+(selectorHighVisitThenCleanupFrameBody visitEntry).size S.F)
    (hBoundsCode : S.P[pBounds]? = some (selectorHighCleanupBoundsBody A.argc cutField stopField))
    (hBoundsCalls : oracleCompilerCallsFit S.F allowed (selectorHighCleanupBoundsThenFrameBody pBounds) = true)
    (hPrepCode : CodeAt S.code prepPos
      (compileStmt S.toCodeLayout (selectorHighPackedCleanedArgsSweepEntryBody pWrite) prepPos))
    (hPrepBelow : prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F ≤ S.disp)
    (hPrepWidth : (selectorHighPackedCleanedArgsSweepEntryBody pWrite).width ≤ S.F)
    (hPrepPos : prepPos = copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F)
    (hCutField : cutField < A.argc) (hStopField : stopField < A.argc)
    (hArgc : (A.argc : ℤ) ≤ S.lim.word) (hTwo : 2 ≤ S.lim.word)
    (hContext : ctx+A.argc*total ≤ S.lim.space)
    (hContextApart : Apart ctx (A.argc*total) bounds (2*total))
    (hContextLive : OracleWalshInitializedRange live ctx ((A.argc*total : ℕ) : ℤ))
    (hContextData : ∀ j < total, μ (ctx+A.argc*j+cutField) = ((jobs j).p.start : ℤ) ∧
      μ (ctx+A.argc*j+stopField) = (stop j : ℤ))
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hWriteArgs : S.P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hWriteTail : S.P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedCleanedArgsSweepEntryBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F+5)
    (hRecords : records+14*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hSlabOutside : Apart hi width records (14*total))
    (hSlabBounds : Apart hi width bounds (2*total))
    (hSlabFit : hi+width ≤ S.lim.space)
    (hVisitSlab : ∀ z : Fin width, hi+z.val ∈ immutable)
    (hVisitBase : baseCell ∈ immutable) (hVisitCount : countCell ∈ immutable)
    (hVisitBaseFit : baseCell < S.lim.space) (hVisitCountFit : countCell < S.lim.space)
    (hBaseBounds : Outside bounds (2*total) baseCell)
    (hCountBounds : Outside bounds (2*total) countCell)
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCleanedCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCleanedCompanionOutside records total countCell)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hStopFit : ∀ j < total, stop j ≤ S.lim.space)
    (globalRoute : Fin width → Finset (Fin groups))
    (coefficient : ∀ z, ↥(globalRoute z) → ℤ)
    (cover : (Σ j : Fin total, Fin (jobs j.val).b.count) ≃ (Σ z : Fin width, ↥(globalRoute z)))
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a)
    (hPool : 7 ≤ S.disp) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hLayout : ∀ j < total, SelectorHighPackedCleanedPlacement S (jobs j) rows desc
      (records+14*j) hi width (stop j) (keep j) (keep (j+1)))
    (hCleanupCaller : ∀ j < total,
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((base : ℤ)+11*j+10)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+6 : ℤ)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+7 : ℤ)))
    (hCleanupKeep : ∀ j < total, keep j (base+11*j+10) ∧
      keep j (records+14*j+6) ∧ keep j (records+14*j+7))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCleanedCompanionOutside records total z.toNat)
    (hInputBounds : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      Outside bounds (2*total) z.toNat)
    (hRoute : ∀ j : Fin total, ∀ k : Fin (jobs j.val).b.count,
      let owner := cover ⟨j,k⟩
      (jobs j.val).request k.val = (owner.1.val : ℤ) ∧
      ((jobs j.val).A*(jobs j.val).B) ((jobs j.val).rows k.val) ((jobs j.val).cols k.val) =
        coefficient owner.1 owner.2)
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    (hTotalMass : ∀ z : Fin width, |(initial ((hi+z.val : ℕ) : ℤ)).toInt|+
      ∑ g : ↥(globalRoute z), |coefficient z g| ≤ S.lim.word) :
    let kernel := selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighCleanedStagedTileFuel S (jobs j) (stop j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(170*total+12)
    let boundsBudget := stepsPerStep S.disp*(60*total+19)
    let visitBudget := stepsPerStep S.disp*
      ((∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10+40)
    ∃ out slack, slack ≤ budget+prepBudget+boundsBudget+visitBudget ∧
      EndStatement.exec S.code (tail+2+budget+5+prepBudget+boundsBudget+visitBudget) visitPos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ z : Fin width, out ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ)+
        BitVec.ofInt w (∑ g : ↥(globalRoute z), coefficient z g)) ∧
      (∀ a, keep total a → SelectorHighCleanedCompanionOutside records total a →
        Outside bounds (2*total) a → a ∈ immutable → a < S.lim.space → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  intro kernel code hCode hBelow requests coreFuel budget prepBudget boundsBudget visitBudget
  obtain ⟨mid,state,slack,hSlack,hImmutable,hFramed,hLoc,hBound,hOutside,hPrepared,hVisitRun⟩ :=
    selectorHighCSRSchedule_prepareCleanupCompiled S
      (tail := tail+2+budget+5+prepBudget+boundsBudget) A jobs args metaFuel leftFuel immutable μ initial
      hVisitEntry hJob hVisitStart hPtrFit hIdsFit hSpace hDepth hArgc hContext hPtr hArgs hArgData hTile
  have hState : state = ⟨frame [base,total,rows,desc,hi,bounds,ctx],state.mem⟩ := by
    cases state
    simp_all
  have hCopyStart : Start S d (selectorHighCleanupBoundsThenFrameBody pBounds)
      ⟨frame [base,total,rows,desc,hi,bounds,ctx],state.mem⟩ copyPos stack mid := by
    rw [← hState]
    exact ⟨hFramed,hCopyCode,hCopyBelow,hCopyWidth,hBound,hVisitStart.room⟩
  have hBoundsData (j : ℕ) (hj : j < total) :
      state.mem (ctx+A.argc*j+cutField) = ((jobs j).p.start : ℤ) ∧
      state.mem (ctx+A.argc*j+stopField) = (stop j : ℤ) := by
    exact ⟨(hImmutable _ (hArgData j hj cutField (by rw [hArgs j hj]; exact hCutField)).1).trans
        (hContextData j hj).1,
      (hImmutable _ (hArgData j hj stopField (by rw [hArgs j hj]; exact hStopField)).1).trans
        (hContextData j hj).2⟩
  have hSlab (z : Fin width) : mid ((hi+z.val : ℕ) : ℤ) = initial ((hi+z.val : ℕ) : ℤ) :=
    hOutside _ (hVisitSlab z) (by have := z.isLt; omega)
  obtain ⟨out,leftover,hLeft,hRun,hValues,hKeep',hCursor,hFinal⟩ :=
    selectorHighCompiledBoundsPrepareAndDispatchCleanedTiles S (tail := tail+slack)
      before after mid jobs stop hCopyStart hBoundsCode hBoundsCalls hPrepCode hPrepBelow hPrepWidth hPrepPos
      hCutField hStopField hArgc hTwo hContext hContextApart hContextLive hBoundsData
      hPrepEntry hWrite hWriteArgs hWriteTail hPrepCalls hInitCode hBefore hRecords hRecordBase hBounds
      hApart hBoundsApart hSlabOutside hSlabBounds hBaseBounds hCountBounds hRowsFit hDescFit hHiFit
      hBaseCell hCountCell hBaseOutside hCountOutside
      ((hOutside _ hVisitBase hVisitBaseFit).trans hBaseValue)
      ((hOutside _ hVisitCount hVisitCountFit).trans hCountValue)
      hDescriptorLive hReady hStopFit globalRoute coefficient cover keep hKeep hKeepNext hPool hHi
      hBase hRows hSpace hw hTop hLayout hCleanupCaller hCleanupKeep hPrepared hInputKeep hInputOutside
      hInputBounds hRoute hProc hCalls hDescCode hEntry hProduce hPack hScatter hDepth hRoom hStageWidth
      hStageFit hWidth hFrame hZero hNeg hMailbox hSlabLive hTileLive
      (fun z => by rw [hSlab z]; exact hTotalMass z) hCode hBelow
  have hLeft' : leftover ≤ budget+prepBudget+boundsBudget := hLeft
  have hSlack' : slack ≤ visitBudget := hSlack
  refine ⟨out,slack+leftover,by omega,?_,?_,?_,hCursor,hFinal⟩
  · rw [← hCopyPos] at hVisitRun
    simpa only [visitBudget,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      hVisitRun.trans (by
        simpa only [budget,prepBudget,boundsBudget,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRun)
  · intro z
    rw [hValues z,hSlab z]
  · intro a hk hr hb hi hf
    exact (hKeep' a hk hr hb).trans (hOutside a hi hf)

/-- Run the cleaned CSR path for a physical shift and advance the
signed-slab invariant with the established word bound. -/
theorem oracleLightPhysicalHighCleanedShift_visitDispatch
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi groups base total tail prepPos prepEntry pWrite pArgs pTail records bounds baseCell countCell rows desc copyPos pBounds cutField stopField ctx visitPos visitEntry pJob ptr ids : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hMiddle : ∀ q : Fin x.len,
      3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let width := x.len*runs
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done →
    ∀ (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w) (stop : ℕ → ℕ)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ) (immutable : Set ℕ)
    (hVisitEntry : S.P[visitEntry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hVisitStart : Start S d (selectorHighVisitThenCleanupFrameBody visitEntry)
      ⟨frame [total,ptr,ids,ctx,base,rows,desc,hi,bounds],μ⟩ visitPos stack initial)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z))
    (hCopyCode : CodeAt S.code copyPos
      (compileStmt S.toCodeLayout (selectorHighCleanupBoundsThenFrameBody pBounds) copyPos))
    (hCopyBelow : copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F ≤ S.disp)
    (hCopyWidth : (selectorHighCleanupBoundsThenFrameBody pBounds).width ≤ S.F)
    (hCopyPos : copyPos = visitPos+(selectorHighVisitThenCleanupFrameBody visitEntry).size S.F)
    (hBoundsCode : S.P[pBounds]? = some (selectorHighCleanupBoundsBody A.argc cutField stopField))
    (hBoundsCalls : oracleCompilerCallsFit S.F allowed (selectorHighCleanupBoundsThenFrameBody pBounds) = true)
    (hPrepCode : CodeAt S.code prepPos
      (compileStmt S.toCodeLayout (selectorHighPackedCleanedArgsSweepEntryBody pWrite) prepPos))
    (hPrepBelow : prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F ≤ S.disp)
    (hPrepWidth : (selectorHighPackedCleanedArgsSweepEntryBody pWrite).width ≤ S.F)
    (hPrepPos : prepPos = copyPos+(selectorHighCleanupBoundsThenFrameBody pBounds).size S.F)
    (hCutField : cutField < A.argc) (hStopField : stopField < A.argc)
    (hArgc : (A.argc : ℤ) ≤ S.lim.word) (hTwo : 2 ≤ S.lim.word)
    (hContext : ctx+A.argc*total ≤ S.lim.space)
    (hContextApart : Apart ctx (A.argc*total) bounds (2*total))
    (hContextLive : OracleWalshInitializedRange live ctx ((A.argc*total : ℕ) : ℤ))
    (hContextData : ∀ j < total, μ (ctx+A.argc*j+cutField) = ((jobs j).p.start : ℤ) ∧
      μ (ctx+A.argc*j+stopField) = (stop j : ℤ))
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedCleanedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some (selectorHighPackedCleanedArgsWriterBody pArgs pTail))
    (hWriteArgs : S.P[pArgs]? = some selectorHighPackedArgsWriterBody)
    (hWriteTail : S.P[pTail]? = some selectorHighCleanupRecordTailBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedCleanedArgsSweepEntryBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedCleanedArgsSweepEntryBody pWrite).size S.F+5)
    (hRecords : records+14*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hBounds : bounds+2*total ≤ S.lim.space)
    (hApart : Apart base (11*total) records (14*total))
    (hBoundsApart : Apart bounds (2*total) records (14*total))
    (hSlabOutside : Apart hi width records (14*total))
    (hSlabBounds : Apart hi width bounds (2*total))
    (hSlabFit : hi+width ≤ S.lim.space)
    (hVisitSlab : ∀ z : Fin width, hi+z.val ∈ immutable)
    (hVisitBase : baseCell ∈ immutable) (hVisitCount : countCell ∈ immutable)
    (hVisitBaseFit : baseCell < S.lim.space) (hVisitCountFit : countCell < S.lim.space)
    (hBaseBounds : Outside bounds (2*total) baseCell)
    (hCountBounds : Outside bounds (2*total) countCell)
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCleanedCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCleanedCompanionOutside records total countCell)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hStopFit : ∀ j < total, stop j ≤ S.lim.space)
    (globalRoute : Fin width → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences globalRoute).length)
    (routeMem : Fin total → ℕ → ℤ)
    (keep : ℕ → ℕ → Prop)
    (hKeep : ∀ j a, keep j a → 81 ≤ a)
    (hKeepNext : ∀ j < total, ∀ a, keep (j+1) a → keep j a)
    (hPool : 7 ≤ S.disp) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hLayout : ∀ j < total, SelectorHighPackedCleanedPlacement S (jobs j) rows desc
      (records+14*j) hi width (stop j) (keep j) (keep (j+1)))
    (hCleanupCaller : ∀ j < total,
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((base : ℤ)+11*j+10)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+6 : ℤ)) ∧
      ((jobs j).b.RuntimeCallerCell (jobs j).p.start ((records+14*j : ℕ)+7 : ℤ)))
    (hCleanupKeep : ∀ j < total, keep j (base+11*j+10) ∧
      keep j (records+14*j+6) ∧ keep j (records+14*j+7))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep j z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCleanedCompanionOutside records total z.toNat)
    (hInputBounds : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      Outside bounds (2*total) z.toNat)
    (hRouteReady : ∀ j : Fin total, SelectorHighJobRouteReady (jobs j.val) S.lim (routeMem j))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      routeMem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector globalRoute).get (scheduled r)).1.val : ℤ))
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    ,
    let cover := scheduled.trans (ownerRouteIncidencePairEquiv globalRoute)
    let coefficient := fun (z : Fin width) (g : ↥(globalRoute z)) => (cover.symm ⟨z,g⟩).value
    let observe (q : Fin x.len) (r : Fin runs)
        (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ q r, initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ p ∈ done, observe q r p)) →
    (∀ q r, (∑ g : ↥(globalRoute (finProdFinEquiv (q,r))),
        |coefficient (finProdFinEquiv (q,r)) g|) ≤
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn plan position
        current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) →
    (∀ q r, (∑ g : ↥(globalRoute (finProdFinEquiv (q,r))), coefficient (finProdFinEquiv (q,r)) g) =
      observe q r current) →
    (∀ j < total, stop j = (jobs j).p.endAddress+(jobs j).d.bits) →
    let kernel := selectorHighCleanedStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighCleanedStagedTileFuel S (jobs j) (stop j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(170*total+12)
    let boundsBudget := stepsPerStep S.disp*(60*total+19)
    let visitBudget := stepsPerStep S.disp*
      ((∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10+40)
    let shiftFuel := 7+stepsPerStep S.disp*81+
      ∑ j ∈ Finset.range total,
        (jobs j).cleanedShiftTileCharge S (A.stepTime (jobs j) (metaFuel j) (leftFuel j))
    ∃ out slack, slack ≤ shiftFuel ∧
      EndStatement.exec S.code (tail+shiftFuel) visitPos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ (q : Fin x.len) (r : Fin runs), out ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ insert current done, observe q r p)) ∧
      (∀ a, keep total a → SelectorHighCleanedCompanionOutside records total a →
        Outside bounds (2*total) a → a ∈ immutable → a < S.lim.space → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  classical
  intro M k runs width plan position hLeft hRight done current hFresh
    A jobs stop args metaFuel leftFuel immutable hVisitEntry hJob hVisitStart hPtrFit hIdsFit
    hPtr hArgs hArgData hTile hCopyCode hCopyBelow hCopyWidth hCopyPos
    hBoundsCode hBoundsCalls hPrepCode hPrepBelow hPrepWidth hPrepPos hCutField hStopField
    hArgc hTwo hContext hContextApart hContextLive hContextData hPrepEntry hWrite hWriteArgs hWriteTail
    hPrepCalls hInitCode hBefore hRecords hRecordBase hBounds hApart hBoundsApart hSlabOutside
    hSlabBounds hSlabFit hVisitSlab hVisitBase hVisitCount hVisitBaseFit hVisitCountFit
    hBaseBounds hCountBounds hRowsFit hDescFit hHiFit hBaseCell hCountCell hBaseOutside hCountOutside
    hBaseValue hCountValue hDescriptorLive hReady hStopFit globalRoute scheduled routeMem keep hKeep
    hKeepNext hPool hHi hBase hRows hSpace hw hTop hLayout hCleanupCaller hCleanupKeep
    hInputKeep hInputOutside hInputBounds hRouteReady hRouted hProc hCalls hDescCode hEntry hProduce
    hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth hFrame hZero hNeg hMailbox hSlabLive
    hTileLive cover coefficient observe hInitial hMass hReadout hStopCanonical kernel code hCode hBelow
    requests coreFuel budget prepBudget boundsBudget visitBudget shiftFuel
  have hWordMass := oracleLightPhysicalHighPackedShift_word S hp hn source hi initial hWord hMiddle
    plan position hLeft hRight done current hFresh globalRoute coefficient hInitial hMass
  have hValue (r : SelectorScheduledRow (total := total) jobs) :
      r.value = coefficient ((ownerRouteIncidencePairEquiv globalRoute) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv globalRoute) (scheduled r)).2 := by
    change r.value = (cover.symm (cover r)).value
    rw [Equiv.symm_apply_apply]
  have hRoute := selectorHighPackedCoverage_fromRoute jobs globalRoute scheduled coefficient routeMem
    hRouteReady hRouted hValue
  obtain ⟨out,slack,hSlack,hRun,hValues,hKeep',hCursor',hFinal⟩ :=
    selectorHighCompiledVisitAndDispatchCleanedTiles S (tail := tail) before after initial A jobs stop
      args metaFuel leftFuel immutable hVisitEntry hJob hVisitStart hPtrFit hIdsFit hPtr hArgs hArgData
      hTile hCopyCode hCopyBelow hCopyWidth hCopyPos hBoundsCode hBoundsCalls hPrepCode hPrepBelow
      hPrepWidth hPrepPos hCutField hStopField hArgc hTwo hContext hContextApart hContextLive
      hContextData hPrepEntry hWrite hWriteArgs hWriteTail hPrepCalls hInitCode hBefore hRecords
      hRecordBase hBounds hApart hBoundsApart hSlabOutside hSlabBounds hSlabFit hVisitSlab hVisitBase
      hVisitCount hVisitBaseFit hVisitCountFit hBaseBounds hCountBounds hRowsFit hDescFit hHiFit
      hBaseCell hCountCell hBaseOutside hCountOutside hBaseValue hCountValue hDescriptorLive hReady
      hStopFit globalRoute coefficient cover keep hKeep hKeepNext hPool hHi hBase hRows hSpace hw
      hTop hLayout hCleanupCaller hCleanupKeep hInputKeep hInputOutside hInputBounds hRoute hProc hCalls
      hDescCode hEntry hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth hFrame hZero
      hNeg hMailbox hSlabLive hTileLive hWordMass hCode hBelow
  have hLedger : 2+budget+5+prepBudget+boundsBudget+visitBudget = shiftFuel := by
    change _ = 7+stepsPerStep S.disp*81+_
    rw [show 2+budget+5+prepBudget+boundsBudget+visitBudget = 7+stepsPerStep S.disp*81+
        ∑ j ∈ Finset.range total, (stepsPerStep S.disp*(A.stepTime (jobs j) (metaFuel j) (leftFuel j)+310)+
          selectorBatchDispatchCharge (jobs j).b.count (selectorHighCleanedStagedTileFuel S (jobs j) (stop j))) from
      selectorHighCleanedVisitDispatch_fuel_eq S jobs
        (fun j => A.stepTime (jobs j) (metaFuel j) (leftFuel j)) stop total]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hStopCanonical j (Finset.mem_range.mp hj)]
    rfl
  have hCharge : slack ≤ shiftFuel := by
    have h := (show slack ≤ budget+prepBudget+boundsBudget+visitBudget from hSlack)
    omega
  refine ⟨out,slack,hCharge,?_,?_,hKeep',hCursor',hFinal⟩
  · rw [← hLedger]
    simpa only [Nat.add_assoc] using hRun
  · intro q r
    have hAddr : (hi+q.val*runs+r.val : ℕ) = hi+(finProdFinEquiv (q,r)).val := by
      change _ = hi+(r.val+runs*q.val)
      rw [Nat.mul_comm]
      omega
    rw [hAddr,hValues,hInitial,hReadout,← BitVec.ofInt_add,Finset.sum_insert hFresh,add_comm]

/-- Carry the compiled visitor's unused fuel and prepared records
through a dispatcher at the following instruction. -/
theorem selectorHighCSRSchedule_dispatchContinuation
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base tileRows desc hi tail dispatchFuel finishPos : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hStart : Start S d (selectorHighVisitThenFrameBody entry)
      ⟨frame [total,ptr,ids,ctx,base,tileRows,desc,hi],μ⟩ pos stack initial)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z))
    (Post : (ℤ → BitVec w) → Prop)
    (hDispatch : ∀ (mid : ℤ → BitVec w) (out : State),
      (∀ z ∈ immutable, out.mem z = μ z) → Framed S.toSizes out stack mid →
      out.loc = frame [base,total,tileRows,desc,hi] → out.Bounded S.lim → (∀ z ∈ immutable, z < S.lim.space → mid (z : ℤ) = initial (z : ℤ)) →
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) →
      ∀ remaining : ℕ, ∃ (final : ℤ → BitVec w) (leftover : ℕ),
        leftover ≤ dispatchFuel ∧
        EndStatement.exec S.code (remaining+dispatchFuel)
          (pos+(selectorHighVisitThenFrameBody entry).size S.F) mid =
          EndStatement.exec S.code (remaining+leftover) finishPos final ∧ Post final) :
    let work := fun j => A.stepTime (jobs j) (metaFuel j) (leftFuel j)
    let prepFuel := (∑ j ∈ Finset.range total, (work j+80))+10+30
    ∃ (final : ℤ → BitVec w) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel+dispatchFuel ∧
      EndStatement.exec S.code (tail+stepsPerStep S.disp*prepFuel+dispatchFuel) pos initial =
        EndStatement.exec S.code (tail+slack) finishPos final ∧ Post final := by
  intro work prepFuel
  obtain ⟨mid,out,slack,hSlack,hStable,hFrame,hLoc,hBound,hKeep,hPrepared,hVisit⟩ :=
    selectorHighCSRSchedule_prepareCompiled (tail := tail+dispatchFuel)
      S A jobs args metaFuel leftFuel immutable μ initial he hJob hStart hPtrFit hIdsFit
      hSpace hDepth hSmall hArgsFit hPtr hArgs hArgData hTile
  obtain ⟨final,leftover,hLeftover,hRun,hPost⟩ :=
    hDispatch mid out hStable hFrame hLoc hBound hKeep hPrepared (tail+slack)
  refine ⟨final,slack+leftover,Nat.add_le_add hSlack hLeftover,?_,hPost⟩
  dsimp only [prepFuel,work]
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hVisit.trans (by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRun)

/-- Decode the native stable filter's output as anchor occurrences.
A retained request contributes all its anchors assigned to the owner. -/
theorem selectorHighFilteredAnchors_cover
    {Q B Group : Type*} {count : ℕ}
    (Anchor : Q → Type*) (anchorBase : ∀ q, Anchor q → B) (owner : Q → B → Group)
    (g : Group) (inTile : Q → Prop) (catalog : Fin count ≃ (q : Q) × Anchor q)
    (eligible : ℕ → Bool)
    (hEligible : ∀ i : Fin count, eligible i.val = true ↔
      inTile (catalog i).1 ∧ owner (catalog i).1 (anchorBase (catalog i).1 (catalog i).2) = g) :
    let live := selectorHighOwnerCoverPrefix eligible count
    let index := (selectorHighOwnerCoverIndex eligible count).symm
    ∃ occurrences : Fin live → {p : Σ q, Anchor q // owner p.1 (anchorBase p.1 p.2) = g},
      (∀ i, (occurrences i).val = catalog (index i).val) ∧
      (∀ i, inTile (occurrences i).val.1) ∧
      ∀ q, inTile q → ∀ (a : Anchor q) (ha : owner q (anchorBase q a) = g),
        ⟨⟨q,a⟩,ha⟩ ∈ Set.range occurrences := by
  intro live index
  let occurrences (i : Fin live) : {p : Σ q, Anchor q // owner p.1 (anchorBase p.1 p.2) = g} :=
    ⟨catalog (index i).val, ((hEligible (index i).val).mp (index i).property).2⟩
  refine ⟨occurrences, fun _ => rfl, fun i => ((hEligible (index i).val).mp (index i).property).1, ?_⟩
  intro q hq a ha
  let src := catalog.symm ⟨q,a⟩
  have hSrc : catalog src = ⟨q,a⟩ := catalog.apply_symm_apply _
  have hKeep : eligible src.val = true := by
    apply (hEligible src).mpr
    rw [hSrc]
    exact ⟨hq,ha⟩
  let dst := (selectorHighOwnerCoverIndex eligible count) ⟨src,hKeep⟩
  refine ⟨dst, Subtype.ext ?_⟩
  change catalog (index dst).val = ⟨q,a⟩
  have hIndex : index dst = ⟨src,hKeep⟩ :=
    (selectorHighOwnerCoverIndex eligible count).symm_apply_apply _
  rw [hIndex]
  exact hSrc

open Classical in
/-- Read a scheduled CSR tile entry using its real right operand format.
The sparse mark stream supplies the selector entries and certifies zero padding. -/
theorem selectorHighScheduledRow_csrOwnerValue
    {w total groups coeffs jobs : ℕ} (tiles : ℕ → SelectorTileScheduledJob w)
    (r : SelectorScheduledRow (total := total) tiles)
    {B Q : Type*} [Fintype B]
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hCopies : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ)
    (route : Q → Finset (Fin groups)) (request : Q → Fin coeffs)
    (select : Q → ∀ g, Fin (width g) → Prop)
    (q : Q) (g : ↥(route q)) (j : Fin jobs)
    (inner : Fin (width g.val) ↪ (Fin (tiles r.1.val).p.depth → Fin (tiles r.1.val).p.inner))
    (slots : ℕ → Option (Fin (width g.val))) (selected : ℕ → Option (Fin jobs))
    {count : ℕ}
    (Anchor : Q → Type*) (anchorBase : ∀ q, Anchor q → B) (owner : Q → B → Fin groups)
    (inTile : Q → Prop) (catalog : Fin count ≃ (q : Q) × Anchor q)
    (eligible : ℕ → Bool) (hInTile : inTile q)
    (hEligible : ∀ i : Fin count, eligible i.val = true ↔
      inTile (catalog i).1 ∧ owner (catalog i).1 (anchorBase (catalog i).1 (catalog i).2) = g.val) :
    let live := selectorHighOwnerCoverPrefix eligible count
    let index := (selectorHighOwnerCoverIndex eligible count).symm
    ∀ (markRow : ℕ → Fin ((tiles r.1.val).p.rows^(tiles r.1.val).p.depth))
      (markInner : ℕ → Fin ((tiles r.1.val).p.inner^(tiles r.1.val).p.depth))
    (hLeft : ∀ word : Fin (tiles r.1.val).p.depth → Fin (tiles r.1.val).p.leftWidth,
      selectorTraceReadMatrices (tiles r.1.val).A (tiles r.1.val).B (Sum.inl word) =
        if ∃ i < live, (markRow i).val*(tiles r.1.val).p.inner^(tiles r.1.val).p.depth +
          (markInner i).val = selectorTensorRowMajor word then 1 else 0)
    (hMarkRow : ∀ i : Fin live,
      markRow i.val = finFunctionFinEquiv ((tiles r.1.val).rows r.2.val) ↔ (catalog (index i).val).1 = q)
    (hMarkInner : ∀ i : Fin live, let p := catalog (index i).val
      markInner i.val = finFunctionFinEquiv (inner (key g.val (anchorBase p.1 p.2))))
    (hSelect : ∀ k, select q g.val k ↔
      ∃ a : Anchor q, owner q (anchorBase q a) = g.val ∧ key g.val (anchorBase q a) = k)
    (hMatrix : (tiles r.1.val).B =
      selectorHighCSRPaddedMatrix width copies key value g.val (request q) slots selected)
    (hSlots : ∀ k, slots (finFunctionFinEquiv (inner k)).val = some k)
    (hJob : selected (finFunctionFinEquiv ((tiles r.1.val).cols r.2.val)).val = some j),
    r.value = alignedOwnerCoefficientProduct (fun g b => b ∈ copies g) key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j := by
  intro live index markRow markInner hLeft hMarkRow hMarkInner hSelect hMatrix hSlots hJob
  obtain ⟨occurrences,hCatalog,_,hCover⟩ :=
    selectorHighFilteredAnchors_cover Anchor anchorBase owner g.val inTile catalog eligible hEligible
  have hRowTag (i : Fin live) :
      markRow i.val = finFunctionFinEquiv ((tiles r.1.val).rows r.2.val) ↔ (occurrences i).val.1 = q := by
    rw [hCatalog i]
    exact hMarkRow i
  have hInnerTag (i : Fin live) : let p := (occurrences i).val
      markInner i.val = finFunctionFinEquiv (inner (key g.val (anchorBase p.1 p.2))) := by
    dsimp only
    rw [hCatalog i]
    exact hMarkInner i
  have hPairs (u : Fin (tiles r.1.val).p.depth → Fin (tiles r.1.val).p.inner) :
      (∃ i < live, markRow i = finFunctionFinEquiv ((tiles r.1.val).rows r.2.val) ∧
        markInner i = finFunctionFinEquiv u) ↔
      ∃ k, inner k = u ∧ select q g.val k := by
    constructor
    · rintro ⟨i,hi,hr,hu⟩
      let idx : Fin live := ⟨i,hi⟩
      have hRow : (occurrences idx).val.1 = q := (hRowTag idx).mp hr
      generalize hOcc : occurrences idx = p at hRow
      rcases p with ⟨⟨u',a⟩,ha⟩
      change u' = q at hRow
      subst u'
      have hInner := hInnerTag idx
      dsimp only at hInner
      rw [hOcc] at hInner
      exact ⟨key g.val (anchorBase q a),
        finFunctionFinEquiv.injective (hInner.symm.trans hu), (hSelect _).mpr ⟨a,ha,rfl⟩⟩
    · rintro ⟨k,hk,hs⟩
      obtain ⟨a,ha,hKey⟩ := (hSelect k).mp hs
      obtain ⟨idx,hOcc⟩ := hCover q hInTile a ha
      refine ⟨idx.val,idx.isLt,(hRowTag idx).mpr (congrArg (fun x => x.val.1) hOcc),?_⟩
      rw [hInnerTag idx,hOcc]
      change finFunctionFinEquiv (inner (key g.val (anchorBase q a))) = _
      rw [hKey,hk]
  have hSelector (u : Fin (tiles r.1.val).p.depth → Fin (tiles r.1.val).p.inner) :
      (tiles r.1.val).A ((tiles r.1.val).rows r.2.val) u =
        if ∃ k, inner k = u ∧ select q g.val k then 1 else 0 := by
    have h := hLeft (fun s => finProdFinEquiv ((tiles r.1.val).rows r.2.val s,u s))
    simp only [selectorTraceReadMatrices, Sum.elim_inl, Equiv.symm_apply_apply] at h
    have hMarks := selectorHighPairedMarks_tensor (count := live) markRow markInner
      (fun s => finProdFinEquiv ((tiles r.1.val).rows r.2.val s,u s))
    simp only [Equiv.symm_apply_apply] at hMarks
    exact h.trans (if_congr (hMarks.trans (hPairs u)) rfl rfl)
  refine selectorHighScheduledRow_ownerValue tiles r (fun g b => b ∈ copies g) key route
    request select value q g j inner ?_ ?_ ?_
  · intro k
    rw [hSelector]
    have h : (∃ a, inner a = inner k ∧ select q g.val a) ↔ select q g.val k := by
      constructor
      · rintro ⟨a,ha,hs⟩
        exact inner.injective ha ▸ hs
      · intro hs
        exact ⟨k,rfl,hs⟩
    exact if_congr h rfl rfl
  · intro u hu
    rw [hSelector, if_neg]
    rintro ⟨a,ha,_⟩
    exact hu ⟨a,ha⟩
  · intro k
    rw [hMatrix]
    exact selectorHighCSRPaddedMatrix_live width copies hCopies key value g.val
      (request q) slots selected (inner k) ((tiles r.1.val).cols r.2.val) k j (hSlots k) hJob

open Classical in
/-- Read the physical numerator and mass bound from scheduled entries
whose right operands use the native rank-major zeta bank. -/
theorem OraclePackedLayout.physicalHighRankMajor_scheduledReadout
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    {w total : ℕ} (tiles : ℕ → SelectorTileScheduledJob w)
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    ∀ (cover : SelectorScheduledRow (total := total) tiles ≃ (u : Query) × ↥(route u)),
    (∀ g : ↥(route q), (cover.symm ⟨q,g⟩).value =
      alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) →
    let rowValue := fun g : ↥(route q) => (cover.symm ⟨q,g⟩).value
    (∑ g, rowValue g) =
        layout.physicalHighDictionaryNumerator source hn plan position i j run true true ∧
      (∑ g, |rowValue g|) ≤
        layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable cover hRows
  dsimp only
  simp only [hRows]
  exact ⟨layout.physicalHighRankMajor_ownerNumerator source hn plan position i j run
      QL QR sites cap a hat mem base jobs jobIndex q col hLeft hRight hc copied key route
      request select owner hCopy hSelect hRoute hTable,
    layout.physicalHighRankMajor_ownerAbsMass source hn plan position i j run
      QL QR sites cap a hat mem base jobs jobIndex q col hLeft hRight hc copied key route
      request select owner hCopy hSelect hRoute hTable⟩

open Classical in
/-- Read the actual scheduled entries for one physical request via the
inverse of the schedule's owner-incidence equivalence. -/
theorem selectorHighScheduledRow_physicalReadout
    {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    {I G Q Tag Job : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {K : G → Type*} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (copied : G → (I → Option (Bool × Bool)) → Prop)
    (key : ∀ g, (I → Option (Bool × Bool)) → K g)
    (route : Q → Finset G) (request : Q → Tag) (select : Q → ∀ g, K g → Prop)
    (value : (I → Option (Bool × Bool)) → Tag → Job → ℤ)
    (incident : Q → (I → Option (Bool × Bool)) → Prop)
    (owner : Q → (I → Option (Bool × Bool)) → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g key, select q g key → g ∈ route q)
    (cover : SelectorScheduledRow (total := total) jobs ≃ (q : Q) × ↥(route q))
    (q : Q) (job : Job)
    (hLeaf : ∀ b, (if incident q b then value b (request q) job else 0) =
      layout.physicalHighDictionaryLeafValue source hn plan position i j run b)
    (hOperands : ∀ g : ↥(route q),
      let r := cover.symm ⟨q,g⟩
      let tile := jobs r.1.val
      ∃ inner : K g.val ↪ (Fin tile.p.depth → Fin tile.p.inner),
        (∀ a, tile.A (tile.rows r.2.val) (inner a) = if select q g.val a then 1 else 0) ∧
        (∀ a ∉ Set.range inner, tile.A (tile.rows r.2.val) a = 0) ∧
        (∀ a, tile.B (inner a) (tile.cols r.2.val) =
          alignedCompressedOwnerValue copied key (fun b => value b (request q) job) g.val a)) :
    let rowValue := fun g : ↥(route q) => (cover.symm ⟨q,g⟩).value
    (∑ g, rowValue g) =
        layout.physicalHighDictionaryNumerator source hn plan position i j run true true ∧
      (∑ g, |rowValue g|) ≤
        layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  have hRow (g : ↥(route q)) : (cover.symm ⟨q,g⟩).value =
      alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ job := by
    obtain ⟨inner,hLeft,hPad,hRight⟩ := hOperands g
    exact selectorHighScheduledRow_ownerValue jobs _ copied key route request select
      value q g job inner hLeft hPad hRight
  dsimp only
  simp only [hRow]
  exact layout.physicalHighDictionary_ownerReadout source hn plan
    position i j run copied key route request select value incident owner hcopy hselect hroute q job hLeaf

open Classical in
/-- The CSR schedule supplies the row values used for an entire packed
shift. The same values satisfy the dispatcher's signed and absolute bounds. -/
theorem selectorHighPackedShift_csrReadout
    {I : Type 0} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w total groups : ℕ} {Tag Job : Type 0} {K : Fin groups → Type*} [∀ g, Fintype (K g)]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (jobs : ℕ → SelectorTileScheduledJob w) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let Q := Fin (x.len*runs)
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length)
      (route : Q → Finset (Fin groups))
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (copied : Fin groups → (I → Option (Bool × Bool)) → Prop)
      (key : ∀ g, (I → Option (Bool × Bool)) → K g)
      (request : Q → Tag) (select : Q → ∀ g, K g → Prop)
      (value : (I → Option (Bool × Bool)) → Tag → Job → ℤ)
      (incident : Q → (I → Option (Bool × Bool)) → Prop)
      (owner : Q → (I → Option (Bool × Bool)) → Fin groups)
      (job : Q → Job),
    (∀ q b, incident q b → copied (owner q b) b) →
    (∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g)) →
    (∀ q g a, select q g a → g ∈ route q) →
    (∀ (q : Fin x.len) (r : Fin runs) b, let z := finProdFinEquiv (q,r)
      (if incident z b then value b (request z) (job z) else 0) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryLeafValue source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) b) →
    let cover := scheduled.trans (ownerRouteIncidencePairEquiv route)
    (∀ row : SelectorScheduledRow (total := total) jobs,
      let p := cover row
      let tile := jobs row.1.val
      ∃ inner : K p.2.val ↪ (Fin tile.p.depth → Fin tile.p.inner),
        (∀ a, tile.A (tile.rows row.2.val) (inner a) = if select p.1 p.2.val a then 1 else 0) ∧
        (∀ a ∉ Set.range inner, tile.A (tile.rows row.2.val) a = 0) ∧
        (∀ a, tile.B (inner a) (tile.cols row.2.val) =
          alignedCompressedOwnerValue copied key
            (fun b => value b (request p.1) (job p.1)) p.2.val a)) →
    let coefficient := fun (z : Q) (g : ↥(route z)) => (cover.symm ⟨z,g⟩).value
    (∀ row, row.value = coefficient (cover row).1 (cover row).2) ∧
    (∀ (q : Fin x.len) (r : Fin runs), let z := finProdFinEquiv (q,r)
      (∑ g : ↥(route z), |coefficient z g|) ≤
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) ∧
    (∀ (q : Fin x.len) (r : Fin runs), let z := finProdFinEquiv (q,r)
      (∑ g : ↥(route z), coefficient z g) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) := by
  intro M k runs Q plan position current route scheduled copied key request select value
    incident owner job hCopy hSelect hRoute hLeaf cover hOperands coefficient
  have hReadout (q : Fin x.len) (r : Fin runs) :
      let z := finProdFinEquiv (q,r)
      (∑ g : ↥(route z), coefficient z g) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true ∧
      (∑ g : ↥(route z), |coefficient z g|) ≤
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) := by
    have hBase := selectorHighScheduledRow_physicalReadout jobs (oracleUnitPackedLayout x q.val hp)
      source hn plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))
      copied key route request select value incident owner hCopy hSelect hRoute cover
      (finProdFinEquiv (q,r)) (job (finProdFinEquiv (q,r)))
    refine hBase (fun b => hLeaf q r b) ?_
    intro g
    dsimp only
    generalize hRow : cover.symm ⟨finProdFinEquiv (q,r),g⟩ = row
    have hPair : cover row = ⟨finProdFinEquiv (q,r),g⟩ := by
      rw [← hRow, Equiv.apply_symm_apply]
    have hTile := hOperands row
    dsimp only at hTile
    rw [hPair] at hTile
    exact hTile
  refine ⟨?_, fun q r => (hReadout q r).2, fun q r => (hReadout q r).1⟩
  intro row
  change row.value = (cover.symm (cover row)).value
  rw [Equiv.symm_apply_apply]

open Classical in
set_option maxHeartbeats 1500000 in
/-- Prepare callback records and execute the packed physical shift. -/
theorem oracleLightPhysicalHighPackedShift_prepareDispatch
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi groups base total tail prepPos prepEntry pWrite records rows desc baseCell countCell : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (hPrepStart : Start S d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],μ⟩ prepPos stack initial)
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedArgsSweepBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedArgsSweepBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedArgsSweepBody pWrite).size S.F+5)
    (hRecords : records+12*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hApart : Apart base (11*total) records (12*total))
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCompanionOutside records total countCell)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hMiddle : ∀ q : Fin x.len,
      3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let width := x.len*runs
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done →
    ∀ (jobs : ℕ → SelectorTileScheduledJob w)
      (route : Fin width → Finset (Fin groups))
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (routeMem : Fin total → ℕ → ℤ),
    let cover := scheduled.trans (ownerRouteIncidencePairEquiv route)
    let coefficient := fun (z : Fin width) (g : ↥(route z)) => (cover.symm ⟨z,g⟩).value
    (∀ (q : Fin x.len) (r : Fin runs), let z := finProdFinEquiv (q,r)
      (∑ g : ↥(route z), coefficient z g) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true ∧
      (∑ g : ↥(route z), |coefficient z g|) ≤
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) →
    ∀ (keep : ℕ → Prop)
    (hKeep : ∀ a, keep a → 81 ≤ a) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hSlabOutside : Apart hi width records (12*total))
    (hLayout : ∀ j < total, SelectorHighPackedTilePlacement S (jobs j) rows desc
      (records+12*j) hi width keep)
    (hInput : ∀ j < total, (jobs j).Prepared initial (base+11*(j : ℤ)))
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCompanionOutside records total z.toNat)
    (hRouteReady : ∀ j : Fin total, SelectorHighJobRouteReady (jobs j.val) S.lim (routeMem j))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      routeMem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    ,
    let observe (q : Fin x.len) (r : Fin runs) (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ q r, initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ p ∈ done, observe q r p)) →
    let kernel := selectorHighStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighStagedTileFuel S (jobs j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(96*total+10)
    ∃ out slack, slack ≤ budget+prepBudget ∧
      EndStatement.exec S.code (tail+2+budget+5+prepBudget) prepPos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ (q : Fin x.len) (r : Fin runs), out ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ insert current done, observe q r p)) ∧
      (∀ a, keep a → SelectorHighCompanionOutside records total a → out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  classical
  intro M k runs width plan position hLeft hRight done current hFresh jobs
    route scheduled routeMem cover coefficient hReadout
    keep hKeep hHi hBase hRows hSpace hw hTop hSlabOutside
    hLayout hInput hInputKeep hInputOutside hRouteReady hRouted hProc hCalls hDescCode hEntry
    hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth hFrame hZero hNeg
    hMailbox hSlabLive hTileLive observe hInitial kernel code hCode hBelow
    requests coreFuel budget prepBudget
  have hValue (row : SelectorScheduledRow (total := total) jobs) :
      row.value = coefficient (cover row).1 (cover row).2 := by
    change row.value = (cover.symm (cover row)).value
    rw [Equiv.symm_apply_apply]
  have hMass := fun q r => (hReadout q r).2
  have hSum := fun q r => (hReadout q r).1
  let ids j := (jobs j).ids.toNat
  let products j := (jobs j).b.results.toNat
  have hFieldsFit (j : ℕ) (hj : j < total) :
      ids j ≤ S.lim.space ∧ products j ≤ S.lim.space ∧ requests j ≤ S.lim.space := by
    have ha := (hLayout j hj).idsFit
    have hb := (hLayout j hj).productsFit
    dsimp [ids,products,requests]
    omega
  have hFields (j : ℕ) (hj : j < total) : let row := base+11*j
      μ (row+10) = ((records+12*j : ℕ) : ℤ) ∧
      μ (row+1) = (ids j : ℤ) ∧ μ (row+5) = (products j : ℤ) ∧
      μ (row+6) = (requests j : ℤ) := by
    let row := base+11*j
    have hRowCast : (row : ℤ) = base+11*(j : ℤ) := by simp [row,Nat.cast_add,Nat.cast_mul]
    have hRead (i : ℕ) (hi' : i < 11) (v : ℤ)
        (h : initial ((row+i : ℕ) : ℤ) = BitVec.ofInt w v) (hv : |v| ≤ S.lim.word) :
        μ (row+i) = v := by
      have hFit : row+i < S.lim.space := by dsimp [row]; omega
      have hEq := congrArg BitVec.toInt ((hPrepStart.rel.mem _ hFit).symm.trans h)
      rwa [ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange (hPrepStart.bounded.2 _)),
        ThreeSumApsp.WordRam.toInt_wd (S.fits.inRange hv)] at hEq
    have hID : ((ids j : ℕ) : ℤ) = (jobs j).ids :=
      Int.toNat_of_nonneg (by have := (jobs j).idsLower; omega)
    have hResult : ((products j : ℕ) : ℤ) = (jobs j).b.results :=
      Int.toNat_of_nonneg (by have := (hLayout j hj).resultsLower; omega)
    have hRecord : ((records+12*j : ℕ) : ℤ) = (jobs j).scatter.desc+6 :=
      (hLayout j hj).recordAddress.symm
    have hData (i : Fin 11) :
        initial ((row+i.val : ℕ) : ℤ) =
          BitVec.ofInt w ((jobs j).rowWords[i.val]'(by simpa [SelectorTileScheduledJob.rowWords] using i.isLt)) := by
      have hd := (hInput j hj).descriptor ⟨i.val,by simp [SelectorTileScheduledJob.rowWords]⟩
      rw [Nat.cast_add,hRowCast]
      convert hd using 1
      rw [List.get_eq_getElem]
      try rfl
    obtain ⟨hIDFit,hResultFit,hCountFit⟩ := hFieldsFit j hj
    refine ⟨hRead 10 (by decide) _ ?_ ?_,hRead 1 (by decide) _ ?_ ?_,
      hRead 5 (by decide) _ ?_ ?_,hRead 6 (by decide) _ ?_ ?_⟩
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hRecord] using hData 10
    · rw [abs_of_nonneg (by positivity)]
      omega
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hID] using hData 1
    · rw [abs_of_nonneg (by positivity)]
      omega
    · simpa [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,hResult] using hData 5
    · rw [abs_of_nonneg (by positivity)]
      omega
    · exact hData 6
    · rw [abs_of_nonneg (by positivity)]
      omega
  obtain ⟨next,slack,locals,heap,final,hSlack,hPrep,hCursor,hFramed,hBound,hRetained,
      hRecordLive,hArgs,hPreserve⟩ :=
    selectorHighPackedArgsSweep_enterDispatcher S (tail := tail+2+budget) ids products requests
      hPrepStart hPrepEntry hWrite (by omega) hSpace hRows hRecords hApart hRowsFit hDescFit hHiFit
      hFieldsFit hFields hDescriptorLive hFrame hZero hNeg hReady hProc hPrepCalls hInitCode
      hRecordBase hBaseCell hCountCell hBaseOutside hCountOutside hBaseValue hCountValue (by omega)
  have hPrepared (j : ℕ) (hj : j < total) :
      (jobs j).Prepared next (base+11*(j : ℤ)) := (hInput j hj).transport (fun z hz => by
    obtain ⟨hNonneg,hK⟩ := hInputKeep j hj z hz
    simpa only [Int.toNat_of_nonneg hNonneg] using hPreserve z.toNat (hKeep _ hK) (hInputOutside j hj z hz))
  have hInitial' (q : Fin x.len) (r : Fin runs) :
      next ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ done, observe q r p) := by
    have hz := (finProdFinEquiv (q,r)).isLt
    rw [hPreserve _ (by omega) (by
      intro j hj
      unfold Outside
      unfold Apart at hSlabOutside
      omega),hInitial]
  obtain ⟨out,leftover,hLeftover,hRun,hValues,hKeep',hCursor',hFinal⟩ :=
    oracleLightPhysicalHighPackedShift_dispatch S (d := d) (tail := tail+slack) before after next
      hp hn source hWord hMiddle plan position hLeft hRight done current hFresh jobs (fun _ => rows)
      (fun _ => desc) (fun j => records+12*j) route coefficient scheduled routeMem keep hKeep hHi hBase
      hRows hSpace hw hTop hCursor ⟨locals,heap,hFramed,hBound⟩ hLayout hPrepared hInputKeep hArgs
      hRouteReady hRouted hValue hProc hCalls hDescCode hEntry hProduce hPack hScatter
      hDepth hRoom hStageWidth hStageFit hWidth final (hFrame.mono hRetained) (hRetained hZero)
      (hRetained hNeg) (hRetained hMailbox) (hSlabLive.mono hRetained)
      (fun j hj => ⟨hRecordLive j hj,((hTileLive j hj).1).mono hRetained,((hTileLive j hj).2).mono hRetained⟩)
      hInitial' hMass hSum hCode hBelow
  have hBudget : slack+leftover ≤ budget+prepBudget := by
    rw [Nat.add_comm budget]
    exact Nat.add_le_add (show slack ≤ prepBudget from hSlack) (show leftover ≤ budget from hLeftover)
  refine ⟨out,slack+leftover,hBudget,?_,hValues,?_,hCursor',hFinal⟩
  · rw [← hBefore] at hPrep
    simpa only [prepBudget,kernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPrep.trans (by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRun)
  · intro a ha hOutside
    exact (hKeep' a ha).trans (hPreserve a (hKeep a ha) hOutside)

open Classical in
set_option maxHeartbeats 2000000 in
/-- Prepare all CSR tiles, populate callback records and execute the
physical high shift with a single compiled execution bound. -/
theorem oracleLightPhysicalHighPackedShift_visitDispatch
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p] {Region : Type*}
    {w : ℕ} (S : Setting w) {d stack pDesc entry pProduce pPack pScatter hi groups base total tail pos visitEntry pJob ptr ids ctx prepPos prepEntry pWrite records rows desc baseCell countCell : ℕ}
    {allowed : ℕ → Bool} {μ : ℕ → ℤ} {live ready : Set ℤ}
    (before after : List EndStatement.Instr) (initial : ℤ → BitVec w)
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ) (immutable : Set ℕ)
    (hVisitEntry : S.P[visitEntry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hVisitStart : Start S d (selectorHighVisitThenFrameBody visitEntry)
      ⟨frame [total,ptr,ids,ctx,base,rows,desc,hi],μ⟩ pos stack initial)
    (hPrepPos : prepPos = pos+(selectorHighVisitThenFrameBody visitEntry).size S.F)
    (hPrepCode : CodeAt S.code prepPos (compileStmt S.toCodeLayout (selectorHighPackedArgsSweepBody pWrite) prepPos))
    (hPrepBelow : prepPos+(selectorHighPackedArgsSweepBody pWrite).size S.F ≤ S.disp)
    (hPrepWidth : (selectorHighPackedArgsSweepBody pWrite).width ≤ S.F)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)

    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hTile : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      Meets S.lim S.P A.pPipeline (d+3) (args j) mem
        (A.stageTime (jobs j) (metaFuel j) (leftFuel j)) (fun _ out =>
          (jobs j).LightPrepared S.lim out (base+11*j) ∧
          ∀ z ∈ selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j, out z = mem z))
    (hPrepEntry : S.P[prepEntry]? = some (selectorHighPackedArgsSweepBody pWrite))
    (hWrite : S.P[pWrite]? = some selectorHighPackedArgsWriterBody)
    (hPrepCalls : oracleCompilerCallsFit S.F allowed (selectorHighPackedArgsSweepBody pWrite) = true)
    (hInitCode : CodeAt S.code (prepPos+(selectorHighPackedArgsSweepBody pWrite).size S.F)
      (selectorTileBatchDispatchInit baseCell countCell))
    (hBefore : before.length = prepPos+(selectorHighPackedArgsSweepBody pWrite).size S.F+5)
    (hRecords : records+12*total ≤ S.lim.space) (hRecordBase : 80 < records)
    (hApart : Apart base (11*total) records (12*total))
    (hRowsFit : rows ≤ S.lim.space) (hDescFit : desc ≤ S.lim.space) (hHiFit : hi ≤ S.lim.space)
    (hBaseCell : 80 < baseCell) (hCountCell : 80 < countCell)
    (hBaseOutside : SelectorHighCompanionOutside records total baseCell)
    (hCountOutside : SelectorHighCompanionOutside records total countCell)
    (hBaseImmutable : baseCell ∈ immutable ∧ baseCell < S.lim.space)
    (hCountImmutable : countCell ∈ immutable ∧ countCell < S.lim.space)
    (hBaseValue : initial baseCell = BitVec.ofInt w base)
    (hCountValue : initial countCell = BitVec.ofInt w total)
    (hDescriptorLive : OracleWalshInitializedRange live base ((11*total : ℕ) : ℤ))
    (hReady : live ⊆ ready)
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (hWord : (2*x.n : ℤ)^132 ≤ S.lim.word)
    (hMiddle : ∀ q : Fin x.len,
      3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let width := x.len*runs
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
      (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length),
    current ∉ done →
    ∀ (route : Fin width → Finset (Fin groups))
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (routeMem : Fin total → ℕ → ℤ),
    let cover := scheduled.trans (ownerRouteIncidencePairEquiv route)
    let coefficient := fun (z : Fin width) (g : ↥(route z)) => (cover.symm ⟨z,g⟩).value
    (∀ (q : Fin x.len) (r : Fin runs), let z := finProdFinEquiv (q,r)
      (∑ g : ↥(route z), coefficient z g) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true ∧
      (∑ g : ↥(route z), |coefficient z g|) ≤
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryAbsMass source hn
          plan position current.1 current.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ))) →
    ∀ (keep : ℕ → Prop)
    (hKeep : ∀ a, keep a → 81 ≤ a) (hHi : 81 ≤ hi)
    (hBase : 81 ≤ base) (hRows : base+11*total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word)
    (hw : 0 < w) (hTop : (base : ℤ)+11*total < (2 : ℤ)^(w-1))
    (hSlabOutside : Apart hi width records (12*total))
    (hLayout : ∀ j < total, SelectorHighPackedTilePlacement S (jobs j) rows desc
      (records+12*j) hi width keep)
    (hInputKeep : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 0 ≤ z ∧ keep z.toNat)
    (hInputOutside : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      SelectorHighCompanionOutside records total z.toNat)
    (hRouteReady : ∀ j : Fin total, SelectorHighJobRouteReady (jobs j.val) S.lim (routeMem j))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      routeMem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hProc : ∀ p body, allowed p = true → S.P[p]? = some body →
      oracleCompilerCallsFit S.F allowed body = true)
    (hCalls : oracleCompilerCallsFit S.F allowed (selectorHighNativePreparedTileBody pDesc entry) = true)
    (hDescCode : S.P[pDesc]? = some selectorHighNativeOwnerDescriptorBody)
    (hEntry : S.P[entry]? = some (selectorHighNativeOwnerPassBody pProduce pScatter))
    (hProduce : S.P[pProduce]? = some (selectorHighNativePackedOwnerProducerBody pPack))
    (hPack : S.P[pPack]? = some selectorHighNativeContributionPackBody)
    (hScatter : S.P[pScatter]? = some selectorHighNativeSparseScatterBody)
    (hDepth : d+2 < S.lim.depth)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hStageWidth : selectorHighStageCallbackBody.width ≤ S.F)
    (hStageFit : oracleCompilerCallsFit S.F allowed selectorHighStageCallbackBody = true)
    (hWidth : (selectorHighNativePreparedTileBody pDesc entry).width ≤ S.F)
    (hFrame : OracleCompilerFrameInitialized S.toSizes stack ready)
    (hZero : cZERO ∈ ready) (hNeg : cNEG ∈ ready)
    (hMailbox : (64 : ℤ) ∈ ready)
    (hSlabLive : OracleWalshInitializedRange ready hi width)
    (hTileLive : ∀ j < total,
      OracleWalshInitializedRange ready (jobs j).ids.toNat (jobs j).b.count ∧
      OracleWalshInitializedRange ready (jobs j).b.results.toNat (jobs j).b.count)
    ,
    let observe (q : Fin x.len) (r : Fin runs) (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ a, hi ≤ a → a < hi+width → a ∈ immutable ∧ a < S.lim.space) →
    (∀ q r, initial ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ p ∈ done, observe q r p)) →
    let kernel := selectorHighStagedTileCode S.toCodeLayout pDesc entry
    let code := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    S.code = code →
    before.length+28+(kernel (before.length+28)).length ≤ S.disp →
    let requests := fun j => (jobs j).b.count
    let coreFuel := fun j => selectorHighStagedTileFuel S (jobs j)
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    let prepBudget := stepsPerStep S.disp*(96*total+10)
    let visitFuel := stepsPerStep S.disp*((∑ j ∈ Finset.range total,
      (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10+30)
    ∃ out slack, slack ≤ visitFuel+budget+prepBudget ∧
      EndStatement.exec S.code (tail+visitFuel+2+budget+5+prepBudget) pos initial =
        EndStatement.exec S.code (tail+slack) (before.length+28+(kernel (before.length+28)).length+2) out ∧
      (∀ (q : Fin x.len) (r : Fin runs), out ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ insert current done, observe q r p)) ∧
      (∀ a, keep a → a ∈ immutable → a < S.lim.space → SelectorHighCompanionOutside records total a →
        out (a : ℤ) = initial (a : ℤ)) ∧
      SelectorTileBatchDispatchCursor out base total total ∧
      ∃ (locals : Fin 7 → ℤ) (heap : ℕ → ℤ),
        Framed S.toSizes ⟨frame (List.ofFn locals),heap⟩ stack out ∧
        (⟨frame (List.ofFn locals),heap⟩ : State).Bounded S.lim := by
  intro M k runs width plan position hLeft hRight done current hFresh route scheduled routeMem
    cover coefficient hReadout keep hKeep hHi hBase hRows hSpace hw hTop hSlabOutside
    hLayout hInputKeep hInputOutside hRouteReady hRouted hProc hCalls hDescCode hEntry
    hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth hFrame hZero hNeg
    hMailbox hSlabLive hTileLive observe hSlabImmutable hInitial kernel code hCode hBelow
    requests coreFuel budget prepBudget visitFuel
  obtain ⟨mid,out,slack,hSlack,_,hFramed,hLoc,hBound,hPreserve,hPrepared,hVisit⟩ :=
    selectorHighCSRSchedule_prepareCompiled (tail := tail+2+budget+5+prepBudget)
      S A jobs args metaFuel leftFuel immutable μ initial hVisitEntry hJob hVisitStart
      hPtrFit hIdsFit hSpace hDepth hSmall hArgsFit hPtr hArgs hArgData hTile
  have hStart : Start S d (selectorHighPackedArgsSweepBody pWrite)
      ⟨frame [base,total,rows,desc,hi],out.mem⟩ prepPos stack mid := by
    obtain ⟨loc,mem⟩ := out
    dsimp only at hLoc
    subst loc
    exact ⟨hFramed,hPrepCode,hPrepBelow,hPrepWidth,hBound,hRoom⟩
  have hSlab (q : Fin x.len) (r : Fin runs) :
      mid ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ done, observe q r p) := by
    have hIdx : (finProdFinEquiv (q,r)).val < width := (finProdFinEquiv (q,r)).isLt
    obtain ⟨hImm,hFit⟩ := hSlabImmutable (hi+(finProdFinEquiv (q,r)).val) (by omega) (by omega)
    exact (hPreserve _ hImm hFit).trans (hInitial q r)
  obtain ⟨final,leftover,hLeftover,hRun,hValues,hKeep',hCursor,hFinal⟩ :=
    oracleLightPhysicalHighPackedShift_prepareDispatch S (tail := tail+slack) before after mid
      hStart hPrepEntry hWrite hPrepCalls hInitCode hBefore hRecords hRecordBase hApart hRowsFit
      hDescFit hHiFit hBaseCell hCountCell hBaseOutside hCountOutside
      ((hPreserve _ hBaseImmutable.1 hBaseImmutable.2).trans hBaseValue)
      ((hPreserve _ hCountImmutable.1 hCountImmutable.2).trans hCountValue)
      hDescriptorLive hReady hp hn source hWord hMiddle plan position hLeft hRight done current
      hFresh jobs route scheduled routeMem hReadout keep hKeep hHi hBase hRows hSpace hw hTop
      hSlabOutside hLayout hPrepared hInputKeep hInputOutside hRouteReady hRouted hProc hCalls
      hDescCode hEntry hProduce hPack hScatter hDepth hRoom hStageWidth hStageFit hWidth hFrame
      hZero hNeg hMailbox hSlabLive hTileLive hSlab hCode hBelow
  have hBudget : slack+leftover ≤ visitFuel+budget+prepBudget := by
    have hVisitBudget : slack ≤ visitFuel := hSlack
    have hDispatchBudget : leftover ≤ budget+prepBudget := hLeftover
    omega
  refine ⟨final,slack+leftover,hBudget,?_,hValues,?_,hCursor,hFinal⟩
  · rw [← hPrepPos] at hVisit
    dsimp only [prepBudget,requests,coreFuel,budget] at hVisit
    dsimp only [visitFuel,prepBudget,requests,coreFuel,budget,kernel]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hVisit.trans (by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hRun)
  · intro a hk hm hf ho
    exact (hKeep' a hk ho).trans (hPreserve a hm hf)

set_option maxHeartbeats 1000000 in
/-- Run one physical shift with source gates into the incoming signed-run slab.
The route occurrence identifies the matrix row whose value the dispatcher adds. -/
theorem oracleLightPhysicalHighDictionaryPass_dispatch
    {I : Type} [Fintype I] [DecidableEq I] {Region : Type*}
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {groups : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n)
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked preserved : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPipeline : S.P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hStart : Start S d (selectorVisitBucketsBody pJob)
      ⟨frame [total,ptr,ids,ctx],μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorVisitBucketsBody pJob).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hStages : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      SelectorHighCSRScheduleStages A (jobs j) S.lim S.P (d+2) (base+11*j)
        (metaFuel j) (leftFuel j) (args j) mem
        (selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j))
    (hProtectedFit : ∀ z ∈ preserved, Limits.Addr S.lim z ∧ z.toNat ∈ immutable)
    (hProtectedHigh : ∀ z ∈ preserved, 81 ≤ z)
    (hProtectedJob : ∀ j < total, (jobs j).b.count ≠ 0 → ∀ z ∈ preserved,
      (jobs j).b.RuntimeCallerCell (jobs j).p.start z)
    (hNoScatter : ∀ j < total, ∀ z ∈ preserved, ∀ k < (jobs j).b.count,
      z ≠ (jobs j).scatter.base+(jobs j).request k)
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (hi : ℕ)
    (route : Fin (x.len*runs) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (r : Fin (x.len*runs)) → ↥(route r) → ℤ)
    (mem : Fin total → ℕ → ℤ)
    (hBaseScatter : ∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ))
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) S.lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hValue : ∀ r, r.value = rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2),
    let address (q : Fin x.len) (r : Fin runs) := ((hi+q.val*runs+r.val : ℕ) : ℤ)
    let observe (q : Fin x.len) (r : Fin runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ q r, address q r ∈ tracked ∧ Limits.Addr S.lim (address q r) ∧
      (address q r).toNat ∈ immutable) →
    (∀ q r, (∑ g ∈ (route (finProdFinEquiv (q,r))).attach, rowValue (finProdFinEquiv (q,r)) g) =
      observe q r) →
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = mid z) ∧
      (∀ z ∈ preserved, next z = BitVec.ofInt w (μ z.toNat)) ∧
      (∀ q r, next (address q r) = initial (address q r) + BitVec.ofInt w (observe q r)) := by
  intro M k runs plan position i j hi route scheduled rowValue mem
    hBaseScatter hReady hRouted hValue address observe hCell hReadout prepFuel rawFuel
  have hSum := oracleLightPhysicalHighDictionaryPass_fromRoute (source := source)
    hp hn true true plan position i j jobs route scheduled hi rowValue S.lim mem
    hBaseScatter hReady hRouted hValue hReadout
  obtain ⟨mid,next,out,slack,hSlack,hFrame,hPrep,hExec,hEffect,hNeg,hProtected,hAccum⟩ :=
    selectorHighCSRSchedule_dispatch_accumulator S A jobs args metaFuel leftFuel immutable μ initial
      before after baseCell countCell tracked preserved layout he hJob hPipeline hStart hBefore hCode
      hPtrFit hIdsFit hSpace hDepth hL hR hSmall hArgsFit hPtr hArgs hArgData hStages
      hProtectedFit hProtectedHigh hProtectedJob hNoScatter
      (fun c : Fin x.len × Fin runs => address c.1 c.2)
      (fun c => observe c.1 c.2) (fun c => hCell c.1 c.2) (fun c => hSum c.1 c.2)
      hw hBaseCell hCountCell hBaseAddr hCountAddr hBase hCount
  exact ⟨mid,next,out,slack,hSlack,hFrame,hPrep,hExec,hEffect,hNeg,hProtected,
    fun q r => hAccum (q,r)⟩

/-- Compose compiled shift passes with their continuation positions.
Each pass may return unused preparation fuel, which stays available
to the following passes and the final continuation. -/
theorem selectorHighShiftSweep_exec
    {w passes : ℕ} (code : List EndStatement.Instr)
    (pos budget : ℕ → ℕ) (tracked : Set ℤ)
    (value : ℕ → ℤ → ℤ) (Ready : ℕ → (ℤ → BitVec w) → Prop)
    (hPass : ∀ b < passes, ∀ t mem, Ready b mem →
      ∃ next slack, slack ≤ budget b ∧ Ready (b+1) next ∧
        EndStatement.exec code (t+budget b) (pos b) mem =
          EndStatement.exec code (t+slack) (pos (b+1)) next ∧
        ∀ z ∈ tracked, next z = mem z + BitVec.ofInt w (value b z))
    (initial : ℤ → BitVec w) (hInitial : Ready 0 initial) (t : ℕ) :
    ∃ next slack, slack ≤ (∑ b ∈ Finset.range passes, budget b) ∧ Ready passes next ∧
      EndStatement.exec code (t+∑ b ∈ Finset.range passes, budget b) (pos 0) initial =
        EndStatement.exec code (t+slack) (pos passes) next ∧
      ∀ z ∈ tracked, next z = initial z +
        BitVec.ofInt w (∑ b ∈ Finset.range passes, value b z) := by
  have sweep : ∀ n ≤ passes, ∀ tail : ℕ,
      ∃ next slack, slack ≤ (∑ b ∈ Finset.range n, budget b) ∧ Ready n next ∧
        EndStatement.exec code (tail+∑ b ∈ Finset.range n, budget b) (pos 0) initial =
          EndStatement.exec code (tail+slack) (pos n) next ∧
        ∀ z ∈ tracked, next z = initial z +
          BitVec.ofInt w (∑ b ∈ Finset.range n, value b z) := by
    intro n
    induction n with
    | zero =>
      intro _ tail
      refine ⟨initial,0,by simp,hInitial,by simp,?_⟩
      intro z _
      simp only [Finset.range_zero, Finset.sum_empty]
      change initial z = initial z + BitVec.ofNat w 0
      rw [BitVec.add_zero]
    | succ n ih =>
      intro hn tail
      obtain ⟨mid, saved, hSaved, hReady, hExec, hValue⟩ := ih (by omega) (tail+budget n)
      obtain ⟨next, slack, hSlack, hNext, hStep, hDelta⟩ :=
        hPass n (by omega) (tail+saved) mid hReady
      refine ⟨next,saved+slack,?_,hNext,?_,?_⟩
      · rw [Finset.sum_range_succ]
        omega
      · rw [Finset.sum_range_succ]
        rw [show tail+((∑ b ∈ Finset.range n, budget b)+budget n) =
          (tail+budget n)+∑ b ∈ Finset.range n, budget b by ac_rfl, hExec,
          show (tail+budget n)+saved = (tail+saved)+budget n by ac_rfl,
          hStep, Nat.add_assoc]
      · intro z hz
        rw [Finset.sum_range_succ,hDelta z hz,hValue z hz,BitVec.ofInt_add,BitVec.add_assoc]
  exact sweep passes le_rfl t

open ThreeSumApsp in
/-- Chain the compiled tile continuations in sorted slice order. The
machine budget counts the actual cleaned staged tile fuel and the
provided entry and dispatch charges. -/
theorem selectorHighCompiledSortedTileSlice_exec
    {w n q : ℕ} (S : Setting w) (shift : ℕ → ℕ)
    (job : Fin n → SelectorTileScheduledJob w) (work : Fin n → ℕ)
    (pos : ℕ → ℕ) (dispatch : Fin n → ℕ)
    (tracked keep : Set ℤ) (value : Fin n → ℤ → ℤ)
    (Ready : ℕ → (ℤ → BitVec w) → Prop) (initial : ℤ → BitVec w)
    (hInitial : Ready 0 initial) (tail : ℕ)
    (hStep : ∀ j : Fin (cntEq shift q n), ∀ t mem, Ready j.val mem →
      let i := (selectorHighShiftBucketEquiv shift n q j).val
      let fuel := dispatch i+(job i).cleanedShiftTileCharge S (work i)
      ∃ next slack, slack ≤ fuel ∧ Ready (j.val+1) next ∧
        EndStatement.exec S.code (t+fuel) (pos j.val) mem =
          EndStatement.exec S.code (t+slack) (pos (j.val+1)) next ∧
        (∀ z ∈ tracked, next z = mem z+BitVec.ofInt w (value i z)) ∧
        (∀ z ∈ keep, next z = mem z)) :
    let total := ∑ j : Fin (cntEq shift q n),
      let i := (selectorHighShiftBucketEquiv shift n q j).val
      dispatch i+(job i).cleanedShiftTileCharge S (work i)
    ∃ next slack, slack ≤ total ∧ Ready (cntEq shift q n) next ∧
      EndStatement.exec S.code (tail+total) (pos 0) initial =
        EndStatement.exec S.code (tail+slack) (pos (cntEq shift q n)) next ∧
      (∀ z ∈ tracked, next z = initial z+
        BitVec.ofInt w (∑ j : Fin (cntEq shift q n), value (selectorHighShiftBucketEquiv shift n q j).val z)) ∧
      (∀ z ∈ keep, next z = initial z) := by
  let len := cntEq shift q n
  let e := selectorHighShiftBucketEquiv shift n q
  let charge (i : Fin n) := dispatch i+(job i).cleanedShiftTileCharge S (work i)
  let fuel (j : ℕ) := if hj : j < len then charge (e ⟨j,hj⟩).val else 0
  let delta (j : ℕ) (z : ℤ) := if hj : j < len then value (e ⟨j,hj⟩).val z else 0
  let Inv j mem := Ready j mem ∧ ∀ z ∈ keep, mem z = initial z
  obtain ⟨next,slack,hSlack,hFinal,hExec,hValue⟩ :=
    selectorHighShiftSweep_exec S.code pos fuel tracked delta Inv (by
      intro j hj t mem hInv
      obtain ⟨next,slack,hSlack,hReady,hExec,hValue,hKeep⟩ :=
        hStep ⟨j,hj⟩ t mem hInv.1
      exact ⟨next,slack,by simpa only [fuel,len,dif_pos hj] using hSlack,
        ⟨hReady,fun z hz => (hKeep z hz).trans (hInv.2 z hz)⟩,
        by simpa only [fuel,len,dif_pos hj] using hExec,
        by simpa only [delta,len,dif_pos hj] using hValue⟩)
    initial ⟨hInitial,fun _ _ => rfl⟩ tail
  have hFuel : (∑ j ∈ Finset.range len, fuel j) = ∑ j : Fin len, charge (e j).val := by
    rw [Finset.sum_fin_eq_sum_range]
  exact ⟨next,slack, hFuel ▸ hSlack,hFinal.1,hFuel ▸ hExec,
    fun z hz => by simpa only [Finset.sum_fin_eq_sum_range,delta] using hValue z hz,
    hFinal.2⟩

/-- Turn the final bit-vector sum of physical dictionary numerators
into the signed high count consumed by normalization. -/
theorem oracleLightPhysicalHighSlab_decodeCell
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {fr w : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n)
    (hw : 0 < w) (hWord : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (q : Fin x.len) (run : ℤ) (cell : BitVec w) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ p, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M p) s = true) →
    (∀ Q ∈ good, ∀ p, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M p) s = true) →
    let layout := oracleUnitPackedLayout x q.val hp
    let high := fun i j => highRunNumerator
      (layout.physicalFullFoldRunFactors source hn plan i j run true true) (selectorLowFullFoldCutoff M)
    cell = BitVec.ofInt w (∑ p : Fin plan.shiftsL.length × Fin plan.shiftsR.length,
      layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true) →
    cell.toInt = (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high i j := by
  intro M k good Γ plan position hMiddle hL hR hCoverL hCoverR layout high hCell
  have hSum : (∑ p : Fin plan.shiftsL.length × Fin plan.shiftsR.length,
      layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true) =
      (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high i j := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact layout.physicalHighDictionaryNumerator_eq source hn plan position i j run true true
  have hFit : |(Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high i j| < (2 : ℤ)^(w-1) :=
    ((oracleLightPhysicalCollapsedRunCells_abs_le hp hn hPre hSmall true true plan hMiddle
      hL hR hCoverL hCoverR q run).2).trans_lt hWord
  rw [hCell,hSum]
  obtain ⟨lo,up⟩ := abs_lt.mp hFit
  exact BitVec.toInt_ofInt_eq_self hw (by omega) up

set_option maxHeartbeats 1000000 in
/-- The compiled shift sweep yields the source-gated high slab with signed decoding. -/
theorem oracleLightPhysicalHighSlab_sweep
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {fr w : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n)
    (hw : 0 < w) (hWord : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (hi : ℕ) (code : List EndStatement.Instr) (pos budget : ℕ → ℕ) (tracked : Set ℤ)
    (value : ℕ → ℤ → ℤ) (Ready : ℕ → (ℤ → BitVec w) → Prop)
    (initial : ℤ → BitVec w) (hInitial : Ready 0 initial) (t : ℕ) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let addr (q : Fin x.len) (r : Fin runs) := hi+q.val*runs+r.val
    let high (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin runs) :=
      highRunNumerator ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) (selectorLowFullFoldCutoff M)
    (∀ b < pairs, ∀ tail mem, Ready b mem →
      ∃ next slack, slack ≤ budget b ∧ Ready (b+1) next ∧
        EndStatement.exec code (tail+budget b) (pos b) mem =
          EndStatement.exec code (tail+slack) (pos (b+1)) next ∧
        ∀ z ∈ tracked, next z = mem z + BitVec.ofInt w (value b z)) →
    (∀ q r, initial (addr q r) = 0) →
    (∀ q r, (addr q r : ℤ) ∈ tracked) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) q r,
      value (finProdFinEquiv p).val (addr q r) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position
          p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) →
    ∃ next slack, slack ≤ (∑ b ∈ Finset.range pairs, budget b) ∧ Ready pairs next ∧
      EndStatement.exec code (t+∑ b ∈ Finset.range pairs, budget b) (pos 0) initial =
        EndStatement.exec code (t+slack) (pos pairs) next ∧
      ∀ q r, (next (addr q r)).toInt =
        (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high q i j r := by
  intro M k runs good Γ plan position hMiddle hLeft hRight hCoverL hCoverR pairs addr high hStep hZero hTrack hPass
  obtain ⟨next,slack,hSlack,hReady,hExec,hCells⟩ :=
    selectorHighShiftSweep_exec code pos budget tracked value Ready hStep initial hInitial t
  refine ⟨next,slack,hSlack,hReady,hExec,?_⟩
  intro q r
  apply oracleLightPhysicalHighSlab_decodeCell hp hn hPre hSmall hw hWord q
    ((r.val : ℤ)-((M+k : ℕ) : ℤ)) (next (addr q r)) plan position hMiddle hLeft hRight hCoverL hCoverR
  rw [hCells _ (hTrack q r),hZero q r]
  change BitVec.ofNat w 0 + _ = _
  rw [BitVec.zero_add]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => (hPass p q r).symm)).symm

/-- Translate the sweep counter to the set of physical shift pairs
already accumulated in the high slab. -/
def selectorHighShiftPrefix {left right b : ℕ} (hb : b ≤ left*right) :
    Finset (Fin left × Fin right) :=
  Finset.univ.map ((Fin.castLEEmb hb).trans finProdFinEquiv.symm.toEmbedding)

theorem selectorHighShiftPrefix_sum {left right b : ℕ} (hb : b ≤ left*right)
    (observe : Fin left × Fin right → ℤ) (value : ℕ → ℤ)
    (hValue : ∀ p, value (finProdFinEquiv p).val = observe p) :
    (∑ p ∈ selectorHighShiftPrefix hb, observe p) = ∑ j ∈ Finset.range b, value j := by
  rw [selectorHighShiftPrefix,Finset.sum_map,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change observe (finProdFinEquiv.symm (Fin.castLE hb j)) = value j.val
  rw [← hValue,Equiv.apply_symm_apply]
  rfl

open Classical in
theorem selectorHighShiftPrefix_succ {left right b : ℕ} (hb : b < left*right) :
    let current := finProdFinEquiv.symm (⟨b,hb⟩ : Fin (left*right))
    current ∉ selectorHighShiftPrefix (Nat.le_of_lt hb) ∧
      insert current (selectorHighShiftPrefix (Nat.le_of_lt hb)) = selectorHighShiftPrefix hb := by
  intro current
  have hMem (n : ℕ) (hn : n ≤ left*right) (p : Fin left × Fin right) :
      p ∈ selectorHighShiftPrefix hn ↔ (finProdFinEquiv p).val < n := by
    simp only [selectorHighShiftPrefix,Finset.mem_map,Finset.mem_univ,true_and,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i,hi⟩
      have h := congrArg (fun p => (finProdFinEquiv p).val) hi
      rw [Equiv.apply_symm_apply] at h
      exact h ▸ i.isLt
    · intro hp
      refine ⟨⟨(finProdFinEquiv p).val,hp⟩,?_⟩
      rw [show Fin.castLEEmb hn ⟨(finProdFinEquiv p).val,hp⟩ = finProdFinEquiv p from Fin.ext rfl]
      exact Equiv.symm_apply_apply _ _
  have hOrdinal : (finProdFinEquiv current).val = b := by
    dsimp only [current]
    rw [Equiv.apply_symm_apply]
  refine ⟨fun h => (Nat.lt_irrefl b) (hOrdinal ▸ (hMem b _ current).mp h),?_⟩
  ext p
  rw [Finset.mem_insert,hMem,hMem]
  have hEq : p = current ↔ (finProdFinEquiv p).val = b := by
    rw [← hOrdinal]
    exact ⟨fun h => congrArg (fun z => (finProdFinEquiv z).val) h,
      fun h => finProdFinEquiv.injective (Fin.ext h)⟩
  rw [hEq]
  omega

open Classical in
/-- A sweep counter selects the exact physical prefix expected by one
packed-dispatch pass and advances it by the current shift. -/
theorem selectorHighShiftPrefix_pass
    {w left right requests runs b hi : ℕ} (hb : b < left*right)
    (observe : Fin requests → Fin runs → (Fin left × Fin right) → ℤ)
    (value : ℕ → ℤ → ℤ) (mem : ℤ → BitVec w)
    (Post : (ℤ → BitVec w) → Prop)
    (hValue : ∀ (p : Fin left × Fin right) q r, value (finProdFinEquiv p).val
      ((hi+q.val*runs+r.val : ℕ) : ℤ) = observe q r p)
    (hBefore : ∀ (q : Fin requests) (r : Fin runs), mem ((hi+q.val*runs+r.val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ j ∈ Finset.range b, value j ((hi+q.val*runs+r.val : ℕ) : ℤ)))
    (hPass : (∀ (q : Fin requests) (r : Fin runs), mem ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ p ∈ selectorHighShiftPrefix (left := left) (right := right) (Nat.le_of_lt hb),
        observe q r p)) →
      ∃ next, Post next ∧ ∀ (q : Fin requests) (r : Fin runs), next ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ insert (finProdFinEquiv.symm (⟨b,hb⟩ : Fin (left*right)))
          (selectorHighShiftPrefix (Nat.le_of_lt hb)), observe q r p)) :
    ∃ next, Post next ∧ ∀ (q : Fin requests) (r : Fin runs), next ((hi+q.val*runs+r.val : ℕ) : ℤ) =
      BitVec.ofInt w (∑ j ∈ Finset.range (b+1), value j ((hi+q.val*runs+r.val : ℕ) : ℤ)) := by
  have hInput (q : Fin requests) (r : Fin runs) :
      mem ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ selectorHighShiftPrefix (Nat.le_of_lt hb), observe q r p) := by
    have hAddr : hi+(finProdFinEquiv (q,r)).val = hi+q.val*runs+r.val := by
      change hi+(r.val+runs*q.val) = hi+q.val*runs+r.val
      rw [Nat.mul_comm runs q.val]
      ac_rfl
    rw [hAddr,hBefore,selectorHighShiftPrefix_sum _ (observe q r)
      (fun j => value j ((hi+q.val*runs+r.val : ℕ) : ℤ)) (fun p => hValue p q r)]
  obtain ⟨next,hPost,hDelta⟩ := hPass hInput
  refine ⟨next,hPost,?_⟩
  intro q r
  rw [hDelta q r,(selectorHighShiftPrefix_succ (left := left) (right := right) hb).2,
    selectorHighShiftPrefix_sum _ (observe q r)
      (fun j => value j ((hi+q.val*runs+r.val : ℕ) : ℤ)) (fun p => hValue p q r)]


/-- Run the whole ordinal sweep from the pass contract used by packed
dispatch, keeping both the next-entry invariant and unused fuel. -/
theorem selectorHighShiftOrdinal_exec
    {w left right requests runs hi : ℕ}
    (code : List EndStatement.Instr) (pos budget : ℕ → ℕ) (preserved : Set ℤ)
    (observe : Fin requests → Fin runs → (Fin left × Fin right) → ℤ)
    (value : ℕ → ℤ → ℤ) (Ready : ℕ → (ℤ → BitVec w) → Prop)
    (initial : ℤ → BitVec w) (hInitial : Ready 0 initial) (t : ℕ)
    (hValue : ∀ (p : Fin left × Fin right) q r, value (finProdFinEquiv p).val
      ((hi+q.val*runs+r.val : ℕ) : ℤ) = observe q r p)
    (hZero : ∀ (q : Fin requests) (r : Fin runs), initial ((hi+q.val*runs+r.val : ℕ) : ℤ) = 0)
    (hStep : ∀ (b : ℕ) (hb : b < left*right) (tail : ℕ) (mem : ℤ → BitVec w), Ready b mem →
      (∀ (q : Fin requests) (r : Fin runs), mem ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ selectorHighShiftPrefix (left := left) (right := right) (Nat.le_of_lt hb),
          observe q r p)) →
      ∃ (next : ℤ → BitVec w) (slack : ℕ), slack ≤ budget b ∧ Ready (b+1) next ∧
        (∀ z ∈ preserved, next z = mem z) ∧
        EndStatement.exec code (tail+budget b) (pos b) mem =
          EndStatement.exec code (tail+slack) (pos (b+1)) next ∧
        ∀ (q : Fin requests) (r : Fin runs), next ((hi+q.val*runs+r.val : ℕ) : ℤ) =
          BitVec.ofInt w (∑ p ∈ insert (finProdFinEquiv.symm (⟨b,hb⟩ : Fin (left*right)))
            (selectorHighShiftPrefix (Nat.le_of_lt hb)), observe q r p)) :
    ∃ next slack, slack ≤ (∑ b ∈ Finset.range (left*right), budget b) ∧ Ready (left*right) next ∧
      (∀ z ∈ preserved, next z = initial z) ∧
      EndStatement.exec code (t+∑ b ∈ Finset.range (left*right), budget b) (pos 0) initial =
        EndStatement.exec code (t+slack) (pos (left*right)) next ∧
      ∀ (q : Fin requests) (r : Fin runs), next ((hi+q.val*runs+r.val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p : Fin left × Fin right, observe q r p) := by
  let addr (q : Fin requests) (r : Fin runs) : ℤ := (hi+q.val*runs+r.val : ℕ)
  let tracked : Set ℤ := Set.range (fun p : Fin requests × Fin runs => addr p.1 p.2)
  let Prefix b (mem : ℤ → BitVec w) :=
    ∀ q r, mem (addr q r) = BitVec.ofInt w (∑ j ∈ Finset.range b, value j (addr q r))
  let ReadyPrefix b mem := Ready b mem ∧ (∀ z ∈ preserved, mem z = initial z) ∧ Prefix b mem
  have hReady : ReadyPrefix 0 initial := ⟨hInitial, fun _ _ => rfl, by
    intro q r
    simpa [addr] using hZero q r⟩
  have hPass (b : ℕ) (hb : b < left*right) (tail : ℕ) (mem : ℤ → BitVec w)
      (hIn : ReadyPrefix b mem) :
      ∃ next slack, slack ≤ budget b ∧ ReadyPrefix (b+1) next ∧
        EndStatement.exec code (tail+budget b) (pos b) mem =
          EndStatement.exec code (tail+slack) (pos (b+1)) next ∧
        ∀ z ∈ tracked, next z = mem z + BitVec.ofInt w (value b z) := by
    let Post (next : ℤ → BitVec w) := ∃ slack, slack ≤ budget b ∧ Ready (b+1) next ∧
        (∀ z ∈ preserved, next z = mem z) ∧
      EndStatement.exec code (tail+budget b) (pos b) mem =
        EndStatement.exec code (tail+slack) (pos (b+1)) next
    obtain ⟨next,⟨slack,hSlack,hNext,hKeep,hExec⟩,hPrefix⟩ :=
      selectorHighShiftPrefix_pass (hi := hi) hb observe value mem Post hValue hIn.2.2 (by
        intro hBefore
        obtain ⟨next,slack,hSlack,hNext,hKeep,hExec,hOut⟩ := hStep b hb tail mem hIn.1 hBefore
        exact ⟨next,⟨slack,hSlack,hNext,hKeep,hExec⟩,hOut⟩)
    have hOut : Prefix (b+1) next := hPrefix
    refine ⟨next,slack,hSlack,⟨hNext,fun z hz => (hKeep z hz).trans (hIn.2.1 z hz),hOut⟩,hExec,?_⟩
    rintro z ⟨⟨q,r⟩,rfl⟩
    change next (addr q r) = mem (addr q r) + BitVec.ofInt w (value b (addr q r))
    rw [hOut q r,hIn.2.2 q r,Finset.sum_range_succ,BitVec.ofInt_add]
  obtain ⟨next,slack,hSlack,hFinal,hExec,_⟩ :=
    selectorHighShiftSweep_exec code pos budget tracked value ReadyPrefix hPass initial hReady t
  refine ⟨next,slack,hSlack,hFinal.1,hFinal.2.1,hExec,?_⟩
  intro q r
  have hSum : (∑ j ∈ Finset.range (left*right), value j (addr q r)) =
      ∑ p : Fin left × Fin right, observe q r p := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => (hValue p q r).symm)).symm
  exact (hFinal.2.2 q r).trans (congrArg (BitVec.ofInt w) hSum)

private abbrev physicalHighSweepMiddleBits (x : OracleInst) (hp : 0 < x.p) :=
  (oracleUnitPackedLayout x 0 hp).middleBits

private noncomputable abbrev physicalHighSweepExtensionBits (m : ℕ) := ⌈(10107/1000 : ℝ)*(m : ℝ)⌉₊ - m

/-- Decode the completed packed ordinal sweep into the physical high counts. -/
theorem oracleLightPhysicalHighSlab_ordinalSweep
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} [NeZero x.p]
    {source : ℕ → ℤ} {fr w : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n)
    (hw : 0 < w) (hWord : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (plan : PhysicalFullFoldRunPlan (physicalHighSweepMiddleBits x hp) (physicalHighSweepExtensionBits (physicalHighSweepMiddleBits x hp)) Region)
    (position : (Fin ((physicalHighSweepMiddleBits x hp)+physicalHighSweepExtensionBits (physicalHighSweepMiddleBits x hp)) ⊕
      Fin ((physicalHighSweepMiddleBits x hp)+physicalHighSweepExtensionBits (physicalHighSweepMiddleBits x hp))) ≃ I)
    (hi t : ℕ) (code : List EndStatement.Instr) (pos budget : ℕ → ℕ) (preserved : Set ℤ)
    (value : ℕ → ℤ → ℤ) (Ready : ℕ → (ℤ → BitVec w) → Prop)
    (initial : ℤ → BitVec w) (hInitial : Ready 0 initial) :
    let M := physicalHighSweepMiddleBits x hp
    let k := physicalHighSweepExtensionBits M
    let runs := 2*(M+k)+1
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let addr (q : Fin x.len) (r : Fin runs) : ℤ := (hi+q.val*runs+r.val : ℕ)
    let observe (q : Fin x.len) (r : Fin runs) (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn
        plan position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) q r,
      value (finProdFinEquiv p).val (addr q r) = observe q r p) →
    (∀ q r, initial (addr q r) = 0) →
    (∀ (b : ℕ) (hb : b < pairs) (tail : ℕ) (mem : ℤ → BitVec w), Ready b mem →
      (∀ (q : Fin x.len) (r : Fin runs), mem ((hi+(finProdFinEquiv (q,r)).val : ℕ) : ℤ) =
        BitVec.ofInt w (∑ p ∈ selectorHighShiftPrefix
          (left := plan.shiftsL.length) (right := plan.shiftsR.length) (Nat.le_of_lt hb), observe q r p)) →
      ∃ (next : ℤ → BitVec w) (slack : ℕ), slack ≤ budget b ∧ Ready (b+1) next ∧
        (∀ z ∈ preserved, next z = mem z) ∧
        EndStatement.exec code (tail+budget b) (pos b) mem =
          EndStatement.exec code (tail+slack) (pos (b+1)) next ∧
        ∀ (q : Fin x.len) (r : Fin runs), next (addr q r) =
          BitVec.ofInt w (∑ p ∈ insert (finProdFinEquiv.symm (⟨b,hb⟩ : Fin pairs))
            (selectorHighShiftPrefix (Nat.le_of_lt hb)), observe q r p)) →
    ∃ next slack, slack ≤ (∑ b ∈ Finset.range pairs, budget b) ∧ Ready pairs next ∧
      (∀ z ∈ preserved, next z = initial z) ∧
      EndStatement.exec code (t+∑ b ∈ Finset.range pairs, budget b) (pos 0) initial =
        EndStatement.exec code (t+slack) (pos pairs) next ∧
      ∀ q r, (next (addr q r)).toInt =
        (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j,
          highRunNumerator ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
            ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) (selectorLowFullFoldCutoff M) := by
  intro M k runs good Γ hMiddle hLeft hRight hCoverL hCoverR pairs addr observe hValue hZero hStep
  obtain ⟨next,slack,hSlack,hFinal,hKeep,hExec,hSlab⟩ :=
    selectorHighShiftOrdinal_exec (hi := hi) code pos budget preserved observe value Ready initial hInitial t
      hValue hZero hStep
  refine ⟨next,slack,hSlack,hFinal,hKeep,hExec,?_⟩
  intro q r
  exact oracleLightPhysicalHighSlab_decodeCell hp hn hPre hSmall hw hWord q
    ((r.val : ℤ)-((M+k : ℕ) : ℤ)) (next (addr q r)) plan position hMiddle hLeft hRight hCoverL hCoverR
    (hSlab q r)

/-- Compose packed shifts stated with their exact incoming and outgoing
prefix sums, then decode the completed high slab as signed integers. -/
theorem oracleLightPhysicalHighSlab_prefixSweep
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {fr w : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n)
    (hw : 0 < w) (hWord : (2*x.n : ℤ)^132 < (2 : ℤ)^(w-1))
    (hi : ℕ) (code : List EndStatement.Instr) (pos budget : ℕ → ℕ)
    (value : ℕ → ℤ → ℤ) (Ready : ℕ → (ℤ → BitVec w) → Prop)
    (initial : ℤ → BitVec w) (hInitial : Ready 0 initial) (t : ℕ) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let addr (q : Fin x.len) (r : Fin runs) := hi+q.val*runs+r.val
    let high (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin runs) :=
      highRunNumerator ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) (selectorLowFullFoldCutoff M)
    let Prefix (b : ℕ) (mem : ℤ → BitVec w) :=
      ∀ q r, mem (addr q r) = BitVec.ofInt w (∑ j ∈ Finset.range b, value j (addr q r))
    (∀ b < pairs, ∀ tail mem, Ready b mem → Prefix b mem →
      ∃ next slack, slack ≤ budget b ∧ Ready (b+1) next ∧
        EndStatement.exec code (tail+budget b) (pos b) mem =
          EndStatement.exec code (tail+slack) (pos (b+1)) next ∧ Prefix (b+1) next) →
    (∀ q r, initial (addr q r) = 0) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) q r,
      value (finProdFinEquiv p).val (addr q r) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position
          p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) →
    ∃ next slack, slack ≤ (∑ b ∈ Finset.range pairs, budget b) ∧ Ready pairs next ∧
      EndStatement.exec code (t+∑ b ∈ Finset.range pairs, budget b) (pos 0) initial =
        EndStatement.exec code (t+slack) (pos pairs) next ∧
      ∀ q r, (next (addr q r)).toInt =
        (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high q i j r := by
  intro M k runs good Γ plan position hMiddle hLeft hRight hCoverL hCoverR pairs addr high
    Prefix hStep hZero hValue
  let tracked : Set ℤ := Set.range (fun p : Fin x.len × Fin runs => (addr p.1 p.2 : ℤ))
  let ReadyPrefix b mem := Ready b mem ∧ Prefix b mem
  have hReady : ReadyPrefix 0 initial := ⟨hInitial, by
    intro q r
    simpa using hZero q r⟩
  obtain ⟨next,slack,hSlack,hFinal,hRun,hCells⟩ :=
    oracleLightPhysicalHighSlab_sweep hp hn hPre hSmall hw hWord hi code pos budget tracked
      value ReadyPrefix initial hReady t plan position hMiddle hLeft hRight hCoverL hCoverR
      (by
        intro b hb tail mem hIn
        obtain ⟨next,slack,hSlack,hNext,hExec,hPrefix⟩ := hStep b hb tail mem hIn.1 hIn.2
        refine ⟨next,slack,hSlack,⟨hNext,hPrefix⟩,hExec,?_⟩
        rintro z ⟨⟨q,r⟩,rfl⟩
        change next (addr q r) = mem (addr q r) + BitVec.ofInt w (value b (addr q r))
        rw [hPrefix q r,hIn.2 q r,Finset.sum_range_succ,BitVec.ofInt_add])
      hZero (fun q r => ⟨(q,r),rfl⟩) hValue
  exact ⟨next,slack,hSlack,hFinal.1,hRun,hCells⟩

/-- Specialize the native sweep to the physical request/run slab.
A linked single-pair pass supplies the dictionary numerator for its ordinal. -/
theorem oracleLightPhysicalHighSlab_nativeSweep_initialized
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {Region : Type*}
    {lim : Limits} {P : Program} {d t pZero pSweep pFill pPass ctx hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {body : Stmt}
    (hp : 0 < x.p) (hn : 0 < x.n)
    (keep : ℕ → Prop) (Ready : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (value : ℕ → ℕ → ℤ)
    (hZero : P[pZero]? = some (selectorHighSignedRunZeroBody pFill))
    (hSweep : P[pSweep]? = some (oracleLightHighNativeShiftSweepBody pPass))
    (hFill : P[pFill]? = some fillBody) (hPass : P[pPass]? = some body)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
    let pairs := plan.shiftsL.length*plan.shiftsR.length
    let width := x.len*runs
    hi+width ≤ lim.space →
    (∀ z, keep z → Outside hi width z) →
    (∀ mem live, r ⊆ live → (∀ z, Outside hi width z → mem z = μ z) →
      OracleWalshInitializedRange live hi width → Ready 0 mem live) →
    Exec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
      ⟨frame [ctx,pairs,hi,x.len,runs],μ⟩ out t →
    (∀ b < pairs, ∀ (mem : ℕ → ℤ) after work live,
      Ready b mem live → OracleWalshInitializedRange live hi width →
      Exec lim P (d+2) body ⟨frame [ctx,b,hi],mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) body
        ⟨frame [ctx,b,hi],mem⟩ after work live ready ∧ Ready (b+1) after.mem ready ∧
        (∀ z < width, after.mem (hi+z) = mem (hi+z)+value b z) ∧
        (∀ z, keep z → after.mem z = mem z)) →
    (∀ (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) (q : Fin x.len) (r : Fin runs),
      value (finProdFinEquiv p).val (q.val*runs+r.val) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position
          p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) →
    ∃ ready, OracleNativeInitializedExec lim P d (oracleLightHighNativeSlabBody pZero pSweep)
      ⟨frame [ctx,pairs,hi,x.len,runs],μ⟩ out t r ready ∧
      Ready pairs out.mem ready ∧ OracleWalshInitializedRange ready hi width ∧
      (∀ (q : Fin x.len) (r : Fin runs), out.mem (hi+q.val*runs+r.val) =
        (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, highRunNumerator
          ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
            ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) (selectorLowFullFoldCutoff M)) ∧
      (∀ z, keep z → out.mem z = μ z) := by
  intro M k runs plan position pairs width hFit hKeep hFirst hRun hStep hDelta
  obtain ⟨ready,hTrace,hFinal,hSlab,hValues,hKeep⟩ :=
    oracleLightHighNativeSlab_initialized value keep Ready hZero hSweep hFill hPass hSpace hFit
      hDepth hKeep hFirst hRun hStep
  refine ⟨ready,hTrace,hFinal,hSlab,?_,hKeep⟩
  intro q r
  let offset := q.val*runs+r.val
  have hOffset : offset < width := calc
    offset < q.val*runs+runs := Nat.add_lt_add_left r.isLt _
    _ = (q.val+1)*runs := by rw [Nat.succ_mul]
    _ ≤ width := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
  rw [Nat.add_assoc]
  change out.mem (hi+offset) = _
  rw [hValues offset hOffset]
  let high (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) :=
    highRunNumerator ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
      ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true) (selectorLowFullFoldCutoff M)
  have hSum : (∑ b ∈ Finset.range pairs, value b offset) =
      (Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, high i j := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ p : Fin plan.shiftsL.length × Fin plan.shiftsR.length,
          (Nat.lcmUpto (2*M) : ℤ)*high p.1 p.2 :=
        (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ((hDelta p q r).trans
          ((oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator_eq source hn plan
            position p.1 p.2 ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true true)).symm)).symm
      _ = _ := by rw [← Finset.mul_sum,Fintype.sum_prod_type]
  exact hSum

end APSPResearch

end

-- ported by pkg/scripts/port.py

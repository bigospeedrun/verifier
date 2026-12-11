import Submission.M32
import Submission.M39
import Submission.M4
import Submission.M45
import Submission.M63
import Submission.M64
import Submission.M66
import Submission.M68
import Submission.M69
import Submission.M70
import Submission.M71

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleWalshScheduledNormalize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- The arithmetic effect of the scheduled tile batches on caller cells. -/
def WalshScheduleEffect {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ)
    (tracked : Set ℤ) (before after : ℤ → BitVec w) : Prop :=
  ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
    (∑ j ∈ Finset.range total, (jobs j).contribution z)

/-- Bound the decoded caller heap using a word bound on each tracked
accumulator sum. Compiler scratch above the Light space limit does not
enter this estimate. -/
theorem walshScheduleAddressableWord
    {w : ℕ} {sizes : Sizes w} {state : State} {q : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (tracked : Set ℤ)
    {before next : ℤ → BitVec w} (hFrame : Framed sizes state q before)
    (hRestore : ∀ i : ℕ, i < 81 → next i = before i)
    (hEffect : WalshScheduleEffect jobs total tracked before next)
    (hTracked : ∀ i : ℕ, 81 ≤ i → i < sizes.lim.space → (i : ℤ) ∈ tracked)
    (hSmall : ∀ i : ℕ, i < 81 → i < sizes.lim.space → |state.mem i| ≤ sizes.lim.word)
    (hBound : ∀ i : ℕ, 81 ≤ i → i < sizes.lim.space →
      |state.mem i + ∑ j ∈ Finset.range total, (jobs j).contribution (i : ℤ)| ≤ sizes.lim.word) :
    ∀ i < sizes.lim.space, |(next (i : ℤ)).toInt| ≤ sizes.lim.word := by
  intro i hFit
  by_cases hLow : i < 81
  · rw [hRestore i hLow, oracleBoundedRawHeap_initial hFrame hFit (hSmall i hLow hFit)]
    exact hSmall i hLow hFit
  · have hHigh : 81 ≤ i := Nat.le_of_not_gt hLow
    rw [hEffect i (hTracked i hHigh hFit),hFrame.rel.mem i hFit]
    change |(BitVec.ofInt w (state.mem i) + BitVec.ofInt w
      (∑ j ∈ Finset.range total, (jobs j).contribution (i : ℤ))).toInt| ≤ sizes.lim.word
    rw [← BitVec.ofInt_add]
    exact (congrArg abs (ThreeSumApsp.WordRam.toInt_wd
      (sizes.fits.inRange (hBound i hHigh hFit)))).le.trans (hBound i hHigh hFit)

/-- Execute the protected selector schedule and then the compiled
redistributed normalizer in one word-RAM execution. The tile products
enter the arithmetic assumptions solely through their tracked effects. -/
theorem walshScheduledNormalize_compiled
    {w : ℕ} (S : Setting w) {x : OracleInst}
    {q d entry pPrepare pFactorial pLow pBits pPow pNorm pQuot fr lo hi powers H scale : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total t : ℕ)
    (tracked : Set ℤ) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (μ₀ : ℕ → ℤ) (ptr baseCell countCell : ℤ)
    (layout : SelectorTileScheduledLayout jobs base total (tracked ∪ Set.Ico ptr (ptr+81)))
    (hFrame : Framed S.toSizes ⟨frame [fr,lo,hi,x.len,scale,powers,x.s,H],μ₀⟩ q m)
    (hw : 0 < w) (hPtrLow : 81 ≤ ptr) (hPtrEnd : ptr+81 < (2 : ℤ)^(w-1))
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
        ptr+81 ≤ (jobs j).scatter.base+(jobs j).request i)
    (hPrefixTracked : ∀ i : ℕ, 81 ≤ i → i < fr → (i : ℤ) ∈ tracked)
    (hPrefixTarget : ∀ i : ℕ, 81 ≤ i → i < fr → ∀ j < total, ∀ a < (jobs j).b.count,
      (i : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hOriginalWord : ∀ i < fr, |μ₀ i| ≤ S.lim.word)
    (hAddrWord : ∀ next, (∀ i : ℕ, i < 81 → next i = m i) →
      WalshScheduleEffect jobs total tracked m next →
      ∀ i < S.lim.space, |(next (i : ℤ)).toInt| ≤ S.lim.word)
    (hArithmetic : ∀ next, WalshScheduleEffect jobs total tracked m next →
      ∀ i < x.len,
        (H.factorial : ℤ)*(next (lo+i : ℕ)).toInt + (next (hi+i : ℕ)).toInt =
          ((scale : ℤ)*H.factorial) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hProduct : ∀ next, WalshScheduleEffect jobs total tracked m next →
      ∀ i < x.len, |(H.factorial : ℤ)*(next (lo+i : ℕ)).toInt| ≤ S.lim.word)
    (he : S.P[entry]? = some (walshNormalizeRedistributedBody pFactorial pLow pPrepare))
    (hfEntry : S.P[pFactorial]? = some walshFactorialScaleBody)
    (hLowEntry : S.P[pLow]? = some walshScaleLowBody)
    (hH : (H : ℤ) ≤ S.lim.word)
    (hPrepare : S.P[pPrepare]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : S.P[pBits]? = some blockBitsBody)
    (hpowEntry : S.P[pPow]? = some powTableBody)
    (hnormEntry : S.P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : S.P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < S.lim.depth) (hscale : 0 < scale)
    (hLowHigh : Apart lo x.len hi x.len) (hLowFr : fr ≤ lo)
    (hdst : fr+x.len ≤ S.lim.space) (hlo : lo+x.len ≤ S.lim.space) (hhi : hi+x.len ≤ S.lim.space)
    (hpows : powers+Nat.size x.s ≤ S.lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len) (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (S.lim.space : ℤ) ≤ S.lim.word) (hblock : 0 < x.s)
    (hmax : ((scale : ℤ)*H.factorial)*(2 : ℤ)^Nat.size x.s ≤ S.lim.word)
    (hCode : S.code = before ++ oracleProtectHeap oracleBorrowedCells
      (fun e => selectorTileScheduledDispatch e baseCell countCell) before.length ++ after)
    (hNormCode : ThreeSumApsp.WordRam.CodeAt S.code (before.length+163+1083+163)
      (compileStmt S.toCodeLayout (walshNormalizeRedistributedBody pFactorial pLow pPrepare)
        (before.length+163+1083+163)))
    (hBelow : before.length+163+1083+163 +
      (walshNormalizeRedistributedBody pFactorial pLow pPrepare).size S.F ≤ S.disp)
    (hWidth : (walshNormalizeRedistributedBody pFactorial pLow pPrepare).width ≤ S.F)
    (hRoom : q+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q)
    (hLoc : ∀ i, |frame [fr,lo,hi,x.len,scale,powers,x.s,H] i| ≤ S.lim.word) :
    let T := walshNormalizeRedistributedTime x.len x.s H
    let fuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (last : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*T ∧
      foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem ∧
      Framed S.toSizes out q last ∧
      EndStatement.exec S.code ((t+stepsPerStep S.disp*T)+(163+fuel+163)) before.length m =
        EndStatement.exec S.code (t+slack) (before.length+163+1083+163+
          (walshNormalizeRedistributedBody pFactorial pLow pPrepare).size S.F) last := by
  dsimp only
  let T := walshNormalizeRedistributedTime x.len x.s H
  obtain ⟨next,hExec,hNext,hEffect,hRestore⟩ :=
    oracleProtectedSelectorSchedule_continue jobs base total (t+stepsPerStep S.disp*T)
      tracked before after m ptr baseCell countCell layout hFrame hw hPtrLow hPtrEnd hPtr hZero hOne
      hBaseCell hCountCell hb hc hBaseApart hCountApart prepared hReadApart hTrackedApart hBackupTargets
  let μ := oracleBoundedRawHeap S.lim next
  have hKept : Kept μ₀ μ fr := by
    intro i hi'
    have hAddr : i < S.lim.space := by omega
    change oracleBoundedRawHeap S.lim next i = μ₀ i
    rw [oracleBoundedRawHeap_read hAddr]
    have hSame : next (i : ℤ) = m (i : ℤ) := by
      by_cases hLow : i < 81
      · exact hRestore i hLow
      · have hSum : (∑ j ∈ Finset.range total, (jobs j).contribution (i : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          exact (jobs j).contribution_eq_zero i (hPrefixTarget i (by omega) hi' j (Finset.mem_range.mp hj))
        rw [hEffect i (hPrefixTracked i (by omega) hi'), hSum]
        simp
    rw [hSame]
    exact oracleBoundedRawHeap_initial hFrame hAddr (hOriginalWord i hi')
  have hScaled (i : ℕ) (h : i < x.len) :
      (H.factorial : ℤ)*μ (lo+i) + μ (hi+i) =
        ((scale : ℤ)*H.factorial)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
    simp only [μ,oracleBoundedRawHeap_read (by omega : lo+i < S.lim.space),
      oracleBoundedRawHeap_read (by omega : hi+i < S.lim.space)]
    exact hArithmetic next hEffect i h
  have hProd (i : ℕ) (h : i < x.len) : |(H.factorial : ℤ)*μ (lo+i)| ≤ S.lim.word := by
    simpa only [μ,oracleBoundedRawHeap_read (by omega : lo+i < S.lim.space)] using hProduct next hEffect i h
  obtain ⟨stmt,hStmt,hEnds⟩ := walshNormalizeRedistributed_meets (μ := μ) he hfEntry hLowEntry hH
    hPrepare hbitsEntry hpowEntry hnormEntry hquotEntry hdepth hscale hScaled hProd hLowHigh hLowFr
    hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hKept
  rw [he] at hStmt
  cases hStmt
  have hStart := oracleBoundedRawHeap_start S (depth := d) hNext hNormCode hBelow hWidth hRoom hLoc
    (hAddrWord next hRestore hEffect)
  exact oracleCompiledContinuation_reserved S
    (by simpa only [hCode,Nat.add_assoc,T] using hExec) hStart hEnds

end APSPResearch

end

/-! ### merged from `OracleWalshAccumulatorBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2

private theorem alignedHalfWordWeight_abs_le {m k : ℕ} (normal signs : Fin k → Bool)
    (a : AlignedRawHalf m k) : |alignedHalfWordWeight normal signs a| ≤ (2 : ℤ)^(m+m+k) := by
  have hrare : (Finset.univ.filter fun i : Fin m => a.1 (.inl i) = 3).card ≤ m := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => a.1 (.inl i) = 3)
  have hinner : ∀ a : Fin 4, ∀ b : Fin 3, |alignedInnerCoefficient a b| ≤ 2 := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have houter : ∀ a b : Bool, ∀ i : Fin 4, ∀ j : Fin 3, |alignedOuterCoefficient (a,b) i j| ≤ 2 := by
    intro a b i j
    cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> decide
  unfold alignedHalfWordWeight
  simp only [abs_mul, Finset.abs_prod, abs_of_nonneg (show (0 : ℤ) ≤ 2^_ by positivity)]
  rw [pow_add, pow_add]
  gcongr
  · decide
  · simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun i _ => hinner (a.1 (.inl i)) (a.2 (.inl i)))
  · simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun i _ => houter (normal i) (signs i) (a.1 (.inr i)) (a.2 (.inr i)))

private theorem walshCharacter_abs {k : ℕ} (a b : Fin k → Bool) : |(binaryWalsh a b : ℤ)| = 1 := by
  unfold binaryWalsh
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem walshSignedOperand_abs_le {k : ℕ} (v : (Fin k → Bool) → ℤ)
    (hv : ∀ x, |v x| ≤ 1) (freq : Fin k → Bool) :
    |∑ b, binaryWalsh b freq * v b| ≤ (2 : ℤ)^k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b : Fin k → Bool, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro b _
      simpa only [abs_mul,walshCharacter_abs,one_mul] using hv b
    _ = _ := by simp

/-- A signed raw pair is bounded uniformly over the coordinate maps.
Both input operands are indicator arrays in a full-fold trial. -/
theorem FullFoldWalshRequest.contribution_abs_le {m k : ℕ} (q : FullFoldWalshRequest m k)
    (hL : ∀ a b, |q.left a b| ≤ 1) (hR : ∀ a b, |q.right a b| ≤ 1)
    (p : AlignedRawHalf m k × AlignedRawHalf m k) :
    |q.contribution p| ≤ (2 : ℤ)^(4*(m+k)) := by
  unfold FullFoldWalshRequest.contribution alignedRawPairTerm
  dsimp only
  split
  · simp only [Int.cast_id,abs_mul]
    rw [show 4*(m+k) = (m+m+k)+(m+m+k)+(k+k) by omega, pow_add, pow_add, pow_add _ k k]
    gcongr
    · exact alignedHalfWordWeight_abs_le _ _ _
    · exact alignedHalfWordWeight_abs_le _ _ _
    · exact walshSignedOperand_abs_le _ (hL _) _
    · exact walshSignedOperand_abs_le _ (hR _) _
  · simp

/-- A partial read over leaves is bounded by the number of raw pairs,
charging each pair at most once. The high sum has the same bound by the
verified saved-box identity. -/
theorem FullFoldWalshRequest.low_high_abs_le {m k : ℕ} (q : FullFoldWalshRequest m k)
    (threshold : ℕ) (hL : ∀ a b, |q.left a b| ≤ 1) (hR : ∀ a b, |q.right a b| ≤ 1) :
    |q.low threshold| ≤ (2 : ℤ)^(12*(m+k)) ∧ |q.high threshold| ≤ (2 : ℤ)^(12*(m+k)) := by
  classical
  have hPartial (pick : FoldLeaf k → Prop) [DecidablePred pick] :
      |∑ leaf ∈ Finset.univ.filter pick, q.leafValue leaf| ≤ (2 : ℤ)^(12*(m+k)) := by
    have hSplit :
        (∑ leaf ∈ Finset.univ.filter pick, q.leafValue leaf) =
          ∑ p, if pick (q.leaf p) then q.contribution p else 0 := by
      rw [Finset.sum_filter]
      trans ∑ leaf, ∑ p ∈ Finset.univ.filter (fun p => q.leaf p = leaf),
        if pick (q.leaf p) then q.contribution p else 0
      · apply Finset.sum_congr rfl
        intro leaf _
        by_cases h : pick leaf
        · rw [if_pos h]
          unfold FullFoldWalshRequest.leafValue
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2,if_pos h]
        · rw [if_neg h]
          symm
          apply Finset.sum_eq_zero
          intro p hp
          rw [(Finset.mem_filter.mp hp).2,if_neg h]
      · exact Finset.sum_fiberwise Finset.univ q.leaf _
    rw [hSplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p : AlignedRawHalf m k × AlignedRawHalf m k, (2 : ℤ)^(4*(m+k)) := by
        apply Finset.sum_le_sum
        intro p _
        split
        · exact q.contribution_abs_le hL hR p
        · simp
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,
          Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        have h3 : (3 : ℤ)^(m+k) ≤ 4^(m+k) := pow_le_pow_left₀ (by decide) (by decide) _
        calc
          _ ≤ (4^(m+k)*4^(m+k))*(4^(m+k)*4^(m+k))*(2 : ℤ)^(4*(m+k)) := by gcongr
          _ = _ := by
            rw [show (4 : ℤ) = 2^2 by decide]
            simp only [← pow_mul,← pow_add]
            congr 1
            omega
  refine ⟨hPartial _,?_⟩
  rw [FullFoldWalshRequest.high,alignedHighSavedSum_correct]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun leaf => threshold ≤ (ordinaryLeafSites leaf).card))
    (by simp) q.leafValue]
  exact hPartial _

/-- The native packed indicator arrays supply the unit operand bounds
without restrictions on weight magnitudes. -/
theorem oraclePackedOperands_abs_le {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (mem : ℕ → ℤ)
    (a : FoldMiddle layout.middleBits) (b : Fin layout.outerBits → Bool) :
    |layout.left mem a b| ≤ 1 ∧ |layout.right mem a b| ≤ 1 := by
  constructor
  · unfold OraclePackedLayout.left fullFoldWalshLeftOperand
    split
    · split <;> decide
    · decide
  · unfold OraclePackedLayout.right fullFoldWalshRightOperand
    split
    · split <;> decide
    · decide

/-- The exact signed low value and both factorial-scaled values fit the
same computed magnitude ceiling. -/
theorem FullFoldWalshRequest.redistributed_abs_le {m k : ℕ}
    (q : FullFoldWalshRequest m k) (threshold H : ℕ)
    (hL : ∀ a b, |q.left a b| ≤ 1) (hR : ∀ a b, |q.right a b| ≤ 1) :
    let bound := (2 : ℤ)^(12*(m+k)+H*Nat.size H)
    |q.low threshold| ≤ bound ∧
      |(H.factorial : ℤ)*q.low threshold| ≤ bound ∧
      |(H.factorial : ℤ)*q.high threshold| ≤ bound := by
  intro bound
  obtain ⟨hLow,hHigh⟩ := q.low_high_abs_le threshold hL hR
  have hFactorNat : H.factorial ≤ 2^(H*Nat.size H) := calc
    _ ≤ H^H := Nat.factorial_le_pow H
    _ ≤ (2^Nat.size H)^H := Nat.pow_le_pow_left (Nat.lt_size_self H).le H
    _ = _ := by rw [← pow_mul,Nat.mul_comm]
  have hFactor : (H.factorial : ℤ) ≤ 2^(H*Nat.size H) := by exact_mod_cast hFactorNat
  have hMul (z : ℤ) (hz : |z| ≤ (2 : ℤ)^(12*(m+k))) :
      |(H.factorial : ℤ)*z| ≤ bound := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ H.factorial)]
    unfold bound
    rw [pow_add,mul_comm]
    exact mul_le_mul hz hFactor (by positivity) (by positivity)
  refine ⟨hLow.trans (pow_le_pow_right₀ (by decide) (by omega)), hMul _ hLow, hMul _ hHigh⟩

/-- Choose the same signed word width for the decoded low and high
arrays and for the in-place factorial product. -/
theorem walshUnitRedistributedAccumulatorFits {x : OracleInst} {index H w : ℕ}
    (hp : 0 < x.p) [NeZero x.p] (hn : 0 < x.n) (hs : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (hH : H ≤ 6*(Nat.log 2 x.n+1))
    (hw : let L := Nat.log 2 x.n+1; 72*L+6*L*Nat.size (6*L) < w-1)
    (mem : ℕ → ℤ) (threshold : ℕ)
    (q : FullFoldWalshRequest (oracleUnitPackedLayout x index hp).middleBits
      (oracleUnitPackedLayout x index hp).outerBits)
    (hLeft : q.left = (oracleUnitPackedLayout x index hp).left mem)
    (hRight : q.right = (oracleUnitPackedLayout x index hp).right mem) :
    |q.low threshold| < (2 : ℤ)^(w-1) ∧
      |(H.factorial : ℤ)*q.low threshold| < (2 : ℤ)^(w-1) ∧
      |(H.factorial : ℤ)*q.high threshold| < (2 : ℤ)^(w-1) := by
  let layout := oracleUnitPackedLayout x index hp
  let L := Nat.log 2 x.n+1
  obtain ⟨hM,hK⟩ := walshUnitLocatorDim_le (index := index) hp hn hs hpn
  obtain ⟨hLow,hProduct,hHigh⟩ := q.redistributed_abs_le threshold H
    (fun a b => by rw [hLeft]; exact (oraclePackedOperands_abs_le layout mem a b).1)
    (fun a b => by rw [hRight]; exact (oraclePackedOperands_abs_le layout mem a b).2)
  have hFact : H*Nat.size H ≤ 6*L*Nat.size (6*L) :=
    Nat.mul_le_mul hH (Nat.size_le_size hH)
  have hExp : 12*(layout.middleBits+layout.outerBits)+H*Nat.size H < w-1 := by
    change layout.middleBits ≤ 3*L at hM
    change layout.outerBits ≤ 3*L at hK
    change 72*L+6*L*Nat.size (6*L) < w-1 at hw
    omega
  have hWord : (2 : ℤ)^(12*(layout.middleBits+layout.outerBits)+H*Nat.size H) < 2^(w-1) :=
    pow_lt_pow_right₀ (by decide) hExp
  exact ⟨hLow.trans_lt hWord,hProduct.trans_lt hWord,hHigh.trans_lt hWord⟩

/-- A single word bound covers the factorial argument and the scaled
denominator used by the quotient routine. -/
theorem walshRedistributedDenominator_fits {m k H s : ℕ} {limit : ℤ}
    (hFit : (2 : ℤ)^(2*(m+k)+H*Nat.size H+Nat.size s) ≤ limit) :
    (H : ℤ) ≤ limit ∧
      ((4^(m+k) : ℕ) : ℤ)*H.factorial*(2 : ℤ)^Nat.size s ≤ limit := by
  refine ⟨?_,?_⟩
  · by_cases h : H = 0
    · subst H
      exact (by positivity : (0 : ℤ) ≤ 2^(2*(m+k)+0*Nat.size 0+Nat.size s)).trans hFit
    · have he : Nat.size H ≤ 2*(m+k)+H*Nat.size H+Nat.size s :=
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans (by omega)
      exact (by exact_mod_cast (Nat.lt_size_self H).le : (H : ℤ) ≤ 2^Nat.size H).trans
        ((pow_le_pow_right₀ (by decide) he).trans hFit)
  · have hScale : ((4^(m+k) : ℕ) : ℤ)*H.factorial*(2 : ℤ)^Nat.size s ≤
        (2 : ℤ)^(2*(m+k)+H*Nat.size H+Nat.size s) := by
      exact_mod_cast walshRedistributionScale_wordBound H (m+k) (Nat.size s)
    exact hScale.trans hFit

/-- The accumulator's word-width envelope also covers the quotient
routine's scaled denominator at the canonical packing dimensions. -/
theorem walshUnitRedistributedNormalize_fits {x : OracleInst} {index H : ℕ} {limit : ℤ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (hH : H ≤ 6*(Nat.log 2 x.n+1))
    (hFit : let L := Nat.log 2 x.n+1; (2 : ℤ)^(72*L+6*L*Nat.size (6*L)) ≤ limit) :
    let layout := oracleUnitPackedLayout x index hp
    (H : ℤ) ≤ limit ∧
      ((4^(layout.middleBits+layout.outerBits) : ℕ) : ℤ)*H.factorial*(2 : ℤ)^Nat.size x.s ≤ limit := by
  intro layout
  let L := Nat.log 2 x.n+1
  obtain ⟨hM,hK⟩ := walshUnitLocatorDim_le (index := index) hp hn hs hpn
  change layout.middleBits ≤ 3*L at hM
  change layout.outerBits ≤ 3*L at hK
  have hSize : Nat.size x.s ≤ L := (Nat.size_le_size hs).trans
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hFact : H*Nat.size H ≤ 6*L*Nat.size (6*L) :=
    Nat.mul_le_mul hH (Nat.size_le_size hH)
  have he : 2*(layout.middleBits+layout.outerBits)+H*Nat.size H+Nat.size x.s ≤
      72*L+6*L*Nat.size (6*L) := by omega
  exact walshRedistributedDenominator_fits ((pow_le_pow_right₀ (by decide) he).trans hFit)

/-- Supply the two arithmetic continuations required by the compiled
scheduler from the exact routed scatter sum and the input indicators. -/
theorem walshScheduledAccumulator_arithmetic {w : ℕ} {x : OracleInst} [NeZero x.p]
    {m k lo hi total threshold : ℕ} (hw : 0 < w) (H : ℕ)
    (jobs : ℕ → SelectorTileScheduledJob w) (before : ℤ → BitVec w) (tracked : Set ℤ)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (side : ℕ) (hside : 0 < side) (harea : x.p ≤ side*side)
    (hRep : ∀ i (h : i < x.len), (req i h).Represents x i side)
    (hTrack : ∀ i < x.len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i (h : i < x.len), before (lo+i : ℕ) = BitVec.ofInt w ((req i h).low threshold))
    (hHighZero : ∀ i < x.len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < x.len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i (h : i < x.len), (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) =
      (H.factorial : ℤ)*((req i h).high threshold))
    (hL : ∀ i (h : i < x.len) a b, |(req i h).left a b| ≤ 1)
    (hR : ∀ i (h : i < x.len) a b, |(req i h).right a b| ≤ 1)
    (limit : ℤ)
    (hFit : (2 : ℤ)^(12*(m+k)+H*Nat.size H) ≤ limit)
    (hWord : 12*(m+k)+H*Nat.size H < w-1) :
    (∀ next, WalshScheduleEffect jobs total tracked before next →
      ∀ i < x.len, (H.factorial : ℤ)*(next (lo+i : ℕ)).toInt + (next (hi+i : ℕ)).toInt =
        ((H.factorial : ℤ)*4^(m+k))*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ)) ∧
    (∀ next, WalshScheduleEffect jobs total tracked before next →
      ∀ i < x.len, |(H.factorial : ℤ)*(next (lo+i : ℕ)).toInt| ≤ limit) := by
  have hBounds i (h : i < x.len) :=
    (req i h).redistributed_abs_le threshold H (hL i h) (hR i h)
  have hSigned : (2 : ℤ)^(12*(m+k)+H*Nat.size H) < 2^(w-1) :=
    pow_lt_pow_right₀ (by decide) hWord
  have hDecoded next hEffect := selectorTileHigh_redistributedCounts hw H.factorial jobs before next
    tracked req side hside harea hRep hTrack hLow hHighZero hNoLowScatter hHigh
    (fun i h => ⟨(hBounds i h).1.trans_lt hSigned,(hBounds i h).2.2.trans_lt hSigned⟩) hEffect
  refine ⟨fun next hEffect i h => (hDecoded next hEffect i h).2,?_⟩
  intro next hEffect i hi'
  rw [(hDecoded next hEffect i hi').1]
  exact (hBounds i hi').2.1.trans hFit

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepLoaded` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

theorem walshDenseSweepNativeCount_eq {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (blocks bands : ℕ) :
    2*(blocks*(bands*((2^M*2^M)*(good.card*2^k)))) =
      Fintype.card (WalshPhysicalSweepVector good blocks bands) := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (walshDenseSweepNativeCoordinates good blocks bands)).symm

/-- Execute the native sweep and return the precise per-band table invariant
needed by the read path. The job contract is indexed by physical coordinates. -/
theorem walshDenseSweepLoaded_meets {lim : Limits} {P : Program}
    {M k d entry pJob base blocks bands ctx fr tick : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k))
    (table : Bool → Fin blocks → Fin bands → WalshBandTransform ℤ M k)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr ≤ lim.space) (hCtx : ctx ≤ fr) :
    let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
    let rank := walshDenseSweepNativeCoordinates good blocks bands
    base+count*2^k ≤ fr →
    (∀ z < fr, ¬ Outside base (count*2^k) z → keep z) →
    (∀ (v : WalshPhysicalSweepVector good blocks bands) (mem : ℕ → ℤ),
      (∀ z < fr, Outside base (count*2^k) z → keep z → mem z = μ z) →
      Meets lim P pJob (d+1) [ctx,(rank v).val,((base+(rank v).val*2^k : ℕ) : ℤ)] mem tick
        (fun _ out =>
          (∀ f : Fin k → Bool, out (base+(rank v).val*2^k+(walshWordIndex k f).val) =
            table v.1 v.2.1 v.2.2.1 v.2.2.2.1.val v.2.2.2.2.1 f v.2.2.2.2.2) ∧
          ∀ z < fr, Outside (base+(rank v).val*2^k) (2^k) z → keep z → out z = mem z)) →
    Meets lim P entry d [count,base,((2^k : ℕ) : ℤ),ctx] μ
      (walshDenseSweepTime count tick) (fun ret out =>
        ret = (count : ℤ) ∧
        (∀ (side : Bool) (block : Fin blocks) (band : Fin bands),
          WalshPhysicalBandTableLoaded out
            (walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k) (2^k)
              (finTwoEquiv.symm side).val block.val band.val) good (table side block band)) ∧
        ∀ z < fr, Outside base (count*2^k) z → keep z → out z = μ z) := by
  intro count rank hTable hKeep hJob
  let eval (v : WalshPhysicalSweepVector good blocks bands) (f : Fin k → Bool) : ℤ :=
    table v.1 v.2.1 v.2.2.1 v.2.2.2.1.val v.2.2.2.2.1 f v.2.2.2.2.2
  let value (i f : ℕ) : ℤ :=
    if hi : i < count then
      if hf : f < 2^k then eval (rank.symm ⟨i,hi⟩) ((walshWordIndex k).symm ⟨f,hf⟩)
      else 0
    else 0
  have hEval (v : WalshPhysicalSweepVector good blocks bands) (f : Fin k → Bool) :
      value (rank v).val (walshWordIndex k f).val = eval v f := by
    have hi : (rank v).val < count := (rank v).isLt
    have hf := (walshWordIndex k f).isLt
    simp only [value, dif_pos hi, dif_pos hf, Fin.eta, Equiv.symm_apply_apply]
  refine (walshDenseSweep_meets value keep he hDepth hSpace hFree hTable (by positivity) hCtx hKeep
    ?_).mono le_rfl ?_
  swap
  · intro ret out hPost
    refine ⟨hPost.1,?_,hPost.2.2⟩
    apply walshDenseSweep_loaded good base blocks bands out table
    intro v f
    exact (hPost.2.1 _ (rank v).isLt _ (walshWordIndex k f).isLt).trans (hEval v f)
  · intro i hi mem hFrame
    let v := rank.symm ⟨i,hi⟩
    have hIndex : (rank v).val = i := by simp [v]
    have hRun := hJob v mem hFrame
    simp only [hIndex] at hRun
    refine hRun.mono le_rfl ?_
    intro ret out hPost
    refine ⟨?_,hPost.2⟩
    intro f hf
    let w := (walshWordIndex k).symm ⟨f,hf⟩
    have hw : (walshWordIndex k w).val = f := by simp [w]
    have hAt := hPost.1 w
    rw [hw] at hAt
    have hVal := hEval v w
    rw [hIndex,hw] at hVal
    exact hAt.trans hVal.symm

/-- The physical table transforms each padded native band independently
in the local frequency dimension. -/
noncomputable def OraclePackedLayout.physicalWalshCoefficientTable {x : OracleInst} {index k : ℕ}
    [NeZero x.p] (layout : OraclePackedLayout x index) (right : Bool)
    (source : ℕ → ℤ) (good : Finset (WalshBandBlock layout.middleBits k)) (band : ℕ) :
    WalshBandTransform ℤ layout.middleBits k :=
  walshTransformBand (layout.physicalWalshBand right source good
    (selectorPhysicalSortedSuffixRank good) band)

theorem OraclePackedLayout.physicalWalshCoefficientTable_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool)
    (source : ℕ → ℤ) (good : Finset (WalshBandBlock layout.middleBits k)) (band : ℕ)
    (Q : WalshBandBlock layout.middleBits k) (normal freq : Fin k → Bool)
    (middle : FoldMiddle layout.middleBits) :
    |layout.physicalWalshCoefficientTable right source good band Q normal freq middle| ≤
      (2 : ℤ)^k := by
  apply walshSignedOperand_abs_le
  intro a
  rcases layout.physicalWalshBand_zero_or_one right source good
    (selectorPhysicalSortedSuffixRank good) band Q normal a middle with h | h <;> simp [h]

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepTrial` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Run metadata and power preparation, then launch the native dense sweep.
The vector count is computed using the live block count returned by setup. -/
def walshDenseSweepTrialBody (pSetup pPowers pSweep : ℕ) : Stmt :=
  .call pSetup ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23].map v) 25 ;;
  .call pPowers [v 0] 26 ;;
  .call pSweep [k 2 *' v 25 *' v 10 *' v 9 *' v 8,v 24,v 19,v 0] 0

def walshDenseSweepTrialTime (setup power sweep : ℕ) : ℕ :=
  setup+power+sweep+130

theorem walshDenseSweepTrial_meets {lim : Limits} {P : Program}
    {d entry pSetup pPowers pSweep context n s digitSide bc ac sideTable blockTable
      slices middleCap bands fr powers bits decodeDst p encPowers encBits tmp width k walshPowers
      bandWidth encDst base blocks setupTime powerTime sweepTime : ℕ} {μ : ℕ → ℤ}
    (ready : (ℕ → ℤ) → Prop) (powered : (ℕ → ℤ) → (ℕ → ℤ) → Prop)
    (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hDepth : d < lim.depth)
    (hArgs : ∀ a ∈ ([context,n,s,digitSide,bc,ac,sideTable,blockTable,slices,middleCap,bands,fr,
      powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,bandWidth,encDst,base] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hBlocks : 0 < blocks) (hBands : 0 < bands) (hMid : 0 < middleCap) (hSlices : 0 < slices)
    (hCount : ((2*blocks*bands*middleCap*slices : ℕ) : ℤ) ≤ lim.word)
    (hSetup : Meets lim P pSetup (d+1) [context,n,s,digitSide,bc,ac,sideTable,blockTable,
      slices,middleCap,bands,fr,powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,
      bandWidth,encDst] μ setupTime (fun ret out => ret = (blocks : ℤ) ∧ ready out))
    (hPower : ∀ mem, ready mem → Meets lim P pPowers (d+1) [context] mem powerTime
      (fun _ out => powered mem out))
    (hSweep : ∀ mem out, ready mem → powered mem out →
      Meets lim P pSweep (d+1) [((2*blocks*bands*middleCap*slices : ℕ) : ℤ),base,width,context]
        out sweepTime post) :
    Meets lim P entry d [context,n,s,digitSide,bc,ac,sideTable,blockTable,slices,middleCap,bands,fr,
      powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,bandWidth,encDst,base] μ
      (walshDenseSweepTrialTime setupTime powerTime sweepTime) post := by
  have hA (a : ℕ) (ha : a ∈
      [context,n,s,digitSide,bc,ac,sideTable,blockTable,slices,middleCap,bands,fr,
        powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,bandWidth,encDst,base]) :
      -lim.word ≤ (a : ℤ) ∧ (a : ℤ) ≤ lim.word := by
    have := hArgs a ha
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
  have hPrefix (a b : ℕ) (hb : 0 < b) : a ≤ a*b :=
    Nat.le_mul_of_pos_right a hb
  have h0 := (hPrefix (2*blocks*bands*middleCap) slices hSlices)
  have h1 := (hPrefix (2*blocks*bands) middleCap hMid)
  have h2 := (hPrefix (2*blocks) bands hBands)
  have h3 := (hPrefix 2 blocks hBlocks)
  have h0Z : 2*(blocks : ℤ)*bands*middleCap ≤ 2*(blocks : ℤ)*bands*middleCap*slices := by
    exact_mod_cast h0
  have h1Z : 2*(blocks : ℤ)*bands ≤ 2*(blocks : ℤ)*bands*middleCap := by exact_mod_cast h1
  have h2Z : 2*(blocks : ℤ) ≤ 2*(blocks : ℤ)*bands := by exact_mod_cast h2
  have h3Z : (2 : ℤ) ≤ 2*(blocks : ℤ) := by exact_mod_cast h3
  have hCountZ : 2*(blocks : ℤ)*bands*middleCap*slices ≤ lim.word := by exact_mod_cast hCount
  have hCtx := hA context (by simp)
  have hBase := hA base (by simp)
  have hWidth := hA width (by simp)
  have hp0 : 0 ≤ 2*(blocks : ℤ) := by positivity
  have hp1 : 0 ≤ 2*(blocks : ℤ)*bands := by positivity
  have hp2 : 0 ≤ 2*(blocks : ℤ)*bands*middleCap := by positivity
  have hp3 : 0 ≤ 2*(blocks : ℤ)*bands*middleCap*slices := by positivity
  apply Meets.of_body he
  unfold walshDenseSweepTrialBody walshDenseSweepTrialTime
  light_call hSetup with ret mid hReady
  obtain ⟨rfl,hReady⟩ := hReady
  light_call (hPower mid hReady) with ignored out hPowered
  exact Ends.callTo (hSweep mid out hReady hPowered) (fun _ _ h => h)
    (by light_side [Nat.cast_mul]) hDepth (by light_time)

/-- The concrete metadata and quotient tables add at most linear fuel
before the already charged full table sweep. -/
theorem walshDenseSweepTrial_setupTime_le {n s bits encBits sweepTime : ℕ}
    (hn : 0 < n) (hs : 0 < s)
    (hBits : bits ≤ 11*(Nat.log 2 n+1))
    (hEncBits : encBits ≤ Nat.log 2 n+1) :
    walshDenseSweepTrialTime (walshDenseSweepSetupTime (walshNativeBlockCount n s))
      (walshDenseSweepPowersTime bits encBits) sweepTime ≤ sweepTime+10000*n := by
  have hCap : 0 < min s n := lt_min hs hn
  have hBlocks := (Nat.le_mul_of_pos_right (walshNativeBlockCount n s) hCap).trans
    (walshNativeBlockCount_mul_cap_le hn hs)
  have hLog := Nat.log_le_self 2 n
  unfold walshDenseSweepTrialTime walshDenseSweepSetupTime walshDenseSweepTablesTime
    walshRuntimeBlockCountTime walshDenseSweepBlockTableTime walshDenseSweepPowersTime powTableTime
  rw [walshDenseSweepContextTime_eq]
  omega

/-- The executable table setup and native dense sweep together fit the
witness's charged high encoder budget. -/
theorem walshWitnessDenseSweepTrialFuel_saved (cutoff gapBits launch : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      let V := walshDenseUnitMagnitude n x.p
      let divBits := walshDenseUnitDivBits n
      let adapterTime := (3778+launch)*(Nat.log 2 n+1)
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshDenseSweepTrialTime (walshDenseSweepSetupTime (walshNativeBlockCount n x.s))
        (walshDenseSweepPowersTime (11*(Nat.log 2 n+1)) divBits)
        (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime)) : ℝ) ≤
        C*(n : ℝ)^rate := by
  obtain ⟨C,hC,hBound⟩ := walshWitnessConcreteDenseSweepFuel_saved cutoff gapBits launch hcut hgap
  refine ⟨C+10000,by positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro x hp factors index hx hp' hs hProd hLen hPool M k good bands I V divBits adapterTime phase rate
  have hPositive : 0 < x.s := by
    rw [hs]
    have := (fullFoldWitnessBlock_bounds hn).2.2.1
    omega
  have hPhase : 0 ≤ phase := by dsimp [phase,fullFoldWitnessBlockExponent]; positivity
  have hRate : 1 ≤ rate := by
    have hv := savedHighEncoder_volumeExponent hPhase
    dsimp [rate]
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hv ⊢
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNRate : (n : ℝ) ≤ (n : ℝ)^rate := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hRate
  let sweepTime := walshDenseSweepTime (Fintype.card I)
    (walshDenseBandRankedTime V x.p divBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime)
  have hFuel := walshDenseSweepTrial_setupTime_le (by omega : 0 < n) hPositive
    (bits := 11*(Nat.log 2 n+1)) (encBits := divBits) (sweepTime := sweepTime) le_rfl le_rfl
  have hSweep := hBound x hp factors index hx hp' hs hProd hLen hPool
  calc
    _ ≤ (sweepTime : ℝ)+10000*n := by exact_mod_cast hFuel
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hSweep (mul_le_mul_of_nonneg_left hNRate (by positivity))

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepTrialInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The four metadata fields read by quotient-table preparation.
The first table leaves the second table's pointer and length intact. -/
structure OracleLightDensePowerContext (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop where
  fields : ∀ i ∈ ([5,6,11,12] : List ℤ), context+i ∈ ready
  base_nonneg : 0 ≤ context
  dest_nonneg : 0 ≤ mem (context+5).toNat
  count_nonneg : 0 ≤ mem (context+6).toNat
  second : ∀ i ∈ ([11,12] : List ℤ), 0 ≤ mem (context+i).toNat ∧
    (context+i < mem (context+5).toNat ∨
     mem (context+5).toNat + mem (context+6).toNat ≤ context+i)

theorem oracleLightDensePowerContext_of_span
    {context powers bits encPowers encBits : ℕ} {mem : ℕ → ℤ} {ready : Set ℤ}
    (hSpan : ∀ i : ℕ, i < 21 → (context : ℤ)+i ∈ ready)
    (hPower : mem (context+5) = powers) (hBits : mem (context+6) = bits)
    (hEncPower : mem (context+11) = encPowers) (hEncBits : mem (context+12) = encBits)
    (hApart : Apart powers bits context 21) :
    OracleLightDensePowerContext context mem ready := by
  have h5 : (↑context + 5 : ℤ).toNat = context+5 := by omega
  have h6 : (↑context + 6 : ℤ).toNat = context+6 := by omega
  have h11Addr : (↑context + 11 : ℤ).toNat = context+11 := by omega
  have h12Addr : (↑context + 12 : ℤ).toNat = context+12 := by omega
  refine ⟨?_,by positivity,?_,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact hSpan 5 (by decide)
    · exact hSpan 6 (by decide)
    · exact hSpan 11 (by decide)
    · exact hSpan 12 (by decide)
  · simp [h5,hPower]
  · simp [h6,hBits]
  · have h11 : (context+11 : ℤ) < powers ∨ (powers : ℤ)+bits ≤ context+11 := by
      unfold Apart at hApart
      omega
    have h12 : (context+12 : ℤ) < powers ∨ (powers : ℤ)+bits ≤ context+12 := by
      unfold Apart at hApart
      omega
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact ⟨by simp [h11Addr,hEncPower],
        by simpa [h5,h6,hPower,hBits] using h11⟩
    · exact ⟨by simp [h12Addr,hEncBits],
        by simpa [h5,h6,hPower,hBits] using h12⟩

/-- Combine the setup's actual write trace with its semantic metadata
postcondition. The trial can pass this result directly to the power calls. -/
theorem oracleLightDenseSweepSetup_powerContext
    {lim : Limits} {P : Program} {d t entry pTables pContext pCount pSide pBlock n s : ℕ}
    {context powers bits encPowers encBits budget : ℕ} {args : List ℤ}
    {μ : ℕ → ℤ} {after : State} {ready : Set ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hEntry : P[entry]? = some (walshDenseSweepSetupBody pTables pContext))
    (hBase : frame args 0 = context) (hn : frame args 1 = n) (hs : frame args 2 = s)
    (hsPos : 0 < s) (hnFit : (n : ℤ) ≤ lim.word) (hsFit : (s : ℤ) ≤ lim.word)
    (hApart : Apart powers bits context 21)
    (hRun : Exec lim P d (walshDenseSweepSetupBody pTables pContext)
      ⟨frame args,μ⟩ after t)
    (hSpec : Meets lim P entry d args μ budget (fun ret mem =>
      mem (context+5) = (powers : ℤ) ∧ mem (context+6) = (bits : ℤ) ∧
      mem (context+11) = (encPowers : ℤ) ∧ mem (context+12) = (encBits : ℤ) ∧
      R ret mem)) :
    ∃ next, OracleNativeInitializedExec lim P d (walshDenseSweepSetupBody pTables pContext)
      ⟨frame args,μ⟩ after t ready next ∧
      OracleLightDensePowerContext context after.mem next ∧
      oracleLightDenseSpan next (frame args 6) 4 ∧
      oracleLightDenseSpan next (frame args 7) (2*(walshNativeBlockCount n s : ℤ)) ∧
      R (after.loc 0) after.mem := by
  obtain ⟨next,hTrack,hContextSpan,hSideSpan,hBlockSpan⟩ :=
    walshDenseSweepSetup_initialized (r := ready) hTables hContext hCount hSide hBlock
      hn hs hsPos hnFit hsFit hRun
  obtain ⟨body,hCode,ref,time,hRef,_,hPost⟩ := hSpec
  rw [hEntry,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef hRun
  obtain ⟨hP,hB,hEP,hEB,hR⟩ := hPost
  refine ⟨next,hTrack,oracleLightDensePowerContext_of_span ?_ hP hB hEP hEB hApart,
    hSideSpan,hBlockSpan,hR⟩
  intro i hi
  have hCell := hContextSpan (i : ℤ) (by positivity) (by exact_mod_cast hi)
  change frame args 0 + (i : ℤ) ∈ next at hCell
  rwa [hBase] at hCell

/-- The sweep can read both quotient tables described by the setup context. -/
def OracleLightDensePowerTables (context : ℤ) (mem : ℕ → ℤ) (ready : Set ℤ) : Prop :=
  (∀ j : ℕ, (j : ℤ) < mem (context+6).toNat → mem (context+5).toNat+j ∈ ready) ∧
  (∀ j : ℕ, (j : ℤ) < mem (context+12).toNat → mem (context+11).toNat+j ∈ ready)

theorem oracleLightDenseTrialRegisterArgs {args : List Expr}
    (h : args.all oracleNativeRegisterExpr = true) (σ : State) (r : Set ℤ) :
    ∀ e ∈ args, OracleNativeExpressionReads σ r e := by
  intro e he
  exact oracleNativeRegisterExpr_reads (List.all_eq_true.mp h e he) σ r

def oracleLightDenseSweepTrialBefore (initial metadata powered : State) : State :=
  ⟨Function.update (Function.update initial.loc 25 (metadata.loc 0)) 26 (powered.loc 0),
    powered.mem⟩

/-- Track the concrete metadata, power-table, and sweep calls in order.
The final call receives the actual vector count and both prepared tables. -/
theorem oracleLightDenseSweepTrial_initialized
    {lim : Limits} {P : Program} {d t pSetup pPowers pSweep pPow : ℕ}
    {setup sweep : Stmt} {σ out : State} {ready : Set ℤ} {R : State → Set ℤ → Prop} {Q : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hSetup : P[pSetup]? = some setup)
    (hPowers : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hSweep : P[pSweep]? = some sweep)
    (h : Exec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep) σ out t)
    (hSetupRun : ∀ {after : State} {work : ℕ},
      Exec lim P (d+1) setup ⟨frame ((List.range 24).map σ.loc),σ.mem⟩ after work →
      ∃ r, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame ((List.range 24).map σ.loc),σ.mem⟩ after work ready r ∧
        OracleLightDensePowerContext (σ.loc 0) after.mem r ∧ R after r)
    (hSweepRun : ∀ {metadata powered after : State} {powerWork work : ℕ} {r r' : Set ℤ},
      R metadata r →
      OracleNativeInitializedExec lim P (d+1) (walshDenseSweepPowersBody pPow)
        ⟨frame [σ.loc 0],metadata.mem⟩ powered powerWork r r' →
      OracleLightDensePowerTables (σ.loc 0) metadata.mem r' →
      let before := oracleLightDenseSweepTrialBefore σ metadata powered
      Exec lim P (d+1) sweep
        ⟨frame [2 * before.loc 25 * before.loc 10 * before.loc 9 * before.loc 8,
          before.loc 24,before.loc 19,before.loc 0],before.mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) sweep
        ⟨frame [2 * before.loc 25 * before.loc 10 * before.loc 9 * before.loc 8,
          before.loc 24,before.loc 19,before.loc 0],before.mem⟩ after work r' next ∧ Q (after.loc 0) after.mem next) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep)
      σ out t ready final ∧ Q (out.loc 0) out.mem final := by
  unfold walshDenseSweepTrialBody at h ⊢
  cases h with
  | seq hs hTail =>
    cases hs with
    | call hs hBody hDepth hRun =>
      rw [hSetup,Option.some.injEq] at hBody
      cases hBody
      obtain ⟨r,hMetadata,hContext,hR⟩ := hSetupRun hRun
      cases hTail with
      | seq hp ht =>
        cases hp with
        | call hp hBody hDepth' hRun =>
          rw [hPowers,Option.some.injEq] at hBody
          cases hBody
          have hCtx : OracleLightDensePowerContext _ _ r := hContext
          obtain ⟨r',hTables,hLeft,hRight⟩ := oracleLightDenseSweepPowers_initialized hPow hRun
            hCtx.fields hCtx.dest_nonneg hCtx.count_nonneg hCtx.base_nonneg hCtx.second
          cases ht with
          | call ht hBody hDepth'' hRun =>
            rw [hSweep,Option.some.injEq] at hBody
            cases hBody
            obtain ⟨r'',hLoop,hPost⟩ := hSweepRun hR hTables ⟨hLeft,hRight⟩ hRun
            exact ⟨r'',.seq (.call hs (oracleLightDenseTrialRegisterArgs (by decide) _ _) hSetup hDepth hMetadata)
              (.seq (.call hp (oracleLightDenseTrialRegisterArgs (by decide) _ _) hPowers hDepth' hTables)
                (.call ht (oracleLightDenseTrialRegisterArgs (by decide) _ _) hSweep hDepth'' hLoop)),hPost⟩

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepTrialPrepared` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The complete trial entry supplies the native side and block rows,
context, and binary powers to the actual sweep continuation. -/
theorem walshDenseSweepTrialPrepared_meets {lim : Limits} {P : Program}
    {d entry pSetup pPowers pSweep pTables pContext pCount pSide pBlock pPow context n s digitSide
      bc ac sideTable blockTable slices middleCap bands fr powers bits decodeDst p encPowers
      encBits tmp width k walshPowers bandWidth encDst base sweepTime : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hPower : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hn : 0 < n)
    (hBase : (base : ℤ) ≤ lim.word)
    (hSmall : 12 ≤ lim.word)
    (hPowFit : powers+bits ≤ lim.space) (hEncFit : encPowers+encBits ≤ lim.space)
    (hPowCtx : Apart powers bits context 21) (hSep : Apart powers bits encPowers encBits)
    (hEncCtx : Apart encPowers encBits context 21)
    (hPowSide : Apart powers bits sideTable 4) (hEncSide : Apart encPowers encBits sideTable 4)
    (hPowBlock : Apart powers bits blockTable (2*walshNativeBlockCount n s))
    (hEncBlock : Apart encPowers encBits blockTable (2*walshNativeBlockCount n s))
    (hPowBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) (hEncBound : ((2^encBits : ℕ) : ℤ) ≤ lim.word)
    (hBands : 0 < bands) (hMid : 0 < middleCap) (hSlices : 0 < slices)
    (hs : 0 < s) (hS : (s : ℤ) ≤ lim.word)
    (hBC : (bc : ℤ) ≤ lim.word) (hAC : (ac : ℤ) ≤ lim.word)
    (hSideFit : sideTable+4 ≤ lim.space)
    (hBlockFit : blockTable+2*walshNativeBlockCount n s ≤ lim.space)
    (hContextFit : context+21 ≤ lim.space)
    (hSideBlock : Apart sideTable 4 blockTable (2*walshNativeBlockCount n s))
    (hContextSide : Apart context 21 sideTable 4)
    (hContextBlock : Apart context 21 blockTable (2*walshNativeBlockCount n s))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hDepth : d+2 < lim.depth) :
    let blocks := walshNativeBlockCount n s
    let words := walshDenseSweepContextWords slices middleCap bands blocks fr powers bits decodeDst
      digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst
    let count := 2*blocks*bands*middleCap*slices
    (∀ z ∈ words, |z| ≤ lim.word) →
    (count : ℤ) ≤ lim.word →
    (∀ out,
      (∀ i < 21, out (context+i) = words[i]!) →
      (out sideTable = (bc : ℤ) ∧ out (sideTable+1) = 1 ∧ out (sideTable+2) = (ac : ℤ) ∧
        out (sideTable+3) = -(digitSide : ℤ)) →
      (∀ b < blocks, out (blockTable+2*b) = ((b*s : ℕ) : ℤ) ∧
        out (blockTable+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) →
      Seg out powers (powList 2 bits) → Seg out encPowers (powList 2 encBits) →
      (∀ i, Outside context 21 i → Outside sideTable 4 i → Outside blockTable (2*blocks) i →
        Outside powers bits i → Outside encPowers encBits i → out i = μ i) →
      Meets lim P pSweep (d+1) [count,base,width,context] out sweepTime post) →
    Meets lim P entry d [context,n,s,digitSide,bc,ac,sideTable,blockTable,slices,middleCap,bands,fr,
      powers,bits,decodeDst,p,encPowers,encBits,tmp,width,k,walshPowers,bandWidth,encDst,base] μ
      (walshDenseSweepTrialTime (walshDenseSweepSetupTime blocks)
        (walshDenseSweepPowersTime bits encBits) sweepTime) post := by
  intro blocks words count hFit hCount hSweep
  let ready := fun (out : ℕ → ℤ) =>
    (∀ i < 21, out (context+i) = words[i]!) ∧
    (out sideTable = (bc : ℤ) ∧ out (sideTable+1) = 1 ∧ out (sideTable+2) = (ac : ℤ) ∧
      out (sideTable+3) = -(digitSide : ℤ)) ∧
    (∀ b < blocks, out (blockTable+2*b) = ((b*s : ℕ) : ℤ) ∧
      out (blockTable+2*b+1) = ((min s (n-b*s) : ℕ) : ℤ)) ∧
    (∀ i, Outside context 21 i → Outside sideTable 4 i → Outside blockTable (2*blocks) i →
      out i = μ i)
  let powered := fun (before after : ℕ → ℤ) =>
    Seg after powers (powList 2 bits) ∧ Seg after encPowers (powList 2 encBits) ∧
      SameOutside2 before after powers bits encPowers encBits
  have hBlocks : 0 < blocks := by
    have hl := (walshNativeBlockCount_live (n := n) hs).2
    by_contra h
    have hz : walshNativeBlockCount n s = 0 := by dsimp [blocks] at h; omega
    rw [hz,zero_mul] at hl
    omega
  have hReady := walshDenseSweepSetup_meets (d := d+1) (μ := μ) hSetup hTables hContext
    hCountCode hSide hBlock hs hS hBC hAC hSideFit hBlockFit hContextFit hSideBlock
    hContextSide hContextBlock hSpace hThree (by omega) hFit
  apply walshDenseSweepTrial_meets ready powered post he (by omega) ?_ hBlocks hBands hMid
    hSlices hCount hReady ?_ ?_
  · intro a ha
    have hw (z : ℕ) (hz : (z : ℤ) ∈ words) : (z : ℤ) ≤ lim.word := (abs_le.mp (hFit _ hz)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    any_goals exact hS
    any_goals exact hBC
    any_goals exact hAC
    any_goals exact hBase
    all_goals apply hw
    all_goals simp [words,walshDenseSweepContextWords]
  · intro mem hMem
    have hPowerPtr : mem (context+5) = (powers : ℤ) := hMem.1 5 (by decide)
    have hPowerBits : mem (context+6) = (bits : ℤ) := hMem.1 6 (by decide)
    have hEncoderPtr : mem (context+11) = (encPowers : ℤ) := hMem.1 11 (by decide)
    have hEncoderBits : mem (context+12) = (encBits : ℤ) := hMem.1 12 (by decide)
    exact walshDenseSweepPowers_meets hPower hPow (by omega) hContextFit hSpace hSmall
      hPowerPtr hPowerBits hEncoderPtr hEncoderBits hPowFit hEncFit hPowCtx hSep hPowBound hEncBound

  · intro mem out hMem hOut
    obtain ⟨hCtx,hSide,hBlock,hMemFrame⟩ := hMem
    obtain ⟨hP,hE,hPowerFrame⟩ := hOut
    have hCtxEq (i : ℕ) (hi : i < 21) : out (context+i) = mem (context+i) :=
      hPowerFrame _ ⟨by unfold Outside; unfold Apart at hPowCtx; omega,
        by unfold Outside; unfold Apart at hEncCtx; omega⟩
    have hSideEq (i : ℕ) (hi : i < 4) : out (sideTable+i) = mem (sideTable+i) :=
      hPowerFrame _ ⟨by unfold Outside; unfold Apart at hPowSide; omega,
        by unfold Outside; unfold Apart at hEncSide; omega⟩
    have hBlockEq (i : ℕ) (hi : i < 2*blocks) :
        out (blockTable+i) = mem (blockTable+i) := by
      change Apart powers bits blockTable (2*blocks) at hPowBlock
      change Apart encPowers encBits blockTable (2*blocks) at hEncBlock
      exact hPowerFrame _ ⟨by unfold Outside; unfold Apart at hPowBlock; omega,
        by unfold Outside; unfold Apart at hEncBlock; omega⟩
    refine hSweep out (fun i hi => (hCtxEq i hi).trans (hCtx i hi)) ?_ ?_ hP hE ?_
    · have h0 := hSideEq 0 (by decide)
      simp only [Nat.add_zero] at h0
      exact ⟨h0.trans hSide.1,(hSideEq 1 (by decide)).trans hSide.2.1,
        (hSideEq 2 (by decide)).trans hSide.2.2.1,(hSideEq 3 (by decide)).trans hSide.2.2.2⟩
    · intro b hb
      have h0 := hBlockEq (2*b) (by omega)
      have h1 := hBlockEq (2*b+1) (by omega)
      rw [← Nat.add_assoc] at h1
      exact ⟨h0.trans (hBlock b hb).1,h1.trans (hBlock b hb).2⟩
    · intro i h1 h2 h3 h4 h5
      exact (hPowerFrame i ⟨h4,h5⟩).trans (hMemFrame i h1 h2 h3)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Contiguous allocation for one physical coefficient sweep. The caller's
cache and protected input occupy addresses below the first fresh word. -/
structure WalshDenseSweepArena where
  context : ℕ
  sideTable : ℕ
  blockTable : ℕ
  decoderPowers : ℕ
  encoderPowers : ℕ
  walshPowers : ℕ
  encoderDescriptor : ℕ
  decoderDescriptor : ℕ
  temp : ℕ
  table : ℕ
  free : ℕ

def walshDenseSweepArena (start blocks bits encBits k tableSlots : ℕ) : WalshDenseSweepArena :=
  let context := start
  let side := context+21
  let block := side+4
  let dec := block+2*blocks
  let enc := dec+bits
  let walsh := enc+encBits
  let desc := walsh+k
  let route := desc+3
  let temp := route+5
  let table := temp+1
  ⟨context,side,block,dec,enc,walsh,desc,route,temp,table,table+tableSlots⟩

def WalshDenseSweepArena.keeps (a : WalshDenseSweepArena) (k z : ℕ) : Prop :=
  Outside a.walshPowers k z ∧ Outside a.encoderDescriptor 3 z ∧ z ≠ a.temp ∧
    Outside a.decoderDescriptor 5 z

def WalshDenseSweepArena.pinned (a : WalshDenseSweepArena) (k tableSlots ptr len : ℕ) : Prop :=
  ∀ z, ptr ≤ z → z < ptr+len → z < a.free ∧ Outside a.table tableSlots z ∧ a.keeps k z

theorem walshDenseSweepArena_pinned {start blocks bits encBits k tableSlots ptr len : ℕ} :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    ptr+len ≤ a.walshPowers → a.pinned k tableSlots ptr len := by
  intro a h z hz hEnd
  change ptr+len ≤ start+21+4+2*blocks+bits+encBits at h
  dsimp [a,walshDenseSweepArena,WalshDenseSweepArena.keeps,Outside]
  omega

theorem walshDenseSweepArena_keepsTable (start blocks bits encBits k tableSlots : ℕ) :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    ∀ z, a.table ≤ z → a.keeps k z := by
  intro a z hz
  dsimp [a,walshDenseSweepArena,WalshDenseSweepArena.keeps,Outside] at *
  omega

theorem walshDenseSweepArena_pinnedMetadata (start blocks bits encBits k tableSlots : ℕ) :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    a.pinned k tableSlots a.context 21 ∧ a.pinned k tableSlots a.sideTable 4 ∧
      a.pinned k tableSlots a.blockTable (2*blocks) ∧
      a.pinned k tableSlots a.decoderPowers bits ∧ a.pinned k tableSlots a.encoderPowers encBits := by
  intro a
  refine ⟨walshDenseSweepArena_pinned ?_,walshDenseSweepArena_pinned ?_,
    walshDenseSweepArena_pinned ?_,walshDenseSweepArena_pinned ?_,walshDenseSweepArena_pinned ?_⟩ <;>
    dsimp [a,walshDenseSweepArena] <;> omega

theorem walshDenseSweepArena_pinnedInput {start blocks bits encBits k tableSlots ptr len : ℕ}
    (h : ptr+len ≤ start) :
    (walshDenseSweepArena start blocks bits encBits k tableSlots).pinned k tableSlots ptr len :=
  walshDenseSweepArena_pinned (by dsimp [walshDenseSweepArena]; omega)

/-- The metadata writer and power generator touch only the initial slices
of this allocation. Their disjointness obligations follow from the offsets. -/
theorem walshDenseSweepArena_setupApart (start blocks bits encBits k tableSlots : ℕ) :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    Apart a.sideTable 4 a.blockTable (2*blocks) ∧
    Apart a.context 21 a.sideTable 4 ∧ Apart a.context 21 a.blockTable (2*blocks) ∧
    Apart a.decoderPowers bits a.context 21 ∧ Apart a.encoderPowers encBits a.context 21 ∧
    Apart a.decoderPowers bits a.encoderPowers encBits ∧
    Apart a.decoderPowers bits a.sideTable 4 ∧ Apart a.encoderPowers encBits a.sideTable 4 ∧
    Apart a.decoderPowers bits a.blockTable (2*blocks) ∧
    Apart a.encoderPowers encBits a.blockTable (2*blocks) := by
  dsimp [walshDenseSweepArena,Apart]
  omega

theorem walshDenseSweepArena_tableApart (start blocks bits encBits k tableSlots : ℕ) :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    Apart a.table tableSlots a.walshPowers k := by
  dsimp [walshDenseSweepArena,Apart]
  omega

theorem walshDenseSweepArena_fit (start blocks bits encBits k tableSlots : ℕ) :
    let a := walshDenseSweepArena start blocks bits encBits k tableSlots
    a.context+21 ≤ a.free ∧ a.sideTable+4 ≤ a.free ∧ a.blockTable+2*blocks ≤ a.free ∧
    a.decoderPowers+bits ≤ a.free ∧ a.encoderPowers+encBits ≤ a.free ∧
    a.walshPowers+k ≤ a.free ∧ a.encoderDescriptor+3 ≤ a.free ∧
    a.decoderDescriptor+5 ≤ a.free ∧ a.temp < a.free ∧ a.table+tableSlots = a.free := by
  dsimp [walshDenseSweepArena]
  omega

theorem walshDenseSweepArena_free_le {start n blocks bits encBits k tableSlots : ℕ}
    (hn : 2 ≤ n) (hBlocks : blocks ≤ 2*n)
    (hBits : bits ≤ 11*(Nat.log 2 n+1)) (hEnc : encBits ≤ Nat.log 2 n+1)
    (hK : k ≤ 4*(Nat.log 2 n+1)) (hTable : tableSlots ≤ n^11) :
    (walshDenseSweepArena start blocks bits encBits k tableSlots).free ≤ start+n^12 := by
  have hLog := Nat.log_le_self 2 n
  have h256 : 256 ≤ n^8 := Nat.pow_le_pow_left hn 8
  have hLarge : 256*n ≤ n^11 := calc
    _ ≤ n^8*n := Nat.mul_le_mul_right n h256
    _ = n^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hTwice : 2*n^11 ≤ n^12 := by
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hn
  dsimp [walshDenseSweepArena]
  omega

/-- Concrete polynomial limits cover the working end of the arena, including
the temporary space of both division routines. -/
theorem walshDenseSweepArena_limits {lim : Limits}
    {start n p blocks k tableSlots : ℕ}
    (hn : 2 ≤ n) (hp : p ≤ n^2) (hBlocks : blocks ≤ 2*n)
    (hK : k ≤ 4*(Nat.log 2 n+1)) (hTable : tableSlots ≤ n^11)
    (hSpace : start+n^13 ≤ lim.space)
    (hWord : ((n^28 : ℕ) : ℤ) ≤ lim.word) :
    let decodeV := n^11
    let V := walshDenseUnitMagnitude n p
    let a := walshDenseSweepArena start blocks (walshDenseUnitDivBits decodeV)
      (walshDenseUnitDivBits n) k tableSlots
    a.free+(Nat.log 2 (V+1)+2) ≤ lim.space ∧
    a.free+(Nat.log 2 (decodeV+1)+2) ≤ lim.space ∧
    (8*(V : ℤ)) ≤ lim.word ∧ ((16*(decodeV+1)^2 : ℕ) : ℤ) ≤ lim.word := by
  intro decodeV V a
  have hn' : 0 < n := by omega
  obtain ⟨hBits,hDec⟩ := walshDenseFlatDecoder_log hn'
  obtain ⟨hEnc,hEncBits⟩ := walshDenseUnitMagnitude_log hn' hp
  have hFree : a.free ≤ start+n^12 :=
    walshDenseSweepArena_free_le hn hBlocks hBits hEncBits.le hK hTable
  have hLog := Nat.log_le_self 2 n
  have h256 : 256 ≤ n^8 := Nat.pow_le_pow_left hn 8
  have hSmall : 256*n ≤ n^12 := calc
    _ ≤ n^8*n := Nat.mul_le_mul_right n h256
    _ = n^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hn' (by decide)
  have hTwice : 2*n^12 ≤ n^13 := by
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hn
  have hEncSpace : Nat.log 2 (V+1)+2 ≤ n^12 := by
    change Nat.log 2 (walshDenseUnitMagnitude n p+1)+2 ≤ _
    omega
  have hDecSpace : Nat.log 2 (decodeV+1)+2 ≤ n^12 := by
    change Nat.log 2 (n^11+1)+2 ≤ _
    omega
  refine ⟨by omega,by omega,?_,?_⟩
  · have hV : 8*V ≤ 256*n^3 := by
      unfold V walshDenseUnitMagnitude
      have h := Nat.mul_le_mul (show n+1 ≤ 2*n by omega) hp
      nlinarith
    have hPoly : 256*n^3 ≤ n^28 := calc
      _ ≤ n^8*n^3 := Nat.mul_le_mul_right _ h256
      _ = n^11 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hn' (by decide)
    have hw : 8*(V : ℤ) ≤ ((n^28 : ℕ) : ℤ) := by exact_mod_cast hV.trans hPoly
    exact hw.trans hWord
  · have h64 : 64 ≤ n^6 := Nat.pow_le_pow_left hn 6
    have hDV : decodeV+1 ≤ 2*decodeV := by
      have hPos : 0 < n^11 := by positivity
      dsimp [decodeV]
      omega
    have hPoly : 16*(decodeV+1)^2 ≤ n^28 := calc
      _ ≤ 16*(2*decodeV)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDV 2)
      _ = 64*n^22 := by dsimp [decodeV]; ring
      _ ≤ n^6*n^22 := Nat.mul_le_mul_right _ h64
      _ = _ := by ring
    exact (Nat.cast_le.mpr hPoly).trans hWord

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepPhysicalLoaded` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def walshDenseSweepKeeps (walshPowers k descriptor tmp decodeDst z : ℕ) : Prop :=
  Outside walshPowers k z ∧ Outside descriptor 3 z ∧ z ≠ tmp ∧ Outside decodeDst 5 z

set_option maxHeartbeats 4500000 in
/-- Semantic value and write footprint of one actual physical coefficient
job, at its native rank and packed output address. -/
theorem walshDenseSweepPhysicalRank_meets
    {lim : Limits} {P : Program}
    {d pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense
      pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock bc ac fr divPowers tmp
      base k walshPowers descriptor context decodeDst decodePowers decodeV sideTable blockTable : ℕ}
    {x : OracleInst} [NeZero x.p] (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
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
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let encBits := walshDenseUnitDivBits x.n
    let bits := walshDenseUnitDivBits decodeV
    let V := walshDenseUnitMagnitude x.n x.p
    let keep := walshDenseSweepKeeps walshPowers k descriptor tmp decodeDst
    let pinned := fun p l => ∀ z, p ≤ z → z < p+l →
      z < fr ∧ Outside base (count*2^k) z ∧ keep z
    let table := fun (right : Bool) (block : Fin blocks) (band : Fin bands) =>
      (oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp).physicalWalshCoefficientTable
        right original good band.val
    let tick := walshDenseBandRankedTime V x.p encBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V))+
      (172*Nat.log 2 (decodeV+1)+116*bits+1005)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    fr+(Nat.log 2 (decodeV+1)+2) ≤ lim.space →
    (8*(V : ℤ)) ≤ lim.word →
    ((16*(decodeV+1)^2 : ℕ) : ℤ) ≤ lim.word →
    count ≤ decodeV →
    base+count*2^k ≤ fr → walshPowers+k ≤ fr → Apart base (count*2^k) walshPowers k → descriptor+3 ≤ fr →
    tmp < fr → decodeDst+5 ≤ fr →
    decodePowers+bits ≤ fr → divPowers+encBits ≤ fr →
    bc+x.n*x.n ≤ fr → ac+x.n*x.n ≤ fr →
    context+21 ≤ fr → sideTable+4 ≤ fr → blockTable+2*blocks ≤ fr →
    (∀ z < fr, ¬ Outside base (count*2^k) z → keep z) →
    pinned context 21 → pinned sideTable 4 → pinned blockTable (2*blocks) →
    pinned decodePowers bits → pinned divPowers encBits →
    pinned bc (x.n*x.n) → pinned ac (x.n*x.n) →
    (∀ i < 21, μ (context+i) =
      (walshDenseSweepContextWords slices middleCap bands blocks fr decodePowers bits decodeDst
        side x.n x.p divPowers encBits tmp (2^k) k sideTable blockTable walshPowers bandWidth descriptor)[i]!) →
    (μ sideTable = (bc : ℤ) ∧ μ (sideTable+1) = 1 ∧
      μ (sideTable+2) = (ac : ℤ) ∧ μ (sideTable+3) = -(side : ℤ)) →
    (∀ b < blocks, μ (blockTable+2*b) = ((b*x.s : ℕ) : ℤ) ∧
      μ (blockTable+2*b+1) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ)) →
    Seg μ decodePowers (powList 2 bits) → Seg μ divPowers (powList 2 encBits) →
    (∀ i < x.n*x.n, μ (bc+i) = original (x.bc+i) % (x.p : ℤ)) →
    (∀ i < x.n*x.n, μ (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) →
    ∀ (v : WalshPhysicalSweepVector good blocks bands) (mem : ℕ → ℤ),
      (∀ z < fr, Outside base (count*2^k) z → keep z → mem z = μ z) →
      let j := (walshDenseSweepNativeCoordinates good blocks bands v).val
      Meets lim P pJob (d+1) [context,j,((base+j*2^k : ℕ) : ℤ)] mem tick
        (fun _ out =>
          (∀ f : Fin k → Bool, out (base+j*2^k+(walshWordIndex k f).val) =
            table v.1 v.2.1 v.2.2.1 v.2.2.2.1.val v.2.2.2.2.1 f v.2.2.2.2.2) ∧
          ∀ z < fr, Outside (base+j*2^k) (2^k) z → keep z → out z = mem z) := by
  intro side M slices middleCap bandWidth blocks bands count encBits bits V keep pinned table tick
    hFEnc hFDec hWEnc hWDec hCount hOutput hWP hWPOut hDst hTmp hDecDst hDP hEP hBC hAC hCtx
    hSide hBlockSize hKeep hPinCtx hPinSide hPinBlock hPinDP hPinEP hPinBC hPinAC
    hContext hSideData hBlockData hDPData hEPData hBCData hACData
  have hFr : fr ≤ lim.space := by omega
  obtain ⟨hPreSide,hPreP,hNBits,hMaxSide,hMaxP,hMaxShift⟩ :=
    walshDenseUnit_wordGuards hn hp hSpace hFEnc (by exact_mod_cast hWEnc)
  have hVWord : (V : ℤ) ≤ lim.word := by omega
  have hNWord : (x.n : ℤ) ≤ lim.word := by
    have hNV : x.n ≤ V := by
      have H := Nat.le_mul_of_pos_right (x.n+1) hp
      dsimp [V,walshDenseUnitMagnitude]
      nlinarith only [H]
    exact (by exact_mod_cast hNV : (x.n : ℤ) ≤ V).trans hVWord
  have hDecWord : (decodeV : ℤ) ≤ lim.word := by
    have h : decodeV ≤ 16*(decodeV+1)^2 := by nlinarith only [Nat.zero_le decodeV]
    exact (by exact_mod_cast h : (decodeV : ℤ) ≤ ((16*(decodeV+1)^2 : ℕ) : ℤ)).trans hWDec
  rintro ⟨right,block,band,Q,normal,middle⟩ mem hFrame
  let index := block.val*(x.n*x.n)
  let layout := oracleUnitPackedLayout x index hp
  let cache := if right then ac else bc
  let shift : ℤ := if right then -(side : ℤ) else 1
  let first := band.val*bandWidth+(selectorPhysicalGoodRank good Q).val*4^k+
    (walshWordIndex k normal).val*2^k
  let rank := (walshMiddleLayout M middle).val
  let start := walshMiddleBlockStart x index
  let vertices := walshMiddleBlockVertices x index
  let slice := (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
  let j := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).val
  let arena := base+j*2^k
  have hJ : j < count := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).isLt
  have hJNat : j = walshDenseSweepRank blocks bands middleCap slices (finTwoEquiv.symm right).val
      block.val band.val rank slice := walshDenseSweepNativeCoordinates_val good blocks bands
        right block band Q normal middle
  have hArena : arena+2^k ≤ fr := by
    have hh := Nat.mul_le_mul_right (2^k) hJ
    rw [Nat.succ_mul] at hh
    dsimp [arena]
    omega
  have hArenaInside (z : ℕ) (hz : ¬ Outside arena (2^k) z) :
      z < fr ∧ ¬ Outside base (count*2^k) z := by
    have hh := Nat.mul_le_mul_right (2^k) hJ
    rw [Nat.succ_mul] at hh
    unfold Outside at *
    dsimp [arena] at *
    omega
  have hArenaKeep (z : ℕ) (hz : ¬ Outside arena (2^k) z) : keep z :=
    hKeep _ (hArenaInside z hz).1 (hArenaInside z hz).2
  have hRead (ptr len i : ℕ) (hPin : pinned ptr len) (hi : i < len) :
      mem (ptr+i) = μ (ptr+i) := by
    obtain ⟨hf,ho,hk⟩ := hPin (ptr+i) (by omega) (by omega)
    exact hFrame _ hf ho hk
  have hPinCache : pinned cache (x.n*x.n) := by cases right <;> simpa [cache]
  have hCache : cache+x.n*x.n ≤ fr := by cases right <;> simpa [cache]
  have hCacheData (i : ℕ) (hi : i < x.n*x.n) : mem (cache+i) =
      (if right then -original (x.ac+i) else original (x.bc+i)) % (x.p : ℤ) := by
    rw [hRead _ _ _ hPinCache hi]
    cases right <;> simp [cache,hBCData i hi,hACData i hi]
  have hSeg (ptr n : ℕ) (hPin : pinned ptr n) (hData : Seg μ ptr (powList 2 n)) :
      Seg mem ptr (powList 2 n) := by
    apply hData.congr
    intro z hz
    rw [length_powList] at hz
    exact hRead _ _ _ hPin hz
  have hDPSeg := hSeg _ _ hPinDP hDPData
  have hEPSeg := hSeg _ _ hPinEP hEPData
  have hApart {ptr len q w : ℕ} (hl : 0 < len) (hw : 0 < w)
      (h : ∀ z, ptr ≤ z → z < ptr+len → Outside q w z) : Apart ptr len q w := by
    by_contra! hn
    have hh := h (max ptr q) (le_max_left _ _) (max_lt (by omega) hn.1)
    have hm : max ptr q < q+w := max_lt hn.2 (by omega)
    exact hh.elim (fun H => (Nat.not_lt_of_ge (le_max_right ptr q)) H) (Nat.not_le_of_gt hm)
  have hWidthPos : 0 < 2^k := by positivity
  have hCachePos : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hEncBitsPos : 0 < encBits := by dsimp [encBits,walshDenseUnitDivBits]; omega
  have hBitsPos : 0 < bits := by dsimp [bits,walshDenseUnitDivBits]; omega
  have hArenaApartCache : Apart arena (2^k) cache (x.n*x.n) := by
    apply hApart hWidthPos hCachePos
    intro z hza hz
    by_contra! ho
    have hro := (hPinCache z ho.1 ho.2).2.1
    exact (hArenaInside z (by unfold Outside; omega)).2 hro
  have hArenaApartPow : Apart arena (2^k) divPowers encBits := by
    apply hApart hWidthPos hEncBitsPos
    intro z hza hz
    by_contra! ho
    have hro := (hPinEP z ho.1 ho.2).2.1
    exact (hArenaInside z (by unfold Outside; omega)).2 hro
  have hArenaApartWP : Apart arena (2^k) walshPowers k := by
    have hh := Nat.mul_le_mul_right (2^k) hJ
    rw [Nat.succ_mul] at hh
    rcases hWPOut with h | h
    · exact Or.inl (by dsimp [arena]; omega)
    · exact Or.inr (h.trans (Nat.le_add_right _ _))
  have hArenaTmp : Outside arena (2^k) tmp := by
    by_contra h
    exact (hArenaKeep tmp h).2.2.1 rfl
  have hPinnedDec {p l : ℕ} (hl : 0 < l) (h : pinned p l) : Apart p l decodeDst 5 :=
    hApart hl (by decide) (fun z h1 h2 => (h z h1 h2).2.2.2.2.2)
  have hPinnedDesc {p l : ℕ} (hl : 0 < l) (h : pinned p l) : Apart p l descriptor 3 :=
    hApart hl (by decide) (fun z h1 h2 => (h z h1 h2).2.2.2.1)
  have hPinnedTmp {p l : ℕ} (h : pinned p l) : Outside p l tmp := by
    by_contra hh
    unfold Outside at hh
    exact (h tmp (by omega) (by omega)).2.2.2.2.1 rfl
  have hPinSub {p l off len : ℕ} (h : pinned p l) (hh : off+len ≤ l) : pinned (p+off) len := by
    intro z hz hz'
    exact h z (by omega) (by omega)
  let t := (finTwoEquiv.symm right).val
  have ht : t < 2 := (finTwoEquiv.symm right).isLt
  have hPinSideRow : pinned (sideTable+2*t) 2 := hPinSub hPinSide (by omega)
  have hPinBlockRow : pinned (blockTable+2*block.val) 2 :=
    hPinSub hPinBlock (by have := block.isLt; omega)
  have hSideCache : mem (sideTable+2*t) = (cache : ℤ) := by
    rw [hRead _ _ _ hPinSide (show 2*t < 4 by omega)]
    cases right <;> simpa [t,cache] using (by first | exact hSideData.1 | exact hSideData.2.2.1)
  have hSideShift : mem (sideTable+2*t+1) = shift := by
    rw [Nat.add_assoc,hRead _ _ _ hPinSide (show 2*t+1 < 4 by omega)]
    cases right <;> simpa [t,shift] using (by first | exact hSideData.2.1 | exact hSideData.2.2.2)
  have ⟨hStart,hVertices⟩ := walshDenseSweepBlockTable_native hn block.val
  have hBlockStart : mem (blockTable+2*block.val) = (start : ℤ) := by
    rw [hRead _ _ _ hPinBlock (show 2*block.val < 2*blocks by have := block.isLt; omega)]
    exact (hBlockData _ block.isLt).1.trans (by exact_mod_cast hStart.symm)
  have hBlockVertices : mem (blockTable+2*block.val+1) = (vertices : ℤ) := by
    rw [Nat.add_assoc, hRead _ _ _ hPinBlock (show 2*block.val+1 < 2*blocks by have := block.isLt; omega)]
    exact (hBlockData _ block.isLt).2.trans (by exact_mod_cast hVertices.symm)
  have hStartLe : start ≤ x.n := by
    have hLive := (walshNativeBlockCount_live (n := x.n) hs).1 _ block.isLt
    rw [show start = block.val*x.s from hStart]
    exact hLive.le
  have hSpan : start+vertices ≤ x.n := by
    have hv : vertices ≤ x.n-start := min_le_right .. 
    omega
  obtain ⟨hRank,hFirst,hVerticesBits⟩ :=
    walshDenseUnit_rankBounds (index := index) hn hs hsn hp good hFit band Q normal middle
  have hValue : ∀ u, layout.middleDecode middle = some u → ∀ i < 2^k, ∀ row < x.n,
      |mem (cache+x.n*row+u.1.val)+shift*(((first+i)%side : ℕ) : ℤ)| ≤ V := by
    intro u _ i _ row hr
    exact walshDenseUnit_cachedValue (index := index) hp original mem right u.1.val row
      (first+i) (Finset.mem_range.mp (Finset.mem_filter.mp u.1.property).1) hr hCacheData
  have hSlices : 0 < slices := by
    dsimp [slices]
    exact Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
  have hMid : 0 < middleCap := by dsimp [middleCap]; positivity
  have hBlocks : 0 < blocks := block.isLt.pos
  have hBands : 0 < bands := band.isLt.pos
  have hSumBounds : slices ≤ count ∧ middleCap ≤ count ∧ bands ≤ count ∧ blocks ≤ count := by
    have hInnerS := Nat.le_mul_of_pos_left slices hMid
    have hInnerM := Nat.le_mul_of_pos_right middleCap hSlices
    have hInner := Nat.mul_pos hMid hSlices
    have hSecond := Nat.le_mul_of_pos_left (middleCap*slices) hBands
    have hBandInner := Nat.le_mul_of_pos_right bands hInner
    have hThird := Nat.le_mul_of_pos_left (bands*(middleCap*slices)) hBlocks
    have hBlockInner := Nat.le_mul_of_pos_right blocks (Nat.mul_pos hBands hInner)
    have hLast := Nat.le_mul_of_pos_left (blocks*(bands*(middleCap*slices))) (by decide : 0 < 2)
    exact ⟨hInnerS.trans (hSecond.trans (hThird.trans hLast)),
      hInnerM.trans (hSecond.trans (hThird.trans hLast)), hBandInner.trans (hThird.trans hLast),
      hBlockInner.trans hLast⟩
  have hDecGuards (r : ℕ) (hr : r ∈ [slices,middleCap,bands,blocks]) :
      decodeV < 2^bits ∧ Emod.Pre lim r decodeV fr ∧ (r : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact walshDenseFlatDecoder_wordGuards hSlices (hSumBounds.1.trans hCount) hSpace hFDec hWDec
    · exact walshDenseFlatDecoder_wordGuards hMid (hSumBounds.2.1.trans hCount) hSpace hFDec hWDec
    · exact walshDenseFlatDecoder_wordGuards hBands (hSumBounds.2.2.1.trans hCount) hSpace hFDec hWDec
    · exact walshDenseFlatDecoder_wordGuards hBlocks (hSumBounds.2.2.2.trans hCount) hSpace hFDec hWDec
  have hJBound : j ≤ decodeV := hJ.le.trans hCount
  have hJBits : j < 2^bits := hJBound.trans_lt (hDecGuards slices (by simp)).1
  have hWordN {a : ℕ} (ha : a ≤ fr) : |(a : ℤ)| ≤ lim.word :=
    Limits.abs_le_of_le hSpace (ha.trans hFr)
  have hWordV {a : ℕ} (ha : a ≤ V) : |(a : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact (Nat.cast_le.mpr ha).trans hVWord
  have hWordD {a : ℕ} (ha : a ≤ decodeV) : |(a : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact (Nat.cast_le.mpr ha).trans hDecWord
  have hFirstWord : |(first : ℤ)| ≤ lim.word := hWordV ((Nat.le_add_right first _).trans hFirst)
  have hShiftWord : |shift| ≤ lim.word := by
    have hMul := hMaxShift right
    have hSide1 : (1 : ℤ) ≤ side := by exact_mod_cast (oracleUnitSide_bounds hp).1
    have hh : |shift| ≤ |shift| *(side : ℤ) := by
      simpa using mul_le_mul_of_nonneg_left hSide1 (abs_nonneg shift)
    exact hh.trans hMul
  have hSliceEq :
      (finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)).val = slice := by
    change (walshWordIndex k normal).val+2^k*(selectorPhysicalGoodRank good Q).val = _
    dsimp [slice]
    ring
  have hSliceLe : slice < slices := hSliceEq ▸
    (finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)).isLt
  have hBWWord : |(bandWidth : ℤ)| ≤ lim.word := by
    apply hWordV
    have H := Nat.mul_le_mul_left x.n (oracleUnitSide_bounds hp).2.1
    exact hFit.trans (H.trans (by dsimp [V,walshDenseUnitMagnitude]; nlinarith only [Nat.zero_le x.p]))
  have hTwo : (2 : ℤ) ≤ lim.word := by
    have hw := hPreP.word
    omega
  have hWords : ∀ a ∈ ([first,side,x.n,cache,x.p,shift,fr,divPowers,encBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,descriptor] : List ℤ), |a| ≤ lim.word := by
    have hPV : x.p ≤ V := by
      have H := Nat.le_mul_of_pos_left x.p (show 0 < x.n+1 by omega)
      dsimp [V,walshDenseUnitMagnitude]
      nlinarith only [H]
    have hSideVal : |(side : ℤ)| ≤ lim.word := hWordV ((oracleUnitSide_bounds hp).2.1.trans hPV)
    have hPVal : |(x.p : ℤ)| ≤ lim.word := hWordV hPV
    have hNVal : |(x.n : ℤ)| ≤ lim.word := by simpa using hNWord
    have hStartVal : |(start : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr hStartLe).trans hNWord
    have hVerticesVal : |(vertices : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr (show vertices ≤ x.n by omega)).trans hNWord
    have hArenaVal : |(arena : ℤ)| ≤ lim.word := hWordN ((Nat.le_add_right _ _).trans hArena)
    have hWidthVal : |((2^k : ℕ) : ℤ)| ≤ lim.word :=
      hWordN ((Nat.le_add_left _ _).trans hArena)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | assumption
      | exact hWordV hRank
      | (apply hWordN
         clear * - hCache hEP hTmp hArena hWP hDst
         omega)
  have hLaunchWords : ∀ a ∈ ([band.val,side,x.n,cache,x.p,shift,fr,divPowers,encBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,slice,bandWidth,0,descriptor] : List ℤ),
      |a| ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact hWordD (band.isLt.le.trans (hSumBounds.2.2.1.trans hCount))
      | exact hWordD (hSliceLe.le.trans (hSumBounds.1.trans hCount))
      | exact hBWWord
      | exact (by simp : |(0 : ℤ)| ≤ 2).trans hTwo
      | exact hWords _ (by simp)
  have hMemCtx (i : ℕ) (hi : i < 21) : mem (context+i) =
      ([slices,middleCap,bands,blocks,fr,decodePowers,bits,decodeDst,side,x.n,x.p,
        divPowers,encBits,tmp,((2^k : ℕ) : ℤ),k,sideTable,blockTable,walshPowers,bandWidth,descriptor] : List ℤ)[i]! :=
    (hRead _ _ _ hPinCtx hi).trans (hContext i hi)
  have hJAlt : j = walshDenseSweepRank blocks bands
      (2^layout.middleBits*2^layout.middleBits) (good.card*2^k)
      (finTwoEquiv.symm right).val block.val band.val (walshMiddleLayout layout.middleBits middle).val
      (finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)).val := by
    rw [hSliceEq]
    exact hJNat
  have hRun := walshDenseSweepPhysicalJob_meets (d := d+1) (arena := arena) layout right original mem
    good Q block band normal middle hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch
    he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPow hLoop hStage hBlock
    (by omega) hTwo hPreSide hPreP hNBits hMaxSide hEPSeg hEP hTmp hCache
    (hPinnedTmp hPinCache) (hPinnedTmp hPinEP) hArena hWP hArenaApartWP hArenaTmp
    hArenaApartCache hArenaApartPow hCacheData hRank hSpan hVerticesBits hMaxP hNWord hDst
    (hPinnedDesc hCachePos hPinCache).symm (hPinnedDesc hEncBitsPos hPinEP).symm hFirst (hMaxShift right) hValue hWords
    hLaunchWords (fun r hr => (hDecGuards r hr).2.1) (fun r hr => (hDecGuards r hr).2.2)
    (hJAlt ▸ hJBound) (hJAlt ▸ hJBits)
    hDPSeg hDP hDecDst (hPinnedDec hBitsPos hPinDP) hMemCtx hCtx (hPinnedDec (by decide) hPinCtx)
    (by omega) (by have := block.isLt; omega) (hPinnedDec (by decide) hPinSideRow) (hPinnedDec (by decide) hPinBlockRow)
    hSideCache hSideShift hBlockStart hBlockVertices (hPinnedDec hCachePos hPinCache) (hPinnedDec hEncBitsPos hPinEP)
  let runAt (r : ℕ) := Meets lim P pJob (d+1) [context,r,arena] mem
    (walshDenseSweepDecodeTime r slices middleCap bands blocks bits+
      (walshDenseBandRankedTime rank x.p encBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V))+45)+350)
    (fun ret out => ret = ((2^k : ℕ) : ℤ) ∧
      (∀ f : Fin k → Bool, out (arena+(walshWordIndex k f).val) =
        ∑ a, binaryWalsh a f * layout.physicalWalshBand right original good
          (selectorPhysicalSortedSuffixRank good) band.val Q.val normal a middle) ∧
      ∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → Outside descriptor 3 z →
        z ≠ tmp → Outside decodeDst 5 z → out z = mem z)
  have hRaw : runAt (walshDenseSweepRank blocks bands (2^layout.middleBits*2^layout.middleBits)
      (good.card*2^k) (finTwoEquiv.symm right).val block.val band.val (walshMiddleLayout layout.middleBits middle).val
      (finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)).val) := hRun
  have hRun' : runAt j := hJAlt.symm ▸ hRaw
  refine hRun'.mono ?_ ?_
  · have hDecFuel := walshDenseSweepDecodeTime_le (slices := slices) (middleCap := middleCap)
        (bands := bands) (blocks := blocks) (bits := bits) hJBound
    have hEncFuel := walshDenseBandRankedTime_mono_rank (p := x.p) (bits := encBits) (count := 2^k)
      (denseTime := walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V)) hRank
    let denseTime := walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V)
    change walshDenseSweepDecodeTime j slices middleCap bands blocks bits+
      (walshDenseBandRankedTime rank x.p encBits (2^k) denseTime+45)+350 ≤
      walshDenseBandRankedTime V x.p encBits (2^k) denseTime+
        (172*Nat.log 2 (decodeV+1)+116*bits+1005)
    calc
      _ ≤ (172*Nat.log 2 (decodeV+1)+116*bits+610)+
          (walshDenseBandRankedTime V x.p encBits (2^k) denseTime+45)+350 :=
        Nat.add_le_add_right (Nat.add_le_add hDecFuel (Nat.add_le_add_right hEncFuel 45)) 350
      _ = _ := by omega
  · intro ret out h
    refine ⟨h.2.1,?_⟩
    intro z hz ho hk
    exact h.2.2 z hz ho hk.1 hk.2.1 hk.2.2.1 hk.2.2.2

set_option maxHeartbeats 4500000 in
/-- The whole native sweep runs the concrete cached encoder for each physical
coordinate and establishes the table invariant consumed by the lookup code. -/
theorem walshDenseSweepPhysicalLoaded_meets
    {lim : Limits} {P : Program}
    {d entry pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense
      pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock bc ac fr divPowers tmp
      base k walshPowers descriptor context decodeDst decodePowers decodeV sideTable blockTable : ℕ}
    {x : OracleInst} [NeZero x.p] (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hEntry : P[entry]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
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
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let encBits := walshDenseUnitDivBits x.n
    let bits := walshDenseUnitDivBits decodeV
    let V := walshDenseUnitMagnitude x.n x.p
    let keep := walshDenseSweepKeeps walshPowers k descriptor tmp decodeDst
    let pinned := fun p l => ∀ z, p ≤ z → z < p+l →
      z < fr ∧ Outside base (count*2^k) z ∧ keep z
    let table := fun (right : Bool) (block : Fin blocks) (band : Fin bands) =>
      (oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp).physicalWalshCoefficientTable
        right original good band.val
    let tick := walshDenseBandRankedTime V x.p encBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V))+
      (172*Nat.log 2 (decodeV+1)+116*bits+1005)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    fr+(Nat.log 2 (decodeV+1)+2) ≤ lim.space →
    (8*(V : ℤ)) ≤ lim.word →
    ((16*(decodeV+1)^2 : ℕ) : ℤ) ≤ lim.word →
    count ≤ decodeV →
    base+count*2^k ≤ fr → walshPowers+k ≤ fr → Apart base (count*2^k) walshPowers k → descriptor+3 ≤ fr →
    tmp < fr → decodeDst+5 ≤ fr →
    decodePowers+bits ≤ fr → divPowers+encBits ≤ fr →
    bc+x.n*x.n ≤ fr → ac+x.n*x.n ≤ fr →
    context+21 ≤ fr → sideTable+4 ≤ fr → blockTable+2*blocks ≤ fr →
    (∀ z < fr, ¬ Outside base (count*2^k) z → keep z) →
    pinned context 21 → pinned sideTable 4 → pinned blockTable (2*blocks) →
    pinned decodePowers bits → pinned divPowers encBits →
    pinned bc (x.n*x.n) → pinned ac (x.n*x.n) →
    (∀ i < 21, μ (context+i) =
      (walshDenseSweepContextWords slices middleCap bands blocks fr decodePowers bits decodeDst
        side x.n x.p divPowers encBits tmp (2^k) k sideTable blockTable walshPowers bandWidth descriptor)[i]!) →
    (μ sideTable = (bc : ℤ) ∧ μ (sideTable+1) = 1 ∧
      μ (sideTable+2) = (ac : ℤ) ∧ μ (sideTable+3) = -(side : ℤ)) →
    (∀ b < blocks, μ (blockTable+2*b) = ((b*x.s : ℕ) : ℤ) ∧
      μ (blockTable+2*b+1) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ)) →
    Seg μ decodePowers (powList 2 bits) → Seg μ divPowers (powList 2 encBits) →
    (∀ i < x.n*x.n, μ (bc+i) = original (x.bc+i) % (x.p : ℤ)) →
    (∀ i < x.n*x.n, μ (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) →
    Meets lim P entry d [count,base,((2^k : ℕ) : ℤ),context] μ
      (walshDenseSweepTime count tick) (fun ret out =>
        ret = (count : ℤ) ∧
        (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
          WalshPhysicalBandTableLoaded out
            (walshDenseSweepBandBase base blocks bands middleCap slices (2^k)
              (finTwoEquiv.symm right).val block.val band.val) good (table right block band)) ∧
        ∀ z < fr, Outside base (count*2^k) z → keep z → out z = μ z) := by
  intro side M slices middleCap bandWidth blocks bands count encBits bits V keep pinned table tick
    hFEnc hFDec hWEnc hWDec hCount hOutput hWP hWPOut hDst hTmp hDecDst hDP hEP hBC hAC hCtx
    hSide hBlockSize hKeep hPinCtx hPinSide hPinBlock hPinDP hPinEP hPinBC hPinAC
    hContext hSideData hBlockData hDPData hEPData hBCData hACData
  have hFr : fr ≤ lim.space := by omega
  refine walshDenseSweepLoaded_meets good table keep hEntry (by omega) hSpace hFr (by omega) hOutput hKeep ?_
  exact walshDenseSweepPhysicalRank_meets hn hs hsn hp original μ good hGood hFit hJob
    hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch he hPrepare hDense hInd hDiv hModCode
    hQuot hTransform hPow hLoop hStage hBlock hDepth hSpace hFEnc hFDec hWEnc hWDec hCount
    hOutput hWP hWPOut hDst hTmp hDecDst hDP hEP hBC hAC hCtx hSide hBlockSize hKeep
    hPinCtx hPinSide hPinBlock hPinDP hPinEP hPinBC hPinAC hContext hSideData hBlockData
    hDPData hEPData hBCData hACData

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepConcreteTrial` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

set_option maxHeartbeats 2500000 in
/-- Execute the full physical encoder trial on a fresh contiguous arena. The
only preloaded values used by the encoder are the two residue caches. -/
theorem walshDenseSweepConcreteTrial_meets {lim : Limits} {P : Program}
    {d entry pSetup pPowers pSweep pTables pContext pCount pSide pBlockTable
      pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock start bc ac k : ℕ}
    {x : OracleInst} [NeZero x.p] (original μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hTrial : P[entry]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlockTable))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlockTable : P[pBlockTable]? = some walshDenseSweepBlockTableBody)
    (hPower : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hEntry : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPowCode : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+8 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : start+x.n^13 ≤ lim.space) (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hBC : bc+x.n*x.n ≤ start) (hAC : ac+x.n*x.n ≤ start)
    (hBCData : ∀ i < x.n*x.n, μ (bc+i) = original (x.bc+i) % (x.p : ℤ))
    (hACData : ∀ i < x.n*x.n, μ (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) :
    let n := x.n
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let V := walshDenseUnitMagnitude n x.p
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    let tick := walshDenseBandRankedTime V x.p encBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V))+
      (172*Nat.log 2 (decodeV+1)+116*bits+1005)
    Meets lim P entry d [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
      a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
      ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table] μ
      (walshDenseSweepTrialTime (walshDenseSweepSetupTime blocks)
        (walshDenseSweepPowersTime bits encBits) (walshDenseSweepTime count tick)) (fun ret out =>
        ret = (count : ℤ) ∧
        (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
          WalshPhysicalBandTableLoaded out
            (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
              (finTwoEquiv.symm right).val block.val band.val) good
            ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
              right original good band.val)) ∧
        ∀ z < start, out z = μ z) := by
  intro n side M slices middleCap bandWidth blocks bands count decodeV bits encBits V a tick
  have hWidth : 0 < bandWidth := by
    have hc := Finset.card_pos.mpr hGood
    dsimp [bandWidth,selectorPhysicalBandWidth]
    positivity
  have hN : 0 < n := by omega
  have hShape := walshUnitLocatorDim_le (index := 0) hp hN hsn hpN
  have hK : k ≤ 4*(Nat.log 2 n+1) := by
    by_cases hk : 0 < k
    · have h := (oracleUnitPackedLayout x 0 hp).physicalBand_outerBits_lt good hk
        (Finset.card_pos.mpr hGood) hFit
      dsimp [n]
      omega
    · omega
  have hCard : count = Fintype.card (WalshPhysicalSweepVector good blocks bands) :=
    walshDenseSweepNativeCount_eq good blocks bands
  have hSlots : count*2^k ≤ n^11 := by
    rw [hCard]
    exact walshUnitDenseSweepTableSlots_le hn hs hsn hp hpN good hWidth hFit
  have hCount : count ≤ decodeV :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ)^k)).trans hSlots
  have hBlockBound := (Nat.le_mul_of_pos_right blocks (lt_min hs hN)).trans
    (walshNativeBlockCount_mul_cap_le hN hs)
  obtain ⟨hLocal,hFlat,hLocalWord,hFlatWord⟩ :=
    walshDenseSweepArena_limits hn hpN hBlockBound hK hSlots hSpacePoly hWord
  have hFr : a.free ≤ lim.space := (Nat.le_add_right ..).trans hLocal
  obtain ⟨hCtxEnd,hSideEnd,hBlockEnd,hDecPowEnd,hEncPowEnd,hWalshEnd,hEncEnd,hDecEnd,hTmpEnd,hOutput⟩ :=
    walshDenseSweepArena_fit start blocks bits encBits k (count*2^k)
  obtain ⟨hSB,hCS,hCB,hDC,hEC,hDE,hDS,hES,hDB,hEB⟩ :=
    walshDenseSweepArena_setupApart start blocks bits encBits k (count*2^k)
  obtain ⟨hPinCtx,hPinSide,hPinBlock,hPinDP,hPinEP⟩ :=
    walshDenseSweepArena_pinnedMetadata start blocks bits encBits k (count*2^k)
  have hPinBC := walshDenseSweepArena_pinnedInput (bits := bits) (encBits := encBits)
    (blocks := blocks) (k := k) (tableSlots := count*2^k) hBC
  have hPinAC := walshDenseSweepArena_pinnedInput (bits := bits) (encBits := encBits)
    (blocks := blocks) (k := k) (tableSlots := count*2^k) hAC
  have hTableApart := walshDenseSweepArena_tableApart start blocks bits encBits k (count*2^k)
  have hBlocks : 0 < blocks := by
    have hl := (walshNativeBlockCount_live (n := n) hs).2
    by_contra h
    have hz : walshNativeBlockCount n x.s = 0 := by dsimp [blocks] at h; omega
    rw [hz,zero_mul] at hl
    omega
  have hBands : 0 < bands := by
    have hl := (selectorPhysicalBandCount_pad (N := n*side) hWidth).1
    have hp' : 0 < n*side := Nat.mul_pos hN (oracleUnitSide_bounds hp).1
    by_contra h
    have hz : selectorPhysicalBandCount (n*side) bandWidth = 0 := by dsimp [bands] at h; omega
    change n*side ≤ selectorPhysicalBandCount (n*side) bandWidth*bandWidth at hl
    rw [hz,zero_mul] at hl
    omega
  have hMid : 0 < middleCap := by dsimp [middleCap]; positivity
  have hSlices : 0 < slices := by dsimp [slices]; exact Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
  have hAssoc : 2*blocks*bands*middleCap*slices = count := by dsimp [count]; ring
  have hBelow (z : ℕ) (hz : z < start) : z < a.free ∧ Outside a.table (count*2^k) z ∧
      walshDenseSweepKeeps a.walshPowers k a.encoderDescriptor a.temp a.decoderDescriptor z := by
    exact walshDenseSweepArena_pinnedInput (ptr := 0) (len := start) (by simp) z (Nat.zero_le _) (by simpa only [Nat.zero_add] using hz)
  have hBound (z : ℕ) (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hz).trans hSpace
  have hWide (z : ℕ) (hz : z ≤ n^28) : (z : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hz).trans hWord
  have hCountPoly : count ≤ n^28 := hCount.trans (Nat.pow_le_pow_right hN (by decide))
  have hPrefix (u v : ℕ) (hv : 0 < v) : u ≤ u*v := Nat.le_mul_of_pos_right u hv
  have hA : blocks*bands*middleCap*slices ≤ count := by
    rw [← hAssoc]
    calc
      _ = 1*blocks*bands*middleCap*slices := by simp
      _ ≤ _ := by gcongr; decide
  have hProd (u v w z : ℕ) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z) :
      u ≤ u*v*w*z :=
    (hPrefix u v hv).trans ((hPrefix _ w hw).trans (hPrefix _ z hz))
  have hBlocksWord : (blocks : ℤ) ≤ lim.word :=
    hWide _ ((hProd blocks bands middleCap slices hBands hMid hSlices).trans (hA.trans hCountPoly))
  have hBandsWord : (bands : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd bands blocks middleCap slices hBlocks hMid hSlices
    rw [Nat.mul_comm bands blocks] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hMiddleWord : (middleCap : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd middleCap bands blocks slices hBands hBlocks hSlices
    rw [show middleCap*bands*blocks = blocks*bands*middleCap by ring] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hSlicesWord : (slices : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd slices bands blocks middleCap hBands hBlocks hMid
    rw [show slices*bands*blocks*middleCap = blocks*bands*middleCap*slices by ring] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hBandWidth : bandWidth = slices*2^k := by
    dsimp [bandWidth,slices,selectorPhysicalBandWidth]
    rw [show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
    ring
  have hSliceCount : slices ≤ count := by
    have hh := hProd slices bands blocks middleCap hBands hBlocks hMid
    rw [show slices*bands*blocks*middleCap = blocks*bands*middleCap*slices by ring] at hh
    exact hh.trans hA
  have hBandWidthWord : (bandWidth : ℤ) ≤ lim.word :=
    hWide _ ((hBandWidth ▸ Nat.mul_le_mul_right (2^k) hSliceCount).trans
      (hSlots.trans (Nat.pow_le_pow_right hN (by decide))))
  have hLengthWord : ((2^k : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^k ≤ slices*2^k := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^k) hSlices
    rw [← hBandWidth] at hh
    exact (Nat.cast_le.mpr hh).trans hBandWidthWord
  have hNPow : n ≤ n^28 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 28 by decide)
  have hPPow : x.p ≤ n^28 := hpN.trans (Nat.pow_le_pow_right hN (by decide))
  have hStart : start ≤ a.free := by dsimp [a,walshDenseSweepArena]; omega
  have hScale : 256*n ≤ n^28 := calc
    _ ≤ n^8*n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 8)
    _ = n^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hN (by decide)
  have hLog := Nat.log_le_self 2 n
  have hBits := (walshDenseFlatDecoder_log hN).1
  have hBitsWord : (bits : ℤ) ≤ lim.word := hWide _ (by change walshDenseUnitDivBits (n^11) ≤ _; omega)
  have hEncBitsWord : (encBits : ℤ) ≤ lim.word := hWide _ (by dsimp [encBits,walshDenseUnitDivBits]; omega)
  have hKWord : (k : ℤ) ≤ lim.word := hWide _ (by omega)
  have hPowHead (z : ℕ) (hz : 0 < z) : 2^(walshDenseUnitDivBits z) ≤ 2*z := by
    rw [walshDenseUnitDivBits,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hz))
  have hDecPowWord : ((2^bits : ℕ) : ℤ) ≤ lim.word := by
    apply hWide
    exact (hPowHead decodeV (by dsimp [decodeV]; positivity)).trans (by
      calc
        2*decodeV ≤ n*decodeV := Nat.mul_le_mul_right _ hn
        _ = n^12 := by dsimp [decodeV]; ring
        _ ≤ _ := Nat.pow_le_pow_right hN (by decide))
  have hEncPowWord : ((2^encBits : ℕ) : ℤ) ≤ lim.word :=
    hWide _ ((hPowHead n hN).trans (by omega))
  have hSmall : (12 : ℤ) ≤ lim.word := by
    have h := hWide 12 (by omega)
    exact h
  have hSetupFit : ∀ z ∈ walshDenseSweepContextWords slices middleCap bands blocks a.free
      a.decoderPowers bits a.decoderDescriptor side n x.p a.encoderPowers encBits a.temp
      (2^k) k a.sideTable a.blockTable a.walshPowers bandWidth a.encoderDescriptor, |z| ≤ lim.word := by
    intro z hz
    simp only [walshDenseSweepContextWords,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    any_goals exact hSlicesWord
    any_goals exact hMiddleWord
    any_goals exact hBandsWord
    any_goals exact hBlocksWord
    any_goals exact hBitsWord
    any_goals exact hEncBitsWord
    any_goals exact hKWord
    any_goals exact hLengthWord
    any_goals exact hBandWidthWord
    any_goals exact hWide n hNPow
    any_goals exact hWide x.p hPPow
    any_goals exact hWide side ((oracleUnitSide_bounds hp).2.1.trans hPPow)
    all_goals exact hBound _ (by dsimp [a,walshDenseSweepArena] at hFr ⊢; omega)
  have hBase : (a.table : ℤ) ≤ lim.word := hBound _ (by dsimp [a,walshDenseSweepArena] at hFr ⊢; omega)
  refine walshDenseSweepTrialPrepared_meets hTrial hSetup hTables hContext hCountCode hSide
    hBlockTable hPower hPowCode hN hBase hSmall (hDecPowEnd.trans hFr) (hEncPowEnd.trans hFr) hDC hDE hEC hDS hES hDB hEB
    hDecPowWord hEncPowWord hBands hMid hSlices hs (hWide _ (hsn.trans hNPow))
    (hBound _ (by omega)) (hBound _ (by omega)) (hSideEnd.trans hFr) (hBlockEnd.trans hFr) (hCtxEnd.trans hFr) hSB hCS hCB
    hSpace (by omega) (by omega) hSetupFit (by rw [hAssoc]; exact hWide _ hCountPoly) ?_
  intro mem hCtx hSideData hBlockData hDec hEnc hKeep
  rw [hAssoc]
  have hCached (ptr i : ℕ) (hPtr : ptr+n*n ≤ start) (hi : i < n*n) : mem (ptr+i) = μ (ptr+i) := by
    have hh : ptr+i < start := by omega
    apply hKeep <;> dsimp [a,walshDenseSweepArena,Outside] <;> omega
  refine (walshDenseSweepPhysicalLoaded_meets (decodeV := decodeV) (bc := bc) (ac := ac)
    (d := d+1) hN hs hsn hp original mem good hGood hFit hEntry hJob hDecode hDecodeDiv hDecodeMod
    hDecodeQuot hLaunch he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPowCode hLoop hStage
    hBlock (by omega) hSpace hLocal hFlat hLocalWord hFlatWord hCount hOutput.le hWalshEnd hTableApart
    hEncEnd hTmpEnd hDecEnd hDecPowEnd hEncPowEnd (hBC.trans hStart) (hAC.trans hStart) hCtxEnd hSideEnd hBlockEnd
    (fun z _ hz => walshDenseSweepArena_keepsTable start blocks bits encBits k (count*2^k) z
      (by unfold Outside at hz; omega))
    hPinCtx hPinSide hPinBlock hPinDP hPinEP hPinBC hPinAC hCtx hSideData hBlockData hDec hEnc
    (fun i hi => (hCached bc i hBC hi).trans (hBCData i hi))
    (fun i hi => (hCached ac i hAC hi).trans (hACData i hi))).mono le_rfl ?_
  intro ret out hOut
  refine ⟨hOut.1,hOut.2.1,?_⟩
  intro z hz
  obtain ⟨hFree,hTable,hKeepZ⟩ := hBelow z hz
  refine (hOut.2.2 z hFree hTable hKeepZ).trans ?_
  apply hKeep <;> dsimp [a,walshDenseSweepArena,Outside] <;> omega

/-- The executable table setup and native dense sweep together fit the
witness's charged high encoder budget. -/
theorem walshWitnessDenseSweepConcreteTrialFuel_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      let V := walshDenseUnitMagnitude n x.p
      let divBits := walshDenseUnitDivBits n
      let decodeV := n^11
      let bits := walshDenseUnitDivBits decodeV
      let adapterTime := 172*Nat.log 2 (decodeV+1)+116*bits+1005
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshDenseSweepTrialTime (walshDenseSweepSetupTime (walshNativeBlockCount n x.s))
        (walshDenseSweepPowersTime bits divBits)
        (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime)) : ℝ) ≤
        C*(n : ℝ)^rate := by
  obtain ⟨C,hC,hBound⟩ := walshWitnessDenseSweepTrialFuel_saved cutoff gapBits 395 hcut hgap
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro x hp factors index hx hp' hs hProd hLen hPool M k good bands I V divBits decodeV bits
    adapterTime phase rate
  have hn' : 0 < n := by omega
  have hBits : bits ≤ 11*(Nat.log 2 n+1) := (walshDenseFlatDecoder_log hn').1
  have hLog : Nat.log 2 (decodeV+1) ≤ 11*(Nat.log 2 n+1) :=
    (walshDenseSweepFlatBits (n := n) (j := decodeV) le_rfl).2
  have hAdapter : adapterTime ≤ (3778+395)*(Nat.log 2 n+1) := by
    dsimp only [adapterTime]
    omega
  have hPow : walshDenseSweepPowersTime bits divBits ≤
      walshDenseSweepPowersTime (11*(Nat.log 2 n+1)) divBits := by
    unfold walshDenseSweepPowersTime powTableTime
    omega
  have hScan : walshDenseSweepTime (Fintype.card I)
      (walshDenseBandRankedTime V x.p divBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime) ≤
      walshDenseSweepTime (Fintype.card I)
      (walshDenseBandRankedTime V x.p divBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+
        (3778+395)*(Nat.log 2 n+1)) := by
    unfold walshDenseSweepTime
    gcongr
  refine le_trans ?_ (hBound x hp factors index hx hp' hs hProd hLen hPool)
  exact_mod_cast (show walshDenseSweepTrialTime _ _ _ ≤ walshDenseSweepTrialTime _ _ _ from by
    unfold walshDenseSweepTrialTime
    gcongr)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepRawTrial` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Prefix the concrete dense trial with signed residue scans. The two raw
source pointers and cache scratch pointer extend the trial's ordinary ABI. -/
def walshDenseSweepRawTrialBody (pCache pTrial : ℕ) : Stmt :=
  .call pCache [v 25,v 26,v 4,v 5,v 1,v 15,v 27] 28 ;;
  .call pTrial [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 0

def walshDenseSweepRawTrialTime (n U trial : ℕ) : ℕ :=
  walshTrialCacheTime n U+trial+40

set_option maxHeartbeats 2000000 in
theorem walshDenseSweepRawTrial_meets {lim : Limits} {P : Program}
    {d entry pCache pResidues pCacheMod pTrial pSetup pPowers pSweep pTables pContext pCount pSide pBlockTable
      pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock cacheStart k : ℕ}
    {x : OracleInst} [NeZero x.p] (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hRaw : P[entry]? = some (walshDenseSweepRawTrialBody pCache pTrial))
    (hCache : P[pCache]? = some (walshTrialCacheBody pResidues))
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pCacheMod))
    (hCacheMod : P[pCacheMod]? = some emodBody)
    (hTrial : P[pTrial]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlockTable))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlockTable : P[pBlockTable]? = some walshDenseSweepBlockTableBody)
    (hPower : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hEntry : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPowCode : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+9 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n))) :
    let n := x.n
    let bc := cacheStart
    let ac := cacheStart+n*n
    let start := cacheStart+2*(n*n)
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let V := walshDenseUnitMagnitude n x.p
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    let tick := walshDenseBandRankedTime V x.p encBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget encBits V))+
      (172*Nat.log 2 (decodeV+1)+116*bits+1005)
    Meets lim P entry d [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
      a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
      ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table,x.bc,x.ac,start] μ
      (walshDenseSweepRawTrialTime n x.U (walshDenseSweepTrialTime (walshDenseSweepSetupTime blocks)
        (walshDenseSweepPowersTime bits encBits) (walshDenseSweepTime count tick))) (fun ret out =>
        ret = (count : ℤ) ∧
        (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
          WalshPhysicalBandTableLoaded out
            (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
              (finTwoEquiv.symm right).val block.val band.val) good
            ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
              right μ good band.val)) ∧
        ∀ z < cacheStart, out z = μ z) := by
  intro n bc ac start side M slices middleCap bandWidth blocks bands count decodeV bits encBits V a tick
  have hBCEnd : bc+n*n ≤ start := by dsimp [bc,start]; omega
  have hACEnd : ac+n*n ≤ start := by dsimp [ac,start]; omega
  have hBCSource : Apart x.bc (n*n) bc (n*n) := Or.inl hPre.belowBC
  have hACSource : Apart x.ac (n*n) ac (n*n) := Or.inl (hPre.belowAC.trans (Nat.le_add_right ..))
  have hACLeft : Apart x.ac (n*n) bc (n*n) := Or.inl hPre.belowAC
  have hCacheApart : Apart bc (n*n) ac (n*n) := Or.inl le_rfl
  have hPreStart : x.toTriInst.Pre μ start := hPre.mono (by dsimp [start]; omega)
  have hCacheRun := walshTrialCache_native_meets (d := d+1) (μ := μ) hCache hResidues hCacheMod
    (by omega) hPreStart hCachePre hBCEnd hACEnd hBCSource hACSource hACLeft hCacheApart
  have hSpaceStart : start+n^13 ≤ lim.space := hSpacePoly
  apply Meets.of_body hRaw
  unfold walshDenseSweepRawTrialBody walshDenseSweepRawTrialTime
  refine Ends.callToThen hCacheRun ?_ (by light_side) (by omega) (by dsimp only [n]; light_time)
  intro r mid hCacheReady
  obtain ⟨hBCData,hACData,hKeep⟩ := hCacheReady
  have hTrialRun := walshDenseSweepConcreteTrial_meets (d := d+1) μ mid hn hs hsn hp hpN good hGood hFit
    hTrial hSetup hTables hContext hCountCode hSide hBlockTable hPower hEntry hJob hDecode hDecodeDiv
    hDecodeMod hDecodeQuot hLaunch he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPowCode
    hLoop hStage hBlock (by omega) hSpace hSpaceStart hWord hBCEnd hACEnd hBCData hACData
  let trialTime := walshDenseSweepTrialTime (walshDenseSweepSetupTime blocks)
    (walshDenseSweepPowersTime bits encBits) (walshDenseSweepTime count tick)
  refine Ends.callTo hTrialRun ?_ ?_ (by omega) ?_
  · intro ret out h
    refine ⟨h.1,h.2.1,?_⟩
    intro z hz
    exact (h.2.2 z (by dsimp [start]; omega)).trans
      (hKeep z (by dsimp [start]; omega) (Or.inl hz) (Or.inl (hz.trans_le (Nat.le_add_right ..))))
  · constructor
    · intro e he'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
      rcases he' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact True.intro
    · rfl
  · change 27 + trialTime ≤ walshTrialCacheTime n x.U+trialTime+40 - (9+walshTrialCacheTime x.n x.U)
    dsimp only [n]
    omega

theorem walshWitnessDenseSweepRawTrialFuel_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index : ℕ),
      x.n = n → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      let V := walshDenseUnitMagnitude n x.p
      let divBits := walshDenseUnitDivBits n
      let decodeV := n^11
      let bits := walshDenseUnitDivBits decodeV
      let adapterTime := 172*Nat.log 2 (decodeV+1)+116*bits+1005
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshDenseSweepRawTrialTime n x.U (walshDenseSweepTrialTime (walshDenseSweepSetupTime (walshNativeBlockCount n x.s))
        (walshDenseSweepPowersTime bits divBits)
        (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime))) : ℝ) ≤
        K*(n : ℝ)^rate := by
  obtain ⟨Kt,hKt,hTrial⟩ := walshWitnessDenseSweepConcreteTrialFuel_saved cutoff gapBits hcut hgap
  obtain ⟨Kc,hKc,hCache⟩ := walshTrialCacheTime_polynomial_weights C A hC hA
  refine ⟨Kt+Kc,by positivity,?_⟩
  filter_upwards [hTrial,eventually_ge_atTop (1 : ℕ)] with n hTrial hn
  intro x hp factors index hx hU hp' hs hProd hLen hPool M k good bands I V divBits decodeV bits
    adapterTime phase rate
  have ht := hTrial x hp factors index hx hp' hs hProd hLen hPool
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hr := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hr' : (21/10 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := (hCache n x.U hn hU).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hr') hKc)
  let t := walshDenseSweepTrialTime (walshDenseSweepSetupTime (walshNativeBlockCount n x.s))
      (walshDenseSweepPowersTime bits divBits)
      (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime))
  change (t : ℝ) ≤ Kt*(n : ℝ)^rate at ht
  change (walshDenseSweepRawTrialTime n x.U t : ℝ) ≤ (Kt+Kc)*(n : ℝ)^rate
  unfold walshDenseSweepRawTrialTime
  push_cast at hc ⊢
  nlinarith only [ht,hc]

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRawTrialInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The raw dense trial fills its two caches before passing control to
the metadata and sweep trial. -/
theorem oracleLightDenseSweepRawTrial_initialized
    {lim : Limits} {P : Program} {d t pCache pResidues pMod pTrial : ℕ}
    {trial : Stmt} {σ out : State} {ready : Set ℤ} {Q : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hCache : P[pCache]? = some (walshTrialCacheBody pResidues))
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (hMod : P[pMod]? = some emodBody)
    (hTrial : P[pTrial]? = some trial)
    (h : Exec lim P d (walshDenseSweepRawTrialBody pCache pTrial) σ out t)
    (hBC : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1*σ.loc 1 → σ.loc 25+i ∈ ready)
    (hAC : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1*σ.loc 1 → σ.loc 26+i ∈ ready)
    (hContinue : ∀ {cached after : State} {cacheWork work : ℕ} {r : Set ℤ},
      OracleNativeInitializedExec lim P (d+1) (walshTrialCacheBody pResidues)
        ⟨frame [σ.loc 25,σ.loc 26,σ.loc 4,σ.loc 5,σ.loc 1,σ.loc 15,σ.loc 27],σ.mem⟩
        cached cacheWork ready r →
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 1*σ.loc 1 → σ.loc 4+i ∈ r) →
      (∀ i : ℤ, 0 ≤ i → i < σ.loc 1*σ.loc 1 → σ.loc 5+i ∈ r) →
      Exec lim P (d+1) trial ⟨frame ((List.range 25).map σ.loc),cached.mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) trial
        ⟨frame ((List.range 25).map σ.loc),cached.mem⟩ after work r next ∧
        Q (after.loc 0) after.mem next) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepRawTrialBody pCache pTrial)
      σ out t ready final ∧ Q (out.loc 0) out.mem final := by
  unfold walshDenseSweepRawTrialBody at h ⊢
  cases h with
  | seq hc ht =>
    cases hc with
    | call hc hBody hDepth hRun =>
      rw [hCache,Option.some.injEq] at hBody
      cases hBody
      obtain ⟨r,hCached,hLeft,hRight⟩ :=
        walshTrialCache_initialized hMod hResidues hRun hBC hAC
      cases ht with
      | call ht hBody hDepth' hRun =>
        rw [hTrial,Option.some.injEq] at hBody
        cases hBody
        have hTrialRun := hRun
        simp [Expr.val,Function.update_of_ne] at hTrialRun
        obtain ⟨next,hNext,hPost⟩ := hContinue hCached hLeft hRight hTrialRun
        refine ⟨next,.seq (.call hc (oracleLightDenseTrialRegisterArgs (by decide) _ _) hCache hDepth hCached)
          (.call ht (oracleLightDenseTrialRegisterArgs (by decide) _ _) hTrial hDepth' ?_),hPost⟩
        have hRange : List.range 25 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] := by decide
        simpa [hRange,Expr.val,Function.update_of_ne] using hNext

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRawPhysicalTrialInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 2200000 in
/-- The raw physical trial authenticates both caches from the original
matrix, then passes its exact concrete arena and live cache spans to
the initialized physical sweep. The original prefix stays protected. -/
theorem oracleLightDenseSweepRawPhysicalTrial_initialized {lim : Limits} {P : Program}
    {d entry pCache pResidues pCacheMod pTrial pSetup pPowers pSweep pTables pContext pCount pSide pBlockTable
      pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock cacheStart k : ℕ}
    {x : OracleInst} [NeZero x.p] {t : ℕ} {out : State} {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hRaw : P[entry]? = some (walshDenseSweepRawTrialBody pCache pTrial))
    (hCache : P[pCache]? = some (walshTrialCacheBody pResidues))
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pCacheMod))
    (hCacheMod : P[pCacheMod]? = some emodBody)
    (hTrial : P[pTrial]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlockTable))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlockTable : P[pBlockTable]? = some walshDenseSweepBlockTableBody)
    (hPower : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hEntry : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPowCode : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+9 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n))) :
    let n := x.n
    let bc := cacheStart
    let ac := cacheStart+n*n
    let start := cacheStart+2*(n*n)
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    let args : List ℤ := [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
      a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
      ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table]
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.bc : ℤ)+i ∈ ready) →
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.ac : ℤ)+i ∈ ready) →
    (∀ {cached : ℕ → ℤ} {after : State} {work : ℕ} {r : Set ℤ},
      (∀ i < n*n, cached (bc+i) = μ (x.bc+i) % (x.p : ℤ)) →
      (∀ i < n*n, cached (ac+i) = (-μ (x.ac+i)) % (x.p : ℤ)) →
      oracleLightDenseSpan r (bc : ℤ) ((n*n : ℕ) : ℤ) →
      oracleLightDenseSpan r (ac : ℤ) ((n*n : ℕ) : ℤ) →
      Exec lim P (d+1) (walshDenseSweepTrialBody pSetup pPowers pSweep)
        ⟨frame args,cached⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1)
        (walshDenseSweepTrialBody pSetup pPowers pSweep) ⟨frame args,cached⟩ after work r next ∧
        oracleLightDenseSpan next (a.table : ℤ) ((count*2^k : ℕ) : ℤ)) →
    Exec lim P d (walshDenseSweepRawTrialBody pCache pTrial)
      ⟨frame (args ++ [(x.bc : ℤ),x.ac,start]),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepRawTrialBody pCache pTrial)
      ⟨frame (args ++ [(x.bc : ℤ),x.ac,start]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final (a.table : ℤ) ((count*2^k : ℕ) : ℤ) ∧
      out.loc 0 = (count : ℤ) ∧
      (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
        WalshPhysicalBandTableLoaded out.mem
          (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
            (finTwoEquiv.symm right).val block.val band.val) good
          ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
            right μ good band.val)) ∧
      ∀ z < cacheStart, out.mem z = μ z := by
  intro n bc ac start side M slices middleCap bandWidth blocks bands count decodeV bits encBits a args
    hSourceBC hSourceAC hPhysical hRun
  have hBCEnd : bc+n*n ≤ start := by dsimp [bc,start]; omega
  have hACEnd : ac+n*n ≤ start := by dsimp [ac,start]; omega
  have hBCSource : Apart x.bc (n*n) bc (n*n) := Or.inl hPre.belowBC
  have hACSource : Apart x.ac (n*n) ac (n*n) := Or.inl (hPre.belowAC.trans (Nat.le_add_right ..))
  have hACLeft : Apart x.ac (n*n) bc (n*n) := Or.inl hPre.belowAC
  have hCacheApart : Apart bc (n*n) ac (n*n) := Or.inl le_rfl
  have hPreStart : x.toTriInst.Pre μ start := hPre.mono (by dsimp [start]; omega)
  have hCacheSpec := walshTrialCache_native_meets (d := d+1) (μ := μ)
    hCache hResidues hCacheMod (by omega) hPreStart hCachePre hBCEnd hACEnd hBCSource
    hACSource hACLeft hCacheApart
  obtain ⟨final,hTracked,hSpan⟩ := oracleLightDenseSweepRawTrial_initialized
    (Q := fun _ _ z => oracleLightDenseSpan z (a.table : ℤ) ((count*2^k : ℕ) : ℤ))
    hCache hResidues hCacheMod hTrial hRun
    (by simpa [frame,args,Nat.cast_mul] using hSourceBC)
    (by simpa [frame,args,Nat.cast_mul] using hSourceAC) (by
      intro cached after work time r hTrackedCache hLeft hRight hTrialRun
      obtain ⟨_,hLinked,ref,spent,hRef,_,hPost⟩ := hCacheSpec
      rw [hCache,Option.some.injEq] at hLinked
      cases hLinked
      have hCached : Exec lim P (d+1) (walshTrialCacheBody pResidues)
          ⟨frame [x.bc,x.ac,bc,ac,n,x.p,start],μ⟩ cached work := by
        simpa [frame,args] using hTrackedCache.exec
      obtain ⟨hSame,_⟩ := oracleNativeExec_unique hRef hCached
      rw [hSame] at hPost
      obtain ⟨hLeftValues,hRightValues,_⟩ := hPost
      have hRange : (List.range 25).map (frame (args ++ [(x.bc : ℤ),x.ac,start])) = args := by
        have hIndices : List.range 25 =
            [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] := by decide
        simp [hIndices,args,frame]
      rw [hRange] at hTrialRun ⊢
      exact hPhysical hLeftValues hRightValues
        (by simpa [oracleLightDenseSpan,args,frame,Nat.cast_mul] using hLeft)
        (by simpa [oracleLightDenseSpan,args,frame,Nat.cast_mul] using hRight) hTrialRun)
  have hRawSpec := walshDenseSweepRawTrial_meets (d := d) μ hn hs hsn hp hpN good hGood hFit
    hRaw hCache hResidues hCacheMod hTrial hSetup hTables hContext hCountCode hSide hBlockTable
    hPower hEntry hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch he hPrepare hDense hInd
    hDiv hModCode hQuot hTransform hPowCode hLoop hStage hBlock hDepth hSpace hSpacePoly hWord hPre hCachePre
  obtain ⟨_,hLinked,ref,spent,hRef,_,hPost⟩ := hRawSpec
  rw [hRaw,Option.some.injEq] at hLinked
  cases hLinked
  obtain ⟨hSame,_⟩ := oracleNativeExec_unique hRef hRun
  rw [hSame] at hPost
  exact ⟨final,hTracked,hSpan,hPost⟩

/-- The initialized contiguous trial output covers the exact addresses
used by the physical per-band coefficient lookup. -/
theorem oracleLightDenseSweepPhysicalCell_initialized {M k blocks bands base : ℕ}
    {ready : Set ℤ} (good : Finset (WalshBandBlock M k))
    (right : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k)
      (2^k) (finTwoEquiv.symm right).val block.val band.val
    oracleLightDenseSpan ready (base : ℤ) ((count*2^k : ℕ) : ℤ) →
    (walshPhysicalBandCell bandBase good Q normal freq middle : ℤ) ∈ ready := by
  intro count bandBase hReady
  let j := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).val
  let f := (walshWordIndex k freq).val
  have hj : j < count := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).isLt
  have hf : f < 2^k := (walshWordIndex k freq).isLt
  have hOff : j*2^k+f < count*2^k := calc
    _ < j*2^k+2^k := Nat.add_lt_add_left hf _
    _ = (j+1)*2^k := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hj
  have hCell : base+j*2^k+f = walshPhysicalBandCell bandBase good Q normal freq middle := by
    rw [show j = _ from walshDenseSweepNativeCoordinates_val good blocks bands right block band Q normal middle]
    exact walshDenseSweep_cell good base blocks bands (finTwoEquiv.symm right) block band Q normal freq middle
  rw [← hCell]
  have h := hReady ((j*2^k+f : ℕ) : ℤ) (by positivity) (by exact_mod_cast hOff)
  simpa only [Nat.cast_add,add_assoc] using h

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalLookupInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- The physical read uses three descriptor words and exactly the table
address computed from them and the two supplied ranks. -/
theorem oracleLightWalshPhysicalBandLookup_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hContext : OracleWalshInitializedRange r (a.loc 0) 3)
    (hCell : a.mem (a.loc 0).toNat + a.loc 1*a.mem (a.loc 0+1).toNat +
      a.mem (a.loc 0+2).toNat + a.loc 2 ∈ r)
    (h : Exec lim P d walshPhysicalBandLookupBody a b t) :
    OracleNativeInitializedExec lim P d walshPhysicalBandLookupBody a b t r r := by
  unfold walshPhysicalBandLookupBody at h ⊢
  cases h with
  | set hSafe =>
    have h0 : a.loc 0 ∈ r := by simpa using hContext 0 (by decide) (by decide)
    have h1 := hContext 1 (by decide) (by decide)
    have h2 := hContext 2 (by decide) (by decide)
    exact .set hSafe (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h0,h1,h2] using hCell)

/-- The physical lookup consumes the exact authenticated cell for its middle and suffix. -/
theorem oracleLightWalshPhysicalBandLookup_fromCell_initialized
    {lim : Limits} {P : Program} {d t ctx M k bandBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    (μ ctx = (bandBase : ℤ)) →
    (μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ)) →
    (μ (ctx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ)) →
    OracleWalshInitializedRange r ctx 3 →
    (walshPhysicalBandCell bandBase good Q normal freq middle : ℤ) ∈ r →
    Exec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t →
    OracleNativeInitializedExec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t r r := by
  intro hBase hWidth hSlice hContext hCell h
  apply oracleLightWalshPhysicalBandLookup_initialized (by simpa [frame] using hContext) _ h
  have hAddr1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hAddr2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast,hAddr1,hAddr2,hBase,hWidth,hSlice]
  unfold walshPhysicalBandCell at hCell
  rw [selectorPhysicalSortedSuffixRank_val,← selectorPhysicalGoodRank_val] at hCell
  push_cast at hCell
  simpa [Nat.cast_add,Nat.cast_mul,add_assoc,pow_mul] using hCell

theorem oracleLightWalshPhysicalBandLookup_fromCellOf_initialized
    {lim : Limits} {P : Program} {d t ctx M k bandBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    (μ ctx = (bandBase : ℤ)) →
    (μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ)) →
    (μ (ctx+2) = (((order Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ)) →
    OracleWalshInitializedRange r ctx 3 →
    (walshPhysicalBandCellOf bandBase order Q normal freq middle : ℤ) ∈ r →
    Exec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t →
    OracleNativeInitializedExec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t r r := by
  intro hBase hWidth hSlice hContext hCell h
  apply oracleLightWalshPhysicalBandLookup_initialized (by simpa [frame] using hContext) _ h
  have hAddr1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hAddr2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast,hAddr1,hAddr2,hBase,hWidth,hSlice]
  unfold walshPhysicalBandCellOf at hCell
  rw [selectorPhysicalSuffixRankOf_val] at hCell
  push_cast at hCell
  simpa [Nat.cast_add,Nat.cast_mul,add_assoc,pow_mul] using hCell

/-- The exact physical table cell is live in the initialized contiguous
output of the dense sweep. -/
theorem oracleLightWalshPhysicalBandLookup_fromSweep_initialized
    {lim : Limits} {P : Program} {d t ctx M k blocks bands base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (right : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k)
      (2^k) (finTwoEquiv.symm right).val block.val band.val
    (μ ctx = (bandBase : ℤ)) →
    (μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ)) →
    (μ (ctx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ)) →
    OracleWalshInitializedRange r ctx 3 →
    oracleLightDenseSpan r (base : ℤ) ((count*2^k : ℕ) : ℤ) →
    Exec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t →
    OracleNativeInitializedExec lim P d walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M middle).val,(walshWordIndex k freq).val],μ⟩ out t r r := by
  intro count bandBase hBase hWidth hSlice hContext hTable h
  exact oracleLightWalshPhysicalBandLookup_fromCell_initialized good Q normal freq middle
    hBase hWidth hSlice hContext
    (oracleLightDenseSweepPhysicalCell_initialized good right block band Q normal freq middle hTable) h

/-- Construct the live three-word physical lookup descriptor from an
initialized native route record. -/
theorem oracleLightWalshPhysicalLookupPrepare_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hRoute : OracleWalshInitializedRange r (a.loc 0) 3)
    (h : Exec lim P d walshPhysicalLookupPrepareBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshPhysicalLookupPrepareBody a b t r r' ∧
      OracleWalshInitializedRange r' (a.loc 11) 3 := by
  unfold walshPhysicalLookupPrepareBody at h ⊢
  cases h with | seq hBase h =>
  cases hBase with | set hBaseSafe =>
  cases h with | seq hSlice h =>
  cases hSlice with | set hSliceSafe =>
  cases h with | seq hStore0 h =>
  cases hStore0 with | store hs0 hv0 hAddr0 =>
  cases h with | seq hStore1 h =>
  cases hStore1 with | store hs1 hv1 hAddr1 =>
  cases h with | seq hStore2 hRet =>
  cases hStore2 with | store hs2 hv2 hAddr2 =>
  cases hRet with | set hRet =>
  have h0 : a.loc 0 ∈ r := by simpa using hRoute 0 (by decide) (by decide)
  have h1 : a.loc 0+1 ∈ r := hRoute 1 (by decide) (by decide)
  have h2 : a.loc 0+2 ∈ r := hRoute 2 (by decide) (by decide)
  refine ⟨_,.seq (.set hBaseSafe ?_) (.seq (.set hSliceSafe ?_)
    (.seq (.store hs0 hv0 hAddr0 (by trivial) (by trivial))
      (.seq (.store hs1 hv1 hAddr1 (by trivial) (by trivial))
        (.seq (.store hs2 hv2 hAddr2 (by trivial) (by trivial)) (.set hRet (by trivial)))))),?_⟩
  · simp [OracleNativeExpressionReads,Expr.val,h0]
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,h1,h2]
  · intro j hj hlt
    simp only [Expr.val,Op.eval,
      Set.mem_insert_iff]
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl|rfl|rfl <;> simp


/-- A translation miss does not enter the table reader. On a match the
actual sink receives the packed original rank and unchanged frequency. -/
theorem oracleLightWalshTranslationPairGate_initialized
    {lim : Limits} {P : Program} {d t pSink : ℕ} {a b : State} {r : Set ℤ}
    {sink : Stmt} (hSink : P[pSink]? = some sink)
    (hLeft : a.loc 3+a.loc 0 ∈ r) (hRight : a.loc 4+a.loc 1 ∈ r)
    (h : Exec lim P d (walshTranslationPairGateBody pSink) a b t)
    (hRead : ∀ out work,
      a.mem (a.loc 3+a.loc 0).toNat = a.loc 5 →
      a.mem (a.loc 4+a.loc 1).toNat = a.loc 6 →
      Exec lim P (d+1) sink ⟨frame [a.loc 8,a.loc 1+a.loc 2*a.loc 0,a.loc 7],a.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) sink
        ⟨frame [a.loc 8,a.loc 1+a.loc 2*a.loc 0,a.loc 7],a.mem⟩ out work r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationPairGateBody pSink) a b t r final := by
  unfold walshTranslationPairGateBody at h ⊢
  have hrL : OracleNativeConditionReads a r (M (v 3 +' v 0) =' v 5) :=
    ⟨⟨⟨trivial,trivial⟩,hLeft⟩,trivial⟩
  have hrR : OracleNativeConditionReads a r (M (v 4 +' v 1) =' v 6) :=
    ⟨⟨⟨trivial,trivial⟩,hRight⟩,trivial⟩
  cases h with
  | iteFalse hs hc hSet =>
    cases hSet with | set hs' => exact ⟨r,.iteFalse hs hc hrL (.set hs' (by trivial))⟩
  | iteTrue hs hc hInner =>
    cases hInner with
    | iteFalse hs' hc' hSet =>
      cases hSet with | set hs'' => exact ⟨r,.iteTrue hs hc hrL (.iteFalse hs' hc' hrR (.set hs'' (by trivial)))⟩
    | iteTrue hs' hc' hCall =>
      cases hCall with
      | call hArgs hProc hDepth hRun =>
        rw [hSink,Option.some.injEq] at hProc
        cases hProc
        obtain ⟨final,hTrack⟩ := hRead _ _ hc hc' hRun
        exact ⟨final,.iteTrue hs hc hrL (.iteTrue hs' hc' hrR
          (.call hArgs (by simp [OracleNativeExpressionReads]) hSink hDepth hTrack))⟩

/-- The prepared reader passes its actual new descriptor interval to the
raw lookup continuation. -/
theorem oracleLightWalshPreparedPhysicalLookup_initialized
    {lim : Limits} {P : Program} {d t pPrepare pLookup : ℕ} {a b : State} {r : Set ℤ}
    {lookup : Stmt} (hPrep : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some lookup)
    (hRoute : OracleWalshInitializedRange r (a.loc 0) 3)
    (h : Exec lim P d (walshPreparedPhysicalLookupBody pPrepare pLookup) a b t)
    (hRead : ∀ prepared after tp tl ready,
      Exec lim P d (.call pPrepare ([0,1,2,3,4,5,6,7,8,9,10,11,12].map v) 23) a prepared tp →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 11) 3 →
      Exec lim P (d+1) lookup ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),prepared.mem⟩ after tl →
      ∃ final, OracleNativeInitializedExec lim P (d+1) lookup
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),prepared.mem⟩ after tl ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshPreparedPhysicalLookupBody pPrepare pLookup) a b t r final := by
  unfold walshPreparedPhysicalLookupBody at h ⊢
  cases h with
  | seq hPrepare hCall =>
    have hPrepExec := hPrepare
    cases hPrepare with
    | call hs hCode hd hPrepareRun =>
      rw [hPrep,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨ready,hTrack,hDst⟩ := oracleLightWalshPhysicalLookupPrepare_initialized
        (by simpa [frame,Expr.val] using hRoute) hPrepareRun
      cases hCall with
      | call hs' hCode' hd' hRun =>
        rw [hLookup,Option.some.injEq] at hCode'
        cases hCode'
        have hArgs (value : ℤ) (mem : ℕ → ℤ) : (([13,14,15,16,17,18,19,20,21,22].map v).map
            (·.val ⟨Function.update a.loc 23 value,mem⟩)) =
            [13,14,15,16,17,18,19,20,21,22].map a.loc := by
          simp [Expr.val,Function.update_of_ne]
        rw [hArgs] at hRun
        obtain ⟨final,hTail⟩ := hRead _ _ _ _ ready hPrepExec hTrack.keeps
          (by simpa [frame,Expr.val] using hDst) hRun
        refine ⟨final,.seq (.call hs ?_ hPrep hd hTrack) (.call hs' ?_ hLookup hd' ?_)⟩
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · rw [hArgs]
          exact hTail


private theorem walshMiddleXorDrop_initialized
    {lim : Limits} {P : Program} {d t arg : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d (walshMiddleXorDropBody arg) a b t) :
    OracleNativeInitializedExec lim P d (walshMiddleXorDropBody arg) a b t r r ∧ b.mem = a.mem := by
  unfold walshMiddleXorDropBody at h ⊢
  cases h with
  | iteTrue hs hc hSkip =>
    cases hSkip
    exact ⟨.iteTrue hs hc (by trivial) .skip,rfl⟩
  | iteFalse hs hc hRound =>
    cases hRound with
    | seq hBit hParity =>
      cases hBit with
      | set hb =>
        cases hParity with
        | set hp =>
          exact ⟨.iteFalse hs hc (by trivial) (.seq (.set hb (by trivial)) (.set hp (by trivial))),rfl⟩

private def oracleLightWalshXorRound : Stmt :=
  .set 7 (M (v 2 +' (v 3 -' k 1 -' v 6))) ;;
  .set 5 (k 0) ;;
  walshMiddleXorDropBody 0 ;;
  walshMiddleXorDropBody 1 ;;
  .set 4 (v 4 +' v 5 *' v 7)

private theorem oracleLightWalshXorRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCell : a.loc 2+(a.loc 3-1-a.loc 6) ∈ r)
    (h : Exec lim P d oracleLightWalshXorRound a b t) :
    OracleNativeInitializedExec lim P d oracleLightWalshXorRound a b t r r ∧ b.mem = a.mem := by
  unfold oracleLightWalshXorRound at h ⊢
  cases h with | seq hRead h =>
  cases hRead with | set hSafe =>
  cases h with | seq hInit h =>
  cases hInit with | set hInit =>
  cases h with | seq hDrop0 h =>
  cases h with | seq hDrop1 hAcc =>
  cases hAcc with | set hAcc =>
  obtain ⟨h0,ha⟩ := walshMiddleXorDrop_initialized (r := r) hDrop0
  obtain ⟨h1,hb⟩ := walshMiddleXorDrop_initialized (r := r) hDrop1
  exact ⟨.seq (.set hSafe (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hCell))
    (.seq (.set hInit (by trivial)) (.seq h0 (.seq h1 (.set hAcc (by trivial))))),hb.trans ha⟩

private theorem oracleLightWalshXorLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {s : Stmt}
    (h : Exec lim P d s a b t)
    (hBody : s = .while (v 6 <' v 3) (oracleLightWalshXorRound ;; .set 6 (v 6 +' k 1)))
    (hReady : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (hIdx : 0 ≤ a.loc 6) :
    OracleNativeInitializedExec lim P d s a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      have h2 := hCore.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
      have h3 := hCore.loc_eq_of_notMem_assigns (y := 3) (by decide +revert)
      have h6 := hCore.loc_eq_of_notMem_assigns (y := 6) (by decide +revert)
      have hc' : before.loc 6 < before.loc 3 := hc
      obtain ⟨hCore',hMem⟩ := oracleLightWalshXorRound_initialized
        (hReady (before.loc 3-1-before.loc 6) (by omega) (by omega)) hCore
      cases hInc with
      | set hIncSafe =>
        obtain ⟨hTail,hTailMem⟩ := ih rfl
          (by simpa [Function.update_of_ne,h2,h3] using hReady)
          (by simp [Expr.val,Op.eval,h6]; omega)
        exact ⟨.whileTrue hs hc (by trivial) (.seq hCore' (.set hIncSafe (by trivial))) hTail,
          hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The shift routine walks the initialized powers from high to low and
keeps memory unchanged. -/
theorem oracleLightWalshMiddleXor_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hReady : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (h : Exec lim P d walshMiddleXorBody a b t) :
    OracleNativeInitializedExec lim P d walshMiddleXorBody a b t r r ∧ b.mem = a.mem := by
  unfold walshMiddleXorBody at h ⊢
  cases h with
  | seq hFor hRet =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hInitSafe =>
        obtain ⟨hLoop',hMem⟩ := oracleLightWalshXorLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hReady) (by simp [Expr.val])
        cases hRet with
        | set hRetSafe =>
          exact ⟨.seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hRetSafe (by trivial)),hMem⟩


private theorem oracleLightWalshMiddleXorCall_initialized
    {lim : Limits} {P : Program} {d t pXor ret : ℕ} {a b : State} {r : Set ℤ}
    {args : List Expr} {vals : List ℤ} {result : ℤ} {fuel : ℕ}
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hArgs : args.map (·.val a) = vals)
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads a r e)
    (hPowers : OracleWalshInitializedRange r (frame vals 2) (frame vals 3))
    (hSpec : Meets lim P pXor (d+1) vals a.mem fuel (fun ret out => ret = result ∧ out = a.mem))
    (h : Exec lim P d (.call pXor args ret) a b t) :
    OracleNativeInitializedExec lim P d (.call pXor args ret) a b t r r ∧
      b.loc ret = result ∧ b.mem = a.mem ∧ ∀ j ≠ ret, b.loc j = a.loc j := by
  have hPost := oracleLightNativeCall_post (hArgs.symm ▸ hSpec) h
  cases h with
  | call hs hCode hd hRun =>
    rw [hx,Option.some.injEq] at hCode
    cases hCode
    rw [hArgs] at hRun
    obtain ⟨hTrack,_⟩ := oracleLightWalshMiddleXor_initialized hPowers hRun
    refine ⟨.call hs hReads hx hd ?_,hPost.1,hPost.2,fun i hi => Function.update_of_ne hi ..⟩
    rw [hArgs]
    exact hTrack

set_option maxHeartbeats 1300000 in
/-- Invert the actual two shifts before entering the ordinal gate. The
callee receives the exact original addresses supplied by the XOR specs. -/
theorem oracleLightWalshRoutedShiftedLookup_initialized
    {lim : Limits} {P : Program} {d t pXor pGate pSink M width powers leftTable rightTable i j freq ctx : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {a b s u originalL originalR : ℤ}
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hPowers : OracleWalshInitializedRange r powers M)
    (hX : Meets lim P pXor (d+1) [a,s,powers,M] μ (80*M+20)
      (fun ret mem => ret = originalL ∧ mem = μ))
    (hY : Meets lim P pXor (d+1) [b,u,powers,M] μ (80*M+20)
      (fun ret mem => ret = originalR ∧ mem = μ))
    (h : Exec lim P d (walshRoutedShiftedLookupBody pXor pGate)
      ⟨frame [a,b,M,width,s,u,powers,leftTable,rightTable,i,j,freq,ctx],μ⟩ out t)
    (hGate : ∀ after work,
      Exec lim P (d+1) (walshTranslationPairGateBody pSink)
        ⟨frame [originalL,originalR,width,leftTable,rightTable,i,j,freq,ctx],μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshTranslationPairGateBody pSink)
        ⟨frame [originalL,originalR,width,leftTable,rightTable,i,j,freq,ctx],μ⟩ after work r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRoutedShiftedLookupBody pXor pGate)
      ⟨frame [a,b,M,width,s,u,powers,leftTable,rightTable,i,j,freq,ctx],μ⟩ out t r final := by
  unfold walshRoutedShiftedLookupBody at h ⊢
  cases h with
  | @seq _ _ afterX _ _ _ _ _ hCallX hRest =>
    obtain ⟨hX',hXVal,hXMem,hXLoc⟩ := oracleLightWalshMiddleXorCall_initialized hx
      (by simp [Expr.val,frame]) (by simp [OracleNativeExpressionReads])
      (by simpa [frame] using hPowers) hX hCallX
    change afterX.mem = μ at hXMem
    cases hRest with
    | @seq _ _ afterY _ _ _ _ _ hCallY hCallGate =>
      obtain ⟨hY',hYVal,hYMem,hYLoc⟩ := oracleLightWalshMiddleXorCall_initialized (vals := [b,u,powers,M]) (result := originalR) hx
        (by simp [Expr.val,frame,hXLoc 1 (by decide),hXLoc 5 (by decide),
          hXLoc 6 (by decide),hXLoc 2 (by decide)])
        (by simp [OracleNativeExpressionReads]) (by simpa [frame] using hPowers)
        (by simpa [hXMem] using hY) hCallY
      have hMem : afterY.mem = μ := hYMem.trans hXMem
      have hLoc (i : ℕ) (h13 : i ≠ 13) (h14 : i ≠ 14) := (hYLoc i h14).trans (hXLoc i h13)
      have hL := (hYLoc 13 (by decide)).trans hXVal
      cases hCallGate with
      | call hs hb hd hRun =>
        rw [hg,Option.some.injEq] at hb
        cases hb
        have hArgs : [v 13,v 14,v 3,v 7,v 8,v 9,v 10,v 11,v 12].map (·.val afterY) =
            [originalL,originalR,width,leftTable,rightTable,i,j,freq,ctx] := by
          simp [Expr.val,frame,hL,hYVal,hLoc 3 (by decide) (by decide),
            hLoc 7 (by decide) (by decide),hLoc 8 (by decide) (by decide),
            hLoc 9 (by decide) (by decide),hLoc 10 (by decide) (by decide),
            hLoc 11 (by decide) (by decide),hLoc 12 (by decide) (by decide)]
        rw [hArgs,hMem] at hRun
        obtain ⟨final,hTrack⟩ := hGate _ _ hRun
        refine ⟨final,.seq hX' (.seq hY' (.call hs (by simp [OracleNativeExpressionReads]) hg hd ?_))⟩
        rw [hArgs,hMem]
        exact hTrack


set_option maxHeartbeats 1400000 in
/-- A complete physical route reads the initialized sweep on an ordinal
match, after computing the original ranks with the actual XOR routines. -/
theorem oracleLightWalshRoutedPhysicalLookup_fromCells_initialized
    {lim : Limits} {P : Program}
    {d t pXor pGate pSink ctx M k bandBase powers leftTable rightTable i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (normal freq : Fin k → Bool) (shifted : FoldMiddle M)
    (s u : Fin M → ZMod 2)
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hCtx : OracleWalshInitializedRange r ctx 3) :
    let args : List ℤ := [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
      M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun n => walshBitEquiv.symm (s n))).val,
      (walshWordIndex M (fun n => walshBitEquiv.symm (u n))).val,
      powers,leftTable,rightTable,i,j,(walshWordIndex k freq).val,ctx]
    μ ctx = (bandBase : ℤ) →
    μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (ctx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ) →
    (∀ middle, (walshPhysicalBandCell bandBase good Q normal freq middle : ℤ) ∈ r) →
    Exec lim P d (walshRoutedShiftedLookupBody pXor pGate) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRoutedShiftedLookupBody pXor pGate)
      ⟨frame args,μ⟩ out t r final := by
  intro args hBase hWidth hSlice hCells hRun
  let orig : FoldMiddle M := ((walshMiddleShift s).symm shifted.1,(walshMiddleShift u).symm shifted.2)
  let a := (walshWordIndex M orig.1).val
  let b := (walshWordIndex M orig.2).val
  let f := (walshWordIndex k freq).val
  have hX := walshMiddleInverseShift_meets (d := d+1) shifted.1 s hx
    hPowerVals hPowerFit hSpace hOne hBound
  have hY := walshMiddleInverseShift_meets (d := d+1) shifted.2 u hx
    hPowerVals hPowerFit hSpace hOne hBound
  refine oracleLightWalshRoutedShiftedLookup_initialized (originalL := a) (originalR := b)
    hx hg hPowers hX hY hRun ?_
  intro after work hGate
  apply oracleLightWalshTranslationPairGate_initialized hl
    (hLeft (a : ℤ) (by positivity) (by exact_mod_cast (walshWordIndex M orig.1).isLt))
    (hRight (b : ℤ) (by positivity) (by exact_mod_cast (walshWordIndex M orig.2).isLt)) hGate
  intro target time _ _ hLookup
  have hRank : (walshMiddleLayout M orig).val = b+2^M*a := rfl
  have hCast : ((walshMiddleLayout M orig).val : ℤ) = (b : ℤ)+((2^M : ℕ) : ℤ)*(a : ℤ) := by
    rw [hRank,Nat.cast_add,Nat.cast_mul]
  have hLookup' : Exec lim P (d+2) walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M orig).val,f],μ⟩ target time := by
    simp only [hCast]
    exact hLookup
  have hTracked := oracleLightWalshPhysicalBandLookup_fromCell_initialized good Q normal freq orig
    hBase hWidth hSlice hCtx (hCells orig) hLookup'
  exact ⟨r,by simpa [hCast,frame] using hTracked⟩


set_option maxHeartbeats 1400000 in
theorem oracleLightWalshRoutedPhysicalLookup_fromCellsOf_initialized
    {lim : Limits} {P : Program}
    {d t pXor pGate pSink ctx M k bandBase powers leftTable rightTable i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (normal freq : Fin k → Bool) (shifted : FoldMiddle M)
    (s u : Fin M → ZMod 2)
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hCtx : OracleWalshInitializedRange r ctx 3) :
    let args : List ℤ := [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
      M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun n => walshBitEquiv.symm (s n))).val,
      (walshWordIndex M (fun n => walshBitEquiv.symm (u n))).val,
      powers,leftTable,rightTable,i,j,(walshWordIndex k freq).val,ctx]
    μ ctx = (bandBase : ℤ) →
    μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (ctx+2) = (((order Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ) →
    (∀ middle, (walshPhysicalBandCellOf bandBase order Q normal freq middle : ℤ) ∈ r) →
    Exec lim P d (walshRoutedShiftedLookupBody pXor pGate) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRoutedShiftedLookupBody pXor pGate)
      ⟨frame args,μ⟩ out t r final := by
  intro args hBase hWidth hSlice hCells hRun
  let orig : FoldMiddle M := ((walshMiddleShift s).symm shifted.1,(walshMiddleShift u).symm shifted.2)
  let a := (walshWordIndex M orig.1).val
  let b := (walshWordIndex M orig.2).val
  let f := (walshWordIndex k freq).val
  have hX := walshMiddleInverseShift_meets (d := d+1) shifted.1 s hx
    hPowerVals hPowerFit hSpace hOne hBound
  have hY := walshMiddleInverseShift_meets (d := d+1) shifted.2 u hx
    hPowerVals hPowerFit hSpace hOne hBound
  refine oracleLightWalshRoutedShiftedLookup_initialized (originalL := a) (originalR := b)
    hx hg hPowers hX hY hRun ?_
  intro after work hGate
  apply oracleLightWalshTranslationPairGate_initialized hl
    (hLeft (a : ℤ) (by positivity) (by exact_mod_cast (walshWordIndex M orig.1).isLt))
    (hRight (b : ℤ) (by positivity) (by exact_mod_cast (walshWordIndex M orig.2).isLt)) hGate
  intro target time _ _ hLookup
  have hRank : (walshMiddleLayout M orig).val = b+2^M*a := rfl
  have hCast : ((walshMiddleLayout M orig).val : ℤ) = (b : ℤ)+((2^M : ℕ) : ℤ)*(a : ℤ) := by
    rw [hRank,Nat.cast_add,Nat.cast_mul]
  have hLookup' : Exec lim P (d+2) walshPhysicalBandLookupBody
      ⟨frame [ctx,(walshMiddleLayout M orig).val,f],μ⟩ target time := by
    simp only [hCast]
    exact hLookup
  have hTracked := oracleLightWalshPhysicalBandLookup_fromCellOf_initialized good order Q normal freq orig
    hBase hWidth hSlice hCtx (hCells orig) hLookup'
  exact ⟨r,by simpa [hCast,frame] using hTracked⟩

set_option maxHeartbeats 1400000 in
/-- A complete physical route reads the initialized sweep on an ordinal
match, after computing the original ranks with the actual XOR routines. -/
theorem oracleLightWalshRoutedPhysicalLookup_fromSweep_initialized
    {lim : Limits} {P : Program}
    {d t pXor pGate pSink ctx M k blocks bands base powers leftTable rightTable i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (right : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal freq : Fin k → Bool) (shifted : FoldMiddle M)
    (s u : Fin M → ZMod 2)
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hCtx : OracleWalshInitializedRange r ctx 3) :
    let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k)
      (2^k) (finTwoEquiv.symm right).val block.val band.val
    let args : List ℤ := [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
      M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun n => walshBitEquiv.symm (s n))).val,
      (walshWordIndex M (fun n => walshBitEquiv.symm (u n))).val,
      powers,leftTable,rightTable,i,j,(walshWordIndex k freq).val,ctx]
    μ ctx = (bandBase : ℤ) →
    μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (ctx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) : ℤ) →
    oracleLightDenseSpan r (base : ℤ) ((count*2^k : ℕ) : ℤ) →
    Exec lim P d (walshRoutedShiftedLookupBody pXor pGate) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRoutedShiftedLookupBody pXor pGate)
      ⟨frame args,μ⟩ out t r final := by
  intro count bandBase args hBase hWidth hSlice hTable hRun
  exact oracleLightWalshRoutedPhysicalLookup_fromCells_initialized good Q normal freq shifted s u
    hx hg hl hPowerVals hPowerFit hSpace hOne hBound hPowers hLeft hRight hCtx hBase hWidth hSlice
    (fun middle => oracleLightDenseSweepPhysicalCell_initialized good right block band Q normal freq middle hTable)
    hRun

/-- The actual physical route context call reads ten initialized words, then
passes their values and the three query ranks to the shifted route. -/
theorem oracleLightWalshPhysicalRouteContext_initialized
    {lim : Limits} {P : Program} {d t pRoute pXor pGate : ℕ}
    {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hContext : OracleWalshInitializedRange r (a.loc 0) 10)
    (h : Exec lim P d (walshPhysicalRouteContextBody pRoute) a b t)
    (hRun : ∀ out time,
      let value (i : ℤ) := a.mem (a.loc 0+i).toNat
      let args := [a.loc 1,a.loc 2,value 0,value 1,value 2,value 3,value 4,value 5,
        value 6,value 7,value 8,a.loc 3,value 9]
      Exec lim P (d+1) (walshRoutedShiftedLookupBody pXor pGate)
        ⟨frame args,a.mem⟩ out time →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshRoutedShiftedLookupBody pXor pGate)
        ⟨frame args,a.mem⟩ out time r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshPhysicalRouteContextBody pRoute) a b t r final := by
  unfold walshPhysicalRouteContextBody at h ⊢
  cases h with
  | call hs hb hd hExec =>
    rw [hRoute,Option.some.injEq] at hb
    cases hb
    obtain ⟨final,hTrack⟩ := hRun _ _ (by simpa [Expr.val,Op.eval] using hExec)
    refine ⟨final,.call hs ?_ hRoute hd (by simpa [Expr.val,Op.eval] using hTrack)⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first
      | trivial
      | simpa [OracleNativeExpressionReads,Expr.val] using hContext 0 (by decide) (by decide)
      | exact ⟨⟨trivial,trivial⟩,hContext _ (by norm_num [Expr.val]) (by norm_num [Expr.val])⟩

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalRelayInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem oracleLightStoreRegisterList_initialized
    {lim : Limits} {P : Program} {d t offset : ℕ} {a b : State} {r : Set ℤ}
    (slots : List ℕ)
    (h : Exec lim P d (selectorArenaEmit (v 0) offset (slots.map v)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorArenaEmit (v 0) offset (slots.map v))
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 0+offset) slots.length := by
  induction slots generalizing offset a b r t with
  | nil =>
    change Exec lim P d (.set 0 (k 0)) a b t at h
    cases h with
    | set hs => exact ⟨r,.set hs (by trivial),by intro i hi hj; simp at hj; omega⟩
  | cons slot slots ih =>
    simp only [List.map_cons,selectorArenaEmit] at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store hs hv ha =>
        obtain ⟨final,hTrack,hCells⟩ := ih (r := insert (a.loc 0+(offset : ℤ)) r) hTail
        have hFirst : a.loc 0+(offset : ℤ) ∈ final :=
          hTrack.keeps (Set.mem_insert _ _)
        refine ⟨final,.seq (.store hs hv ha (by trivial) (by trivial)) hTrack,?_⟩
        intro i hi hlo
        by_cases hi0 : i = 0
        · simpa [hi0] using hFirst
        · have hlt : i-1 < (slots.length : ℤ) := by simp at hlo; omega
          have hc := hCells (i-1) (by omega) hlt
          simpa [Nat.cast_add,add_assoc] using hc

/-- The static route writer initializes its entire ten-word ABI by stores. -/
theorem oracleLightWalshPhysicalRouteDescriptor_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshPhysicalRouteDescriptorBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d walshPhysicalRouteDescriptorBody a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) 10 := by
  obtain ⟨final,hTrack,hWords⟩ := oracleLightStoreRegisterList_initialized
    (r := r) (offset := 0) [1,2,3,4,5,6,7,8,9,10] h
  exact ⟨final,hTrack,by simpa using hWords⟩

/-- Read the selected shift-list entries and write the ten-word physical
route context using the existing runtime descriptor producer. -/
theorem oracleLightWalshPhysicalRouteDescriptorFromShifts_initialized
    {lim : Limits} {P : Program} {d t pWrite : ℕ} {a b : State} {r : Set ℤ}
    (hw : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hL : a.loc 3+a.loc 8 ∈ r) (hR : a.loc 4+a.loc 9 ∈ r)
    (h : Exec lim P d (walshPhysicalRouteDescriptorFromShiftsBody pWrite) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshPhysicalRouteDescriptorFromShiftsBody pWrite)
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 0) 10 := by
  unfold walshPhysicalRouteDescriptorFromShiftsBody at h ⊢
  cases h with
  | call hs hp hd hRun =>
    rw [hw,Option.some.injEq] at hp
    cases hp
    obtain ⟨final,hTrack,hWords⟩ := oracleLightWalshPhysicalRouteDescriptor_initialized (r := r) hRun
    refine ⟨final,.call hs ?_ hw hd hTrack,by simpa [frame,Expr.val] using hWords⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,hL,hR]


/-- The real physical relay reads its two selected shifts, writes the
route context, and hands its exact initialized interval to preparation. -/
theorem oracleLightWalshPhysicalLookupRelay_initialized
    {lim : Limits} {P : Program} {d t pDescriptor pWrite pPrepared pPrepare pLookup : ℕ}
    {a b : State} {r : Set ℤ}
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hShiftL : a.loc 23+a.loc 28 ∈ r) (hShiftR : a.loc 24+a.loc 29 ∈ r)
    (h : Exec lim P d (walshPhysicalLookupRelayBody pDescriptor pPrepared) a b t)
    (hContinue : ∀ allocated after ta tc ready,
      Exec lim P d (.call pDescriptor ([22,17,20,23,24,25,26,27,28,29,11].map v) 30) a allocated ta →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 22) 10 →
      Exec lim P (d+1) (walshPreparedPhysicalLookupBody pPrepare pLookup)
        ⟨frame ((List.range 23).map a.loc),allocated.mem⟩ after tc →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshPreparedPhysicalLookupBody pPrepare pLookup)
        ⟨frame ((List.range 23).map a.loc),allocated.mem⟩ after tc ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshPhysicalLookupRelayBody pDescriptor pPrepared)
      a b t r final := by
  unfold walshPhysicalLookupRelayBody at h ⊢
  cases h with
  | seq hAlloc hRead =>
    have hAlloc' := hAlloc
    cases hAlloc with
    | @call _ _ allocOut _ _ _ _ _ hs hCode hd hRun =>
      rw [hDescriptor,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨ready,hTrack,hContext⟩ := oracleLightWalshPhysicalRouteDescriptorFromShifts_initialized
        hWrite hShiftL hShiftR hRun
      cases hRead with
      | @call _ _ target _ _ _ _ time hs' hCode' hd' hRun' =>
        rw [hPrepared,Option.some.injEq] at hCode'
        cases hCode'
        have hArgs (z : ℤ) (mem : ℕ → ℤ) :
            ((List.range 23).map v).map (·.val ⟨Function.update a.loc 30 z,mem⟩) =
            (List.range 23).map a.loc := by
          simp only [List.map_map,Function.comp_def,Expr.val]
          apply List.map_congr_left
          intro i hi
          exact Function.update_of_ne (by have := List.mem_range.mp hi; omega) ..
        have hExec : Exec lim P (d+1) (walshPreparedPhysicalLookupBody pPrepare pLookup)
            ⟨frame ((List.range 23).map a.loc),allocOut.mem⟩ target time := by
          change Exec lim P (d+1) _
            ⟨frame (((List.range 23).map v).map (·.val ⟨Function.update a.loc 30 (allocOut.loc 0),allocOut.mem⟩)),
              allocOut.mem⟩ target time at hRun'
          rwa [hArgs] at hRun'
        obtain ⟨final,hTail⟩ := hContinue _ _ _ _ ready hAlloc' hTrack.keeps
          hContext hExec
        refine ⟨final,.seq (.call hs ?_ hDescriptor hd hTrack) (.call hs' ?_ hPrepared hd' ?_)⟩
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · change OracleNativeInitializedExec lim P (d+1) _
            ⟨frame (((List.range 23).map v).map (·.val ⟨Function.update a.loc 30 (allocOut.loc 0),allocOut.mem⟩)),
              allocOut.mem⟩ target time ready final
          rwa [hArgs]

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalBandQueryInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

set_option maxHeartbeats 1500000 in
/-- Track the physical paired-locator controller. The actual calls produce
the two middle ranks and the frequency before the chosen branch swaps them. -/
theorem oracleLightWalshBandLocatorPairRanks_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute gamma xi normal opposite M k ctx a b f fuelA fuelB fuelF : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hCtx : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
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
    (h : Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t)
    (hContinue : ∀ after time,
      let args : List ℤ := [ctx,((if right then b else a : ℕ) : ℤ),
        ((if right then a else b : ℕ) : ℤ),f]
      Exec lim P (d+1) (walshPhysicalRouteContextBody pRoute) ⟨frame args,μ⟩ after time →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshPhysicalRouteContextBody pRoute)
        ⟨frame args,μ⟩ after time r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame [gamma,xi,normal,opposite,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        walshLocatorBitWord right,ctx],μ⟩ out t r final := by
  unfold walshBandLocatorPairRanksBody at h ⊢
  refine oracleLightWalshLocatorRankPrefix_initialized right hRank hRow hNormal hOpposite
    hGamma hXi hA hB hF h ?_
  intro actual time hMem _ hSide hPtr hA' hB' hF' hBranch
  cases hBranch with
  | iteTrue hSafe hTrue hCall =>
    have hRight : right = true := by
      cases right <;> simp [Cond.Holds,Expr.val,hSide,walshLocatorBitWord] at hTrue ⊢
    cases hCall with
    | @call _ _ target _ _ _ _ callTime hArgs hCode hDepth hBody =>
      rw [hCtx,Option.some.injEq] at hCode
      cases hCode
      have h := hContinue target callTime
      simp only [hRight,ite_true] at h
      obtain ⟨final,hTrack⟩ := h (by simpa [Expr.val,hMem,hPtr,hA',hB',hF'] using hBody)
      exact ⟨final,.iteTrue hSafe hTrue (by trivial)
        (.call hArgs (by simp [OracleNativeExpressionReads]) hCtx hDepth
          (by simpa [Expr.val,hMem,hPtr,hA',hB',hF'] using hTrack))⟩
  | iteFalse hSafe hFalse hCall =>
    have hRight : right = false := by
      cases right <;> simp [Cond.Holds,Expr.val,hSide,walshLocatorBitWord] at hFalse ⊢
    cases hCall with
    | @call _ _ target _ _ _ _ callTime hArgs hCode hDepth hBody =>
      rw [hCtx,Option.some.injEq] at hCode
      cases hCode
      have h := hContinue target callTime
      simp only [hRight,Bool.false_eq_true,ite_false] at h
      obtain ⟨final,hTrack⟩ := h (by simpa [Expr.val,hMem,hPtr,hA',hB',hF'] using hBody)
      exact ⟨final,.iteFalse hSafe hFalse (by trivial)
        (.call hArgs (by simp [OracleNativeExpressionReads]) hCtx hDepth
          (by simpa [Expr.val,hMem,hPtr,hA',hB',hF'] using hTrack))⟩


set_option maxHeartbeats 2100000 in
/-- The complete physical band query is initialized by the dense coefficient
sweep and the generated route and lookup descriptor words. -/
theorem oracleLightWalshRawPhysicalBandLookup_fromCells_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx bandBase i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (s u : Fin M → ZMod 2)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hContext : OracleWalshInitializedRange r routeCtx 10)
    (hLookup : OracleWalshInitializedRange r lookupCtx 3)
    (hNormal : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ)) :
    let sr := (walshWordIndex M (fun z => walshBitEquiv.symm (s z))).val
    let ur := (walshWordIndex M (fun z => walshBitEquiv.symm (u z))).val
    let args := ([gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
      walshLocatorBitWord right,routeCtx] : List ℤ)
    Seg μ routeCtx (walshPhysicalRouteDescriptorWords M (2^M) sr ur powers leftTable rightTable i j lookupCtx) →
    μ lookupCtx = (bandBase : ℤ) →
    μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (lookupCtx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k slice).val*2^k : ℕ) : ℤ) →
    (∀ middle, (walshPhysicalBandCell bandBase good Q slice (walshRawAddress Ξ opposite 1) middle : ℤ) ∈ r) →
    Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame args,μ⟩ out t r final := by
  intro sr ur args hFields hBase hWidth hSlice hCells hRun
  let a := (walshWordIndex M (walshRawAddress Γ normal 3)).val
  let b := (walshWordIndex M (walshRawAddress Γ opposite 2)).val
  let f := (walshWordIndex k (walshRawAddress Ξ opposite 1)).val
  have hM : (M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le).trans hInner
  have hk : (k : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le).trans hOuter
  have ha := walshLocatorRank_matvec_meets (d := d+1) normal Γ 3 hr hrow (by omega)
    hN hΓ hFour hNormalFit hGammaFit hSpace hM hInner
  have hb := walshLocatorRank_matvec_meets (d := d+1) opposite Γ 2 hr hrow (by omega)
    hO hΓ (by omega) hOppositeFit hGammaFit hSpace hM hInner
  have hf := walshLocatorRank_matvec_meets (d := d+1) opposite Ξ 1 hr hrow (by omega)
    hO hΞ (by omega) hOppositeFit hXiFit hSpace hk hOuter
  have hRowRange {m ptr : ℕ} (hGrid : OracleWalshInitializedRange r ptr ((m*(M+k) : ℕ) : ℤ))
      (row : ℤ) (hlo : 0 ≤ row) (hhi : row < m) :
      OracleWalshInitializedRange r (ptr+row*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ) := by
    intro col hcol hcol'
    let cols : ℤ := (M+k : ℕ)
    have hh : (row+1)*cols ≤ m*cols := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hlt : row*cols+col < m*cols := by rw [add_mul,one_mul] at hh; change col < cols at hcol'; omega
    have hx := hGrid (row*cols+col) (by positivity) (by exact_mod_cast hlt)
    simpa only [cols,add_assoc] using hx
  refine oracleLightWalshBandLocatorPairRanks_initialized (a := a) (b := b) (f := f)
    right hr hrow hc hNormal hOpposite (hRowRange hGamma) (hRowRange hXi) ha hb hf hRun ?_
  intro target time
  dsimp only
  intro hCall
  refine oracleLightWalshPhysicalRouteContext_initialized hRoute (by simpa [frame] using hContext) hCall ?_
  intro routeOut work
  dsimp only
  intro hRead
  let middle := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
  let shifted := if right then middle.swap else middle
  have h0 : μ routeCtx = (M : ℤ) := hFields 0 (by change 0 < 10; decide)
  have h1 : μ (routeCtx+1) = ((2^M : ℕ) : ℤ) := hFields 1 (by change 1 < 10; decide)
  have h2 : μ (routeCtx+2) = (sr : ℤ) := hFields 2 (by change 2 < 10; decide)
  have h3 : μ (routeCtx+3) = (ur : ℤ) := hFields 3 (by change 3 < 10; decide)
  have h4 : μ (routeCtx+4) = (powers : ℤ) := hFields 4 (by change 4 < 10; decide)
  have h5 : μ (routeCtx+5) = (leftTable : ℤ) := hFields 5 (by change 5 < 10; decide)
  have h6 : μ (routeCtx+6) = (rightTable : ℤ) := hFields 6 (by change 6 < 10; decide)
  have h7 : μ (routeCtx+7) = (i : ℤ) := hFields 7 (by change 7 < 10; decide)
  have h8 : μ (routeCtx+8) = (j : ℤ) := hFields 8 (by change 8 < 10; decide)
  have h9 : μ (routeCtx+9) = (lookupCtx : ℤ) := hFields 9 (by change 9 < 10; decide)
  have hAddr1 : ((routeCtx : ℤ)+1).toNat = routeCtx+1 := by omega
  have hAddr2 : ((routeCtx : ℤ)+2).toNat = routeCtx+2 := by omega
  have hAddr3 : ((routeCtx : ℤ)+3).toNat = routeCtx+3 := by omega
  have hAddr4 : ((routeCtx : ℤ)+4).toNat = routeCtx+4 := by omega
  have hAddr5 : ((routeCtx : ℤ)+5).toNat = routeCtx+5 := by omega
  have hAddr6 : ((routeCtx : ℤ)+6).toNat = routeCtx+6 := by omega
  have hAddr7 : ((routeCtx : ℤ)+7).toNat = routeCtx+7 := by omega
  have hAddr8 : ((routeCtx : ℤ)+8).toNat = routeCtx+8 := by omega
  have hAddr9 : ((routeCtx : ℤ)+9).toNat = routeCtx+9 := by omega
  have hExec := oracleLightWalshRoutedPhysicalLookup_fromCells_initialized
    (d := d+2) (t := work) (out := routeOut) (i := i) (j := j)
    good Q slice (walshRawAddress Ξ opposite 1) shifted s u hx hg hl
    hPowerVals hPowerFit hSpace (by omega) hInner hPowers hLeft hRight hLookup
    hBase hWidth hSlice hCells
  have hWord1 : ((if right then b else a : ℕ) : ℤ) = ((walshWordIndex M shifted.1).val : ℤ) := by
    cases right <;> rfl
  have hWord2 : ((if right then a else b : ℕ) : ℤ) = ((walshWordIndex M shifted.2).val : ℤ) := by
    cases right <;> rfl
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ,add_zero,Int.toNat_natCast,
    hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,hAddr8,hAddr9,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hWord1,hWord2] at hRead ⊢
  exact hExec hRead

set_option maxHeartbeats 2100000 in
theorem oracleLightWalshRawPhysicalBandLookup_fromCellsOf_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx bandBase i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (s u : Fin M → ZMod 2)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hContext : OracleWalshInitializedRange r routeCtx 10)
    (hLookup : OracleWalshInitializedRange r lookupCtx 3)
    (hNormal : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ)) :
    let sr := (walshWordIndex M (fun z => walshBitEquiv.symm (s z))).val
    let ur := (walshWordIndex M (fun z => walshBitEquiv.symm (u z))).val
    let args := ([gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
      walshLocatorBitWord right,routeCtx] : List ℤ)
    Seg μ routeCtx (walshPhysicalRouteDescriptorWords M (2^M) sr ur powers leftTable rightTable i j lookupCtx) →
    μ lookupCtx = (bandBase : ℤ) →
    μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (lookupCtx+2) = (((order Q).val*4^k+
      (walshWordIndex k slice).val*2^k : ℕ) : ℤ) →
    (∀ middle, (walshPhysicalBandCellOf bandBase order Q slice (walshRawAddress Ξ opposite 1) middle : ℤ) ∈ r) →
    Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame args,μ⟩ out t r final := by
  intro sr ur args hFields hBase hWidth hSlice hCells hRun
  let a := (walshWordIndex M (walshRawAddress Γ normal 3)).val
  let b := (walshWordIndex M (walshRawAddress Γ opposite 2)).val
  let f := (walshWordIndex k (walshRawAddress Ξ opposite 1)).val
  have hM : (M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le).trans hInner
  have hk : (k : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le).trans hOuter
  have ha := walshLocatorRank_matvec_meets (d := d+1) normal Γ 3 hr hrow (by omega)
    hN hΓ hFour hNormalFit hGammaFit hSpace hM hInner
  have hb := walshLocatorRank_matvec_meets (d := d+1) opposite Γ 2 hr hrow (by omega)
    hO hΓ (by omega) hOppositeFit hGammaFit hSpace hM hInner
  have hf := walshLocatorRank_matvec_meets (d := d+1) opposite Ξ 1 hr hrow (by omega)
    hO hΞ (by omega) hOppositeFit hXiFit hSpace hk hOuter
  have hRowRange {m ptr : ℕ} (hGrid : OracleWalshInitializedRange r ptr ((m*(M+k) : ℕ) : ℤ))
      (row : ℤ) (hlo : 0 ≤ row) (hhi : row < m) :
      OracleWalshInitializedRange r (ptr+row*((M+k : ℕ) : ℤ)) ((M+k : ℕ) : ℤ) := by
    intro col hcol hcol'
    let cols : ℤ := (M+k : ℕ)
    have hh : (row+1)*cols ≤ m*cols := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hlt : row*cols+col < m*cols := by rw [add_mul,one_mul] at hh; change col < cols at hcol'; omega
    have hx := hGrid (row*cols+col) (by positivity) (by exact_mod_cast hlt)
    simpa only [cols,add_assoc] using hx
  refine oracleLightWalshBandLocatorPairRanks_initialized (a := a) (b := b) (f := f)
    right hr hrow hc hNormal hOpposite (hRowRange hGamma) (hRowRange hXi) ha hb hf hRun ?_
  intro target time
  dsimp only
  intro hCall
  refine oracleLightWalshPhysicalRouteContext_initialized hRoute (by simpa [frame] using hContext) hCall ?_
  intro routeOut work
  dsimp only
  intro hRead
  let middle := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
  let shifted := if right then middle.swap else middle
  have h0 : μ routeCtx = (M : ℤ) := hFields 0 (by change 0 < 10; decide)
  have h1 : μ (routeCtx+1) = ((2^M : ℕ) : ℤ) := hFields 1 (by change 1 < 10; decide)
  have h2 : μ (routeCtx+2) = (sr : ℤ) := hFields 2 (by change 2 < 10; decide)
  have h3 : μ (routeCtx+3) = (ur : ℤ) := hFields 3 (by change 3 < 10; decide)
  have h4 : μ (routeCtx+4) = (powers : ℤ) := hFields 4 (by change 4 < 10; decide)
  have h5 : μ (routeCtx+5) = (leftTable : ℤ) := hFields 5 (by change 5 < 10; decide)
  have h6 : μ (routeCtx+6) = (rightTable : ℤ) := hFields 6 (by change 6 < 10; decide)
  have h7 : μ (routeCtx+7) = (i : ℤ) := hFields 7 (by change 7 < 10; decide)
  have h8 : μ (routeCtx+8) = (j : ℤ) := hFields 8 (by change 8 < 10; decide)
  have h9 : μ (routeCtx+9) = (lookupCtx : ℤ) := hFields 9 (by change 9 < 10; decide)
  have hAddr1 : ((routeCtx : ℤ)+1).toNat = routeCtx+1 := by omega
  have hAddr2 : ((routeCtx : ℤ)+2).toNat = routeCtx+2 := by omega
  have hAddr3 : ((routeCtx : ℤ)+3).toNat = routeCtx+3 := by omega
  have hAddr4 : ((routeCtx : ℤ)+4).toNat = routeCtx+4 := by omega
  have hAddr5 : ((routeCtx : ℤ)+5).toNat = routeCtx+5 := by omega
  have hAddr6 : ((routeCtx : ℤ)+6).toNat = routeCtx+6 := by omega
  have hAddr7 : ((routeCtx : ℤ)+7).toNat = routeCtx+7 := by omega
  have hAddr8 : ((routeCtx : ℤ)+8).toNat = routeCtx+8 := by omega
  have hAddr9 : ((routeCtx : ℤ)+9).toNat = routeCtx+9 := by omega
  have hExec := oracleLightWalshRoutedPhysicalLookup_fromCellsOf_initialized
    (d := d+2) (t := work) (out := routeOut) (i := i) (j := j)
    good order Q slice (walshRawAddress Ξ opposite 1) shifted s u hx hg hl
    hPowerVals hPowerFit hSpace (by omega) hInner hPowers hLeft hRight hLookup
    hBase hWidth hSlice hCells
  have hWord1 : ((if right then b else a : ℕ) : ℤ) = ((walshWordIndex M shifted.1).val : ℤ) := by
    cases right <;> rfl
  have hWord2 : ((if right then a else b : ℕ) : ℤ) = ((walshWordIndex M shifted.2).val : ℤ) := by
    cases right <;> rfl
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ,add_zero,Int.toNat_natCast,
    hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,hAddr8,hAddr9,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hWord1,hWord2] at hRead ⊢
  exact hExec hRead

set_option maxHeartbeats 2100000 in
/-- The complete physical band query is initialized by the dense coefficient
sweep and the generated route and lookup descriptor words. -/
theorem oracleLightWalshRawPhysicalBandLookup_fromSweep_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base blocks bands i j : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (s u : Fin M → ZMod 2)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hContext : OracleWalshInitializedRange r routeCtx 10)
    (hLookup : OracleWalshInitializedRange r lookupCtx 3)
    (hNormal : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ)) :
    let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k)
      (2^k) (finTwoEquiv.symm right).val block.val band.val
    let sr := (walshWordIndex M (fun z => walshBitEquiv.symm (s z))).val
    let ur := (walshWordIndex M (fun z => walshBitEquiv.symm (u z))).val
    let args := ([gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
      walshLocatorBitWord right,routeCtx] : List ℤ)
    Seg μ routeCtx (walshPhysicalRouteDescriptorWords M (2^M) sr ur powers leftTable rightTable i j lookupCtx) →
    μ lookupCtx = (bandBase : ℤ) →
    μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ) →
    μ (lookupCtx+2) = (((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k slice).val*2^k : ℕ) : ℤ) →
    oracleLightDenseSpan r (base : ℤ) ((count*2^k : ℕ) : ℤ) →
    Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame args,μ⟩ out t r final := by
  intro count bandBase sr ur args hFields hBase hWidth hSlice hTable hRun
  exact oracleLightWalshRawPhysicalBandLookup_fromCells_initialized right good Q slice Γ Ξ normal opposite s u
    hr hrow hc hRoute hx hg hl hDepth hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace
    hFour hInner hOuter hPowerVals hPowerFit hPowers hLeft hRight hContext hLookup
    hNormal hOpposite hGamma hXi hFields hBase hWidth hSlice
    (fun middle => oracleLightDenseSweepPhysicalCell_initialized good right block band Q slice
      (walshRawAddress Ξ opposite 1) middle hTable) hRun

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepDecodeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorNatDivmod_initialized
    {lim : Limits} {P : Program} {d t pMod pQuot : ℕ} {a b : State} {r : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorNatDivmodBody pMod pQuot) a b t)
    (hPowers : oracleLightDenseSpan r (a.loc 3) (a.loc 4)) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorNatDivmodBody pMod pQuot) a b t r r' ∧
      a.loc 5 ∈ r' := by
  unfold selectorNatDivmodBody at h ⊢
  cases h with | seq hRem hTail =>
  cases hRem with | call hs hm' hd hRemRun =>
  rw [hm,Option.some.injEq] at hm'
  cases hm'
  obtain ⟨r₁,hRem'⟩ := oracleLightEmod_initialized (r := r) hRemRun
  cases hTail with | seq hQuot hStore =>
  cases hQuot with | call hs' hq' hd' hQuotRun =>
  rw [hq,Option.some.injEq] at hq'
  cases hq'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 3) (a.loc 4) :=
    fun i hi hj => hRem'.keeps (hPowers i hi hj)
  have hQuot' := oracleLightExactQuotient_initialized (r := r₁) hQuotRun
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,oracleLightDenseSpan] using hPowers')
  cases hStore with | store ha he hAddr =>
  refine ⟨_,.seq (.call hs (by simp [OracleNativeExpressionReads]) hm hd hRem')
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hq hd' hQuot')
      (.store ha he hAddr trivial trivial)),?_⟩
  simp [Expr.val,Function.update_of_ne]

private theorem denseDecodeDivCall_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot input offset dst : ℕ}
    {a b : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d
      (.call pDiv [v input,v (5-offset),v 5,v 6,v 7,v 8 +' k offset] dst) a b t)
    (hPowers : oracleLightDenseSpan r (a.loc 6) (a.loc 7)) :
    ∃ r', OracleNativeInitializedExec lim P d
      (.call pDiv [v input,v (5-offset),v 5,v 6,v 7,v 8 +' k offset] dst) a b t r r' ∧
      a.loc 8+offset ∈ r' ∧ ∀ i ≠ dst, b.loc i = a.loc i := by
  cases h with | call hs he hd hRun =>
  rw [hDiv,Option.some.injEq] at he
  cases he
  obtain ⟨r',hRun',hCell⟩ := selectorNatDivmod_initialized hm hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  exact ⟨r',.call hs (by simp [OracleNativeExpressionReads]) hDiv hd hRun',
    by simpa [frame,Expr.val,Op.eval] using hCell,fun i hi => Function.update_of_ne hi ..⟩

theorem walshDenseSweepDecode_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ} {a b : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshDenseSweepDecodeBody pDiv) a b t)
    (hPowers : oracleLightDenseSpan r (a.loc 6) (a.loc 7)) :
    ∃ r', OracleNativeInitializedExec lim P d (walshDenseSweepDecodeBody pDiv) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 8) 5 := by
  unfold walshDenseSweepDecodeBody at h ⊢
  cases h with | seq h4 rest =>
  cases rest with | seq h3 rest =>
  cases rest with | seq h2 rest =>
  cases rest with | seq h1 rest =>
  cases rest with | seq h0 hOut =>
  obtain ⟨r4,h4',h4Cell,h4Loc⟩ := denseDecodeDivCall_initialized (offset := 4) hDiv hm hq h4 hPowers
  obtain ⟨r3,h3',h3Cell,h3Loc⟩ := denseDecodeDivCall_initialized (offset := 3) hDiv hm hq h3
    (by rw [h4Loc 6 (by decide),h4Loc 7 (by decide)]; exact fun i hi he => h4'.keeps (hPowers i hi he))
  obtain ⟨r2,h2',h2Cell,h2Loc⟩ := denseDecodeDivCall_initialized (offset := 2) hDiv hm hq h2
    (by rw [h3Loc 6 (by decide),h3Loc 7 (by decide),h4Loc 6 (by decide),h4Loc 7 (by decide)];
        exact fun i hi he => h3'.keeps (h4'.keeps (hPowers i hi he)))
  obtain ⟨r1,h1',h1Cell,h1Loc⟩ := denseDecodeDivCall_initialized (offset := 1) hDiv hm hq h1
    (by rw [h2Loc 6 (by decide),h2Loc 7 (by decide),h3Loc 6 (by decide),h3Loc 7 (by decide),
          h4Loc 6 (by decide),h4Loc 7 (by decide)];
        exact fun i hi he => h2'.keeps (h3'.keeps (h4'.keeps (hPowers i hi he))))
  cases h0 with | store ha he hAddr =>
  cases hOut with | set hSafe =>
  refine ⟨_,.seq h4' (.seq h3' (.seq h2' (.seq h1'
    (.seq (.store ha he hAddr trivial trivial) (.set hSafe trivial))))),?_⟩
  intro i hi hEnd
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  simp only [Expr.val,h1Loc 8 (by decide),h2Loc 8 (by decide),h3Loc 8 (by decide),h4Loc 8 (by decide)]
    at h1Cell h2Cell h3Cell ⊢
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · simp
  · exact Set.mem_insert_of_mem _ h1Cell
  · exact Set.mem_insert_of_mem _ (h1'.keeps h2Cell)
  · exact Set.mem_insert_of_mem _ (h1'.keeps (h2'.keeps h3Cell))
  · exact Set.mem_insert_of_mem _ (h1'.keeps (h2'.keeps (h3'.keeps h4Cell)))

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalRankedReadInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem oracleLightSelectorNatDivmodCall_initialized
    {lim : Limits} {P : Program} {d t pDivmod pMod pQuot ret : ℕ}
    {a b : State} {r : Set ℤ} {args : List Expr}
    {pointer width : ℤ}
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads a r e)
    (hPowers : OracleWalshInitializedRange r pointer width)
    (hBase : frame (args.map (·.val a)) 3 = pointer)
    (hBits : frame (args.map (·.val a)) 4 = width)
    (h : Exec lim P d (.call pDivmod args ret) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (.call pDivmod args ret) a b t r final ∧
      frame (args.map (·.val a)) 5 ∈ final := by
  cases h with
  | call hs hCode hd hRun =>
    rw [hDiv,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack,hCell⟩ := selectorNatDivmod_initialized hm hq hRun (by
      change oracleLightDenseSpan r (frame (args.map (·.val a)) 3) (frame (args.map (·.val a)) 4)
      rw [hBase,hBits]
      exact hPowers)
    exact ⟨final,.call hs hReads hDiv hd hTrack,hCell⟩

set_option maxHeartbeats 1400000 in
/-- Track the physical rank's three native divisions. The first remainder
write authenticates the load in the second division, and the final four
route words are all initialized before the relay. -/
theorem oracleLightSelectorBandRoute_initialized
    {lim : Limits} {P : Program} {d t pDivmod pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ}
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 4) (a.loc 5))
    (h : Exec lim P d (selectorBandRouteBody pDivmod) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorBandRouteBody pDivmod) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 6) 4 := by
  unfold selectorBandRouteBody at h ⊢
  cases h with
  | @seq _ _ a1 _ _ _ _ _ ha ht =>
    obtain ⟨r1,hA,hA3⟩ := oracleLightSelectorNatDivmodCall_initialized hDiv hm hq
      (by simp [OracleNativeExpressionReads]) hPowers rfl rfl ha
    have hA6 := ha.loc_eq_of_notMem_assigns (y := 6) (by simp)
    have hA4 := ha.loc_eq_of_notMem_assigns (y := 4) (by simp)
    have hA5 := ha.loc_eq_of_notMem_assigns (y := 5) (by simp)
    have hA3' : a1.loc 6+3 ∈ r1 := by simpa [frame,Expr.val,Op.eval,hA6] using hA3
    cases ht with
    | @seq _ _ a2 _ _ _ _ _ hb ht =>
      obtain ⟨r2,hB,hB3⟩ := oracleLightSelectorNatDivmodCall_initialized hDiv hm hq
        (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,hA3']) (hPowers.mono hA.keeps)
        (by simpa [frame,Expr.val] using hA4) (by simpa [frame,Expr.val] using hA5) hb
      have hB6 := (hb.loc_eq_of_notMem_assigns (y := 6) (by simp)).trans hA6
      have hB4 := (hb.loc_eq_of_notMem_assigns (y := 4) (by simp)).trans hA4
      have hB5 := (hb.loc_eq_of_notMem_assigns (y := 5) (by simp)).trans hA5
      have hB3' : a.loc 6+3 ∈ r2 := by simpa [frame,Expr.val,Op.eval,hA6] using hB3
      cases ht with
      | @seq _ _ a3 _ _ _ _ _ hc ht =>
        obtain ⟨r3,hC,hC2⟩ := oracleLightSelectorNatDivmodCall_initialized hDiv hm hq
          (by simp [OracleNativeExpressionReads]) (hPowers.mono (hA.keeps.trans hB.keeps))
          (by simpa [frame,Expr.val] using hB4) (by simpa [frame,Expr.val] using hB5) hc
        have hC6 := (hc.loc_eq_of_notMem_assigns (y := 6) (by simp)).trans hB6
        have h2 : a.loc 6+2 ∈ r3 := by simpa [frame,Expr.val,Op.eval,hB6] using hC2
        have h3 : a.loc 6+3 ∈ r3 := hC.keeps hB3'
        cases ht with
        | seq hs0 ht =>
          cases hs0 with
          | store hs0 hv0 hd0 =>
            cases ht with
            | seq hs1 hRet =>
              cases hs1 with
              | store hs1 hv1 hd1 =>
                cases hRet with
                | set hRet =>
                  refine ⟨_,.seq hA (.seq hB (.seq hC (.seq
                    (.store hs0 hv0 hd0 (by trivial) (by trivial))
                    (.seq (.store hs1 hv1 hd1 (by trivial) (by trivial))
                      (.set hRet (by trivial)))))),?_⟩
                  intro j hj hj'
                  simp only [Expr.val,Op.eval,hC6,Set.mem_insert_iff]
                  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                  rcases h with rfl|rfl|rfl|rfl <;> simp [h2,h3]


/-- Connect the actual mixed-radix decoder to its native physical relay.
The relay receives the exact generated four-word route record. -/
theorem oracleLightWalshRankedPhysicalLookup_initialized
    {lim : Limits} {P : Program} {d t pRoute pRelay pDivmod pMod pQuot : ℕ} {relay : Stmt}
    {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some relay)
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t)
    (hContinue : ∀ decoded after td tr ready,
      Exec lim P d (.call pRoute ([30,31,32,33,34,35,0].map v) 36) a decoded td →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 0) 4 →
      Exec lim P (d+1) relay
        ⟨frame ((List.range 30).map a.loc),decoded.mem⟩ after tr →
      ∃ final, OracleNativeInitializedExec lim P (d+1) relay
        ⟨frame ((List.range 30).map a.loc),decoded.mem⟩ after tr ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t r final := by
  unfold walshRankedPhysicalLookupBody at h ⊢
  cases h with
  | seq hDecode hRead =>
    have hDecode' := hDecode
    cases hDecode with
    | @call _ _ decoded _ _ _ _ _ hs hCode hd hRun =>
      rw [hRoute,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨ready,hTrack,hWords⟩ := oracleLightSelectorBandRoute_initialized
        hDiv hm hq hPowers hRun
      cases hRead with
      | @call _ _ target _ _ _ _ time hs' hCode' hd' hRun' =>
        rw [hRelay,Option.some.injEq] at hCode'
        cases hCode'
        have hArgs : ((List.range 30).map v).map (·.val ⟨Function.update a.loc 36 (decoded.loc 0),decoded.mem⟩) =
            (List.range 30).map a.loc := by
          simp only [List.map_map,Function.comp_def,Expr.val]
          apply List.map_congr_left
          intro i hi
          exact Function.update_of_ne (by have := List.mem_range.mp hi; omega) ..
        rw [hArgs] at hRun'
        obtain ⟨final,hTail⟩ := hContinue _ _ _ _ ready hDecode' hTrack.keeps hWords hRun'
        refine ⟨final,.seq (.call hs ?_ hRoute hd hTrack) (.call hs' ?_ hRelay hd' ?_)⟩
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · rwa [hArgs]


/-- The source-row relay reads only the decoded mask rank before handing
the selected table pointers to the ordinary physical relay. -/
theorem oracleLightWalshSourceRouteRelay_initialized
    {lim : Limits} {P : Program} {d t pRelay : ℕ} {relay : Stmt}
    {a b : State} {ready : Set ℤ}
    (hRelay : P[pRelay]? = some relay)
    (hMask : a.loc 0+1 ∈ ready)
    (h : Exec lim P d (walshSourceRouteRelayBody pRelay) a b t)
    (hContinue : ∀ out work,
      let args := ((List.range 30).map walshSourceRouteArg).map (·.val a)
      Exec lim P (d+1) relay ⟨frame args,a.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) relay
        ⟨frame args,a.mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshSourceRouteRelayBody pRelay) a b t ready final := by
  unfold walshSourceRouteRelayBody at h ⊢
  cases h with
  | call hs hCode hd hRun =>
    rw [hRelay,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack⟩ := hContinue _ _ hRun
    refine ⟨final,.call hs ?_ hRelay hd hTrack⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    unfold walshSourceRouteArg
    split_ifs <;> simp [walshSourceRouteLeft,walshSourceRouteRight,walshSourceRouteRead,
      OracleNativeExpressionReads,Expr.val,Op.eval,hMask]

/-- Track the decoder and the source relay in the same initialized
execution. The ordinary relay starts with the pointers selected in RAM. -/
theorem oracleLightWalshRankedSourceRoute_initialized
    {lim : Limits} {P : Program} {d t pRoute pSource pRelay pDivmod pMod pQuot : ℕ}
    {relay : Stmt} {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some relay)
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t)
    (hContinue : ∀ decoded after td tr ready,
      Exec lim P d (.call pRoute ([30,31,32,33,34,35,0].map v) 36) a decoded td →
      r ⊆ ready → OracleWalshInitializedRange ready (a.loc 0) 4 →
      let src : State := ⟨frame ((List.range 30).map a.loc),decoded.mem⟩
      let args := ((List.range 30).map walshSourceRouteArg).map (·.val src)
      Exec lim P (d+2) relay ⟨frame args,decoded.mem⟩ after tr →
      ∃ final, OracleNativeInitializedExec lim P (d+2) relay
        ⟨frame args,decoded.mem⟩ after tr ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t r final := by
  refine oracleLightWalshRankedPhysicalLookup_initialized hRoute hDiv hm hq hSource hPowers h ?_
  intro decoded after td tr ready hDecode hKeep hWords hExec
  have hMask := hWords 1 (by decide) (by decide)
  refine oracleLightWalshSourceRouteRelay_initialized hRelay (by simpa [frame] using hMask) hExec ?_
  exact fun target work => hContinue decoded target td work ready hDecode hKeep hWords

/-- Connect the outer low reader's actual packed-rank computation to the
physical decoder with the rank in the decoder's first argument slot. -/
theorem oracleLightWalshLocatorPhysicalLookup_initialized
    {lim : Limits} {P : Program} {d t pPack pRead pMask pNormal pFrequency pRoute pRelay : ℕ}
    {a b : State} {r : Set ℤ}
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pRoute pRelay))
    (h : Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) a b t)
    (hRank : ∀ after work,
      Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame ((List.range 10).map a.loc),a.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1)
        (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame ((List.range 10).map a.loc),a.mem⟩ after work r ready)
    (hContinue : ∀ packed after tp work ready,
      Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame ((List.range 10).map a.loc),a.mem⟩ packed tp →
      r ⊆ ready →
      let args := ((List.range 30).map fun i => a.loc (10+i)) ++
        [packed.loc 0,a.loc 7,a.loc 9,a.loc 40,a.loc 41,a.loc 42]
      Exec lim P (d+1) (walshRankedPhysicalLookupBody pRoute pRelay)
        ⟨frame args,packed.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshRankedPhysicalLookupBody pRoute pRelay)
        ⟨frame args,packed.mem⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead) a b t r final := by
  unfold walshLocatorPhysicalLookupBody at h ⊢
  cases h with
  | seq hFirst hTail =>
    cases hFirst with
    | @call _ _ packed _ _ _ _ tp hs hc hd hExec =>
      rw [hPack,Option.some.injEq] at hc
      cases hc
      have hMapped : ((List.range 10).map v).map (·.val a) = (List.range 10).map a.loc := by
        simp [List.map_map,Function.comp_def,Expr.val]
      change Exec lim P (d+1) _ ⟨frame (((List.range 10).map v).map (·.val a)),a.mem⟩ packed tp at hExec
      have hPacked := hExec
      rw [hMapped] at hPacked
      obtain ⟨ready,hTracked⟩ := hRank packed tp hPacked
      cases hTail with
      | @call _ _ target _ _ _ _ time hs' hc' hd' hExec' =>
        rw [hRead,Option.some.injEq] at hc'
        cases hc'
        let slots := (List.range 30).map (10+·) ++ [43,7,9,40,41,42]
        let after := State.mk (Function.update a.loc 43 (packed.loc 0)) packed.mem
        have hArgs : (slots.map v).map (·.val after) =
            ((List.range 30).map fun i => a.loc (10+i)) ++
            [packed.loc 0,a.loc 7,a.loc 9,a.loc 40,a.loc 41,a.loc 42] := by
          simp only [slots,List.map_append,List.map_map,Function.comp_def,Expr.val,after,
            List.map_cons,List.map_nil,Function.update_self,Function.update_of_ne (by decide : 7 ≠ 43),
            Function.update_of_ne (by decide : 9 ≠ 43),Function.update_of_ne (by decide : 40 ≠ 43),
            Function.update_of_ne (by decide : 41 ≠ 43),Function.update_of_ne (by decide : 42 ≠ 43)]
          congr 1
        change Exec lim P (d+1) _ ⟨frame ((slots.map v).map (·.val after)),packed.mem⟩ target time at hExec'
        rw [hArgs] at hExec'
        obtain ⟨final,hFinal⟩ := hContinue packed target tp time ready hPacked hTracked.keeps hExec'
        refine ⟨final,.seq (r' := ready) (.call hs ?_ hPack hd ?_) (.call hs' ?_ hRead hd' ?_)⟩
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · change OracleNativeInitializedExec lim P (d+1) _
            ⟨frame (((List.range 10).map v).map (·.val a)),a.mem⟩ packed tp r ready
          rwa [hMapped]
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          trivial
        · change OracleNativeInitializedExec lim P (d+1) _
            ⟨frame ((slots.map v).map (·.val after)),packed.mem⟩ target time ready final
          rwa [hArgs]


set_option maxHeartbeats 1500000 in
/-- Join the physical rank decoder, the shift-list relay and both descriptor
producers. There is a single remaining callback, for the physical band
query after both descriptor records have actually been initialized. -/
theorem oracleLightWalshRankedPhysicalLookup_fromQuery_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx : ℕ}
    {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (hShiftL : a.loc 23+a.loc 28 ∈ r) (hShiftR : a.loc 24+a.loc 29 ∈ r)
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t)
    (hQuery : ∀ (decoded allocated prepared after : State) (td ta tp work : ℕ) (known : Set ℤ),
      Exec lim P d (.call pRoute ([30,31,32,33,34,35,0].map v) 36) a decoded td →
      Exec lim P (d+1) (.call pDescriptor ([22,17,20,23,24,25,26,27,28,29,11].map v) 30)
        ⟨frame ((List.range 30).map a.loc),decoded.mem⟩ allocated ta →
      Exec lim P (d+2) (.call pPrepare ([0,1,2,3,4,5,6,7,8,9,10,11,12].map v) 23)
        ⟨frame ((List.range 23).map a.loc),allocated.mem⟩ prepared tp →
      r ⊆ known →
      OracleWalshInitializedRange known (a.loc 22) 10 →
      OracleWalshInitializedRange known (a.loc 11) 3 →
      Exec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),prepared.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),prepared.mem⟩ after work known final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t r final := by
  refine oracleLightWalshRankedPhysicalLookup_initialized hRoute hDiv hm hq hRelay hPowers h ?_
  intro decoded after td tr ready hDecode hKeep hRouteWords hRead
  refine oracleLightWalshPhysicalLookupRelay_initialized hDescriptor hWrite hPrepared
    (hKeep hShiftL) (hKeep hShiftR) hRead ?_
  intro allocated relayAfter ta tc relayReady hAlloc hKeep' hContext hPrepareCall
  refine oracleLightWalshPreparedPhysicalLookup_initialized hPrepare hLookup
    (fun j hj hj' => hKeep' (hRouteWords j hj (by omega))) hPrepareCall ?_
  intro prepared queryAfter tp work final hPrep hKeep'' hLookupWords hBand
  exact hQuery decoded allocated prepared queryAfter td ta tp work final hDecode hAlloc hPrep
    (hKeep.trans (hKeep'.trans hKeep'')) (hContext.mono hKeep'') hLookupWords hBand

set_option maxHeartbeats 1500000 in
/-- Track the source-selecting route and both descriptor writes before
calling the native band query. -/
theorem oracleLightWalshRankedSourceRoute_fromQuery_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pSource pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx : ℕ}
    {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (hShiftL : a.loc 23+a.loc 28 ∈ r) (hShiftR : a.loc 24+a.loc 29 ∈ r)
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t)
    (hQuery : ∀ (decoded allocated prepared after : State) (td ta tp work : ℕ) (known : Set ℤ),
      Exec lim P d (.call pRoute ([30,31,32,33,34,35,0].map v) 36) a decoded td →
      let src : State := ⟨frame ((List.range 30).map a.loc),decoded.mem⟩
      let args := ((List.range 30).map walshSourceRouteArg).map (·.val src)
      let loc := frame args
      Exec lim P (d+2) (.call pDescriptor ([22,17,20,23,24,25,26,27,28,29,11].map v) 30)
        ⟨loc,decoded.mem⟩ allocated ta →
      Exec lim P (d+3) (.call pPrepare ([0,1,2,3,4,5,6,7,8,9,10,11,12].map v) 23)
        ⟨frame ((List.range 23).map loc),allocated.mem⟩ prepared tp →
      r ⊆ known →
      OracleWalshInitializedRange known (loc 22) 10 →
      OracleWalshInitializedRange known (loc 11) 3 →
      Exec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map loc),prepared.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map loc),prepared.mem⟩ after work known final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t r final := by
  refine oracleLightWalshRankedSourceRoute_initialized hRoute hDiv hm hq hSource hRelay hPowers h ?_
  intro decoded after td tr ready hDecode hKeep hRouteWords src args hRead
  refine oracleLightWalshPhysicalLookupRelay_initialized hDescriptor hWrite hPrepared
    (show frame args 23+frame args 28 ∈ ready from hKeep hShiftL)
    (show frame args 24+frame args 29 ∈ ready from hKeep hShiftR) hRead ?_
  intro allocated relayAfter ta tc relayReady hAlloc hKeep' hContext hPrepareCall
  refine oracleLightWalshPreparedPhysicalLookup_initialized hPrepare hLookup
    (fun j hj hj' => hKeep' (hRouteWords j hj (by omega))) hPrepareCall ?_
  intro prepared queryAfter tp work final hPrep hKeep'' hLookupWords hBand
  exact hQuery decoded allocated prepared queryAfter td ta tp work final hDecode hAlloc hPrep
    (hKeep.trans (hKeep'.trans hKeep'')) (hContext.mono hKeep'') hLookupWords hBand

end APSPResearch

end

/-! ### merged from `OracleLightAcceptedPackedRankInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightCompactNormalRound : Stmt :=
  .ite (M (v 0 +' (v 1 -' k 1 -' v 4)) <' k 2)
    (.set 2 (v 2 +' v 3 *' M (v 0 +' (v 1 -' k 1 -' v 4))) ;;
      .set 3 (k 2 *' v 3)) .skip

private theorem oracleLightCompactNormalRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCell : a.loc 0+(a.loc 1-1-a.loc 4) ∈ r)
    (h : Exec lim P d oracleLightCompactNormalRound a b t) :
    OracleNativeInitializedExec lim P d oracleLightCompactNormalRound a b t r r := by
  unfold oracleLightCompactNormalRound at h ⊢
  have hRead : OracleNativeConditionReads a r (M (v 0 +' (v 1 -' k 1 -' v 4)) <' k 2) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hCell
  cases h with
  | iteFalse hs hc hSkip => cases hSkip; exact .iteFalse hs hc hRead .skip
  | iteTrue hs hc hBoth =>
    cases hBoth with
    | seq hSet hDouble =>
      cases hSet with
      | set hValue =>
        cases hDouble with
        | set hPower =>
          exact .iteTrue hs hc hRead
            (.seq (.set hValue (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hCell))
              (.set hPower (by trivial)))

private theorem oracleLightCompactNormalLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 4 <' v 1) (oracleLightCompactNormalRound ;; .set 4 (v 4 +' k 1)))
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hStart : 0 ≤ a.loc 4) : OracleNativeInitializedExec lim P d body a b t r r := by
  induction h with
  | whileFalse hs hc => cases hBody; exact .whileFalse hs hc (by trivial)
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hFirst hInc =>
      have h0 := hFirst.loc_eq_of_notMem_assigns (y := 0) (by decide +revert)
      have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
      have h4 := hFirst.loc_eq_of_notMem_assigns (y := 4) (by decide +revert)
      have hlo : before.loc 4 < before.loc 1 := hc
      have hFirst' := oracleLightCompactNormalRound_initialized
        (hSpan (before.loc 1-1-before.loc 4) (by omega) (by omega)) hFirst
      cases hInc with
      | set hIncSafe =>
        exact .whileTrue hs hc (by trivial) (.seq hFirst' (.set hIncSafe (by trivial)))
          (ih rfl (by simpa [Function.update_of_ne,h0,h1] using hSpan)
            (by simp [Expr.val,Op.eval,h4]; omega))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The normal rank reads the initialized selector word backwards, within
its supplied length. -/
theorem oracleLightWalshCompactNormalRank_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (h : Exec lim P d walshCompactNormalRankBody a b t) :
    OracleNativeInitializedExec lim P d walshCompactNormalRankBody a b t r r := by
  unfold walshCompactNormalRankBody at h ⊢
  cases h with
  | seq hPow hTail =>
    cases hPow with
    | set hPowSafe =>
      cases hTail with
      | seq hFor hResult =>
        cases hFor with
        | seq hInit hLoop =>
          cases hInit with
          | set hInitSafe =>
            have hLoop' := oracleLightCompactNormalLoop_initialized hLoop rfl
              (by simpa [Function.update_of_ne] using hSpan) (by simp [Expr.val])
            cases hResult with
            | set hResultSafe =>
              exact .seq (.set hPowSafe (by trivial))
                (.seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hResultSafe (by trivial)))

set_option maxHeartbeats 1500000 in
/-- Track the packed-rank producer used by the outer low reader. The
normal loop and actual frequency matrix reads are closed here; its mask
catalog call can contribute additional initialized scratch. -/
theorem oracleLightWalshAcceptedPackedRank_initialized
    {lim : Limits} {P : Program} {d t pMask pNormal pFrequency pRow : ℕ}
    {a b : State} {r : Set ℤ} {maskBody : Stmt}
    (hMask : P[pMask]? = some maskBody)
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRows : P[pRow]? = some walshLocatorParityRowBody)
    (hNormalSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hOppositeSpan : OracleWalshInitializedRange r (a.loc 4) (a.loc 1))
    (hMatrix : ∀ i : ℤ, 0 ≤ i → i < a.loc 5 →
      OracleWalshInitializedRange r (a.loc 3+i*a.loc 1) (a.loc 1))
    (h : Exec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency) a b t)
    (hMaskRun : ∀ out work, Exec lim P (d+1) maskBody
      ⟨frame [a.loc 0,a.loc 1,a.loc 2],a.mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) maskBody
        ⟨frame [a.loc 0,a.loc 1,a.loc 2],a.mem⟩ out work r ready) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshAcceptedPackedRankBody pMask pNormal pFrequency) a b t r final := by
  unfold walshAcceptedPackedRankBody at h ⊢
  cases h with
  | @seq _ _ masked _ _ _ _ _ hM hTail =>
    have hMKeep (i : ℕ) (hi : i ≠ 10) :=
      hM.loc_eq_of_notMem_assigns (y := i) (by simpa [Stmt.assigns] using hi)
    cases hM with
    | call hm hmc hmd hMaskExec =>
      rw [hMask,Option.some.injEq] at hmc
      cases hmc
      obtain ⟨ready,hMask'⟩ := hMaskRun _ _ hMaskExec
      cases hTail with
      | @seq _ _ normal _ _ _ _ _ hN hTail =>
        have hNKeep (i : ℕ) (hi : i ≠ 11) :=
          hN.loc_eq_of_notMem_assigns (y := i) (by simpa [Stmt.assigns] using hi)
        cases hN with
        | call hn hnc hnd hNormalExec =>
          rw [hNormal,Option.some.injEq] at hnc
          cases hnc
          have hNormal' := oracleLightWalshCompactNormalRank_initialized
            (by simpa [frame,Expr.val,hMKeep 0 (by decide),hMKeep 1 (by decide)] using
              hNormalSpan.mono hMask'.keeps) hNormalExec
          cases hTail with
          | seq hF hRet =>
            cases hF with
            | call hf hfc hfd hFreqExec =>
              rw [hFrequency,Option.some.injEq] at hfc
              cases hfc
              have hLoc (i : ℕ) (h10 : i ≠ 10) (h11 : i ≠ 11) :=
                (hNKeep i h11).trans (hMKeep i h10)
              obtain ⟨hFreq',_⟩ := oracleLightWalshLocatorRank_initialized hRows
                (by simpa [frame,Expr.val,hLoc 4 (by decide) (by decide),hLoc 1 (by decide) (by decide)]
                  using hOppositeSpan.mono hMask'.keeps)
                (by
                  intro i hi hlo j hj hlj
                  apply hMask'.keeps
                  have hh := hMatrix i hi (by simpa [frame,Expr.val,hLoc 5 (by decide) (by decide)] using hlo)
                  simpa [frame,Expr.val,hLoc 3 (by decide) (by decide),hLoc 1 (by decide) (by decide)] using
                    hh j hj (by simpa [frame,Expr.val,hLoc 1 (by decide) (by decide)] using hlj))
                hFreqExec
              cases hRet with
              | set hs =>
                exact ⟨ready,.seq (.call hm (by simp [OracleNativeExpressionReads]) hMask hmd hMask')
                  (.seq (.call hn (by simp [OracleNativeExpressionReads]) hNormal hnd hNormal')
                    (.seq (.call hf (by simp [OracleNativeExpressionReads]) hFrequency hfd hFreq')
                      (.set hs (by trivial))))⟩

end APSPResearch

end

/-! ### merged from `OracleLightMaskCatalogInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightPrivateMaskRound : Stmt :=
  .ite (k 1 <' M (v 0 +' v 3)) (.set 2 (v 2 +' v 2 +' k 1)) (.set 2 (v 2 +' v 2))

private theorem oracleLightPrivateMaskRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCell : a.loc 0+a.loc 3 ∈ r)
    (h : Exec lim P d oracleLightPrivateMaskRound a b t) :
    OracleNativeInitializedExec lim P d oracleLightPrivateMaskRound a b t r r := by
  unfold oracleLightPrivateMaskRound at h ⊢
  have hRead : OracleNativeConditionReads a r (k 1 <' M (v 0 +' v 3)) :=
    ⟨trivial,⟨⟨trivial,trivial⟩,hCell⟩⟩
  cases h with
  | iteTrue hs hc hSet => cases hSet with | set h => exact .iteTrue hs hc hRead (.set h (by trivial))
  | iteFalse hs hc hSet => cases hSet with | set h => exact .iteFalse hs hc hRead (.set h (by trivial))

private theorem oracleLightPrivateMaskLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 3 <' v 1) (oracleLightPrivateMaskRound ;; .set 3 (v 3 +' k 1)))
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1)) (hStart : 0 ≤ a.loc 3) :
    OracleNativeInitializedExec lim P d body a b t r r := by
  induction h with
  | whileFalse hs hc => cases hBody; exact .whileFalse hs hc (by trivial)
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hFirst hInc =>
      have h0 := hFirst.loc_eq_of_notMem_assigns (y := 0) (by decide +revert)
      have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
      have h3 := hFirst.loc_eq_of_notMem_assigns (y := 3) (by decide +revert)
      have hFirst' := oracleLightPrivateMaskRound_initialized (hSpan _ hStart hc) hFirst
      cases hInc with
      | set hIncSafe =>
        exact .whileTrue hs hc (by trivial) (.seq hFirst' (.set hIncSafe (by trivial)))
          (ih rfl (by simpa [Function.update_of_ne,h0,h1] using hSpan)
            (by simp [Expr.val,Op.eval,h3]; omega))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The mask-key scan reads the initialized normal selector word and
keeps its intermediate state entirely in registers. -/
theorem oracleLightWalshPrivateMaskKey_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (h : Exec lim P d walshPrivateMaskKeyBody a b t) :
    OracleNativeInitializedExec lim P d walshPrivateMaskKeyBody a b t r r := by
  unfold walshPrivateMaskKeyBody at h ⊢
  cases h with
  | seq hFor hResult =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hInitSafe =>
        have hLoop' := oracleLightPrivateMaskLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hSpan) (by simp [Expr.val])
        cases hResult with
        | set hResultSafe =>
          exact .seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hResultSafe (by trivial))

/-- The phase-local checker reads the expected key and, only on a match,
the one-based rank from the same initialized two-word context. -/
theorem oracleLightWalshFixedPhaseMaskRank_initialized
    {lim : Limits} {P : Program} {d t pKey : ℕ} {a b : State} {r : Set ℤ}
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hCtx : OracleWalshInitializedRange r (a.loc 2) 2)
    (h : Exec lim P d (walshFixedPhaseMaskRankBody pKey) a b t)
    (hKeyMem : ∀ out work,
      Exec lim P (d+1) walshPrivateMaskKeyBody ⟨frame [a.loc 0,a.loc 1],a.mem⟩ out work →
      out.mem = a.mem) :
    OracleNativeInitializedExec lim P d (walshFixedPhaseMaskRankBody pKey) a b t r r ∧
      b.mem = a.mem := by
  unfold walshFixedPhaseMaskRankBody at h ⊢
  cases h with
  | seq hCall hCheck =>
    cases hCall with
    | call hs hc hd hRun =>
      rw [hKey,Option.some.injEq] at hc
      cases hc
      have hRun' := oracleLightWalshPrivateMaskKey_initialized
        (by simpa [Expr.val,frame] using hSpan) hRun
      have hMem := hKeyMem _ _ hRun
      have hKeyLive := hCtx 0 (by decide) (by decide)
      have hRankLive := hCtx 1 (by decide) (by decide)
      cases hCheck with
      | iteTrue hSafe hEq hSet =>
        cases hSet with
        | set hWrite =>
          exact ⟨.seq (.call hs (by simp [OracleNativeExpressionReads]) hKey hd hRun')
            (.iteTrue hSafe hEq (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
              Expr.val,Function.update_of_ne] using hKeyLive)
              (.set hWrite (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,
                Function.update_of_ne] using hRankLive))),hMem⟩
      | iteFalse hSafe hNe hSet =>
        cases hSet with
        | set hWrite =>
          exact ⟨.seq (.call hs (by simp [OracleNativeExpressionReads]) hKey hd hRun')
            (.iteFalse hSafe hNe (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
              Expr.val,Function.update_of_ne] using hKeyLive) (.set hWrite (by trivial))),hMem⟩

/-- Track the actual packed-rank program with the phase-local mask checker. -/
theorem oracleLightWalshAcceptedPackedRank_fixedPhase_initialized
    {lim : Limits} {P : Program} {d t pMask pKey pNormal pFrequency pRow : ℕ}
    {a b : State} {r : Set ℤ}
    (hMask : P[pMask]? = some (walshFixedPhaseMaskRankBody pKey))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRows : P[pRow]? = some walshLocatorParityRowBody)
    (hNormalSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hOppositeSpan : OracleWalshInitializedRange r (a.loc 4) (a.loc 1))
    (hContext : OracleWalshInitializedRange r (a.loc 2) 2)
    (hMatrix : ∀ i : ℤ, 0 ≤ i → i < a.loc 5 →
      OracleWalshInitializedRange r (a.loc 3+i*a.loc 1) (a.loc 1))
    (h : Exec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency) a b t)
    (hKeyMem : ∀ out work,
      Exec lim P (d+2) walshPrivateMaskKeyBody ⟨frame [a.loc 0,a.loc 1],a.mem⟩ out work →
      out.mem = a.mem) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshAcceptedPackedRankBody pMask pNormal pFrequency) a b t r final := by
  refine oracleLightWalshAcceptedPackedRank_initialized hMask hNormal hFrequency hRows
    hNormalSpan hOppositeSpan hMatrix h ?_
  intro out work hExec
  refine ⟨r,(oracleLightWalshFixedPhaseMaskRank_initialized hKey
    (by simpa [frame] using hNormalSpan) (by simpa [frame] using hContext) hExec ?_).1⟩
  intro after steps hRun
  exact hKeyMem after steps (by simpa [frame] using hRun)

/-- A binary-lifting step either retains its cursor or advances it by a
positive stride. The only key read is below the live catalog count. -/
theorem oracleLightSelectorMaskLookupStep_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hKeys : OracleWalshInitializedRange r (a.loc 3) (a.loc 2))
    (hLo : 0 ≤ a.loc 0) (hStride : 0 < a.loc 1)
    (h : Exec lim P d selectorMaskLookupStepBody a b t) :
    OracleNativeInitializedExec lim P d selectorMaskLookupStepBody a b t r r ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 0 := by
  unfold selectorMaskLookupStepBody at h ⊢
  cases h with
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc (by trivial) .skip,rfl,hLo⟩
  | iteTrue hs hc hInside =>
    have hRead : OracleNativeConditionReads a r (M (v 3 +' (v 0 +' v 1 -' k 1)) <' v 4) := by
      have hlt : a.loc 0+a.loc 1 ≤ a.loc 2 := by
        simpa [Cond.Holds,Expr.val,Op.eval] using hc
      have hCell := hKeys (a.loc 0+a.loc 1-1) (by omega) (by omega)
      simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hCell
    cases hInside with
    | iteFalse hs' hc' hSkip =>
      cases hSkip
      exact ⟨.iteTrue hs hc (by trivial) (.iteFalse hs' hc' hRead .skip),rfl,hLo⟩
    | iteTrue hs' hc' hSet =>
      cases hSet with
      | set hSafe =>
        exact ⟨.iteTrue hs hc (by trivial) (.iteTrue hs' hc' hRead (.set hSafe (by trivial))),
          rfl,by simp [Expr.val,Op.eval]; omega⟩

private def oracleLightMaskLookupRound (pStep : ℕ) : Stmt :=
  .call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5

private theorem oracleLightMaskLookupLoop_initialized
    {lim : Limits} {P : Program} {d t pStep : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 6 <' v 0) (oracleLightMaskLookupRound pStep ;; .set 6 (v 6 +' k 1)))
    (hKeys : OracleWalshInitializedRange r (a.loc 2) (a.loc 1))
    (hPowers : OracleWalshInitializedRange r (a.loc 4) (a.loc 0))
    (hPowerVals : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < a.mem (a.loc 4+i).toNat)
    (hCursor : 0 ≤ a.loc 5) (hIdx : 0 ≤ a.loc 6) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ b.mem = a.mem ∧ 0 ≤ b.loc 5 := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl,hCursor⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hFirst hInc =>
      unfold oracleLightMaskLookupRound at hFirst
      have h0 := hFirst.loc_eq_of_notMem_assigns (y := 0) (by simp [Stmt.assigns])
      have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by simp [Stmt.assigns])
      have h2 := hFirst.loc_eq_of_notMem_assigns (y := 2) (by simp [Stmt.assigns])
      have h4 := hFirst.loc_eq_of_notMem_assigns (y := 4) (by simp [Stmt.assigns])
      have h6 := hFirst.loc_eq_of_notMem_assigns (y := 6) (by simp [Stmt.assigns])
      have hi : before.loc 6 < before.loc 0 := hc
      have hp := hPowerVals (before.loc 0-before.loc 6-1) (by omega) (by omega)
      have hpRead := hPowers (before.loc 0-before.loc 6-1) (by omega) (by omega)
      cases hFirst with
      | call hSafe hCode hDepth hRun =>
        rw [hStep,Option.some.injEq] at hCode
        cases hCode
        obtain ⟨hTrack,hMem,hNext⟩ := oracleLightSelectorMaskLookupStep_initialized
          (by simpa [frame,Expr.val] using hKeys) (by simpa [frame,Expr.val] using hCursor)
          (by simpa [frame,Expr.val,Op.eval] using hp) hRun
        cases hInc with
        | set hIncSafe =>
          obtain ⟨hTail,hTailMem,hFinal⟩ := ih rfl
            (by simpa [Function.update_of_ne,h1,h2] using hKeys)
            (by simpa [Function.update_of_ne,h4,h0] using hPowers)
            (by simpa [Function.update_of_ne,h4,h0,hMem] using hPowerVals)
            (by simpa [Function.update_of_ne] using hNext)
            (by simp [Expr.val,Op.eval]; omega)
          refine ⟨.whileTrue hs hc (by trivial) (.seq (.call hSafe ?_ hStep hDepth hTrack)
            (.set hIncSafe (by trivial))) hTail,hTailMem.trans hMem,hFinal⟩
          intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl <;>
            simp [OracleNativeExpressionReads,Expr.val,Op.eval,hpRead]
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- Search an initialized sparse mask catalog using its positive binary
powers. The returned catalog cursor remains nonnegative. -/
theorem oracleLightSelectorMaskLookup_initialized
    {lim : Limits} {P : Program} {d t pStep : ℕ} {a b : State} {r : Set ℤ}
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hKeys : OracleWalshInitializedRange r (a.loc 2) (a.loc 1))
    (hPowers : OracleWalshInitializedRange r (a.loc 4) (a.loc 0))
    (hPowerVals : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < a.mem (a.loc 4+i).toNat)
    (hCursor : 0 ≤ a.loc 5)
    (h : Exec lim P d (selectorMaskLookupBody pStep) a b t) :
    OracleNativeInitializedExec lim P d (selectorMaskLookupBody pStep) a b t r r ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 0 := by
  unfold selectorMaskLookupBody at h ⊢
  cases h with
  | seq hFor hResult =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hInitSafe =>
        obtain ⟨hLoop',hMem,hFinal⟩ := oracleLightMaskLookupLoop_initialized hStep hLoop rfl
          (by simpa [Function.update_of_ne] using hKeys)
          (by simpa [Function.update_of_ne] using hPowers)
          (by simpa [Function.update_of_ne] using hPowerVals)
          (by simpa [Function.update_of_ne] using hCursor) (by simp [Expr.val])
        cases hResult with
        | set hResultSafe =>
          exact ⟨.seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hResultSafe (by trivial)),
            hMem,by simpa [Expr.val] using hFinal⟩


set_option maxHeartbeats 1200000 in
/-- A successful mask lookup reads only the selected initialized payload.
Both miss paths return zero without reading a payload. -/
theorem oracleLightSelectorMaskCatalogFind_initialized
    {lim : Limits} {P : Program} {d t pLookup pStep : ℕ} {a b : State} {r : Set ℤ}
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hKeys : OracleWalshInitializedRange r (a.loc 2) (a.loc 1))
    (hPayload : OracleWalshInitializedRange r (a.loc 5) (a.loc 1))
    (hPowers : OracleWalshInitializedRange r (a.loc 4) (a.loc 0))
    (hPowerVals : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < a.mem (a.loc 4+i).toNat)
    (h : Exec lim P d (selectorMaskCatalogFindBody pLookup) a b t) :
    OracleNativeInitializedExec lim P d (selectorMaskCatalogFindBody pLookup) a b t r r := by
  unfold selectorMaskCatalogFindBody at h ⊢
  cases h with
  | seq hSearch hChoose =>
    cases hSearch with
    | call hArgs hCode hDepth hRun =>
      rw [hl,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨hTrack,_,hCursor⟩ := oracleLightSelectorMaskLookup_initialized hs
        (by simpa [frame,Expr.val] using hKeys) (by simpa [frame,Expr.val] using hPowers)
        (by simpa [frame,Expr.val] using hPowerVals) (by simp [frame,Expr.val]) hRun
      refine .seq (.call hArgs (by simp [OracleNativeExpressionReads]) hl hDepth hTrack) ?_
      cases hChoose with
      | iteFalse hSafe hMiss hZero =>
        cases hZero with | set hs => exact .iteFalse hSafe hMiss (by trivial) (.set hs (by trivial))
      | @iteTrue _ _ _ _ _ _ _ hSafe hFound hCheck =>
        have hlt : _ := hFound
        simp only [Cond.Holds,Expr.val,Function.update_self,Function.update_of_ne (by decide : 1 ≠ 6)] at hlt
        have hKey := hKeys _ hCursor hlt
        have hPay := hPayload _ hCursor hlt
        cases hCheck with
        | iteFalse hSafe' hWrong hZero =>
          cases hZero with
          | set hZeroSafe =>
            exact .iteTrue hSafe hFound (by trivial) (.iteFalse hSafe' hWrong
              (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,
                Function.update_of_ne] using hKey) (.set hZeroSafe (by trivial)))
        | iteTrue hSafe' hMatch hLoad =>
          cases hLoad with
          | set hLoadSafe =>
            exact .iteTrue hSafe hFound (by trivial) (.iteTrue hSafe' hMatch
              (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,
                Function.update_of_ne] using hKey) (.set hLoadSafe
                (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne] using hPay)))

/-- The actual global-good lookup runs the normal-word key scan and
passes the five initialized metadata fields and the key into the catalog. -/
theorem oracleLightWalshGlobalGoodCatalog_initialized
    {lim : Limits} {P : Program} {d t pKey pFind pLookup : ℕ} {a b : State} {r : Set ℤ}
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hContext : OracleWalshInitializedRange r (a.loc 2) 5)
    (h : Exec lim P d (walshGlobalGoodCatalogBody pKey pFind) a b t)
    (hContinue : ∀ (keyed out : State) (tk time : ℕ),
      Exec lim P (d+1) walshPrivateMaskKeyBody ⟨frame [a.loc 0,a.loc 1],a.mem⟩ keyed tk →
      let value (i : ℤ) := keyed.mem (a.loc 2+i).toNat
      Exec lim P (d+1) (selectorMaskCatalogFindBody pLookup)
        ⟨frame [value 0,value 1,value 2,keyed.loc 0,value 3,value 4],keyed.mem⟩ out time →
      OracleNativeInitializedExec lim P (d+1) (selectorMaskCatalogFindBody pLookup)
        ⟨frame [value 0,value 1,value 2,keyed.loc 0,value 3,value 4],keyed.mem⟩ out time r r) :
    OracleNativeInitializedExec lim P d (walshGlobalGoodCatalogBody pKey pFind) a b t r r := by
  unfold walshGlobalGoodCatalogBody at h ⊢
  cases h with
  | seq hKey hFind =>
    cases hKey with
    | @call _ _ keyed _ _ _ _ _ hs hCode hd hRun =>
      rw [hk,Option.some.injEq] at hCode
      cases hCode
      have hKey' := oracleLightWalshPrivateMaskKey_initialized (r := r)
        (by simpa [frame,Expr.val] using hNormal) hRun
      cases hFind with
      | call hs' hc' hd' hRun' =>
        rw [hf,Option.some.injEq] at hc'
        cases hc'
        have hTrack := hContinue keyed _ _ _ hRun (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hRun')
        refine .seq (.call hs (by simp [OracleNativeExpressionReads]) hk hd hKey')
          (.call hs' ?_ hf hd' (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hTrack))
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals
          first
          | trivial
          | simpa [OracleNativeExpressionReads,Expr.val,Function.update_of_ne] using hContext 0 (by decide) (by decide)
          | exact ⟨⟨trivial,trivial⟩,hContext _ (by norm_num [Expr.val]) (by norm_num [Expr.val])⟩


/-- Close the global-good catalog on its actual metadata and initialized
key, payload, and power spans. -/
theorem oracleLightWalshGlobalGoodCatalog_fromInput_initialized
    {lim : Limits} {P : Program}
    {d t pKey pFind pLookup pStep normal cols context levels count keys powers payload fuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hKey : Meets lim P pKey (d+1) [normal,cols] μ fuel (fun _ mem => mem = μ))
    (hFields : Seg μ context [levels,count,keys,powers,payload])
    (hNormal : OracleWalshInitializedRange r normal cols)
    (hContext : OracleWalshInitializedRange r context 5)
    (hKeys : OracleWalshInitializedRange r keys count)
    (hPayload : OracleWalshInitializedRange r payload count)
    (hPowers : OracleWalshInitializedRange r powers levels)
    (hPowerVals : ∀ i : ℤ, 0 ≤ i → i < levels → 0 < μ ((powers : ℤ)+i).toNat)
    (h : Exec lim P d (walshGlobalGoodCatalogBody pKey pFind) ⟨frame [normal,cols,context],μ⟩ out t) :
    OracleNativeInitializedExec lim P d (walshGlobalGoodCatalogBody pKey pFind)
      ⟨frame [normal,cols,context],μ⟩ out t r r := by
  refine oracleLightWalshGlobalGoodCatalog_initialized hk hf hNormal hContext h ?_
  intro keyed target tk time hExec
  dsimp only
  intro hLookup
  obtain ⟨_,hCode,hEnds⟩ := hKey
  rw [hk,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ref,_,hReference,_,hMem⟩ := hEnds
  obtain ⟨he,_⟩ := oracleNativeExec_unique hReference hExec
  rw [he] at hMem
  have h0 : μ context = (levels : ℤ) := hFields 0 (by change 0 < 5; decide)
  have h1 : μ (context+1) = (count : ℤ) := hFields 1 (by change 1 < 5; decide)
  have h2 : μ (context+2) = (keys : ℤ) := hFields 2 (by change 2 < 5; decide)
  have h3 : μ (context+3) = (powers : ℤ) := hFields 3 (by change 3 < 5; decide)
  have h4 : μ (context+4) = (payload : ℤ) := hFields 4 (by change 4 < 5; decide)
  have hAddr1 : ((context : ℤ)+1).toNat = context+1 := by omega
  have hAddr2 : ((context : ℤ)+2).toNat = context+2 := by omega
  have hAddr3 : ((context : ℤ)+3).toNat = context+3 := by omega
  have hAddr4 : ((context : ℤ)+4).toNat = context+4 := by omega
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ,add_zero,Int.toNat_natCast,
    hAddr1,hAddr2,hAddr3,hAddr4,hMem,h0,h1,h2,h3,h4] at hLookup ⊢
  exact oracleLightSelectorMaskCatalogFind_initialized hl hs hKeys hPayload hPowers hPowerVals hLookup


/-- The complete packed-rank producer runs with an initialized mask catalog,
the two selector words, and the frequency matrix. -/
theorem oracleLightWalshAcceptedPackedRank_fromCatalog_initialized
    {lim : Limits} {P : Program}
    {d t pMask pKey pFind pLookup pStep pNormal pFrequency pRow
      normal cols context xi opposite rows levels count keys powers payload fuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {band bandWidth plane labelWidth : ℤ}
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRows : P[pRow]? = some walshLocatorParityRowBody)
    (hKey : Meets lim P pKey (d+2) [normal,cols] μ fuel (fun _ mem => mem = μ))
    (hFields : Seg μ context [levels,count,keys,powers,payload])
    (hNormalSpan : OracleWalshInitializedRange r normal cols)
    (hOppositeSpan : OracleWalshInitializedRange r opposite cols)
    (hMatrix : ∀ i : ℤ, 0 ≤ i → i < rows → OracleWalshInitializedRange r (xi+i*cols) cols)
    (hContext : OracleWalshInitializedRange r context 5)
    (hKeys : OracleWalshInitializedRange r keys count)
    (hPayload : OracleWalshInitializedRange r payload count)
    (hPowers : OracleWalshInitializedRange r powers levels)
    (hPowerVals : ∀ i : ℤ, 0 ≤ i → i < levels → 0 < μ ((powers : ℤ)+i).toNat)
    (h : Exec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame [normal,cols,context,xi,opposite,rows,band,bandWidth,plane,labelWidth],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame [normal,cols,context,xi,opposite,rows,band,bandWidth,plane,labelWidth],μ⟩ out t r final := by
  refine oracleLightWalshAcceptedPackedRank_initialized hMask hNormal hFrequency hRows
    hNormalSpan hOppositeSpan hMatrix h ?_
  intro after work hRun
  exact ⟨r,oracleLightWalshGlobalGoodCatalog_fromInput_initialized hk hf hl hs hKey hFields
    hNormalSpan hContext hKeys hPayload hPowers hPowerVals hRun⟩

end APSPResearch

end

/-! ### merged from `OracleLightWeightedOperandInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightRawCountRound : Stmt :=
  .ite (M (v 0 +' v 4) =' v 2) (.set 3 (v 3 +' k 1)) .skip

private theorem oracleLightRawCountRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCell : a.loc 0+a.loc 4 ∈ r)
    (h : Exec lim P d oracleLightRawCountRound a b t) :
    OracleNativeInitializedExec lim P d oracleLightRawCountRound a b t r r ∧
      (b.loc 3 = a.loc 3 ∨ b.loc 3 = a.loc 3+1) ∧ b.mem = a.mem := by
  unfold oracleLightRawCountRound at h ⊢
  have hRead : OracleNativeConditionReads a r (M (v 0 +' v 4) =' v 2) :=
    ⟨⟨⟨trivial,trivial⟩,hCell⟩,trivial⟩
  cases h with
  | iteTrue hs hc hSet =>
    cases hSet with
    | set hSafe => exact ⟨.iteTrue hs hc hRead (.set hSafe (by trivial)),Or.inr (by simp [Expr.val,Op.eval]),rfl⟩
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc hRead .skip,Or.inl rfl,rfl⟩

private theorem oracleLightRawCountLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 4 <' v 1) (oracleLightRawCountRound ;; .set 4 (v 4 +' k 1)))
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hIdx : 0 ≤ a.loc 4) (hIdx' : a.loc 4 ≤ a.loc 1)
    (hCount : 0 ≤ a.loc 3) (hCount' : a.loc 3 ≤ a.loc 4) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ 0 ≤ b.loc 3 ∧ b.loc 3 ≤ a.loc 1 ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),hCount,hCount'.trans hIdx',rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hFirst hInc =>
      have h0 := hFirst.loc_eq_of_notMem_assigns (y := 0) (by decide +revert)
      have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
      have h4 := hFirst.loc_eq_of_notMem_assigns (y := 4) (by decide +revert)
      have hlt : before.loc 4 < before.loc 1 := hc
      obtain ⟨hTrack,hValue,hMem⟩ := oracleLightRawCountRound_initialized (hSpan _ hIdx hlt) hFirst
      cases hInc with
      | set hIncSafe =>
        obtain ⟨hTail,hFin,hUpper,hTailMem⟩ := ih rfl
          (by simpa [Function.update_of_ne,h0,h1] using hSpan)
          (by simp [Expr.val,Op.eval,h4]; omega)
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h4,h1]; omega)
          (by simp [Function.update_of_ne]; omega)
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h4]; omega)
        exact ⟨.whileTrue hs hc (by trivial) (.seq hTrack (.set hIncSafe (by trivial))) hTail,
          hFin,by simpa [Function.update_of_ne,h1] using hUpper,hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The raw counting loop reads only the initialized selector word, and
its return count stays between zero and the word length. -/
theorem oracleLightWalshRawCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hLen : 0 ≤ a.loc 1) (hInitial : a.loc 3 = 0)
    (h : Exec lim P d walshRawCountBody a b t) :
    OracleNativeInitializedExec lim P d walshRawCountBody a b t r r ∧
      0 ≤ b.loc 0 ∧ b.loc 0 ≤ a.loc 1 ∧ b.mem = a.mem := by
  unfold walshRawCountBody at h ⊢
  cases h with
  | seq hFor hRet =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hInitSafe =>
        obtain ⟨hLoop',hLo,hHi,hMem⟩ := oracleLightRawCountLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hSpan)
          (by simp [Expr.val]) (by simpa [Expr.val,Function.update_of_ne] using hLen)
          (by simp [Function.update_of_ne,hInitial]) (by simp [Expr.val,Function.update_of_ne,hInitial])
        cases hRet with
        | set hRetSafe =>
          exact ⟨.seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hRetSafe (by trivial)),
            by simpa [Expr.val] using hLo,by simpa [Expr.val,Function.update_of_ne] using hHi,hMem⟩


private def oracleLightLocatorPhysicalContextExpr (i : ℕ) : Expr :=
  if i = 0 ∨ i = 25 then v 0
  else if i = 4 ∨ i = 26 then v 1
  else if i = 31 then v 2
  else M (v 3 +' k i)

/-- Track the low reader's actual 43-word context argument load. The
injected selector pointers and side are kept in registers. -/
theorem oracleLightWalshLocatorPhysicalContext_initialized
    {lim : Limits} {P : Program} {d t pLookup pPack pRead : ℕ} {a b : State} {r : Set ℤ}
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hContext : OracleWalshInitializedRange r (a.loc 3) 43)
    (h : Exec lim P d (walshLocatorPhysicalContextBody pLookup) a b t)
    (hContinue : ∀ out work,
      let args := (List.range 43).map fun (i : ℕ) => if i = 0 ∨ i = 25 then a.loc 0
        else if i = 4 ∨ i = 26 then a.loc 1
        else if i = 31 then a.loc 2 else a.mem (a.loc 3+i).toNat
      Exec lim P (d+1) (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,a.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1)
        (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,a.mem⟩ out work r final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalContextBody pLookup) a b t r final := by
  unfold walshLocatorPhysicalContextBody at h ⊢
  cases h with
  | @call _ _ target _ _ _ _ work hs hc hd hRun =>
    rw [hLookup,Option.some.injEq] at hc
    cases hc
    let exprs := (List.range 43).map oracleLightLocatorPhysicalContextExpr
    have hArgs : exprs.map (·.val a) = (List.range 43).map (fun (i : ℕ) => if i = 0 ∨ i = 25 then a.loc 0
        else if i = 4 ∨ i = 26 then a.loc 1
        else if i = 31 then a.loc 2 else a.mem (a.loc 3+i).toNat) := by
      simp only [exprs,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro i _
      unfold oracleLightLocatorPhysicalContextExpr
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    change Exec lim P (d+1) _ ⟨frame (exprs.map (·.val a)),a.mem⟩ target work at hRun
    rw [hArgs] at hRun
    obtain ⟨final,hTracked⟩ := hContinue target work hRun
    refine ⟨final,.call hs ?_ hLookup hd ?_⟩
    · intro e he
      change e ∈ exprs at he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      unfold oracleLightLocatorPhysicalContextExpr
      split <;> try trivial
      split <;> try trivial
      split <;> try trivial
      have hi' : i < 43 := List.mem_range.mp hi
      exact ⟨⟨trivial,trivial⟩,hContext (i : ℤ) (by positivity) (by exact_mod_cast hi')⟩
    · change OracleNativeInitializedExec lim P (d+1) _
        ⟨frame (exprs.map (·.val a)),a.mem⟩ target work r final
      rwa [hArgs]

/-- The locator's existing context writer initializes all 43 words. -/
theorem oracleLightWalshLocatorPhysicalContextWrite_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshLocatorPhysicalContextWriteBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d walshLocatorPhysicalContextWriteBody a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) 43 := by
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightStoreRegisterList_initialized
    (r := r) (offset := 0) ((List.range 43).map (·+1)) h
  exact ⟨final,hTrack,by simpa using hSpan⟩


/-- The weighted operand's counting, orientation, run test and post-read
weighting are tracked on the existing executable body. The guard and
the physical reader are supplied at their actual call states. -/
theorem oracleLightWalshGlobalOperand_withGuard_initialized
    {lim : Limits} {P : Program} {d t pCount pGood pRead : ℕ}
    {a b : State} {r : Set ℤ} {good read : Stmt}
    (accepted : Prop)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some good) (hRead : P[pRead]? = some read)
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hOpposite : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hLen : 0 ≤ a.loc 2)
    (hWeights : OracleWalshInitializedRange r (a.loc 5) (a.loc 2+1))
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t)
    (hGuard : ∀ (before out : State) (work : ℕ),
      before.mem = a.mem → before.loc 0 = a.loc 0 → before.loc 2 = a.loc 2 → before.loc 6 = a.loc 6 →
      Exec lim P (d+1) good ⟨frame [before.loc 0,before.loc 2,before.loc 6],before.mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) good
        ⟨frame [before.loc 0,before.loc 2,before.loc 6],before.mem⟩ out work r ready ∧ out.mem = before.mem ∧ (out.loc 0 = 1 → accepted))
    (hLookup : ∀ (before out : State) (work : ℕ) (ready : Set ℤ),
      accepted → r ⊆ ready → before.mem = a.mem → before.loc 0 = a.loc 0 → before.loc 1 = a.loc 1 →
      before.loc 3 = a.loc 3 → before.loc 6 = a.loc 6 →
      Exec lim P (d+1) read ⟨frame [before.loc 0,before.loc 1,before.loc 3,before.loc 6],before.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame [before.loc 0,before.loc 1,before.loc 3,before.loc 6],before.mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t r final := by
  unfold walshGlobalOperandBody at h ⊢
  cases h with
  | @seq _ _ c1 _ _ _ _ _ hN hTail =>
    have hNLoc (j : ℕ) (hj : j ≠ 7) := hN.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
    cases hN with
    | @call _ _ countN _ _ _ _ _ hn hCode hd hRun =>
      let c1 : State := ⟨Function.update a.loc 7 (countN.loc 0),countN.mem⟩
      rw [hCount,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨hN',hLo,hHi,hNMem⟩ := oracleLightWalshRawCount_initialized
        (by simpa [frame,Expr.val] using hNormal) (by simpa [frame,Expr.val] using hLen)
        (by simp [frame,Expr.val]) hRun
      have hNLo : 0 ≤ c1.loc 7 := by simpa only [c1,Function.update_self] using hLo
      have hNHi : c1.loc 7 ≤ a.loc 2 := by simpa [c1,frame,Expr.val] using hHi
      cases hTail with
      | @seq _ _ c2 _ _ _ _ _ hO hTail =>
        have hOLoc (j : ℕ) (hj : j ≠ 8) := hO.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
        cases hO with
        | @call _ _ countO _ _ _ _ _ ho hoc hod hORun =>
          let c2 : State := ⟨Function.update c1.loc 8 (countO.loc 0),countO.mem⟩
          rw [hCount,Option.some.injEq] at hoc
          cases hoc
          obtain ⟨hO',_,_,hOMem⟩ := oracleLightWalshRawCount_initialized
            (by simpa [frame,Expr.val,hNLoc 1 (by decide),hNLoc 2 (by decide)] using hOpposite)
            (by simpa [frame,Expr.val,hNLoc 2 (by decide)] using hLen)
            (by simp [frame,Expr.val]) hORun
          cases hTail with
          | @seq _ _ c3 _ _ branch orientTime time hDirection hBranch =>
            have hDLoc (j : ℕ) (hj : j ≠ 9) :=
              hDirection.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
            have hAllLoc (j : ℕ) (h7 : j ≠ 7) (h8 : j ≠ 8) (h9 : j ≠ 9) :=
              (hDLoc j h9).trans ((hOLoc j h8).trans (hNLoc j h7))
            have hCountEq : c3.loc 7 = c1.loc 7 :=
              (hDLoc 7 (by decide)).trans (hOLoc 7 (by decide))
            have hDirection' : OracleNativeInitializedExec lim P d
                (.ite (v 3 =' k 1) (.set 9 (v 7 -' v 8)) (.set 9 (v 8 -' v 7))) c2 c3 orientTime r r ∧ c3.mem = c2.mem := by
              cases hDirection with
              | iteTrue hs hc hSet => cases hSet with | set hSafe => exact ⟨.iteTrue hs hc (by trivial) (.set hSafe (by trivial)),rfl⟩
              | iteFalse hs hc hSet => cases hSet with | set hSafe => exact ⟨.iteFalse hs hc (by trivial) (.set hSafe (by trivial)),rfl⟩
            have hMem : c3.mem = a.mem := hDirection'.2.trans (hOMem.trans hNMem)
            obtain ⟨final,hBranch'⟩ :
                ∃ final, OracleNativeInitializedExec lim P d
                  (.ite (v 9 =' v 4)
                    (.call pGood [v 0,v 2,v 6] 10 ;;
                      .ite (v 10 =' k 1)
                        (.call pRead [v 0,v 1,v 3,v 6] 11 ;; .set 0 (M (v 5 +' v 7) *' v 11))
                        (.set 0 (k 0)))
                    (.set 0 (k 0))) c3 b time r final := by
              cases hBranch with
              | iteFalse hs hc hSet =>
                cases hSet with | set hSafe => exact ⟨r,.iteFalse hs hc (by trivial) (.set hSafe (by trivial))⟩
              | iteTrue hs hc hYes =>
                cases hYes with
                | @seq _ _ c4 _ _ _ _ _ hGoodCall hResult =>
                  have hGLoc (j : ℕ) (hj : j ≠ 10) :=
                    hGoodCall.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
                  cases hGoodCall with
                  | @call _ _ guarded _ _ _ _ _ hg hgc hgd hGRun =>
                    let c4 : State := ⟨Function.update c3.loc 10 (guarded.loc 0),guarded.mem⟩
                    rw [hGood,Option.some.injEq] at hgc
                    cases hgc
                    obtain ⟨ready,hGood',hGuardMem,hAccepted⟩ := hGuard c3 _ _ hMem
                      (hAllLoc 0 (by decide) (by decide) (by decide))
                      (hAllLoc 2 (by decide) (by decide) (by decide))
                      (hAllLoc 6 (by decide) (by decide) (by decide)) hGRun
                    cases hResult with
                    | iteFalse hs' hc' hZero =>
                      cases hZero with
                      | set hSafe =>
                        exact ⟨ready,.iteTrue hs hc (by trivial)
                          (.seq (.call hg (by simp [OracleNativeExpressionReads]) hGood hgd hGood')
                            (.iteFalse hs' hc' (by trivial) (.set hSafe (by trivial))))⟩
                    | iteTrue hs' hc' hMore =>
                      cases hMore with
                      | @seq _ _ c5 _ _ _ _ _ hReadCall hWeight =>
                        have hGL (j : ℕ) (h7 : j ≠ 7) (h8 : j ≠ 8) (h9 : j ≠ 9) (h10 : j ≠ 10) :=
                          (hGLoc j h10).trans (hAllLoc j h7 h8 h9)
                        have hRLoc (j : ℕ) (hj : j ≠ 11) :=
                          hReadCall.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
                        cases hReadCall with
                        | @call _ _ readOut _ _ _ _ _ hr hrc hrd hRRun =>
                          let c5 : State := ⟨Function.update c4.loc 11 (readOut.loc 0),readOut.mem⟩
                          rw [hRead,Option.some.injEq] at hrc
                          cases hrc
                          have hGuardOne : guarded.loc 0 = 1 := by
                            simpa [c4,Expr.val,Op.eval] using hc'
                          obtain ⟨final,hRead'⟩ := hLookup c4 _ _ ready (hAccepted hGuardOne) hGood'.keeps (hGuardMem.trans hMem)
                            (hGL 0 (by decide) (by decide) (by decide) (by decide))
                            (hGL 1 (by decide) (by decide) (by decide) (by decide))
                            (hGL 3 (by decide) (by decide) (by decide) (by decide))
                            (hGL 6 (by decide) (by decide) (by decide) (by decide)) hRRun
                          have hWeightBase := (hRLoc 5 (by decide)).trans
                            (hGL 5 (by decide) (by decide) (by decide) (by decide))
                          have hWeightIdx := (hRLoc 7 (by decide)).trans ((hGLoc 7 (by decide)).trans hCountEq)
                          have hCell : c5.loc 5+c5.loc 7 ∈ final := by
                            rw [hWeightBase,hWeightIdx]
                            exact hRead'.keeps (hGood'.keeps (hWeights _ hNLo (by omega)))
                          cases hWeight with
                          | set hSafe =>
                            exact ⟨final,.iteTrue hs hc (by trivial)
                              (.seq (.call hg (by simp [OracleNativeExpressionReads]) hGood hgd hGood')
                                (.iteTrue hs' hc' (by trivial)
                                  (.seq (.call hr (by simp [OracleNativeExpressionReads]) hRead hrd hRead')
                                    (.set hSafe (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,c4,c5,Function.update_of_ne] using hCell)))))⟩
            exact ⟨final,.seq (.call hn (by simp [OracleNativeExpressionReads]) hCount hd hN')
              (.seq (.call ho (by simp [OracleNativeExpressionReads]) hCount hod hO')
                (.seq hDirection'.1 hBranch'))⟩


theorem oracleLightWalshGlobalOperand_initialized
    {lim : Limits} {P : Program} {d t pCount pGood pRead : ℕ}
    {a b : State} {r : Set ℤ} {good read : Stmt}
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some good) (hRead : P[pRead]? = some read)
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hOpposite : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hLen : 0 ≤ a.loc 2)
    (hWeights : OracleWalshInitializedRange r (a.loc 5) (a.loc 2+1))
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t)
    (hGuard : ∀ (before out : State) (work : ℕ),
      before.mem = a.mem → before.loc 0 = a.loc 0 → before.loc 2 = a.loc 2 → before.loc 6 = a.loc 6 →
      Exec lim P (d+1) good ⟨frame [before.loc 0,before.loc 2,before.loc 6],before.mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) good
        ⟨frame [before.loc 0,before.loc 2,before.loc 6],before.mem⟩ out work r ready ∧ out.mem = before.mem)
    (hLookup : ∀ (before out : State) (work : ℕ) (ready : Set ℤ),
      r ⊆ ready → before.mem = a.mem → before.loc 0 = a.loc 0 → before.loc 1 = a.loc 1 →
      before.loc 3 = a.loc 3 → before.loc 6 = a.loc 6 →
      Exec lim P (d+1) read ⟨frame [before.loc 0,before.loc 1,before.loc 3,before.loc 6],before.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame [before.loc 0,before.loc 1,before.loc 3,before.loc 6],before.mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t r final := by
  refine oracleLightWalshGlobalOperand_withGuard_initialized True hCount hGood hRead hNormal
    hOpposite hLen hWeights h ?_ ?_
  · intro before out work hMem h0 h2 h6 hRun
    obtain ⟨ready,hTrack,hStable⟩ := hGuard before out work hMem h0 h2 h6 hRun
    exact ⟨ready,hTrack,hStable,fun _ => trivial⟩
  · intro before out work ready _
    exact hLookup before out work ready

/-- The good-word guard reads the mask-context pointer from slot two and
calls the initialized mask catalog only through that live pointer. -/
theorem oracleLightWalshLocatorGoodGuard_initialized
    {lim : Limits} {P : Program} {d t pMask : ℕ} {a b : State} {r : Set ℤ} {mask : Stmt}
    (hMask : P[pMask]? = some mask)
    (hContext : a.loc 2+2 ∈ r)
    (h : Exec lim P d (walshLocatorGoodGuardBody pMask) a b t)
    (hContinue : ∀ out work,
      Exec lim P (d+1) mask ⟨frame [a.loc 0,a.loc 1,a.mem (a.loc 2+2).toNat],a.mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) mask
        ⟨frame [a.loc 0,a.loc 1,a.mem (a.loc 2+2).toNat],a.mem⟩ out work r ready ∧ out.mem = a.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorGoodGuardBody pMask) a b t r final ∧ b.mem = a.mem := by
  unfold walshLocatorGoodGuardBody at h ⊢
  cases h with
  | seq hLookup hCheck =>
    cases hLookup with
    | call hs hc hd hRun =>
      rw [hMask,Option.some.injEq] at hc
      cases hc
      obtain ⟨ready,hTrack,hMem⟩ := hContinue _ _ hRun
      have hReads : ∀ e ∈ [v 0,v 1,M (v 2 +' k 2)], OracleNativeExpressionReads a r e := by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl
        · trivial
        · trivial
        · exact ⟨⟨trivial,trivial⟩,hContext⟩
      cases hCheck with
      | iteTrue hs' hc' hZero =>
        cases hZero with
        | set hSafe =>
          exact ⟨ready,.seq (.call hs hReads hMask hd hTrack)
            (.iteTrue hs' hc' (by trivial) (.set hSafe (by trivial))),hMem⟩
      | iteFalse hs' hc' hOne =>
        cases hOne with
        | set hSafe =>
          exact ⟨ready,.seq (.call hs hReads hMask hd hTrack)
            (.iteFalse hs' hc' (by trivial) (.set hSafe (by trivial))),hMem⟩


/-- The fixed-phase guard follows the initialized context pointer and
tracks both the matching and rejected paths. -/
theorem oracleLightWalshLocatorGoodGuard_fixedPhase_initialized
    {lim : Limits} {P : Program} {d t pMask pKey : ℕ} {a b : State} {r : Set ℤ}
    (hMask : P[pMask]? = some (walshFixedPhaseMaskRankBody pKey))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hContext : a.loc 2+2 ∈ r)
    (hSpan : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hPhase : OracleWalshInitializedRange r (a.mem (a.loc 2+2).toNat) 2)
    (h : Exec lim P d (walshLocatorGoodGuardBody pMask) a b t)
    (hKeyMem : ∀ out work,
      Exec lim P (d+2) walshPrivateMaskKeyBody ⟨frame [a.loc 0,a.loc 1],a.mem⟩ out work →
      out.mem = a.mem) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshLocatorGoodGuardBody pMask) a b t r final ∧ b.mem = a.mem := by
  refine oracleLightWalshLocatorGoodGuard_initialized hMask hContext h ?_
  intro out work hExec
  obtain ⟨hTrack,hMem⟩ := oracleLightWalshFixedPhaseMaskRank_initialized hKey
    (by simpa [frame] using hSpan) (by simpa [frame] using hPhase) hExec
    (fun after steps hRun => hKeyMem after steps (by simpa [frame] using hRun))
  exact ⟨r,hTrack,hMem⟩

/-- Connect the weighted low operand to its real good-word guard and
physical context loader. Their callbacks see the actual loaded arguments. -/
theorem oracleLightWalshGlobalOperand_fromLoadedLookups_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked : ℕ}
    {a b : State} {r : Set ℤ} {mask : Stmt}
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hMask : P[pMask]? = some mask)
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hOpposite : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hLen : 0 ≤ a.loc 2)
    (hWeights : OracleWalshInitializedRange r (a.loc 5) (a.loc 2+1))
    (hContext : OracleWalshInitializedRange r (a.loc 6) 43)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t)
    (hCatalog : ∀ (mem : ℕ → ℤ) out work, mem = a.mem →
      Exec lim P (d+2) mask ⟨frame [a.loc 0,a.loc 2,mem (a.loc 6+2).toNat],mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) mask
        ⟨frame [a.loc 0,a.loc 2,mem (a.loc 6+2).toNat],mem⟩ out work r ready ∧ out.mem = mem)
    (hPhysical : ∀ (mem : ℕ → ℤ) out work ready,
      r ⊆ ready → mem = a.mem →
      let args := (List.range 43).map fun (i : ℕ) => if i = 0 ∨ i = 25 then a.loc 0
        else if i = 4 ∨ i = 26 then a.loc 1
        else if i = 31 then a.loc 3 else mem (a.loc 6+i).toNat
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame args,mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2)
        (walshLocatorPhysicalLookupBody pPack pRanked) ⟨frame args,mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t r final := by
  refine oracleLightWalshGlobalOperand_initialized hCount hGood hRead hNormal hOpposite hLen hWeights h ?_ ?_
  · intro before out work hMem h0 h2 h6 hGuard
    refine oracleLightWalshLocatorGoodGuard_initialized hMask
      (by simpa [frame,h6] using hContext 2 (by decide) (by decide)) hGuard ?_
    intro after time hMaskRun
    obtain ⟨final,hTrack,hPreserve⟩ := hCatalog before.mem after time hMem (by simpa [frame,h0,h2,h6] using hMaskRun)
    exact ⟨final,by simpa [frame,h0,h2,h6] using hTrack,hPreserve⟩
  · intro before out work ready hKeep hMem h0 h1 h3 h6 hRead
    refine oracleLightWalshLocatorPhysicalContext_initialized hLookup
      (by simpa [frame,h6] using hContext.mono hKeep) hRead ?_
    intro after time
    dsimp only
    intro hExec
    obtain ⟨final,hTrack⟩ := hPhysical before.mem after time ready hKeep hMem
      (by simpa [frame,h0,h1,h3,h6] using hExec)
    exact ⟨final,by simpa [frame,h0,h1,h3,h6] using hTrack⟩

/-- Retain the proven guard postcondition through the actual physical read. -/
theorem oracleLightWalshGlobalOperand_fromAcceptedLoadedLookups_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked guardFuel : ℕ}
    {a b : State} {r : Set ℤ} {mask : Stmt}
    (accepted : Prop)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hMask : P[pMask]? = some mask)
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hOpposite : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hLen : 0 ≤ a.loc 2)
    (hWeights : OracleWalshInitializedRange r (a.loc 5) (a.loc 2+1))
    (hContext : OracleWalshInitializedRange r (a.loc 6) 43)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t)
    (hCatalog : ∀ (mem : ℕ → ℤ) out work, mem = a.mem →
      Exec lim P (d+2) mask ⟨frame [a.loc 0,a.loc 2,mem (a.loc 6+2).toNat],mem⟩ out work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) mask
        ⟨frame [a.loc 0,a.loc 2,mem (a.loc 6+2).toNat],mem⟩ out work r ready ∧ out.mem = mem)
    (hGuardSpec : Meets lim P pGood (d+1) [a.loc 0,a.loc 2,a.loc 6] a.mem guardFuel
      (fun ret _ => ret = 1 → accepted))
    (hPhysical : ∀ (mem : ℕ → ℤ) out work ready,
      accepted → r ⊆ ready → mem = a.mem →
      let args := (List.range 43).map fun (i : ℕ) => if i = 0 ∨ i = 25 then a.loc 0
        else if i = 4 ∨ i = 26 then a.loc 1
        else if i = 31 then a.loc 3 else mem (a.loc 6+i).toNat
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame args,mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2)
        (walshLocatorPhysicalLookupBody pPack pRanked) ⟨frame args,mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead) a b t r final := by
  refine oracleLightWalshGlobalOperand_withGuard_initialized accepted hCount hGood hRead hNormal hOpposite hLen hWeights h ?_ ?_
  · intro before out work hMem h0 h2 h6 hGuard
    obtain ⟨body,hGuardCode,reference,refTime,hRef,_,hPost⟩ := hGuardSpec
    rw [hGood,Option.some.injEq] at hGuardCode
    subst body
    have hRef' : Exec lim P (d+1) (walshLocatorGoodGuardBody pMask)
        ⟨frame [before.loc 0,before.loc 2,before.loc 6],before.mem⟩ reference refTime := by
      simpa only [hMem,h0,h2,h6] using hRef
    have hAccept : out.loc 0 = 1 → accepted := by
      have hEq := (oracleNativeExec_unique hGuard hRef').1
      simpa only [hEq] using hPost
    obtain ⟨ready,hTrack,hStable⟩ := oracleLightWalshLocatorGoodGuard_initialized hMask
      (by simpa [frame,h6] using hContext 2 (by decide) (by decide)) hGuard (by
      intro after time hMaskRun
      obtain ⟨final,hTrack,hPreserve⟩ := hCatalog before.mem after time hMem (by simpa [frame,h0,h2,h6] using hMaskRun)
      exact ⟨final,by simpa [frame,h0,h2,h6] using hTrack,hPreserve⟩)
    exact ⟨ready,hTrack,hStable,hAccept⟩
  · intro before out work ready hAccepted hKeep hMem h0 h1 h3 h6 hRead
    refine oracleLightWalshLocatorPhysicalContext_initialized hLookup
      (by simpa [frame,h6] using hContext.mono hKeep) hRead ?_
    intro after time
    dsimp only
    intro hExec
    obtain ⟨final,hTrack⟩ := hPhysical before.mem after time ready hAccepted hKeep hMem
      (by simpa [frame,h0,h1,h3,h6] using hExec)
    exact ⟨final,by simpa [frame,h0,h1,h3,h6] using hTrack⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepLoopInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def denseSweepArgs : List Expr := [v 3,v 4,v 1 +' (v 4 *' v 2)]

private def denseSweepLoop (p : ℕ) : Stmt :=
  .while (v 4 <' v 0) (.seq (.call p denseSweepArgs 5) (.set 4 (v 4 +' k 1)))

private theorem denseSweepLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job prog : Stmt}
    {a b : State} {ready : Set ℤ} {count base width ctx : ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d prog a b t) (hProg : prog = denseSweepLoop p)
    (hSetup : a.loc 0 = count ∧ a.loc 1 = base ∧ a.loc 2 = width ∧ a.loc 3 = ctx)
    (hStart : 0 ≤ a.loc 4) (hInv : Inv a.mem)
    (hJob : ∀ {i : ℤ} {μ : ℕ → ℤ} {out : State} {work : ℕ} {live : Set ℤ},
      0 ≤ i → i < count → ready ⊆ live → Inv μ →
      Exec lim P (d+1) job ⟨frame [ctx,i,base+i*width],μ⟩ out work →
      ∃ after, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [ctx,i,base+i*width],μ⟩ out work live after ∧
        oracleLightDenseSpan after (base+i*width) width ∧ Inv out.mem)
    {live : Set ℤ} (hLive : ready ⊆ live) :
    ∃ after, OracleNativeInitializedExec lim P d prog a b t live after ∧ Inv b.mem ∧
      ∀ i : ℤ, a.loc 4 ≤ i → i < count → oracleLightDenseSpan after (base+i*width) width := by
  induction h generalizing live with
  | whileFalse hs hc =>
    cases hProg
    refine ⟨live,.whileFalse hs hc ⟨trivial,trivial⟩,hInv,?_⟩
    change ¬ _ < _ at hc
    intro i hi hEnd
    exfalso
    apply hc
    exact lt_of_le_of_lt hi (by simpa only [Expr.val,hSetup.1] using hEnd)
  | @whileTrue _ a mid _ _ _ _ _ hs hc hStep hTail _ ihTail =>
    cases hProg
    have hEnd : a.loc 4 < count := by
      change a.loc 4 < a.loc 0 at hc
      rwa [hSetup.1] at hc
    cases hStep with | seq hCall hInc =>
    cases hCall with | @call _ _ called _ _ _ _ _ hSafe hLookup hDepth hRun =>
    rw [he,Option.some.injEq] at hLookup
    subst_vars
    have hFrame : denseSweepArgs.map (·.val a) = [ctx,a.loc 4,base+a.loc 4*width] := by
      simp [denseSweepArgs,Expr.val,Op.eval,hSetup.2.1,hSetup.2.2.1,hSetup.2.2.2]
    rw [hFrame] at hRun
    obtain ⟨after,hRun',hRow,hKeep⟩ := hJob hStart hEnd hLive hInv hRun
    have hCall' := OracleNativeInitializedExec.call (x := 5) (r := live) hSafe
      (by simp [denseSweepArgs,OracleNativeExpressionReads]) he hDepth (hFrame.symm ▸ hRun')
    cases hInc with | set hIncSafe =>
    let mid : State := ⟨Function.update (Function.update a.loc 5 (called.loc 0)) 4 (a.loc 4+1),called.mem⟩
    have hNext : mid.loc 4 = a.loc 4+1 := by
      simp [mid]
    have hSetup' : mid.loc 0 = count ∧ mid.loc 1 = base ∧ mid.loc 2 = width ∧ mid.loc 3 = ctx := by
      simpa [mid,Expr.val,Op.eval,Function.update_of_ne] using hSetup
    obtain ⟨finished,hTail',hInv',hRows⟩ := ihTail rfl hSetup' (show 0 ≤ mid.loc 4 by omega) hKeep (@hJob) (hLive.trans hRun'.keeps)
    refine ⟨finished,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq hCall' (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hInv',?_⟩
    intro i hi hLt j hj hWidth
    by_cases hEq : i = a.loc 4
    · subst i
      exact hTail'.keeps (hRow j hj hWidth)
    · exact hRows i (show mid.loc 4 ≤ i by omega) hLt j hj hWidth
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hProg

/-- The native sweep initializes the exact contiguous output row for
each flat vector rank, by following the executable call sequence. -/
theorem walshDenseSweep_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job : Stmt}
    {a b : State} {ready : Set ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d (walshDenseSweepBody p) a b t)
    (hJob : ∀ {i : ℤ} {μ : ℕ → ℤ} {out : State} {work : ℕ} {live : Set ℤ},
      0 ≤ i → i < a.loc 0 → ready ⊆ live → Inv μ →
      Exec lim P (d+1) job ⟨frame [a.loc 3,i,a.loc 1+i*a.loc 2],μ⟩ out work →
      ∃ after, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [a.loc 3,i,a.loc 1+i*a.loc 2],μ⟩ out work live after ∧
        oracleLightDenseSpan after (a.loc 1+i*a.loc 2) (a.loc 2) ∧ Inv out.mem) (hInv : Inv a.mem) :
    ∃ after, OracleNativeInitializedExec lim P d (walshDenseSweepBody p) a b t ready after ∧ Inv b.mem ∧
      ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → oracleLightDenseSpan after (a.loc 1+i*a.loc 2) (a.loc 2) := by
  unfold walshDenseSweepBody Stmt.for at h ⊢
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hOut with | set hOutSafe =>
  obtain ⟨after,hLoop',hInv',hRows⟩ := denseSweepLoop_initialized Inv he hLoop rfl
      (by simp [Function.update_of_ne]) (by simp [Expr.val]) hInv hJob Set.Subset.rfl
  refine ⟨after,.seq (.seq (.set hSafe trivial) hLoop') (.set hOutSafe trivial),hInv',?_⟩
  simpa [Expr.val] using hRows

end APSPResearch

end

/-! ### merged from `SelectorLowMatchedScalarReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Inside each copy the scalar jobs follow the canonical residues. -/
def selectorLowCyclicJobRank (copies q : ℕ) [NeZero q] :
    Fin copies × ZMod q ≃ Fin (copies*q) :=
  (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv q).toEquiv.symm).trans finProdFinEquiv

theorem selectorLowCyclicJobRank_val {copies q : ℕ} [NeZero q]
    (copy : Fin copies) (u : ZMod q) :
    (selectorLowCyclicJobRank copies q (copy,u)).val = copy.val*q+u.val := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    change u.val+(q+1)*copy.val = copy.val*(q+1)+u.val
    ring

/-- Unsigned form of the complementary residue used by the right reader. -/
theorem selectorLowCyclicComplement_val {q : ℕ} [NeZero q] (ell u : ZMod q) :
    (ell-u).val = (ell.val+q-u.val)%q := by
  have hu : u.val ≤ ell.val+q := by have := u.val_lt; omega
  have hz : ((ell.val+q-u.val : ℕ) : ZMod q) = ell-u := by
    rw [Nat.cast_sub hu]
    simp
  rw [← ZMod.val_natCast, hz]

/-- Wrap once when the requested residue precedes the left residue. -/
def selectorLowCyclicComplementBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (v 2 -' (v 1 -' v 0))) (.set 0 (v 0 -' v 1))

private theorem selectorLowCyclicComplement_nat_meets
    {lim : Limits} {P : Program} {entry d q e u : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowCyclicComplementBody)
    (hE : e < q) (hU : u < q) (hWord : (q : ℤ) ≤ lim.word) :
    Meets lim P entry d [e,u,q] μ 20
      (fun ret out => ret = ((e+q-u)%q : ℕ) ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorLowCyclicComplementBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hlt : (e : ℤ) < u := by simpa [Cond.Holds,Expr.val] using h
    have hAddr : (e+q-u)%q = e+q-u := Nat.mod_eq_of_lt (by omega)
    have hCast : ((e+q-u : ℕ) : ℤ) = (q : ℤ)-((u : ℤ)-e) := by omega
    exact Ends.setTo ((e+q-u : ℕ) : ℤ) ⟨by simp [hAddr,setLocal],rfl⟩
      (by light_side [hCast]) (by light_time)
  · intro h
    have hle : (u : ℤ) ≤ e := by simpa [Cond.Holds,Expr.val] using h
    have hAddr : (e+q-u)%q = e-u := by
      rw [show e+q-u = (e-u)+q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hCast : ((e-u : ℕ) : ℤ) = (e : ℤ)-u := by omega
    exact Ends.setTo ((e-u : ℕ) : ℤ) ⟨by simp [hAddr,setLocal],rfl⟩
      (by light_side [hCast]) (by light_time)

theorem selectorLowCyclicComplement_meets
    {lim : Limits} {P : Program} {entry d q : ℕ} [NeZero q] {μ : ℕ → ℤ}
    (ell u : ZMod q)
    (he : P[entry]? = some selectorLowCyclicComplementBody)
    (hWord : (q : ℤ) ≤ lim.word) :
    Meets lim P entry d [ell.val,u.val,q] μ 20
      (fun ret out => ret = ((ell-u).val : ℤ) ∧ out = μ) := by
  rw [selectorLowCyclicComplement_val]
  exact selectorLowCyclicComplement_nat_meets he ell.val_lt u.val_lt hWord

/-- Fetch the right coefficient in a degree row stored by cyclic residue. -/
def selectorLowCyclicRightReadBody (pComplement : ℕ) : Stmt :=
  .call pComplement [v 1,v 2,v 3] 4 ;;
  .set 0 (M (v 0 +' v 4))

private theorem selectorLowCyclicRightRead_nat_meets
    {lim : Limits} {P : Program} {entry pComplement d base q e u : ℕ} {μ : ℕ → ℤ}
    (hE : e < q) (hU : u < q)
    (he : P[entry]? = some (selectorLowCyclicRightReadBody pComplement))
    (hc : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hDepth : d < lim.depth) (hFit : base+q ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRead : |μ (base+((e+q-u)%q))| ≤ lim.word) :
    Meets lim P entry d [base,e,u,q] μ 55
      (fun ret out => ret = μ (base+((e+q-u)%q)) ∧ out = μ) := by
  have hWord : (q : ℤ) ≤ lim.word := by omega
  have hR : (e+q-u)%q < q := Nat.mod_lt _ (by omega)
  have hAddr : ((base : ℤ)+(((e+q-u)%q : ℕ) : ℤ)).toNat = base+((e+q-u)%q) := by omega
  rw [Int.natCast_emod] at hAddr
  have hBounds := abs_le.mp hRead
  have hCall := selectorLowCyclicComplement_nat_meets (μ := μ) (d := d+1) hc hE hU hWord
  apply Meets.of_body he
  unfold selectorLowCyclicRightReadBody
  light_call hCall with residue out hPost
  obtain ⟨hResidue,hOut⟩ := hPost
  subst residue
  subst out
  exact Ends.setTo (μ (base+((e+q-u)%q))) ⟨rfl,rfl⟩
    (by light_side [hAddr]) (by light_time)

theorem selectorLowCyclicRightRead_meets
    {lim : Limits} {P : Program} {entry pComplement d base q : ℕ} [NeZero q] {μ : ℕ → ℤ}
    (ell u : ZMod q)
    (he : P[entry]? = some (selectorLowCyclicRightReadBody pComplement))
    (hc : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hDepth : d < lim.depth) (hFit : base+q ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRead : |μ (base+(ell-u).val)| ≤ lim.word) :
    Meets lim P entry d [base,ell.val,u.val,q] μ 55
      (fun ret out => ret = μ (base+(ell-u).val) ∧ out = μ) := by
  rw [selectorLowCyclicComplement_val] at hRead ⊢
  exact selectorLowCyclicRightRead_nat_meets ell.val_lt u.val_lt he hc hDepth hFit hSpace hRead

/-- Copy a fixed residue down the strided degree rows. -/
def selectorLowCyclicDegreeCopyBody : Stmt :=
  .for 4 (v 3) (.store (v 1 +' v 4) (M (v 0 +' v 2 *' v 4))) ;;
  .set 0 (k 0)

theorem selectorLowCyclicDegreeCopy_meets
    {lim : Limits} {P : Program} {entry d source dst stride len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowCyclicDegreeCopyBody)
    (hStride : 0 < stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hSource : source+stride*len ≤ lim.space) (hDst : dst+len ≤ lim.space)
    (hSep : Apart source (stride*len) dst len)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < len, |μ (source+stride*i)| ≤ lim.word) :
    Meets lim P entry d [source,dst,stride,len] μ (60*len+20)
      (fun _ out => (∀ i < len, out (dst+i) = μ (source+stride*i)) ∧
        SameOutside μ out dst len) := by
  have hLen : (len : ℤ) ≤ lim.word := by omega
  let value (i : ℕ) := μ (source+stride*i)
  let inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value i
  apply Meets.of_body he
  unfold selectorLowCyclicDegreeCopyBody
  refine Ends.next (60*len+10) (Ends.forScratch [] inv len 50
    (show μ = wrote μ dst value 0 by rw [wrote_zero]) ?_ ?_ ?_
    (by simp) (by simp) hLen ?_) ?_
  · intro i loc mem hi h
    subst mem
    have hStep := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hStep
    have hEnd : source+stride*i < source+stride*len := by omega
    have hRead : wrote μ dst value i (source+stride*i) = value i :=
      wrote_rest (by unfold Apart at hSep; omega)
    have hAddr : ((source : ℤ)+(stride : ℤ)*i).toNat = source+stride*i := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hWord := abs_le.mp (hValue i hi)
    have hMul : (stride : ℤ)*i = (stride*i : ℕ) := by push_cast; rfl
    exact Ends.storeTo (dst+i) (value i) (by simp [inv,wrote_succ])
      (by light_side [Nat.cast_add,hAddr,hRead,value]) (by light_time)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun _ h => wrote_done (f := value) h,sameOutside_wrote (f := value) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Place the two selected residue columns in adjacent padded rows. -/
def selectorLowCyclicDegreePairBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 2,v 3,v 4] 6 ;;
  .call pCopy [v 1,v 2 +' v 5,v 3,v 4] 0

theorem selectorLowCyclicDegreePair_meets
    {lim : Limits} {P : Program} {entry pCopy d left right dst q len width : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowCyclicDegreePairBody pCopy))
    (hc : P[pCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hDepth : d < lim.depth) (hq : 0 < q) (hqW : (q : ℤ) ≤ lim.word)
    (hLen : len ≤ width) (hDst : dst+2*width ≤ lim.space)
    (hL : left+q*len ≤ lim.space) (hR : right+q*len ≤ lim.space)
    (hSepL : Apart left (q*len) dst (2*width)) (hSepR : Apart right (q*len) dst (2*width))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValueL : ∀ i < len, |μ (left+q*i)| ≤ lim.word)
    (hValueR : ∀ i < len, |μ (right+q*i)| ≤ lim.word) :
    Meets lim P entry d [left,right,dst,q,len,width] μ (120*len+95)
      (fun _ out => (∀ i < len, out (dst+i) = μ (left+q*i) ∧
          out (dst+width+i) = μ (right+q*i)) ∧ SameOutside μ out dst (2*width)) := by
  have hSepL' : Apart left (q*len) dst len := by unfold Apart at *; omega
  have hSepR' : Apart right (q*len) (dst+width) len := by unfold Apart at *; omega
  have hRunL := selectorLowCyclicDegreeCopy_meets (d := d+1)
    hc hq hqW hL (by omega) hSepL' hSpace hValueL
  apply Meets.of_body he
  unfold selectorLowCyclicDegreePairBody
  light_call hRunL with ret mid hPost
  obtain ⟨hWrittenL,hFrameL⟩ := hPost
  have hKeep (i : ℕ) (hi : i < len) : mid (right+q*i) = μ (right+q*i) := by
    have hStep := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hStep
    exact hFrameL _ (by unfold Outside; unfold Apart at hSepR; omega)
  have hRunR := selectorLowCyclicDegreeCopy_meets (μ := mid) (d := d+1)
    hc hq hqW hR (by omega) hSepR' hSpace
      (fun i hi => by rw [hKeep i hi]; exact hValueR i hi)
  refine Ends.callTo hRunR ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro _ out ⟨hWrittenR,hFrameR⟩
  refine ⟨fun i hi => ⟨?_,(hWrittenR i hi).trans (hKeep i hi)⟩,?_⟩
  · exact (hFrameR _ (by unfold Outside; omega)).trans (hWrittenL i hi)
  · intro i hi
    unfold Outside at hi
    exact (hFrameR i (by unfold Outside; omega)).trans (hFrameL i (by unfold Outside; omega))

/-- Select the complementary residue and materialize both degree rows. -/
def selectorLowCyclicDegreePrepareBody (pComplement pPair : ℕ) : Stmt :=
  .call pComplement [v 3,v 4,v 5] 8 ;;
  .call pPair [v 0 +' v 4,v 1 +' v 8,v 2,v 5,v 6,v 7] 0

private theorem selectorLowCyclicDegreePrepare_nat_meets
    {lim : Limits} {P : Program} {entry pComplement pPair pCopy d left right dst q len width e u : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pCopy))
    (hc : P[pCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hDepth : d+1 < lim.depth) (hE : e < q) (hU : u < q) (hqW : (q : ℤ) ≤ lim.word)
    (hLen : len ≤ width) (hDst : dst+2*width ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+u+q*len ≤ lim.space)
    (hR : right+(e+q-u)%q+q*len ≤ lim.space)
    (hSepL : Apart (left+u) (q*len) dst (2*width))
    (hSepR : Apart (right+(e+q-u)%q) (q*len) dst (2*width))
    (hValueL : ∀ i < len, |μ (left+u+q*i)| ≤ lim.word)
    (hValueR : ∀ i < len, |μ (right+(e+q-u)%q+q*i)| ≤ lim.word) :
    Meets lim P entry d [left,right,dst,e,u,q,len,width] μ (120*len+145)
      (fun _ out => (∀ i < len, out (dst+i) = μ (left+u+q*i) ∧
        out (dst+width+i) = μ (right+(e+q-u)%q+q*i)) ∧ SameOutside μ out dst (2*width)) := by
  let vR := (e+q-u)%q
  have hq : 0 < q := by omega
  have hM := selectorLowCyclicComplement_nat_meets (μ := μ) (d := d+1) hm hE hU hqW
  have hPair := selectorLowCyclicDegreePair_meets (d := d+1)
    hp hc hDepth hq hqW hLen hDst hL hR hSepL hSepR hSpace hValueL hValueR
  apply Meets.of_body he
  unfold selectorLowCyclicDegreePrepareBody
  light_call hM with residue out hPost
  obtain ⟨hResidue,hOut⟩ := hPost
  subst out
  have hRes : residue = (vR : ℤ) := hResidue
  subst residue
  have hRm : vR < q := Nat.mod_lt _ hq
  change right+vR+q*len ≤ lim.space at hR
  have hRV : (vR : ℤ) = ((e+q-u : ℕ) : ℤ)%q := Int.natCast_emod ..
  exact Ends.callTo hPair (by simp) (by light_side [Nat.cast_add,← hRV]) (by omega) (by light_time)

theorem selectorLowCyclicDegreePrepare_meets
    {lim : Limits} {P : Program} {entry pComplement pPair pCopy d left right dst q len width : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell u : ZMod q)
    (he : P[entry]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pCopy))
    (hc : P[pCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hDepth : d+1 < lim.depth) (hqW : (q : ℤ) ≤ lim.word)
    (hLen : len ≤ width) (hDst : dst+2*width ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+u.val+q*len ≤ lim.space)
    (hR : right+(ell-u).val+q*len ≤ lim.space)
    (hSepL : Apart (left+u.val) (q*len) dst (2*width))
    (hSepR : Apart (right+(ell-u).val) (q*len) dst (2*width))
    (hValueL : ∀ i < len, |μ (left+u.val+q*i)| ≤ lim.word)
    (hValueR : ∀ i < len, |μ (right+(ell-u).val+q*i)| ≤ lim.word) :
    Meets lim P entry d [left,right,dst,ell.val,u.val,q,len,width] μ (120*len+145)
      (fun _ out => (∀ i < len, out (dst+i) = μ (left+u.val+q*i) ∧
        out (dst+width+i) = μ (right+(ell-u).val+q*i)) ∧ SameOutside μ out dst (2*width)) := by
  rw [selectorLowCyclicComplement_val] at hR hSepR hValueR ⊢
  exact selectorLowCyclicDegreePrepare_nat_meets he hm hp hc hDepth ell.val_lt u.val_lt hqW
    hLen hDst hSpace hL hR hSepL hSepR hValueL hValueR

/-- Materialize every residue of one copy in the contraction batch layout. -/
def selectorLowCyclicDegreeSweepBody (pPrepare : ℕ) : Stmt :=
  .for 7 (v 4)
    (.call pPrepare [v 0,v 1,v 2 +' k 2 *' v 6 *' v 7,v 3,v 7,v 4,v 5,v 6] 8) ;;
  .set 0 (k 0)

theorem selectorLowCyclicDegreeSweep_meets
    {lim : Limits} {P : Program} {entry pPrepare pComplement pPair pCopy d left right dst q len width : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q)
    (he : P[entry]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pCopy))
    (hc : P[pCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hDepth : d+2 < lim.depth) (hqW : (q : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLen : len ≤ width) (hDst : dst+(2*width)*q ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+q+q*len ≤ lim.space) (hR : right+q+q*len ≤ lim.space)
    (hSepL : Apart left (q+q*len) dst ((2*width)*q))
    (hSepR : Apart right (q+q*len) dst ((2*width)*q))
    (hValues : ∀ u : ZMod q, ∀ i < len,
      |μ (left+u.val+q*i)| ≤ lim.word ∧ |μ (right+(ell-u).val+q*i)| ≤ lim.word) :
    Meets lim P entry d [left,right,dst,ell.val,q,len,width] μ (q*(120*len+215)+20)
      (fun _ out => (∀ u : ZMod q, ∀ i < len,
        out (dst+(2*width)*u.val+i) = μ (left+u.val+q*i) ∧
        out (dst+(2*width)*u.val+width+i) = μ (right+(ell-u).val+q*i)) ∧
        SameOutside μ out dst ((2*width)*q)) := by
  let span := 2*width
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ u : ZMod q, u.val < j → ∀ i < len,
      mem (dst+span*u.val+i) = μ (left+u.val+q*i) ∧
      mem (dst+span*u.val+width+i) = μ (right+(ell-u).val+q*i)) ∧
      SameOutside μ mem dst (span*q)
  have hEll := ell.val_lt
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hSpan := Nat.le_mul_of_pos_left span hq
  rw [Nat.mul_comm q span] at hSpan
  have hSpanWord : (2 : ℤ)*width ≤ lim.word := by
    change dst+span*q ≤ lim.space at hDst
    have hw : span ≤ lim.space := by omega
    exact_mod_cast (Int.ofNat_le.mpr hw).trans hSpace
  change dst+span*q ≤ lim.space at hDst
  change Apart left (q+q*len) dst (span*q) at hSepL
  change Apart right (q+q*len) dst (span*q) at hSepR
  apply Meets.of_body he
  unfold selectorLowCyclicDegreeSweepBody
  refine Ends.next (q*(120*len+215)+10) (Ends.forScratch [8] inv q (120*len+200)
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hqW ?_) ?_
  · intro j loc mem hj h
    let u : ZMod q := (j : ZMod q)
    have hu : u.val = j := ZMod.val_natCast_of_lt hj
    have hur := (ell-u).val_lt
    let addr := dst+span*j
    have hStep := Nat.mul_le_mul_left span (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hStep
    have hSubL : Apart (left+u.val) (q*len) addr span := by
      unfold Apart at *; simp only [addr,hu]; omega
    have hSubR : Apart (right+(ell-u).val) (q*len) addr span := by
      unfold Apart at *; simp only [addr]; omega
    have hLread (i : ℕ) (hi : i < len) : mem (left+u.val+q*i) = μ (left+u.val+q*i) := by
      have hMul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hMul
      exact h.2 _ (by unfold Outside; unfold Apart at hSepL; omega)
    have hRread (i : ℕ) (hi : i < len) :
        mem (right+(ell-u).val+q*i) = μ (right+(ell-u).val+q*i) := by
      have hMul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hMul
      exact h.2 _ (by unfold Outside; unfold Apart at hSepR; omega)
    have hRun := selectorLowCyclicDegreePrepare_meets (μ := mem) (d := d+1) (dst := addr)
      ell u hPrep hm hp hc (by omega) hqW hLen (by change addr+span ≤ _; dsimp [addr]; omega)
      hSpace (by omega) (by omega) hSubL hSubR
      (fun i hi => by rw [hLread i hi]; exact (hValues u i hi).1)
      (fun i hi => by rw [hRread i hi]; exact (hValues u i hi).2)
    have hAddrWord : (dst : ℤ)+2*(width : ℤ)*j ≤ lim.word := by
      have := (Int.ofNat_le.mpr (show addr ≤ lim.space by dsimp [addr]; omega)).trans hSpace
      simpa only [addr,span,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using this
    have hAddrNonneg : 0 ≤ (dst : ℤ)+2*(width : ℤ)*j := by positivity
    have hOffset : 0 ≤ (2 : ℤ)*width*j := by positivity
    refine Ends.callTo hRun ?_ (by light_side [addr,span,hu,Nat.cast_add,Nat.cast_mul,hAddrWord,hAddrNonneg,hOffset])
      (by omega) (by light_time)
    intro _ out ⟨hRows,hFrame⟩
    refine ⟨?_,fun x hx => (hFrame x (by unfold Outside at *; dsimp [addr]; omega)).trans (h.2 x hx)⟩
    intro t ht i hi
    by_cases hj' : t.val = j
    · have ht' : t = u := by
        apply (ZMod.finEquiv q).symm.injective
        apply Fin.ext
        cases q with
        | zero => omega
        | succ q => exact hj'.trans hu.symm
      subst t
      obtain ⟨hl,hr⟩ := hRows i hi
      rw [hLread i hi] at hl
      rw [hRread i hi] at hr
      simpa only [addr,hu] using And.intro hl hr
    · have hBefore := Nat.mul_le_mul_left span (show t.val+1 ≤ j by omega)
      rw [Nat.mul_succ] at hBefore
      obtain ⟨hl,hr⟩ := h.1 t (by omega) i hi
      have hWidthSpan : width+width = span := by dsimp [span]; omega
      exact ⟨(hFrame _ (by unfold Outside; dsimp only [addr]; omega)).trans hl,
        (hFrame _ (by unfold Outside; dsimp only [addr]; omega)).trans hr⟩
  · intro loc mem h
    exact Ends.setTo 0 ⟨fun u i hi => h.1 u u.val_lt i hi,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left q (show 1+(120*len+200)+7 ≤ 120*len+215 by omega)
    omega
  · light_time

/-- Launch each copy with its source descriptor and its own output block. -/
def selectorLowCyclicCopyBatchBody (pCopy : ℕ) : Stmt :=
  .for 4 (v 0)
    (.call pCopy [v 1,v 4,v 2 +' v 3 *' v 4] 5) ;;
  .set 0 (k 0)

theorem selectorLowCyclicCopyBatch_meets
    {lim : Limits} {P : Program} {entry pCopy d count ctx dst width tick : ℕ}
    {μ : ℕ → ℤ} (used : ℕ → ℕ → Prop) (value : ℕ → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowCyclicCopyBatchBody pCopy))
    (hDepth : d < lim.depth) (hWidth : (width : ℤ) ≤ lim.word)
    (hDst : dst+width*count ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hUsed : ∀ j < count, ∀ a, used j a → a < width)
    (hCopy : ∀ j < count, ∀ mem, SameOutside μ mem dst (width*count) →
      Meets lim P pCopy (d+1) [ctx,j,dst+width*j] mem tick
        (fun _ out => (∀ a, used j a → out (dst+width*j+a) = value j a) ∧
          SameOutside mem out (dst+width*j) width)) :
    Meets lim P entry d [count,ctx,dst,width] μ (count*(tick+55)+20)
      (fun _ out => (∀ j < count, ∀ a, used j a → out (dst+width*j+a) = value j a) ∧
        SameOutside μ out dst (width*count)) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, ∀ a, used j a → mem (dst+width*j+a) = value j a) ∧
      SameOutside μ mem dst (width*count)
  apply Meets.of_body he
  unfold selectorLowCyclicCopyBatchBody
  refine Ends.next (count*(tick+55)+10) (Ends.forScratch [5] inv count (tick+40)
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hStep := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hStep
    have hAddrWord : (dst : ℤ)+(width : ℤ)*i ≤ lim.word := by
      have hFit : dst+width*i ≤ lim.space := by omega
      simpa only [Nat.cast_add,Nat.cast_mul] using (Int.ofNat_le.mpr hFit).trans hSpace
    have hNonneg : 0 ≤ (width : ℤ)*i := by positivity
    refine Ends.callTo (hCopy i hi mem h.2) ?_ (by light_side [Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro _ out ⟨hWrite,hFrame⟩
    refine ⟨?_,fun a ha => (hFrame a (by unfold Outside at *; omega)).trans (h.2 a ha)⟩
    intro j hj a ha
    by_cases hEq : j = i
    · subst j
      exact hWrite a ha
    · have hj' : j < i := by omega
      have hBefore := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hj')
      rw [Nat.mul_succ] at hBefore
      have hCap := hUsed j (by omega) a ha
      exact (hFrame _ (by unfold Outside; omega)).trans (h.1 j hj' a ha)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+(tick+40)+7 ≤ tick+55 by omega)
    omega
  · light_time

/-- Load the common cyclic fields and one copy's source descriptor. -/
def selectorLowCyclicCopyLoadBody (pSweep : ℕ) : Stmt :=
  .set 3 (v 0 +' k 3 +' k 3 *' v 1) ;;
  .call pSweep [M (v 3),M (v 3 +' k 1),v 2,M (v 0),M (v 0 +' k 1),
    M (v 3 +' k 2),M (v 0 +' k 2)] 0

theorem selectorLowCyclicCopyLoad_meets
    {lim : Limits} {P : Program} {entry pSweep d ctx j dst left right e q len width tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hDepth : d < lim.depth)
    (hCtx : ctx+3+3*j+3 ≤ lim.space)
    (hDst : dst ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeft : (left : ℤ) ≤ lim.word) (hRight : (right : ℤ) ≤ lim.word)
    (hE : (e : ℤ) ≤ lim.word) (hQ : (q : ℤ) ≤ lim.word)
    (hLen : (len : ℤ) ≤ lim.word) (hWidth : (width : ℤ) ≤ lim.word)
    (hReadE : μ ctx = (e : ℤ)) (hReadQ : μ (ctx+1) = (q : ℤ))
    (hReadWidth : μ (ctx+2) = (width : ℤ))
    (hReadLeft : μ (ctx+3+3*j) = (left : ℤ))
    (hReadRight : μ (ctx+3+3*j+1) = (right : ℤ))
    (hReadLen : μ (ctx+3+3*j+2) = (len : ℤ))
    (hRun : Meets lim P pSweep (d+1) [left,right,dst,e,q,len,width] μ tick post) :
    Meets lim P entry d [ctx,j,dst] μ (tick+75) post := by
  let addr := ctx+3+3*j
  have hAddr : (addr : ℤ) = (ctx : ℤ)+3+3*j := by push_cast [addr]; ring
  have hC1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hC2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hA1 : ((addr : ℤ)+1).toNat = addr+1 := by omega
  have hA2 : ((addr : ℤ)+2).toNat = addr+2 := by omega
  have hLoad0 : μ addr = left := hReadLeft
  have hLoad1 : μ (addr+1) = right := hReadRight
  have hLoad2 : μ (addr+2) = len := hReadLen
  have hFitA : addr+3 ≤ lim.space := hCtx
  have h3 : (3 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicCopyLoadBody
  light_set (addr : ℤ) using hAddr
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [hC1,hC2,hA1,hA2,← hAddr,hLoad0,hLoad1,hLoad2,Int.toNat_natCast])
    hDepth (by light_time)

/-- Load all copy descriptors and materialize their complementary rows. -/
theorem selectorLowCyclicCopyBatch_rows_meets
    {lim : Limits} {P : Program}
    {entry pLoad pSweep pPrepare pComplement pPair pCopy d ctx dst count q width : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (left right len : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pCopy))
    (hc : P[pCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hDepth : d+4 < lim.depth)
    (hq : (q : ℤ) ≤ lim.word) (hw : ((2*width)*q : ℕ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hDst : dst+((2*width)*q)*count ≤ lim.space) (hCtx : ctx+3+3*count ≤ lim.space)
    (hCtxSep : Apart ctx (3+3*count) dst (((2*width)*q)*count))
    (hE : μ ctx = (ell.val : ℤ)) (hQ : μ (ctx+1) = (q : ℤ))
    (hW : μ (ctx+2) = (width : ℤ))
    (hDescriptors : ∀ j < count, μ (ctx+3+3*j) = (left j : ℤ) ∧
      μ (ctx+3+3*j+1) = (right j : ℤ) ∧ μ (ctx+3+3*j+2) = (len j : ℤ))
    (hInputs : ∀ j < count, len j ≤ width ∧
      left j+q+q*len j ≤ lim.space ∧ right j+q+q*len j ≤ lim.space ∧
      Apart (left j) (q+q*len j) dst (((2*width)*q)*count) ∧
      Apart (right j) (q+q*len j) dst (((2*width)*q)*count))
    (hValues : ∀ j < count, ∀ u : ZMod q, ∀ i < len j,
      |μ (left j+u.val+q*i)| ≤ lim.word ∧ |μ (right j+(ell-u).val+q*i)| ≤ lim.word) :
    Meets lim P entry d [count,ctx,dst,(2*width)*q] μ (count*(q*(120*width+215)+150)+20)
      (fun _ out => (∀ j < count, ∀ u : ZMod q, ∀ i < len j,
        out (dst+((2*width)*q)*j+(2*width)*u.val+i) = μ (left j+u.val+q*i) ∧
        out (dst+((2*width)*q)*j+(2*width)*u.val+width+i) = μ (right j+(ell-u).val+q*i)) ∧
        SameOutside μ out dst (((2*width)*q)*count)) := by
  let span := 2*width
  let block := span*q
  change dst+block*count ≤ lim.space at hDst
  change Apart ctx (3+3*count) dst (block*count) at hCtxSep
  let value (j a : ℕ) := if a%span < width then μ (left j+a/span+q*(a%span))
    else μ (right j+(ell-(a/span : ZMod q)).val+q*(a%span-width))
  let used (j a : ℕ) := ∃ u : ZMod q, ∃ i < len j,
    a = span*u.val+i ∨ a = span*u.val+width+i
  have hOff (j : ℕ) (hj : j < count) (u : ZMod q) (i : ℕ) (hi : i < len j) :
      span*u.val+i < block ∧ span*u.val+width+i < block := by
    have hLen := (hInputs j hj).1
    have h := Nat.mul_le_mul_left span (Nat.succ_le_of_lt u.val_lt)
    rw [Nat.mul_succ] at h
    change span*u.val+i < span*q ∧ span*u.val+width+i < span*q
    have : span = width+width := by dsimp [span]; omega
    omega
  have hDecode (j : ℕ) (hj : j < count) (u : ZMod q) (i : ℕ) (hi : i < len j) :
      value j (span*u.val+i) = μ (left j+u.val+q*i) ∧
      value j (span*u.val+width+i) = μ (right j+(ell-u).val+q*i) := by
    have hiw := hi.trans_le (hInputs j hj).1
    have hspan : 0 < span := by dsimp [span]; omega
    have h₁ : i < span := by dsimp [span]; omega
    have h₂ : width+i < span := by dsimp [span]; omega
    have hcast : (u.val : ZMod q) = u := ZMod.natCast_zmod_val u
    have hDiv (r : ℕ) (hr : r < span) : (u.val*span+r)/span = u.val := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hspan,Nat.div_eq_of_lt hr,Nat.zero_add]
    rw [Nat.add_assoc (span*u.val) width i]
    simp only [value,Nat.mul_comm span u.val,Nat.mul_add_mod_self_right,hDiv i h₁,hDiv (width+i) h₂,
      Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,
      Nat.zero_add, Nat.add_zero,if_pos hiw,if_neg (show ¬ width+i < width by omega),hcast]
    rw [show width+i-width = i by omega]
    exact ⟨True.intro,rfl⟩
  refine (selectorLowCyclicCopyBatch_meets (width := block) (tick := q*(120*width+215)+95)
    used value he (by omega) hw hDst (by omega) hCount hSpace ?_ ?_).mono ?_ ?_
  · intro j hj a ha
    obtain ⟨u,i,hi,rfl | rfl⟩ := ha
    · exact (hOff j hj u i hi).1
    · exact (hOff j hj u i hi).2
  · intro j hj mem hFrame
    let addr := dst+block*j
    have hStep := Nat.mul_le_mul_left block (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hStep
    have hAddrFit : addr+block ≤ lim.space := by dsimp [addr]; omega
    obtain ⟨hLen,hL,hR,hSepL,hSepR⟩ := hInputs j hj
    change Apart (left j) (q+q*len j) dst (block*count) at hSepL
    change Apart (right j) (q+q*len j) dst (block*count) at hSepR
    have hLS : Apart (left j) (q+q*len j) addr block := by
      unfold Apart at *; dsimp [addr]; omega
    have hRS : Apart (right j) (q+q*len j) addr block := by
      unfold Apart at *; dsimp [addr]; omega
    have hCtxKeep (a : ℕ) (ha : a < 3+3*count) : mem (ctx+a) = μ (ctx+a) :=
      hFrame _ (by unfold Apart at hCtxSep; unfold Outside; omega)
    have hLC (u : ZMod q) (i : ℕ) (hi : i < len j) :
        mem (left j+u.val+q*i) = μ (left j+u.val+q*i) := by
      have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at h
      have := u.val_lt
      exact hFrame _ (by unfold Outside; unfold Apart at hSepL; omega)
    have hRC (u : ZMod q) (i : ℕ) (hi : i < len j) :
        mem (right j+(ell-u).val+q*i) = μ (right j+(ell-u).val+q*i) := by
      have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at h
      have := (ell-u).val_lt
      exact hFrame _ (by unfold Outside; unfold Apart at hSepR; omega)
    have hRun := selectorLowCyclicDegreeSweep_meets (μ := mem) (d := d+2) ell
      hSweep hPrep hm hp hc (by omega) hq hTwo hLen hAddrFit hSpace hL hR hLS hRS
      (fun u i hi => by rw [hLC u i hi,hRC u i hi]; exact hValues j hj u i hi)
    have hE' : mem ctx = (ell.val : ℤ) := by simpa using (hCtxKeep 0 (by omega)).trans hE
    have hL' : mem (ctx+3+3*j) = (left j : ℤ) := by
      simpa only [Nat.add_assoc] using (hCtxKeep (3+3*j) (by omega)).trans
        (by simpa only [← Nat.add_assoc] using (hDescriptors j hj).1)
    have hR' : mem (ctx+3+3*j+1) = (right j : ℤ) := by
      simpa only [Nat.add_assoc] using (hCtxKeep (3+3*j+1) (by omega)).trans
        (by simpa only [← Nat.add_assoc] using (hDescriptors j hj).2.1)
    have hN' : mem (ctx+3+3*j+2) = (len j : ℤ) := by
      simpa only [Nat.add_assoc] using (hCtxKeep (3+3*j+2) (by omega)).trans
        (by simpa only [← Nat.add_assoc] using (hDescriptors j hj).2.2)
    have hEll := ell.val_lt
    have hLoadRun := selectorLowCyclicCopyLoad_meets hLoad (by omega) (by omega)
      (show addr ≤ lim.space by omega) hSpace (by omega) (by omega) (by omega) hq
      (by omega) hWidth hE' ((hCtxKeep 1 (by omega)).trans hQ) ((hCtxKeep 2 (by omega)).trans hW)
      hL' hR' hN' hRun
    have hTime := Nat.mul_le_mul_left q (show 120*len j+215 ≤ 120*width+215 by omega)
    refine hLoadRun.mono (by omega) ?_
    intro _ out ⟨hRows,hKeep⟩
    refine ⟨?_,hKeep⟩
    intro a ha
    obtain ⟨u,i,hi,rfl | rfl⟩ := ha
    · rw [(hDecode j hj u i hi).1]
      simpa only [addr,Nat.add_assoc] using ((hRows u i hi).1.trans (hLC u i hi))
    · rw [(hDecode j hj u i hi).2]
      simpa only [addr,Nat.add_assoc] using ((hRows u i hi).2.trans (hRC u i hi))
  · rfl
  · intro _ out ⟨hRows,hFrame⟩
    refine ⟨?_,hFrame⟩
    intro j hj u i hi
    obtain ⟨hDL,hDR⟩ := hDecode j hj u i hi
    have hLeft := (hRows j hj _ ⟨u,i,hi,Or.inl rfl⟩).trans hDL
    have hRight := (hRows j hj _ ⟨u,i,hi,Or.inr rfl⟩).trans hDR
    exact ⟨by simpa only [span,block,Nat.add_assoc] using hLeft,
      by simpa only [span,block,Nat.add_assoc] using hRight⟩

/-- The copy-major output of the preparer is exactly the input row
address for the contraction's canonical cyclic job rank. -/
theorem selectorLowCyclicPreparedRow_eq {copies q : ℕ} [NeZero q]
    (rows width : ℕ) (copy : Fin copies) (u : ZMod q) (side : Bool) :
    selectorLowScalarMatchedRow rows width (selectorLowCyclicJobRank copies q (copy,u)).val side =
      rows+((2*width)*q)*copy.val+(2*width)*u.val+(if side then width else 0) := by
  rw [selectorLowCyclicJobRank_val]
  unfold selectorLowScalarMatchedRow
  ring

theorem selectorLowCyclicPreparedRows_auth {copies q rows width : ℕ} [NeZero q]
    {mem pre : ℕ → ℤ} (ell : ZMod q) (left right len : ℕ → ℕ)
    (hPrepared : ∀ j < copies, ∀ u : ZMod q, ∀ i < len j,
      mem (rows+((2*width)*q)*j+(2*width)*u.val+i) = pre (left j+u.val+q*i) ∧
      mem (rows+((2*width)*q)*j+(2*width)*u.val+width+i) =
        pre (right j+(ell-u).val+q*i)) :
    ∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < len c.val →
      mem (selectorLowScalarMatchedRow rows width
        (selectorLowCyclicJobRank copies q (c,u)).val side+i) =
        pre ((if side then right c.val else left c.val)+
          (if side then (ell-u).val else u.val)+q*i) := by
  intro c u side i hi
  rw [selectorLowCyclicPreparedRow_eq]
  cases side
  · simpa using (hPrepared c.val c.isLt u i hi).1
  · simpa using (hPrepared c.val c.isLt u i hi).2

/-- Prepare and contract a complete cyclic request in one RAM entry. -/
def selectorLowCyclicReadoutBody (pSizes pBatch pContract : ℕ) : Stmt :=
  .call pSizes [v 0,v 1,v 6,v 8] 9 ;;
  .call pBatch [v 0,v 1,v 2,v 3] 8 ;;
  .call pContract [v 2,v 4,v 5,v 4,v 6,v 7] 0

theorem selectorLowCyclicReadout_meets
    {lim : Limits} {P : Program} {entry pSizes pBatch pContract d copies ctx rows q width sizes weights
      sizeTick prepTick contractTick : ℕ} [NeZero q] {μ : ℕ → ℤ}
    (ell : ZMod q) (left right len : ℕ → ℕ) (expected : ℤ)
    (he : P[entry]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hApart : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hSizesRun : Meets lim P pSizes (d+1) [copies,ctx,sizes,q] μ sizeTick
      (fun _ mem => (∀ c : Fin copies, ∀ u : ZMod q,
        mem (sizes+(selectorLowCyclicJobRank copies q (c,u)).val) =
          ((width-len c.val : ℕ) : ℤ)) ∧ SameOutside μ mem sizes (q*copies)))
    (hPrepare : ∀ pre, SameOutside μ pre sizes (q*copies) →
      Meets lim P pBatch (d+1) [copies,ctx,rows,(2*width)*q] pre prepTick
      (fun _ mem => (∀ j < copies, ∀ u : ZMod q, ∀ i < len j,
        mem (rows+((2*width)*q)*j+(2*width)*u.val+i) = μ (left j+u.val+q*i) ∧
        mem (rows+((2*width)*q)*j+(2*width)*u.val+width+i) = μ (right j+(ell-u).val+q*i)) ∧
        SameOutside pre mem rows (((2*width)*q)*copies)))
    (hContract : ∀ mem,
      (∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < len c.val →
        mem (selectorLowScalarMatchedRow rows width
          (selectorLowCyclicJobRank copies q (c,u)).val side+i) =
          μ ((if side then right c.val else left c.val)+
            (if side then (ell-u).val else u.val)+q*i)) →
      (∀ c : Fin copies, ∀ u : ZMod q,
        mem (sizes+(selectorLowCyclicJobRank copies q (c,u)).val) =
          ((width-len c.val : ℕ) : ℤ)) →
      (∀ a, Outside rows (((2*width)*q)*copies) a → Outside sizes (q*copies) a → mem a = μ a) →
      Meets lim P pContract (d+1) [rows,width,copies*q,width,sizes,weights] mem contractTick
        (fun ret out => ret = expected ∧ out = mem)) :
    Meets lim P entry d [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q] μ
      (sizeTick+prepTick+contractTick+65)
      (fun ret out => ret = expected ∧
        ∀ a, Outside rows (((2*width)*q)*copies) a → Outside sizes (q*copies) a → out a = μ a) := by
  have hC := hArgs copies (by simp)
  have hCtx := hArgs ctx (by simp)
  have hRows := hArgs rows (by simp)
  have hBlock := hArgs ((2*width)*q) (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs (copies*q) (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hq := hArgs q (by simp)
  apply Meets.of_body he
  unfold selectorLowCyclicReadoutBody
  light_call hSizesRun with _ pre hSizePost
  obtain ⟨hSizeValues,hSizeFrame⟩ := hSizePost
  have hPrepRun := hPrepare pre hSizeFrame
  light_call hPrepRun with _ mid hPost
  obtain ⟨hPrepared,hFrame⟩ := hPost
  have hSizeMid (c : Fin copies) (u : ZMod q) :
      mid (sizes+(selectorLowCyclicJobRank copies q (c,u)).val) =
        ((width-len c.val : ℕ) : ℤ) := by
    have hlt := (selectorLowCyclicJobRank copies q (c,u)).isLt.trans_le (Nat.mul_comm copies q).le
    exact (hFrame _ (by unfold Apart at hApart; unfold Outside; omega)).trans (hSizeValues c u)
  have hKeep (a : ℕ) (hr : Outside rows (((2*width)*q)*copies) a)
      (hs : Outside sizes (q*copies) a) : mid a = μ a :=
    (hFrame a hr).trans (hSizeFrame a hs)
  have hRun := hContract mid (selectorLowCyclicPreparedRows_auth ell left right len hPrepared)
    hSizeMid hKeep
  exact Ends.callTo hRun (fun _ _ ⟨hr,hm⟩ => ⟨hr,hm ▸ hKeep⟩)
    (by light_side) hDepth (by light_time)

/-- The contraction indexes a size word for each residue job. Store the
same channel cardinality throughout one copy's residue strip. -/
def selectorLowCyclicSizeStripBody : Stmt :=
  .set 4 (v 2 -' v 3) ;;
  .for 5 (v 1) (.store (v 0 +' v 5) (v 4)) ;;
  .set 0 (k 0)

theorem selectorLowCyclicSizeStrip_meets
    {lim : Limits} {P : Program} {entry d dst q cutoff len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowCyclicSizeStripBody)
    (hLen : len ≤ cutoff) (hCutoff : (cutoff : ℤ) ≤ lim.word)
    (hDst : dst+q ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,q,cutoff,len] μ (40*q+30)
      (fun _ out => (∀ u < q, out (dst+u) = ((cutoff-len : ℕ) : ℤ)) ∧
        SameOutside μ out dst q) := by
  let value (_ : ℕ) : ℤ := (cutoff-len : ℕ)
  let inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value i
  have hq : (q : ℤ) ≤ lim.word := by omega
  have hCast : ((cutoff-len : ℕ) : ℤ) = (cutoff : ℤ)-len :=
    Nat.cast_sub hLen
  apply Meets.of_body he
  unfold selectorLowCyclicSizeStripBody
  light_set (((cutoff-len : ℕ) : ℤ)) using hCast
  refine Ends.next (40*q+20) (Ends.forScratch [] inv q 30
    (show μ = wrote μ dst value 0 by rw [wrote_zero]) ?_ ?_ ?_
    (by simp) (by simp) hq ?_) ?_
  · intro i loc mem hi h
    subst mem
    exact Ends.storeTo (dst+i) (value i) (by simp [inv,wrote_succ])
      (by light_side [Nat.cast_add,value,hCast]) (by light_time)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun _ h => wrote_done (f := value) h,sameOutside_wrote (f := value) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Read the degree length from the same descriptor as the row
preparer and write the corresponding contraction size strip. -/
def selectorLowCyclicSizeLoadBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 2,M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 5 +' k 3 *' v 1)] 0

theorem selectorLowCyclicSizeLoad_meets
    {lim : Limits} {P : Program} {entry pStrip d ctx j dst q cutoff len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hs : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d < lim.depth)
    (hLen : len ≤ cutoff) (hCutoff : (cutoff : ℤ) ≤ lim.word)
    (hDst : dst+q ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx+6+3*j ≤ lim.space)
    (hQ : μ (ctx+1) = (q : ℤ)) (hW : μ (ctx+2) = (cutoff : ℤ))
    (hN : μ (ctx+5+3*j) = (len : ℤ)) :
    Meets lim P entry d [ctx,j,dst] μ (40*q+85)
      (fun _ out => (∀ u < q, out (dst+u) = ((cutoff-len : ℕ) : ℤ)) ∧
        SameOutside μ out dst q) := by
  have hRun := selectorLowCyclicSizeStrip_meets (μ := μ) (d := d+1) hs hLen hCutoff hDst hSpace
  have hA1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hA2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hA5 : ((ctx : ℤ)+5+3*j).toNat = ctx+5+3*j := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicSizeLoadBody
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side [hA1,hA2,hA5]) hDepth (by light_time)

/-- Materialize the contraction's channel size at every canonical job. -/
theorem selectorLowCyclicSizeBatch_meets
    {lim : Limits} {P : Program} {entry pLoad pStrip d ctx dst copies q cutoff : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (len : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hl : P[pLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hs : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d+1 < lim.depth)
    (hCutoff : (cutoff : ℤ) ≤ lim.word) (hCopies : (copies : ℤ) ≤ lim.word)
    (hq : (q : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : dst+q*copies ≤ lim.space) (hCtx : ctx+3+3*copies ≤ lim.space)
    (hSep : Apart ctx (3+3*copies) dst (q*copies))
    (hQ : μ (ctx+1) = (q : ℤ)) (hW : μ (ctx+2) = (cutoff : ℤ))
    (hLengths : ∀ j < copies, len j ≤ cutoff ∧ μ (ctx+5+3*j) = (len j : ℤ)) :
    Meets lim P entry d [copies,ctx,dst,q] μ (copies*(40*q+140)+20)
      (fun _ out => (∀ c : Fin copies, ∀ u : ZMod q,
        out (dst+(selectorLowCyclicJobRank copies q (c,u)).val) =
          ((cutoff-len c.val : ℕ) : ℤ)) ∧ SameOutside μ out dst (q*copies)) := by
  refine (selectorLowCyclicCopyBatch_meets (width := q) (tick := 40*q+85)
    (fun _ a => a < q) (fun j _ => ((cutoff-len j : ℕ) : ℤ)) he (by omega)
    hq hDst (by omega) hCopies hSpace (fun _ _ _ ha => ha) ?_).mono ?_ ?_
  · intro j hj mem hFrame
    have hStep := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hStep
    have hKeep (a : ℕ) (ha : a < 3+3*copies) : mem (ctx+a) = μ (ctx+a) :=
      hFrame _ (by unfold Apart at hSep; unfold Outside; omega)
    have hN : mem (ctx+5+3*j) = (len j : ℤ) := by
      simpa only [Nat.add_assoc] using (hKeep (5+3*j) (by omega)).trans
        (by simpa only [← Nat.add_assoc] using (hLengths j hj).2)
    exact selectorLowCyclicSizeLoad_meets hl hs (by omega) (hLengths j hj).1 hCutoff
      (by omega) hSpace (by omega) ((hKeep 1 (by omega)).trans hQ)
      ((hKeep 2 (by omega)).trans hW) hN
  · exact le_rfl
  · intro _ out ⟨hRows,hFrame⟩
    refine ⟨fun c u => ?_,hFrame⟩
    rw [selectorLowCyclicJobRank_val,Nat.mul_comm c.val q,← Nat.add_assoc]
    exact hRows c.val c.isLt u.val u.val_lt

/-- Each cyclic index supplies one scalar contraction. The right row
uses the complementary cyclic index for the same requested coefficient. -/
theorem selectorLowPairedPhaseRead_eq_scalarSum {q : ℕ} [NeZero q]
    (sites cutoff size : ℕ) (ell : ZMod q) (read : Bool → ℕ → ZMod q → ℤ) :
    selectorLowPairedPhaseRead sites cutoff size ell read =
      ∑ u : ZMod q, selectorLowPairedScalarPhaseRead sites cutoff size
        (fun side i => read side i (if side then ell-u else u)) := by
  unfold selectorLowPairedPhaseRead selectorLowPairedScalarPhaseRead
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro degree _
  by_cases hs : size ≤ degree
  · simp only [if_pos hs, Bool.false_eq_true, if_false, if_true]
    rw [Finset.sum_comm, Finset.mul_sum]
    rfl
  · simp [hs]

/-- The stored weight at degree channelSize+t applies to the
anti-diagonal t in the two restored coefficient rows. -/
theorem selectorLowMatchedScalarCopySum_eq {μ : ℕ → ℤ}
    {left right weights sites cutoff channelSize : ℕ}
    (read : Bool → ℕ → ℤ)
    (hWeights : ∀ d < cutoff, μ (weights+d) = lowRunResidualWeight sites d cutoff)
    (hLeft : ∀ i < cutoff-channelSize, μ (left+i) = read false i)
    (hRight : ∀ i < cutoff-channelSize, μ (right+i) = read true i) :
    selectorLowMatchedScalarCopySum μ left right (weights+channelSize) (cutoff-channelSize) =
      selectorLowPairedScalarPhaseRead sites cutoff channelSize read := by
  unfold selectorLowPairedScalarPhaseRead selectorLowMatchedScalarCopySum
  rw [← Finset.sum_filter]
  have hSet : (Finset.range cutoff).filter (channelSize ≤ ·) = Finset.Ico channelSize cutoff := by
    ext d
    simp [and_comm]
  rw [hSet,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [Nat.add_assoc,hWeights _ (by omega),show channelSize+t-channelSize = t by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hLeft _ (by omega),hRight _ (by omega)]

open Classical in
/-- Bind the restored adjacent rows to the mathematical copy inventory
and obtain exactly the translated low numerator of one native request. -/
theorem selectorLowMatchedScalarBatch_numerator_eq
    {M k shiftsL shiftsR copies rows cutoff weights : ℕ} {μ : ℕ → ℤ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (card : ℕ → ℕ)
    (hCard : ∀ c : Fin copies, card c.val = (rank.symm c).1.val.card)
    (hWeights : ∀ d < cutoff, μ (weights+d) =
      lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff)
    (hRows : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      μ (selectorLowScalarMatchedRow rows cutoff (rank w).val side+i) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i) :
    (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)) =
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff := by
  let read (c : Fin copies) (side : Bool) (i : ℕ) :=
    μ (selectorLowScalarMatchedRow rows cutoff c.val side+i)
  rw [selectorLowScalarTranslationIncidence_packed factors cutoff hc rank read hRows,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro c _
  rw [hCard c]
  exact selectorLowMatchedScalarCopySum_eq (read c) hWeights (fun _ _ => rfl) (fun _ _ => rfl)

open Classical in
/-- The scalar batch can be used for a cyclic readout by storing one
paired row per copy and cyclic index. -/
theorem selectorLowMatchedScalarBatch_cyclic_eq
    {q copies jobs rows cutoff weights sites : ℕ} [NeZero q] {μ : ℕ → ℤ}
    (rank : Fin copies × ZMod q ≃ Fin jobs) (size : Fin copies → ℕ)
    (ell : ZMod q) (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hWeights : ∀ d < cutoff, μ (weights+d) = lowRunResidualWeight sites d cutoff)
    (hRows : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < cutoff-size c →
      μ (selectorLowScalarMatchedRow rows cutoff (rank (c,u)).val side+i) =
        read c side i (if side then ell-u else u)) :
    (∑ j : Fin jobs, selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j.val false)
      (selectorLowScalarMatchedRow rows cutoff j.val true)
      (weights+size (rank.symm j).1) (cutoff-size (rank.symm j).1)) =
      ∑ c : Fin copies, selectorLowPairedPhaseRead sites cutoff (size c) ell (read c) := by
  simp_rw [selectorLowPairedPhaseRead_eq_scalarSum]
  rw [← Fintype.sum_prod_type (f := fun x : Fin copies × ZMod q =>
    selectorLowPairedScalarPhaseRead sites cutoff (size x.1)
      (fun side i => read x.1 side i (if side then ell-x.2 else x.2)))]
  symm
  apply Fintype.sum_equiv rank
  intro x
  rw [Equiv.symm_apply_apply]
  exact (selectorLowMatchedScalarCopySum_eq _ hWeights
    (fun i hi => hRows x.1 x.2 false i hi) (fun i hi => hRows x.1 x.2 true i hi)).symm

/-- Bound the absolute product sum for one anti-diagonal. -/
theorem selectorLowMatchedScalarDotAbs_le
    {μ : ℕ → ℤ} {left right degree : ℕ} {coeffBound : ℤ}
    (hCoeff : 0 ≤ coeffBound)
    (hInput : ∀ i ≤ degree, |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound) :
    (∑ i ∈ Finset.range (degree+1), |μ (left+i)*μ (right+(degree-i))|) ≤
      ((degree+1 : ℕ) : ℤ)*coeffBound^2 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (degree+1), coeffBound^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [abs_mul,pow_two]
      exact mul_le_mul (hInput i (by omega)).1
        (hInput (degree-i) (Nat.sub_le ..)).2 (abs_nonneg _) hCoeff
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Uniform coefficient and weight bounds control every intermediate
weighted anti-diagonal sum. -/
theorem selectorLowMatchedScalarCopyAbs_le
    {μ : ℕ → ℤ} {left right weights len : ℕ} {coeffBound weightBound : ℤ}
    (hCoeff : 0 ≤ coeffBound) (hWeight : 0 ≤ weightBound)
    (hInputs : ∀ i < len,
      |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound ∧ |μ (weights+i)| ≤ weightBound) :
    (∑ j ∈ Finset.range len, |μ (weights+j)| *
      ∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|) ≤
      (len : ℤ)^2*weightBound*coeffBound^2 := by
  calc
    _ ≤ ∑ _j ∈ Finset.range len, (len : ℤ)*weightBound*coeffBound^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hDot := selectorLowMatchedScalarDotAbs_le (μ := μ) (left := left)
        (right := right) (degree := j) hCoeff
        (fun i hi => ⟨(hInputs i (by omega)).1,(hInputs i (by omega)).2.1⟩)
      have hDot' := hDot.trans (mul_le_mul_of_nonneg_right
        (show ((j+1 : ℕ) : ℤ) ≤ len by exact_mod_cast Nat.succ_le_of_lt hjlt) (sq_nonneg _))
      have h := mul_le_mul (hInputs j hjlt).2.2 hDot' (Finset.sum_nonneg fun _ _ => abs_nonneg _) hWeight
      convert h using 1 <;> ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem selectorLowMatchedScalarCopySum_abs_le
    {μ : ℕ → ℤ} {left right weights len : ℕ} {coeffBound weightBound : ℤ}
    (hCoeff : 0 ≤ coeffBound) (hWeight : 0 ≤ weightBound)
    (hInputs : ∀ i < len,
      |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound ∧ |μ (weights+i)| ≤ weightBound) :
    |selectorLowMatchedScalarCopySum μ left right weights len| ≤
      (len : ℤ)^2*weightBound*coeffBound^2 := by
  unfold selectorLowMatchedScalarCopySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (selectorLowMatchedScalarCopyAbs_le hCoeff hWeight hInputs)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)

/-- Supply the RAM batch's arithmetic preconditions from uniform input
bounds and budgets for a full-width row and the final accumulator. -/
theorem selectorLowMatchedScalarBatch_uniform_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies sizes weights : ℕ}
    {μ : ℕ → ℤ} (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*copies*cutoff ≤ lim.space)
    (hSizes : sizes+copies ≤ lim.space) (hWeights : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hRead : ∀ j < copies, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ B ∧
      |μ (weights+card j+i)| ≤ W)
    (hDotWord : (cutoff : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (cutoff : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : (copies : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies cutoff) (fun ret out =>
        ret = (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
          (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
          (weights+card j) (cutoff-card j)) ∧ out = μ) := by
  have hPoly (j : ℕ) :
      ((cutoff-card j : ℕ) : ℤ)^2*W*B^2 ≤ (cutoff : ℤ)^2*W*B^2 := by
    have ht : ((cutoff-card j : ℕ) : ℤ) ≤ cutoff := by exact_mod_cast Nat.sub_le cutoff (card j)
    gcongr
  refine selectorLowMatchedScalarBatch_meets card he hCopy hDot hDepth hSpace hRows hSizes hWeights
    hCard (fun j hj i hi => ?_) (fun j hj t ht => ?_) (fun j hj => ?_) ?_
  · obtain ⟨hL,hR,hWt⟩ := hRead j hj i hi
    exact ⟨hL.trans hBW,hR.trans hBW,hWt.trans hWW⟩
  · refine (selectorLowMatchedScalarDotAbs_le hB (fun i hi => ?_)).trans
      ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)).trans hDotWord)
    · have h := hRead j hj i (by omega)
      exact ⟨h.1,h.2.1⟩
    · exact_mod_cast (show t+1 ≤ cutoff by omega)
  · exact (selectorLowMatchedScalarCopyAbs_le hB hW (hRead j hj)).trans
      ((hPoly j).trans hCopyWord)
  · calc
      _ ≤ ∑ _j ∈ Finset.range copies, (cutoff : ℤ)^2*W*B^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (selectorLowMatchedScalarCopySum_abs_le hB hW (hRead j (Finset.mem_range.mp hj))).trans
          (hPoly j)
      _ ≤ _ := by simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hBatchWord

/-- Execute the cyclic readout with the same RAM loop over the expanded
scalar jobs. The size table repeats the channel size for each residue. -/
theorem selectorLowMatchedScalarBatch_cyclic_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies jobs sizes weights sites q : ℕ}
    [NeZero q] {μ : ℕ → ℤ}
    (rank : Fin copies × ZMod q ≃ Fin jobs) (size : Fin copies → ℕ)
    (card : ℕ → ℕ) (ell : ZMod q) (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hCardRank : ∀ j : Fin jobs, card j.val = size (rank.symm j).1)
    (hWeights : ∀ d < cutoff, μ (weights+d) = lowRunResidualWeight sites d cutoff)
    (hRows : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < cutoff-size c →
      μ (selectorLowScalarMatchedRow rows cutoff (rank (c,u)).val side+i) =
        read c side i (if side then ell-u else u))
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRowSpace : rows+2*jobs*cutoff ≤ lim.space)
    (hSizes : sizes+jobs ≤ lim.space) (hWeightSpace : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < jobs, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hRead : ∀ j < jobs, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ lim.word ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ lim.word ∧
      |μ (weights+card j+i)| ≤ lim.word)
    (hDotFit : ∀ j < jobs, ∀ t < cutoff-card j,
      (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
        μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|) ≤ lim.word)
    (hCopyFit : ∀ j < jobs,
      (∑ t ∈ Finset.range (cutoff-card j), |μ (weights+card j+t)| *
        (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
          μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|)) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range jobs, |selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)|) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,jobs,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime jobs cutoff) (fun ret out =>
        ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites cutoff (size c) ell (read c)) ∧
        out = μ) := by
  refine (selectorLowMatchedScalarBatch_meets card he hCopy hDot hDepth hSpace
    hRowSpace hSizes hWeightSpace hCard hRead hDotFit hCopyFit hAcc).mono le_rfl ?_
  intro ret out ⟨hRet,hOut⟩
  refine ⟨hRet.trans ?_,hOut⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hCardRank]
  exact selectorLowMatchedScalarBatch_cyclic_eq rank size ell read hWeights hRows

/-- Use uniform coefficient bounds to execute the packed cyclic contraction. -/
theorem selectorLowMatchedScalarBatch_cyclic_uniform_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies jobs sizes weights sites q : ℕ}
    [NeZero q] {μ : ℕ → ℤ}
    (rank : Fin copies × ZMod q ≃ Fin jobs) (size : Fin copies → ℕ)
    (card : ℕ → ℕ) (B W : ℤ) (ell : ZMod q) (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hCardRank : ∀ j : Fin jobs, card j.val = size (rank.symm j).1)
    (hWeights : ∀ d < cutoff, μ (weights+d) = lowRunResidualWeight sites d cutoff)
    (hRows : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < cutoff-size c →
      μ (selectorLowScalarMatchedRow rows cutoff (rank (c,u)).val side+i) =
        read c side i (if side then ell-u else u))
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRowSpace : rows+2*jobs*cutoff ≤ lim.space)
    (hSizes : sizes+jobs ≤ lim.space) (hWeightSpace : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < jobs, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hCoeffs : ∀ c u side i, i < cutoff-size c → |read c side i u| ≤ B)
    (hWeightBound : ∀ d < cutoff, |μ (weights+d)| ≤ W)
    (hDotWord : (cutoff : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (cutoff : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : (jobs : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,jobs,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime jobs cutoff) (fun ret out =>
        ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites cutoff (size c) ell (read c)) ∧
        out = μ) := by
  have hRead (j : ℕ) (hj : j < jobs) (i : ℕ) (hi : i < cutoff-card j) :
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ B ∧
      |μ (weights+card j+i)| ≤ W := by
    let t : Fin jobs := ⟨j,hj⟩
    let x := rank.symm t
    have hx : rank (x.1,x.2) = t := rank.apply_symm_apply t
    have hc : card j = size x.1 := hCardRank t
    have hi' : i < cutoff-size x.1 := by omega
    have hLeft := hRows x.1 x.2 false i hi'
    have hRight := hRows x.1 x.2 true i hi'
    rw [hx] at hLeft hRight
    change μ (selectorLowScalarMatchedRow rows cutoff j false+i) = read x.1 false i x.2 at hLeft
    change μ (selectorLowScalarMatchedRow rows cutoff j true+i) = read x.1 true i (ell-x.2) at hRight
    rw [hLeft,hRight,Nat.add_assoc weights]
    exact ⟨hCoeffs _ _ _ _ hi',hCoeffs _ _ _ _ hi',hWeightBound _ (by omega)⟩
  refine (selectorLowMatchedScalarBatch_uniform_meets card B W he hCopy hDot hDepth hSpace
    hRowSpace hSizes hWeightSpace hCard hB hW hBW hWW hRead hDotWord hCopyWord hBatchWord).mono le_rfl ?_
  intro ret out ⟨hRet,hOut⟩
  refine ⟨hRet.trans ?_,hOut⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hCardRank]
  exact selectorLowMatchedScalarBatch_cyclic_eq rank size ell read hWeights hRows

/-- The canonical size and row tables supply the uniform cyclic
contraction directly, including the channel-dependent truncation. -/
theorem selectorLowCyclicPreparedContract_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows width copies sizes weights sites q : ℕ}
    [NeZero q] {mem : ℕ → ℤ}
    (len : Fin copies → ℕ) (B W : ℤ) (ell : ZMod q) (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRowSpace : rows+2*(copies*q)*width ≤ lim.space)
    (hSizes : sizes+copies*q ≤ lim.space) (hWeightSpace : weights+width ≤ lim.space)
    (hLen : ∀ c, 0 < len c ∧ len c ≤ width)
    (hSize : ∀ c u, mem (sizes+(selectorLowCyclicJobRank copies q (c,u)).val) =
      ((width-len c : ℕ) : ℤ))
    (hWeights : ∀ d < width, mem (weights+d) = lowRunResidualWeight sites d width)
    (hRows : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ), i < len c →
      mem (selectorLowScalarMatchedRow rows width (selectorLowCyclicJobRank copies q (c,u)).val side+i) =
        read c side i (if side then ell-u else u))
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hCoeffs : ∀ c u side i, i < len c → |read c side i u| ≤ B)
    (hWeightBound : ∀ d < width, |mem (weights+d)| ≤ W)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [rows,width,copies*q,width,sizes,weights] mem
      (selectorLowMatchedScalarBatchTime (copies*q) width) (fun ret out =>
        ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len c) ell (read c)) ∧
        out = mem) := by
  let rank := selectorLowCyclicJobRank copies q
  let card (j : ℕ) := if h : j < copies*q then width-len (rank.symm ⟨j,h⟩).1 else 0
  have hCardRank (j : Fin (copies*q)) : card j.val = width-len (rank.symm j).1 := by
    simp [card,j.isLt]
  have hCard (j : ℕ) (hj : j < copies*q) :
      card j < width ∧ mem (sizes+j) = (card j : ℤ) := by
    let t : Fin (copies*q) := ⟨j,hj⟩
    let x := rank.symm t
    have hx : rank (x.1,x.2) = t := rank.apply_symm_apply t
    have hc : card j = width-len x.1 := hCardRank t
    have h := hLen x.1
    rw [hc]
    refine ⟨by omega,?_⟩
    simpa only [rank,hx] using hSize x.1 x.2
  have hSub (c : Fin copies) : width-(width-len c) = len c := by have := (hLen c).2; omega
  exact selectorLowMatchedScalarBatch_cyclic_uniform_meets rank (fun c => width-len c)
    card B W ell read hCardRank hWeights (by simpa only [rank,hSub] using hRows)
    he hCopy hDot hDepth hSpace hRowSpace hSizes hWeightSpace hCard hB hW hBW hWW
    (by simpa only [hSub] using hCoeffs) hWeightBound hDotWord hCopyWord hBatchWord

/-- Execute all three phases using the same authenticated copy descriptors. -/
theorem selectorLowCyclicReadout_prepared_meets
    {lim : Limits} {P : Program}
    {entry pSizes pSizeLoad pStrip pBatch pLoad pSweep pPrepare pComplement pPair pDegreeCopy
      pContract pCopy pDot d copies ctx rows q width sizes weights sites : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (left right len : ℕ → ℕ)
    (read : Fin copies → Bool → ℕ → ZMod q → ℤ) (B W : ℤ)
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
    (hDepth : d+5 < lim.depth)
    (hArgs : ∀ x ∈ [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space)
    (hSizesFit : sizes+q*copies ≤ lim.space)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hWeightsFit : weights+width ≤ lim.space)
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hE : μ ctx = (ell.val : ℤ)) (hQ : μ (ctx+1) = (q : ℤ))
    (hWidth : μ (ctx+2) = (width : ℤ))
    (hDescriptors : ∀ j < copies, μ (ctx+3+3*j) = (left j : ℤ) ∧
      μ (ctx+3+3*j+1) = (right j : ℤ) ∧ μ (ctx+3+3*j+2) = (len j : ℤ))
    (hLen : ∀ j < copies, 0 < len j ∧ len j ≤ width)
    (hInputs : ∀ j < copies, left j+q+q*len j ≤ lim.space ∧ right j+q+q*len j ≤ lim.space ∧
      Apart (left j) (q+q*len j) rows (((2*width)*q)*copies) ∧
      Apart (right j) (q+q*len j) rows (((2*width)*q)*copies) ∧
      Apart (left j) (q+q*len j) sizes (q*copies) ∧ Apart (right j) (q+q*len j) sizes (q*copies))
    (hRead : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) i, i < len c.val →
      μ ((if side then right c.val else left c.val)+u.val+q*i) = read c side i u)
    (hWeights : ∀ i < width, μ (weights+i) = lowRunResidualWeight sites i width)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hCoeffs : ∀ c u side i, i < len c.val → |read c side i u| ≤ B)
    (hWeightBound : ∀ i < width, |μ (weights+i)| ≤ W)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q] μ
      ((copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
        selectorLowMatchedScalarBatchTime (copies*q) width+65)
      (fun ret out =>
        ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len c.val) ell (read c)) ∧
        ∀ a, Outside rows (((2*width)*q)*copies) a → Outside sizes (q*copies) a → out a = μ a) := by
  have hWidthWord := hArgs width (by simp)
  have hCopiesWord := hArgs copies (by simp)
  have hqWord := hArgs q (by simp)
  have hSizeRun := selectorLowCyclicSizeBatch_meets (d := d+1) len hSizeCode hSizeLoad hStrip
    (by omega) hWidthWord hCopiesWord hqWord hSpace hSizesFit hCtxFit hCtxSizes hQ hWidth
    (fun j hj => ⟨(hLen j hj).2,by
      rw [← (show ctx+3+3*j+2 = ctx+5+3*j by omega)]
      exact (hDescriptors j hj).2.2⟩)
  refine selectorLowCyclicReadout_meets ell left right len _ he (by omega) hArgs hSizesRows hSizeRun ?_ ?_
  · intro pre hFrame
    have hCtxKeep (a : ℕ) (ha : a < 3+3*copies) : pre (ctx+a) = μ (ctx+a) :=
      hFrame _ (by unfold Apart at hCtxSizes; unfold Outside; omega)
    have hDesc (j : ℕ) (hj : j < copies) :
        pre (ctx+3+3*j) = μ (ctx+3+3*j) ∧ pre (ctx+3+3*j+1) = μ (ctx+3+3*j+1) ∧
          pre (ctx+3+3*j+2) = μ (ctx+3+3*j+2) := by
      exact ⟨by simpa only [Nat.add_assoc] using hCtxKeep (3+3*j) (by omega),
        by simpa only [Nat.add_assoc] using hCtxKeep (3+3*j+1) (by omega),
        by simpa only [Nat.add_assoc] using hCtxKeep (3+3*j+2) (by omega)⟩
    have hKeep (j : ℕ) (hj : j < copies) (u : ZMod q) (i : ℕ) (hi : i < len j) :
        pre (left j+u.val+q*i) = μ (left j+u.val+q*i) ∧
        pre (right j+(ell-u).val+q*i) = μ (right j+(ell-u).val+q*i) := by
      obtain ⟨_,_,_,_,hl,hr⟩ := hInputs j hj
      have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at h
      have hU := u.val_lt
      have hR := (ell-u).val_lt
      unfold Apart at hl hr
      exact ⟨hFrame _ (by unfold Outside; omega),hFrame _ (by unfold Outside; omega)⟩
    have hRun := selectorLowCyclicCopyBatch_rows_meets (μ := pre) (d := d+1)
      ell left right len hBatch hLoad hSweep hPrep hm hp hdc (by omega) hqWord
      (hArgs _ (by simp)) hWidthWord hCopiesWord hSpace hTwo hRowsFit hCtxFit hCtxRows
      ((by simpa using hCtxKeep 0 (by omega) : pre ctx = μ ctx).trans hE)
      ((hCtxKeep 1 (by omega)).trans hQ) ((hCtxKeep 2 (by omega)).trans hWidth)
      (fun j hj => by
        obtain ⟨a,b,c⟩ := hDesc j hj
        rw [a,b,c]
        exact hDescriptors j hj)
      (fun j hj => by obtain ⟨a,b,c,e,_,_⟩ := hInputs j hj; exact ⟨(hLen j hj).2,a,b,c,e⟩)
      (fun j hj u i hi => by
        obtain ⟨a,b⟩ := hKeep j hj u i hi
        rw [a,b]
        have hl : μ (left j+u.val+q*i) = read ⟨j,hj⟩ false i u := hRead ⟨j,hj⟩ u false i hi
        have hr : μ (right j+(ell-u).val+q*i) = read ⟨j,hj⟩ true i (ell-u) :=
          hRead ⟨j,hj⟩ (ell-u) true i hi
        rw [hl,hr]
        exact ⟨(hCoeffs _ _ _ _ hi).trans hBW,(hCoeffs _ _ _ _ hi).trans hBW⟩)
    refine hRun.mono le_rfl ?_
    intro _ out ⟨hRows,hOutside⟩
    exact ⟨fun j hj u i hi =>
      ⟨(hRows j hj u i hi).1.trans (hKeep j hj u i hi).1,
       (hRows j hj u i hi).2.trans (hKeep j hj u i hi).2⟩,hOutside⟩
  · intro mem hRows hSizes hFrame
    have hKeep (i : ℕ) (hi : i < width) : mem (weights+i) = μ (weights+i) :=
      hFrame _ (by unfold Outside; unfold Apart at hWeightsRows; omega)
        (by unfold Outside; unfold Apart at hWeightsSizes; omega)
    have hr : rows+2*(copies*q)*width ≤ lim.space := by
      convert hRowsFit using 1 <;> ring
    have hs : sizes+copies*q ≤ lim.space := by rwa [Nat.mul_comm copies q]
    exact selectorLowCyclicPreparedContract_meets (d := d+1) (fun c => len c.val)
      B W ell read hContract hCopy hDot (by omega) hSpace hr hs hWeightsFit
      (fun c => hLen c.val c.isLt) hSizes (fun i hi => (hKeep i hi).trans (hWeights i hi))
      (fun c u side i hi => by
        cases side
        · exact (hRows c u false i hi).trans (hRead c u false i hi)
        · exact (hRows c u true i hi).trans (hRead c (ell-u) true i hi))
      hB hW hBW hWW hCoeffs (fun i hi => hKeep i hi ▸ hWeightBound i hi)
      hDotWord hCopyWord hBatchWord

open Classical in
/-- Identify the cyclic readout result with the selected coefficient of
the translated low numerator. The descriptor length is exactly the
number of degrees surviving the channel shift. -/
theorem selectorLowCyclicReadout_result_eq
    {q M k shiftsL shiftsR copies width : ℕ} [NeZero q]
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (hc : width ≤ Fintype.card (LowRunSite M)) (ell : ZMod q)
    (rank : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (len : Fin copies → ℕ) (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hLen : ∀ c, len c = width-(rank.symm c).1.val.card)
    (hRead : ∀ (w : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ) (u : ZMod q), i < len (rank w) →
      let f := factors w.2.1 w.2.2
      read (rank w) side i u =
        lowRunChannelObserve i u (lowRunChannelPolynomial side
          (if side then f.right else f.left) w.1.val)) :
    (∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M))
      width (width-len c) ell (read c)) =
    (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) width).coeff ell := by
  rw [selectorLowTranslationIncidence_packed factors width hc ell rank read ?_]
  · apply Finset.sum_congr rfl
    intro c _
    have h := (Finset.mem_filter.mp (rank.symm c).1.property).2
    have hCard : width-len c = (rank.symm c).1.val.card := by rw [hLen]; omega
    rw [hCard]
  · intro w side i u hi
    apply hRead w side i u
    simpa only [hLen,Equiv.symm_apply_apply] using hi

/-- An original request ID for the grouped coefficient dispatcher.
Its restored position has a residue-contiguous row for each degree. -/
def selectorLowCyclicSourceRank (copies width q : ℕ) :
    Fin copies × Fin 2 × Fin width × Fin q ≃ Fin (copies*(2*(width*q))) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

theorem selectorLowCyclicSourceRank_val {copies width q : ℕ}
    (copy : Fin copies) (side : Fin 2) (degree : Fin width) (u : Fin q) :
    (selectorLowCyclicSourceRank copies width q (copy,side,degree,u)).val =
      (2*copy.val+side.val)*(width*q)+u.val+q*degree.val := by
  change u.val+q*degree.val+(width*q)*side.val+(2*(width*q))*copy.val = _
  ring

/-- Decode the dispatcher request ID without consulting the coefficient
storage. The suffix divisions use the same two radices as restoration. -/
theorem selectorLowCyclicSourceRank_decode {copies width q : ℕ}
    (r : Fin (copies*(2*(width*q)))) :
    let x := (selectorLowCyclicSourceRank copies width q).symm r
    x.1.val = r.val/(2*(width*q)) ∧
    x.2.1.val = r.val%(2*(width*q))/(width*q) ∧
    x.2.2.1.val = r.val%(width*q)/q ∧
    x.2.2.2.val = r.val%q := by
  intro x
  refine ⟨rfl,rfl,?_,?_⟩
  · change r.val%(2*(width*q))%(width*q)/q = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  · change r.val%(2*(width*q))%(width*q)%q = _
    exact (Nat.mod_mod_of_dvd _ (dvd_mul_left q width)).trans
      (Nat.mod_mod_of_dvd _ (dvd_trans (dvd_mul_left q width) (dvd_mul_left (width*q) 2)))

/-- The three divisions in the RAM decoder recover the four
coordinates of the original request ID. -/
theorem selectorLowCyclicSourceDispatch_coords {copies width q : ℕ}
    (r : Fin (copies*(2*(width*q)))) :
    let x := (selectorLowCyclicSourceRank copies width q).symm r
    r.val/(width*q)/2 = x.1.val ∧ r.val/(width*q)%2 = x.2.1.val ∧
      r.val%(width*q)/q = x.2.2.1.val ∧ r.val%(width*q)%q = x.2.2.2.val := by
  intro x
  let tail := x.2.2.2.val+q*x.2.2.1.val
  have hq : 0 < q := Nat.zero_lt_of_lt x.2.2.2.isLt
  have hw : 0 < width := Nat.zero_lt_of_lt x.2.2.1.isLt
  have hspan : 0 < width*q := Nat.mul_pos hw hq
  have htail : tail < width*q := by
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt x.2.2.1.isLt)
    rw [Nat.mul_succ,Nat.mul_comm q width] at h
    have hU := x.2.2.2.isLt
    dsimp only [tail]
    omega
  have hRank := selectorLowCyclicSourceRank_val x.1 x.2.1 x.2.2.1 x.2.2.2
  have hx : selectorLowCyclicSourceRank copies width q (x.1,x.2.1,x.2.2.1,x.2.2.2) = r :=
    (selectorLowCyclicSourceRank copies width q).apply_symm_apply r
  rw [hx,Nat.add_assoc] at hRank
  change r.val = (2*x.1.val+x.2.1.val)*(width*q)+tail at hRank
  have hHead : r.val/(width*q) = 2*x.1.val+x.2.1.val := by
    rw [hRank,Nat.add_comm,Nat.add_mul_div_right _ _ hspan,Nat.div_eq_of_lt htail,Nat.zero_add]
  have hTail : r.val%(width*q) = tail := by
    rw [hRank,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt htail]
  have hs := x.2.1.isLt
  rw [hHead,hTail]
  refine ⟨by omega,by omega,?_,?_⟩
  · dsimp only [tail]
    rw [Nat.mul_comm q,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt x.2.2.2.isLt,Nat.zero_add]
  · dsimp only [tail]
    rw [Nat.mul_comm q,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt x.2.2.2.isLt]

/-- Decode a request ID and call the coefficient evaluator with
copy, side, degree, and residue. All three divisions reuse one scratch word. -/
def selectorLowCyclicSourceDispatchBody (pDiv pEval : ℕ) : Stmt :=
  .set 12 (v 7) ;;
  .call pDiv [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .set 8 (M (v 6)) ;;
  .call pDiv [v 7,k 2,v 3,v 4,v 5,v 6] 9 ;;
  .set 10 (M (v 6)) ;;
  .call pDiv [v 8,v 2,v 3,v 4,v 5,v 6] 11 ;;
  .call pEval [v 12,v 9,v 10,v 11,M (v 6)] 0

theorem selectorLowCyclicSourceDispatch_meets
    {lim : Limits} {P : Program} {d entry pDiv pEval pMod pQuot rank span q fr powers bits tmp ctx V tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowCyclicSourceDispatchBody pDiv pEval))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hSpan : Emod.Pre lim span V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim q V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hSpanWord : (span : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hQWord : (q : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hEval : ∀ mem, (∀ i < fr, i ≠ tmp → mem i = μ i) →
      Meets lim P pEval (d+1)
        [ctx,((rank/span/2 : ℕ) : ℤ),((rank/span%2 : ℕ) : ℤ),
          ((rank%span/q : ℕ) : ℤ),((rank%span%q : ℕ) : ℤ)] mem tick post) :
    Meets lim P entry d [rank,span,q,fr,powers,bits,tmp,ctx] μ
      (selectorNatDivmodTime rank span bits+selectorNatDivmodTime (rank/span) 2 bits+
        selectorNatDivmodTime (rank%span) q bits+tick+135) post := by
  have hS := hSpan.space
  have hW := hSpan.word
  have hF := hSpan.free
  have hQW := hQ.word
  have hTwoW := hTwo.word
  have hSpanQuot := Nat.div_le_self rank span
  have hSpanRem := Nat.mod_le rank span
  have hSide := (Nat.mod_le (rank/span) 2).trans hSpanQuot
  have hCopy := (Nat.div_le_self (rank/span) 2).trans hSpanQuot
  have hDegree := (Nat.div_le_self (rank%span) q).trans hSpanRem
  have hResidue := (Nat.mod_le (rank%span) q).trans hSpanRem
  have hPreserve (mem : ℕ → ℤ) (h : ∀ i < fr, i ≠ tmp → mem i = μ i) :
      Seg mem powers (powList 2 bits) := by
    apply hPow.congr
    intro j hj
    rw [length_powList] at hj
    exact h _ (by omega) (by unfold Outside at hSep; omega)
  have hFirst := selectorNatDivmod_meets (μ := μ) (d := d+1) hDiv hm hq (by omega)
    hSpan hRank (hSpanQuot.trans_lt hBits) hSpanWord hPow hRegion hTmp
  apply Meets.of_body he
  unfold selectorLowCyclicSourceDispatchBody
  light_set (ctx : ℤ)
  light_call hFirst with slot mid hPost
  obtain ⟨rfl,hRem,hKeep⟩ := hPost
  light_set (((rank%span : ℕ) : ℤ)) using hRem
  have hSecond := selectorNatDivmod_meets (μ := mid) (d := d+1) hDiv hm hq (by omega)
    hTwo (hSpanQuot.trans hRank) (hCopy.trans_lt hBits) hTwoWord
    (hPreserve mid hKeep) hRegion hTmp
  light_call hSecond with copy next hPost
  obtain ⟨rfl,hSideRead,hKeep'⟩ := hPost
  light_set (((rank/span%2 : ℕ) : ℤ)) using hSideRead
  have hNext : ∀ i < fr, i ≠ tmp → next i = μ i :=
    fun i hi hn => (hKeep' i hi hn).trans (hKeep i hi hn)
  have hThird := selectorNatDivmod_meets (μ := next) (d := d+1) hDiv hm hq (by omega)
    hQ (hSpanRem.trans hRank) (hDegree.trans_lt hBits) hQWord
    (hPreserve next hNext) hRegion hTmp
  light_call hThird with degree out hPost
  obtain ⟨rfl,hResidueRead,hKeep''⟩ := hPost
  exact Ends.callTo (hEval out (fun i hi hn => (hKeep'' i hi hn).trans (hNext i hi hn)))
    (fun _ _ h => h) (by light_side [hResidueRead]) (by omega) (by light_time)

/-- The evaluator can refer to typed request coordinates directly. -/
theorem selectorLowCyclicSourceDispatch_ranked_meets
    {lim : Limits} {P : Program} {d entry pDiv pEval pMod pQuot copies width q fr powers bits tmp ctx V tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (r : Fin (copies*(2*(width*q))))
    (he : P[entry]? = some (selectorLowCyclicSourceDispatchBody pDiv pEval))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hSpan : Emod.Pre lim (width*q) V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim q V fr)
    (hRank : r.val ≤ V) (hBits : r.val < 2^bits)
    (hSpanWord : ((width*q : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hQWord : (q : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hEval : let x := (selectorLowCyclicSourceRank copies width q).symm r
      ∀ mem, (∀ i < fr, i ≠ tmp → mem i = μ i) →
      Meets lim P pEval (d+1)
        [ctx,x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val] mem tick post) :
    Meets lim P entry d [r.val,(width*q : ℕ),q,fr,powers,bits,tmp,ctx] μ
      (selectorNatDivmodTime r.val (width*q) bits+selectorNatDivmodTime (r.val/(width*q)) 2 bits+
        selectorNatDivmodTime (r.val%(width*q)) q bits+tick+135) post := by
  refine selectorLowCyclicSourceDispatch_meets he hDiv hm hq hDepth hSpan hTwo hQ
    hRank hBits hSpanWord hTwoWord hQWord hPow hRegion hTmp hSep hCtx ?_
  intro mem hMem
  obtain ⟨ha,hb,hc,hd⟩ := selectorLowCyclicSourceDispatch_coords r
  rw [ha,hb,hc,hd]
  exact hEval mem hMem

/-- The dense restore layout includes padding IDs. Evaluate only
degrees used by the copy and return zero in padding slots. -/
def selectorLowCyclicDegreeGuardBody (pEval : ℕ) : Stmt :=
  .ite (v 3 <' M (M (v 0) +' v 1))
    (.call pEval [v 0,v 1,v 2,v 3,v 4] 0) (.set 0 (k 0))

theorem selectorLowCyclicDegreeGuard_meets
    {lim : Limits} {P : Program} {d entry pEval ctx copy side degree u lengths len tick : ℕ}
    {μ : ℕ → ℤ} (value : ℤ)
    (he : P[entry]? = some (selectorLowCyclicDegreeGuardBody pEval))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx < lim.space) (hAddr : lengths+copy < lim.space)
    (hSide : (side : ℤ) ≤ lim.word) (hDegree : (degree : ℤ) ≤ lim.word)
    (hU : (u : ℤ) ≤ lim.word) (hLen : (len : ℤ) ≤ lim.word)
    (hLengths : μ ctx = (lengths : ℤ)) (hRead : μ (lengths+copy) = (len : ℤ))
    (hEval : degree < len → Meets lim P pEval (d+1) [ctx,copy,side,degree,u] μ tick
      (fun ret out => ret = value ∧ out = μ)) :
    Meets lim P entry d [ctx,copy,side,degree,u] μ (tick+35)
      (fun ret out => ret = (if degree < len then value else 0) ∧ out = μ) := by
  have hA : ((lengths : ℤ)+copy).toNat = lengths+copy := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicDegreeGuardBody
  refine Ends.iteLast ?_ ?_ (by light_side [hLengths,hRead,hA]) (by light_time)
  · intro h
    have hZ : (degree : ℤ) < len := by simpa [Cond.Holds,Expr.val,hLengths,hRead,hA] using h
    have hD : degree < len := by omega
    exact Ends.callTo (hEval hD) (fun _ _ ⟨r,m⟩ => ⟨by simpa [hD] using r,m⟩)
      (by light_side) hDepth (by light_time)
  · intro h
    have hZ : ¬ (degree : ℤ) < len := by simpa [Cond.Holds,Expr.val,hLengths,hRead,hA] using h
    have hD : ¬ degree < len := by omega
    exact Ends.setTo 0 ⟨by simp [hD,setLocal],rfl⟩ (by light_side) (by light_time)

/-- Decode a packed request, reject padding, and run a valid coefficient
read with the catalog and source tables preserved across decoding. -/
theorem selectorLowCyclicSourceDispatch_guarded_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pGuard pEval pMod pQuot copies width q fr powers bits tmp ctx lengths V tick : ℕ}
    {μ : ℕ → ℤ} (r : Fin (copies*(2*(width*q)))) (len : Fin copies → ℕ) (value : ℤ)
    (he : P[entry]? = some (selectorLowCyclicSourceDispatchBody pDiv pGuard))
    (hGuard : P[pGuard]? = some (selectorLowCyclicDegreeGuardBody pEval))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hSpan : Emod.Pre lim (width*q) V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim q V fr)
    (hRank : r.val ≤ V) (hBits : r.val < 2^bits)
    (hSpanWord : ((width*q : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hQWord : (q : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp)
    (hCtx : ctx < fr) (hCtxTmp : ctx ≠ tmp)
    (hLengthsFit : lengths+copies ≤ fr) (hLengthsTmp : Outside lengths copies tmp)
    (hLengths : μ ctx = (lengths : ℤ))
    (hLen : ∀ c : Fin copies, μ (lengths+c.val) = (len c : ℤ) ∧ (len c : ℤ) ≤ lim.word)
    (hEval : let x := (selectorLowCyclicSourceRank copies width q).symm r
      ∀ mem, (∀ i < fr, i ≠ tmp → mem i = μ i) → x.2.2.1.val < len x.1 →
      Meets lim P pEval (d+2) [ctx,x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val] mem tick
        (fun ret out => ret = value ∧ out = mem)) :
    let x := (selectorLowCyclicSourceRank copies width q).symm r
    Meets lim P entry d [r.val,(width*q : ℕ),q,fr,powers,bits,tmp,ctx] μ
      (selectorNatDivmodTime r.val (width*q) bits+selectorNatDivmodTime (r.val/(width*q)) 2 bits+
        selectorNatDivmodTime (r.val%(width*q)) q bits+(tick+35)+135)
      (fun ret out => ret = (if x.2.2.1.val < len x.1 then value else 0) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  intro x
  have hCtxW : (ctx : ℤ) ≤ lim.word := by
    have hf := hSpan.free
    have hs := hSpan.space
    omega
  refine selectorLowCyclicSourceDispatch_ranked_meets r he hDiv hm hq hDepth
    hSpan hTwo hQ hRank hBits hSpanWord hTwoWord hQWord hPow hRegion hTmp hSep hCtxW ?_
  dsimp only
  intro mem hFrame
  have hCopyFit := x.1.isLt
  have hSideFit := x.2.1.isLt
  have hDegreeFit := x.2.2.1.isLt
  have hUFit := x.2.2.2.isLt
  have hFr := hSpan.free
  have hSpace := hSpan.space
  have hV := hSpan.word
  have hL := hFrame ctx hCtx hCtxTmp
  have hC : lengths+x.1.val < fr := by omega
  have hNe : lengths+x.1.val ≠ tmp := by unfold Outside at hLengthsTmp; omega
  obtain ⟨_,hSide,hDegree,hU⟩ := selectorLowCyclicSourceDispatch_coords r
  have hSideW : (x.2.1.val : ℤ) ≤ lim.word := by
    have h := (Nat.mod_le (r.val/(width*q)) 2).trans ((Nat.div_le_self _ _).trans hRank)
    change r.val/(width*q)%2 = x.2.1.val at hSide
    omega
  have hDegreeW : (x.2.2.1.val : ℤ) ≤ lim.word := by
    have h := (Nat.div_le_self (r.val%(width*q)) q).trans ((Nat.mod_le _ _).trans hRank)
    change r.val%(width*q)/q = x.2.2.1.val at hDegree
    omega
  have hUW : (x.2.2.2.val : ℤ) ≤ lim.word := by
    have h := (Nat.mod_le (r.val%(width*q)) q).trans ((Nat.mod_le _ _).trans hRank)
    change r.val%(width*q)%q = x.2.2.2.val at hU
    omega
  exact (selectorLowCyclicDegreeGuard_meets value hGuard (by omega) hSpace (by omega)
    (by omega) hSideW hDegreeW hUW (hLen x.1).2 (hL.trans hLengths)
    ((hFrame _ hC hNe).trans (hLen x.1).1) (hEval mem hFrame)).mono le_rfl
      (fun _ _ ⟨hRet,hMem⟩ => ⟨hRet,hMem ▸ hFrame⟩)

/-- One grouped phase key is shared by all degrees and residues of a
copy-side row. Reuse the verified strip writer to expand the keys. -/
def selectorLowCyclicPhaseKeyLoadBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 2,M (v 0),M (v 0 +' k 1 +' v 1),k 0] 0

theorem selectorLowCyclicPhaseKeyLoad_meets
    {lim : Limits} {P : Program} {d entry pStrip ctx j dst span key : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hs : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d < lim.depth) (hDst : dst+span ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hCtx : ctx+2+j ≤ lim.space)
    (hKey : (key : ℤ) ≤ lim.word) (hSpan : μ ctx = (span : ℤ))
    (hRead : μ (ctx+1+j) = (key : ℤ)) :
    Meets lim P entry d [ctx,j,dst] μ (40*span+70)
      (fun _ out => (∀ i < span, out (dst+i) = (key : ℤ)) ∧ SameOutside μ out dst span) := by
  have hRun := selectorLowCyclicSizeStrip_meets (μ := μ) (d := d+1)
    (len := 0) hs (Nat.zero_le key) hKey hDst hSpace
  have hAddr : ((ctx : ℤ)+1+j).toNat = ctx+1+j := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicPhaseKeyLoadBody
  exact Ends.callTo hRun (fun _ _ h => by simpa using h)
    (by light_side [hSpan,hRead,hAddr]) hDepth (by light_time)

theorem selectorLowCyclicPhaseKeysExpand_meets
    {lim : Limits} {P : Program} {d entry pLoad pStrip span rows ctx dst : ℕ} {μ : ℕ → ℤ}
    (key : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hl : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hs : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d+1 < lim.depth)
    (hDst : dst+span*rows ≤ lim.space) (hCtx : ctx+1+rows ≤ lim.space)
    (hSpanWord : (span : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSep : Apart ctx (1+rows) dst (span*rows))
    (hSpan : μ ctx = (span : ℤ))
    (hKeys : ∀ j < rows, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word) :
    Meets lim P entry d [rows,ctx,dst,span] μ (rows*(40*span+125)+20)
      (fun _ out => (∀ j < rows, ∀ i < span, out (dst+span*j+i) = (key j : ℤ)) ∧
        SameOutside μ out dst (span*rows)) := by
  refine (selectorLowCyclicCopyBatch_meets (tick := 40*span+70)
    (fun _ i => i < span) (fun j _ => (key j : ℤ)) he (by omega) hSpanWord hDst
      (by omega) (by omega) hSpace (fun _ _ _ hi => hi) ?_).mono le_rfl ?_
  · intro j hj mem hFrame
    have hStep := Nat.mul_le_mul_left span (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hStep
    have hS : mem ctx = (span : ℤ) :=
      (hFrame _ (by unfold Outside; unfold Apart at hSep; omega)).trans hSpan
    have hK : mem (ctx+1+j) = (key j : ℤ) :=
      (hFrame _ (by unfold Outside; unfold Apart at hSep; omega)).trans (hKeys j hj).1
    exact selectorLowCyclicPhaseKeyLoad_meets hl hs (by omega) (by omega) hSpace
      (by omega) (hKeys j hj).2 hS hK
  · intro _ _ h
    exact h

/-- An authenticated request-order restore provides the strided source
rows for the cyclic preparation pass. -/
theorem selectorLowCyclicSourceRank_read {copies width q src : ℕ} [NeZero q]
    (mem : ℕ → ℤ) (len : Fin copies → ℕ)
    (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hLen : ∀ c, len c ≤ width)
    (hRestored : ∀ (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q),
      i.val < len c →
      mem (src+(selectorLowCyclicSourceRank copies width q
        (c,if side then 1 else 0,i,u)).val) =
        read c side i.val (ZMod.finEquiv q u))
    (c : Fin copies) (side : Bool) (i : ℕ) (hi : i < len c) (u : ZMod q) :
    mem (src+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) = read c side i u := by
  let r := (ZMod.finEquiv q).symm u
  have hr : r.val = u.val := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => rfl
  have h := hRestored c side ⟨i,hi.trans_le (hLen c)⟩ r hi
  rw [selectorLowCyclicSourceRank_val] at h
  have hu : ZMod.finEquiv q r = u := (ZMod.finEquiv q).apply_symm_apply u
  cases side <;> simpa [hr,hu,Nat.add_assoc] using h

private def selectorLowCyclicSourceDescriptorExprs : List Expr :=
  [v 1 +' k 2 *' v 2 *' v 3,v 1 +' (k 2 *' v 2 +' k 1) *' v 3,v 4]

/-- Emit the source bases and degree length for a copy in restore order. -/
def selectorLowCyclicSourceDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCyclicSourceDescriptorExprs

theorem selectorLowCyclicSourceDescriptor_meets
    {lim : Limits} {P : Program} {d entry dst src j span len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowCyclicSourceDescriptorBody)
    (hDst : dst+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hJ : ((2*j+1 : ℕ) : ℤ) ≤ lim.word) (hSpan : (span : ℤ) ≤ lim.word)
    (hLen : (len : ℤ) ≤ lim.word)
    (hSource : src+(2*j+1)*span ≤ lim.space) :
    Meets lim P entry d [dst,src,j,span,len] μ
      (selectorArenaEmitTime (v 0) selectorLowCyclicSourceDescriptorExprs)
      (fun _ out => Seg out dst [((src+2*j*span : ℕ) : ℤ),
        ((src+(2*j+1)*span : ℕ) : ℤ),len] ∧ SameOutside μ out dst 3) := by
  let loc : List ℤ := [dst,src,j,span,len]
  let words : List ℤ := [((src+2*j*span : ℕ) : ℤ),((src+(2*j+1)*span : ℕ) : ℤ),len]
  have hOrder := Nat.mul_le_mul_right span (show 2*j ≤ 2*j+1 by omega)
  have hSmall : (2 : ℤ) ≤ lim.word := by omega
  have hL : (src : ℤ)+2*(j : ℤ)*span ≤ lim.word := by
    have hl : src+2*j*span ≤ lim.space := by omega
    exact_mod_cast (Int.ofNat_le.mpr hl).trans hSpace
  have hR : (src : ℤ)+(2*(j : ℤ)+1)*span ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hSource).trans hSpace
  have hLp : 0 ≤ (2 : ℤ)*j*span := by positivity
  have hRp : 0 ≤ (2*(j : ℤ)+1)*span := by positivity
  apply Meets.of_body he
  unfold selectorLowCyclicSourceDescriptorBody
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowCyclicSourceDescriptorExprs words μ
    rfl (by simpa [selectorLowCyclicSourceDescriptorExprs] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hi' : i < 3 := hi
    interval_cases i <;>
      light_side [loc,words,selectorLowCyclicSourceDescriptorExprs,Nat.cast_add,Nat.cast_mul]
  · intro out h
    simpa [selectorLowCyclicSourceDescriptorExprs,words] using h

/-- Write all three-word copy descriptors after the shared header. -/
def selectorLowCyclicSourceDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pRow [v 1 +' k 3 *' v 5,v 2,v 5,v 3,M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)

def selectorLowCyclicSourceDescriptorTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowCyclicSourceDescriptorExprs

theorem selectorLowCyclicSourceDescriptors_meets
    {lim : Limits} {P : Program} {d entry pRow dst src copies span lengths : ℕ} {μ : ℕ → ℤ}
    (len : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hr : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hDepth : d < lim.depth)
    (hDst : dst+3*copies ≤ lim.space) (hLengths : lengths+copies ≤ lim.space)
    (hSep : Apart lengths copies dst (3*copies))
    (hSource : src+(2*copies)*span ≤ lim.space)
    (hSpan : (span : ℤ) ≤ lim.word) (hWord : 3 ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : ∀ j < copies, μ (lengths+j) = (len j : ℤ) ∧ (len j : ℤ) ≤ lim.word) :
    Meets lim P entry d [copies,dst,src,span,lengths] μ
      (copies*(selectorArenaEmitTime (v 0) selectorLowCyclicSourceDescriptorExprs+70)+20)
      (fun _ out => (∀ j < copies, Seg out (dst+3*j)
        [((src+2*j*span : ℕ) : ℤ),((src+(2*j+1)*span : ℕ) : ℤ),len j]) ∧
        SameOutside μ out dst (3*copies)) := by
  let tick := selectorArenaEmitTime (v 0) selectorLowCyclicSourceDescriptorExprs
  let words (j : ℕ) : List ℤ := [((src+2*j*span : ℕ) : ℤ),((src+(2*j+1)*span : ℕ) : ℤ),len j]
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+3*i) (words i)) ∧ SameOutside μ mem dst (3*copies)
  have hCount : (copies : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicSourceDescriptorsBody
  refine Ends.next (copies*(tick+70)+10) (Ends.forScratch [6] inv copies (tick+55)
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    have hRead : mem (lengths+j) = (len j : ℤ) :=
      (h.2 _ (by unfold Outside; unfold Apart at hSep; omega)).trans (hLen j hj).1
    have hSourceJ := Nat.mul_le_mul_right span (show 2*j+1 ≤ 2*copies by omega)
    have hLenW := (hLen j hj).2
    have hRow := selectorLowCyclicSourceDescriptor_meets (μ := mem) (d := d+1)
      (dst := dst+3*j) (src := src) (j := j) (span := span) (len := len j)
      hr (by omega) hSpace (by omega) hSpan hLenW (by omega)
    have hCast : ((lengths : ℤ)+j).toNat = lengths+j := by omega
    refine Ends.callTo hRow ?_ (by light_side [hRead,hCast,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro _ out ⟨hWritten,hFrame⟩
    refine ⟨?_,fun a ha => (hFrame a (by unfold Outside at *; omega)).trans (h.2 a ha)⟩
    intro i hi
    by_cases hEq : i = j
    · subst i
      exact hWritten
    · apply (h.1 i (by omega)).congr
      intro a ha
      have ha' : a < 3 := ha
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by dsimp only [tick]; light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left copies (show 1+(tick+55)+7 ≤ tick+70 by omega)
    omega
  · dsimp only [tick]; light_time

/-- Read the full translated low numerator from authenticated coefficient
rows using the verified matched-vector RAM batch. -/
theorem selectorLowMatchedScalarBatch_numerator_meets
    {lim : Limits} {P : Program}
    {d entry pCopy pDot M k shiftsL shiftsR rows cutoff copies sizes weights : ℕ}
    {μ : ℕ → ℤ} (card : ℕ → ℕ)
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (hRankCard : ∀ c : Fin copies, card c.val = (rank.symm c).1.val.card)
    (hWeights : ∀ d < cutoff, μ (weights+d) =
      lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff)
    (hCoeffs : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      μ (selectorLowScalarMatchedRow rows cutoff (rank w).val side+i) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRowSpace : rows+2*copies*cutoff ≤ lim.space)
    (hSizes : sizes+copies ≤ lim.space) (hWeightsSpace : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hRead : ∀ j < copies, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ lim.word ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ lim.word ∧
      |μ (weights+card j+i)| ≤ lim.word)
    (hDotFit : ∀ j < copies, ∀ t < cutoff-card j,
      (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
        μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|) ≤ lim.word)
    (hCopyFit : ∀ j < copies,
      (∑ t ∈ Finset.range (cutoff-card j), |μ (weights+card j+t)| *
        (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
          μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|)) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range copies, |selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)|) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies cutoff) (fun ret out =>
        ret = (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff) ∧
        out = μ) := by
  refine (selectorLowMatchedScalarBatch_meets card he hCopy hDot hDepth hSpace
    hRowSpace hSizes hWeightsSpace hCard hRead hDotFit hCopyFit hAcc).mono le_rfl ?_
  intro ret out ⟨hRet,hOut⟩
  exact ⟨hRet.trans (selectorLowMatchedScalarBatch_numerator_eq factors hc rank card
    hRankCard hWeights hCoeffs),hOut⟩

/-- Sum the routed low and high results before removing the Walsh
scale. The kernel equality is supplied by the locator reconstruction. -/
theorem selectorLowHighTranslated_exactQuotient
    {M k shiftsL shiftsR cutoff : ℕ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (scale : ℕ) (expected low high : ℤ) (hScale : scale ≠ 0)
    (hLow : low = ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff)
    (hHigh : high = ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, highRunNumerator (factors i j) cutoff)
    (kernel : Fin shiftsL → Fin shiftsR → ℤ)
    (hSplit : ∀ i j, lowRunNumerator (factors i j) cutoff +
      highRunNumerator (factors i j) cutoff = kernel i j)
    (hKernel : (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, kernel i j) =
      expected * (scale : ℤ)) :
    low+high = expected * (scale : ℤ) ∧ (low+high)/(scale : ℤ) = expected := by
  have hSum : low+high = expected * (scale : ℤ) := by
    rw [hLow,hHigh,← Finset.sum_add_distrib,← hKernel]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hSplit i j)
  exact ⟨hSum,by rw [hSum, Int.mul_ediv_cancel _ (by exact_mod_cast hScale)]⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedFoldedRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

noncomputable def selectorLowGroupedDegreeSelector
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {rows inner : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → N ⊕ O → Bool × Bool) : Matrix (Fin rows) (Fin inner) ℤ :=
  fun q s => lowWindowSelectorRow cap
    (Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true)
    (coordinate s)

noncomputable def selectorLowGroupedDegreeStored
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {inner jobs : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin jobs → ℕ) : Matrix (Fin inner) (Fin jobs) ℤ :=
  fun s job => (lowWindowStoredVector cap group.1
    (lowWindowForward (fun u => lowWindowMixedBasis u.val)
      (lowWindowRestrictedRaw inside
        (fun u => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) u.val) (raw job)))
    (coordinate s)).coeff (degree job)

open Classical in
theorem selectorLowGroupedDegreeProduct_eq
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {rows inner jobs : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (labels : Fin rows → N ⊕ O → Bool × Bool)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin jobs → ℕ) (q : Fin rows) (job : Fin jobs)
    (hGroup : lowWindowMixedGroupKey inside (labels q) = group) :
    (selectorLowGroupedDegreeSelector inside cap coordinate labels *
      selectorLowGroupedDegreeStored inside cap coordinate group raw degree) q job =
      (lowWindowRestrictedMixedRead inside cap (labels q) (raw job)).coeff (degree job) := by
  have hread := lowWindowRestrictedMixedMatrix_group inside cap group labels raw ⟨q,hGroup⟩ job
  dsimp only at hread
  rw [← hread]
  let active := Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true
  let data (s : LowWindowCoordinate {u // inside u} cap) :=
    lowWindowStoredVector cap group.1
      (lowWindowForward (fun u => lowWindowMixedBasis u.val)
        (lowWindowRestrictedRaw inside
          (fun u => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) u.val) (raw job))) s
  let observe := (Polynomial.lcoeff ℤ (degree job)).toAddMonoidHom
  change (∑ s : Fin inner, lowWindowSelectorRow cap active (coordinate s) *
    observe (data (coordinate s))) =
    observe (∑ s : LowWindowCoordinate {u // inside u} cap,
      lowWindowSelectorRow cap active s * data s)
  rw [coordinate.sum_comp (fun s => lowWindowSelectorRow cap active s * observe (data s)),map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.val ⊆ active <;> simp [lowWindowSelectorRow,hs]

open Classical in
/-- All requested polynomial degrees can share one integer selector
matrix. The stored column observes its own degree before multiplication. -/
theorem selectorLowWindowTiledDegrees_correct
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {i base j rank rows inner jobs : ℕ}
    (F : ScaledIntegerSelectorFormula i base j rank) (a b : ℝ)
    (hk : 1 < base) (hinner : 0 < inner) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (i : ℝ) = (base : ℝ)^a) (hj : (j : ℝ) = (base : ℝ)^b)
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (labels : Fin rows → N ⊕ O → Bool × Bool)
    (hgroup : ∀ q, lowWindowMixedGroupKey inside (labels q) = group)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin jobs → ℕ) :
    let selector := selectorLowGroupedDegreeSelector inside cap coordinate labels
    let stored := selectorLowGroupedDegreeStored inside cap coordinate group raw degree
    let n := (Nat.log base inner).succ
    let height := ⌊(inner : ℝ)^a⌋₊
    let width := ⌊(inner : ℝ)^b⌋₊
    ∃ (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n),
      ∀ q job, F.tiledProduct n height width hh hw hrows hcols selector stored q job =
        (lowWindowRestrictedMixedRead inside cap (labels q) (raw job)).coeff (degree job) := by
  intro A B n height width
  obtain ⟨hh,hw,hrows,hcols,hprod⟩ := F.tiledProduct_log_correct a b hk hinner ha hb hi hj A B
  refine ⟨hh,hw,hrows,hcols,?_⟩
  intro q job
  rw [hprod]
  exact selectorLowGroupedDegreeProduct_eq inside cap coordinate group labels raw degree q job (hgroup q)

/-- A full-fold cyclic dispatcher has a unique residue. The evaluator
loads the routed scalar result for its side and degree. The shared context
is `[lengths,routeRows,results]`; each route row holds result offsets. -/
def selectorLowGroupedFoldedReadBody : Stmt :=
  .set 5 (M (M (v 0 +' k 1) +' (k 2 *' v 1 +' v 2))) ;;
  .set 6 (M (v 5 +' v 3)) ;;
  .set 0 (M (M (v 0 +' k 2) +' v 6))

def selectorLowGroupedFoldedReadTime : ℕ := 45

theorem selectorLowGroupedFoldedRead_meets {lim : Limits} {P : Program}
    {d entry ctx copy side degree residue routeRows route results offset : ℕ} {μ : ℕ → ℤ}
    (value : ℤ)
    (he : P[entry]? = some selectorLowGroupedFoldedReadBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space)
    (hRow : routeRows+(2*copy+side) < lim.space)
    (hRoute : route+degree < lim.space)
    (hValue : results+offset < lim.space) (_hWord : |value| ≤ lim.word)
    (hRouteRows : μ (ctx+1) = (routeRows : ℤ)) (hResults : μ (ctx+2) = (results : ℤ))
    (hRoutePtr : μ (routeRows+(2*copy+side)) = (route : ℤ))
    (hOffset : μ (route+degree) = (offset : ℤ))
    (hRead : μ (results+offset) = value) :
    Meets lim P entry d [ctx,copy,side,degree,residue] μ selectorLowGroupedFoldedReadTime
      (fun ret out => ret = value ∧ out = μ) := by
  have hCtx1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hCtx2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hRowAddr : ((routeRows : ℤ)+(2*(copy : ℤ)+(side : ℤ))).toNat =
      routeRows+(2*copy+side) := by omega
  have hRouteAddr : ((route : ℤ)+(degree : ℤ)).toNat = route+degree := by omega
  have hResAddr : ((results : ℤ)+(offset : ℤ)).toNat = results+offset := by omega
  apply Meets.of_body he
  unfold selectorLowGroupedFoldedReadBody selectorLowGroupedFoldedReadTime
  light_set (route : ℤ) using hCtx1,hRowAddr,hRouteRows,hRoutePtr
  light_set (offset : ℤ) using hRouteAddr,hOffset
  exact Ends.setTo value ⟨rfl,rfl⟩
    (by light_side [hCtx2,hResAddr,hResults,hRead]) (by light_time)

/-- A ready tile result may be published through the established degree
guard. Unmaterialized padded degrees return zero, without a route read. -/
theorem selectorLowGroupedFoldedRead_guard_meets {lim : Limits} {P : Program}
    {d entry pRead ctx copy side degree residue lengths len routeRows route results offset : ℕ}
    {μ : ℕ → ℤ}
    (value : ℤ)
    (he : P[entry]? = some (selectorLowCyclicDegreeGuardBody pRead))
    (hCode : P[pRead]? = some selectorLowGroupedFoldedReadBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hLengthAddr : lengths+copy < lim.space)
    (hSide : (side : ℤ) ≤ lim.word) (hDegree : (degree : ℤ) ≤ lim.word)
    (hU : (residue : ℤ) ≤ lim.word) (hLen : (len : ℤ) ≤ lim.word)
    (hLengthTable : μ ctx = (lengths : ℤ)) (hLength : μ (lengths+copy) = (len : ℤ))
    (hRouteRows : μ (ctx+1) = (routeRows : ℤ)) (hResults : μ (ctx+2) = (results : ℤ))
    (hTile : degree < len →
      routeRows+(2*copy+side) < lim.space ∧ route+degree < lim.space ∧ results+offset < lim.space ∧
      |value| ≤ lim.word ∧ μ (routeRows+(2*copy+side)) = (route : ℤ) ∧
      μ (route+degree) = (offset : ℤ) ∧ μ (results+offset) = value) :
    Meets lim P entry d [ctx,copy,side,degree,residue] μ (selectorLowGroupedFoldedReadTime+35)
      (fun ret out => ret = (if degree < len then value else 0) ∧ out = μ) := by
  refine selectorLowCyclicDegreeGuard_meets value he hDepth hSpace (by omega)
    hLengthAddr hSide hDegree hU hLen hLengthTable hLength ?_
  intro hd
  obtain ⟨hrow,hroute,hvalue,hword,hptr,hoffset,hread⟩ := hTile hd
  exact selectorLowGroupedFoldedRead_meets value hCode hSpace hSmall hCtx hrow hroute
    hvalue hword hRouteRows hResults hptr hoffset hread

/-- A selected integer product entry exposed by the grouped tile
is the requested full-fold channel read. The padding branch never needs
a tile result or a route row. -/
theorem selectorLowGroupedFoldedChannelRead_meets
    {lim : Limits} {P : Program}
    {d entry pRead ctx copy side requestedDegree lengths len routeRows route results offset : ℕ}
    {μ : ℕ → ℤ}
    {M k rows inner jobs : ℕ}
    (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside) (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin jobs → LowRunOuterLetters k → ℤ[X]) (degree : Fin jobs → ℕ)
    (row : Fin rows) (job : Fin jobs) (channel : Finset (LowRunSite M))
    (operand : AlignedRawHalf M k → ℤ)
    (hGroup : lowWindowMixedGroupKey inside (labels row) = group)
    (hDegreeMatch : degree job = requestedDegree)
    (hWindow : lowWindowRestrictedMixedRead inside cap (labels row) (raw job) =
      lowRunChannelPolynomial right operand channel)
    (he : P[entry]? = some (selectorLowCyclicDegreeGuardBody pRead))
    (hCode : P[pRead]? = some selectorLowGroupedFoldedReadBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hLengthAddr : lengths+copy < lim.space)
    (hSide : (side : ℤ) ≤ lim.word) (hDegree : (requestedDegree : ℤ) ≤ lim.word)
    (hLen : (len : ℤ) ≤ lim.word)
    (hLengthTable : μ ctx = (lengths : ℤ)) (hLength : μ (lengths+copy) = (len : ℤ))
    (hRouteRows : μ (ctx+1) = (routeRows : ℤ)) (hResults : μ (ctx+2) = (results : ℤ))
    (hTile : requestedDegree < len →
      routeRows+(2*copy+side) < lim.space ∧ route+requestedDegree < lim.space ∧
      results+offset < lim.space ∧ |μ (results+offset)| ≤ lim.word ∧
      μ (routeRows+(2*copy+side)) = (route : ℤ) ∧ μ (route+requestedDegree) = (offset : ℤ) ∧
      μ (results+offset) = (selectorLowGroupedDegreeSelector inside cap coordinate labels *
        selectorLowGroupedDegreeStored inside cap coordinate group raw degree) row job) :
    Meets lim P entry d [ctx,copy,side,requestedDegree,0] μ (selectorLowGroupedFoldedReadTime+35)
      (fun ret out => ret = (if requestedDegree < len then
        (lowRunChannelPolynomial right operand channel).coeff requestedDegree else 0) ∧ out = μ) := by
  refine selectorLowGroupedFoldedRead_guard_meets (residue := 0) (route := route) (offset := offset) _ he hCode hDepth hSpace hSmall hCtx hLengthAddr
    hSide hDegree (by simpa only [Nat.cast_zero] using (show (0 : ℤ) ≤ lim.word by omega)) hLen hLengthTable hLength hRouteRows hResults ?_
  intro hd
  obtain ⟨hr,hp,ho,hw,hRoute,hOff,hRead⟩ := hTile hd
  rw [selectorLowGroupedDegreeProduct_eq inside cap coordinate group labels raw degree row job hGroup,
    hWindow,hDegreeMatch] at hRead
  exact ⟨hr,hp,ho,hRead ▸ hw,hRoute,hOff,hRead⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedStoredTile` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The packed canonical root sweep already evaluates the scalar operand of
the grouped coefficient product. Its row index is the rare-set slot, and
its column supplies both the channel and the requested degree. -/
def selectorLowGroupedStoredJob {M k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {u // inside u} cap)
    (src degree : ℕ) (channel : Finset (LowRunSite M)) : SelectorLowCanonicalJobSpec M k :=
  ⟨src,degree,inside,inferInstance,cap,group,slot,channel⟩

theorem selectorLowGroupedStoredJob_value {M k inner cols : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (src : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (i : Fin inner) (j : Fin cols) :
    (selectorLowGroupedStoredJob inside cap group (coordinate i) src (degree j) (channel j)).value right raw =
      selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot right raw (channel col)) degree i j := rfl

/-- The native map-and-pack entry reads the prepared grouped row-major
operand and writes the radix-paired order consumed by the tile evaluator. -/
theorem selectorLowGroupedStoredTile_meets {lim : Limits} {P : Program}
    {d entry pGenerate pStage pRow pCopy pPack a b n src table dst M k inner cols : ℕ}
    {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (liveRow : Fin (a^n) → Option (Fin inner)) (liveCol : Fin (b^n) → Option (Fin cols))
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (he : P[entry]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hLoaded : ∀ (i : Fin (a^n)) (j : Fin (b^n)), μ (src+(i.val*b^n+j.val)) =
      match liveRow i, liveCol j with
      | some r, some c =>
          (selectorLowGroupedStoredJob inside cap group (coordinate r) scratch (degree c) (channel c)).value right raw
      | _, _ => 0)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+3 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table,(a*b)^n,dst] μ
        (selectorTensorMapGenerateTime a b n+45*((a*b)^n)+90) (fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        match liveRow (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            liveCol (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
        | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree r c
        | _, _ => 0) ∧
      ∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  refine (selectorGenerateAndPackTensorOperand_meets he hgenerate hstage hrow hcopy hpack
    ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc hWord hw hdepth).mono le_rfl ?_
  intro _ out ⟨hValue,hFrame⟩
  refine ⟨fun word => ?_,hFrame⟩
  rw [hValue word]
  rw [selectorTensorRowMajor, hLoaded]
  split <;> rfl

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedStoredPopulation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Flatten canonical grouped source jobs in the exact row-major
order expected by the rectangular tile. -/
def selectorLowGroupedStoredRequest {M k inner cols : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (rank : Fin (inner*cols)) : SelectorLowCanonicalJobSpec M k :=
  let p := (finProdFinEquiv : Fin inner × Fin cols ≃ Fin (inner*cols)).symm rank
  selectorLowGroupedStoredJob inside cap group (coordinate p.1) scratch (degree p.2) (channel p.2)

theorem selectorLowGroupedStoredRequest_pair {M k inner cols : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (i : Fin inner) (j : Fin cols) :
    selectorLowGroupedStoredRequest inside cap group coordinate scratch degree channel
      (finProdFinEquiv (i,j)) =
    selectorLowGroupedStoredJob inside cap group (coordinate i) scratch (degree j) (channel j) := by
  unfold selectorLowGroupedStoredRequest
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- Populate the live full-fold rectangular coefficient source by
running the existing canonical packed-root sweep over its row-major
jobs. The root table remains live throughout the population. -/
theorem selectorLowGroupedStoredPopulation_meets {lim : Limits} {P : Program}
    {d entry pPacked pSource pPower pRows pLane pBit pJob jobs dst powers keys base stride
      M k inner cols : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst (inner*cols)))
    (he : P[entry]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*(inner*cols) ≤ lim.space)
    (hKeys : keys+4*(inner*cols) ≤ lim.space) (hDst : dst+inner*cols ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst (inner*cols))
    (hKeepDst : ∀ j < inner*cols, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin (inner*cols), ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin (inner*cols), ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hOpp : ∀ j : Fin cols, lowRunPrivateOpposite right (channel j) = opposite)
    (hDegree : ∀ j : Fin cols, degree j < stride)
    (hSrc : scratch+4*(k+k) ≤ lim.space) (hSrcBase : scratch+3 ≤ lim.space)
    (hSep : Apart powers (k+k) scratch (4*(k+k)))
    (hSrcFlags : Apart scratch (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst (inner*cols) z →
      Outside powers (k+k) z ∧ Outside scratch (4*(k+k)) z) :
    let request := selectorLowGroupedStoredRequest inside cap group coordinate scratch degree channel
    (∀ i, (request i).terms ≤ A.capacity) →
    (∀ i, (request i).SumFits lim right raw) →
    (∀ i : Fin (inner*cols), Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot)) →
    (∀ i : Fin (inner*cols), Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) →
    Meets lim P entry d [jobs,dst,inner*cols,1,0] μ
      ((155*(k+k)+55)*(∑ i : Fin (inner*cols), (request i).terms)+
        (inner*cols)*(1537*(k+k)+1113)+5)
      (fun _ out =>
        (∀ (i : Fin inner) (j : Fin cols), out (dst+(i.val*cols+j.val)) =
          selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree i j) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  intro request hTerms hSum hPacked hRowsMem
  have hRun := selectorLowSharedPackedSourceSweep_meets right raw opposite C request keep A
    he hPackedJob hJob hSource hPower hRows hLane hBit hDepth hSpace hSmall hJobsBase hJobsFit
    hKeys hDst hRoot hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys hHeaderPow hHeaderKeys
    hKeepKeys hKeepRecord hPow hRoots (fun _ => hOpp _) (fun _ => hDegree _) hTerms hSum
    (fun _ => hSrc) (fun _ => hSrcBase) (fun _ => hSep) (fun _ => hSrcFlags)
    (fun _ => hKeepPrepare) hPacked hRowsMem
  refine hRun.mono le_rfl ?_
  intro _ out ⟨hValues,hKeepRoots,hKeep⟩
  refine ⟨?_,hKeepRoots,hKeep⟩
  intro i j
  have hCell := hValues (finProdFinEquiv (i,j))
  rw [show (finProdFinEquiv (i,j)).val = i.val*cols+j.val by
    change j.val+cols*i.val = _
    rw [Nat.add_comm,Nat.mul_comm]] at hCell
  rw [hCell]
  dsimp only [request]
  rw [selectorLowGroupedStoredRequest_pair,selectorLowGroupedStoredJob_value]

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedStoredPad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Copy the live prefix and clear just the remaining suffix of this row.
Entirely padded rows only execute the clear. -/
def selectorLowGroupedStoredPadRowBody (pCopy pFill : ℕ) : Stmt :=
  .ite (v 0 <' v 2)
    (.call pCopy [v 1 +' v 0 *' v 3,v 5,v 3] 6 ;;
     .call pFill [v 5 +' v 3,v 4 -' v 3,k 0] 0)
    (.call pFill [v 5,v 4,k 0] 0)

def selectorLowGroupedStoredPadRowTime (width : ℕ) : ℕ := 16*width+70

theorem selectorLowGroupedStoredPadRow_meets
    {lim : Limits} {P : Program} {d entry pCopy pFill row src inner cols width dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+inner*cols ≤ lim.space) (hDst : dst+width ≤ lim.space)
    (hCols : cols ≤ width) (hRow : (row : ℤ) ≤ lim.word) (_hInner : (inner : ℤ) ≤ lim.word)
    (hSep : Apart src (inner*cols) dst width) :
    Meets lim P entry d [row,src,inner,cols,width,dst] μ (selectorLowGroupedStoredPadRowTime width)
      (fun _ out =>
        (∀ j < width, out (dst+j) = if row < inner ∧ j < cols then μ (src+row*cols+j) else 0) ∧
        SameOutside μ out dst width) := by
  apply Meets.of_body he
  unfold selectorLowGroupedStoredPadRowBody selectorLowGroupedStoredPadRowTime
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hLive : row < inner := by simpa [Cond.Holds,Expr.val] using h
    have hMul := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hLive)
    rw [Nat.succ_mul] at hMul
    have hFit : src+row*cols+cols ≤ lim.space := by omega
    have hSpan : Apart (src+row*cols) cols dst cols := by
      unfold Apart at hSep ⊢
      omega
    have hWord : (src : ℤ)+(row : ℤ)*cols ≤ lim.word := by
      exact (by exact_mod_cast (show src+row*cols ≤ lim.space by omega) :
        (src : ℤ)+(row : ℤ)*cols ≤ lim.space).trans hSpace
    have hNN : 0 ≤ (row : ℤ)*cols := by positivity
    have hCopyRun := copy_meets (d := d+1) (μ := μ) hCopy hSpace hFit
      (by omega : dst+cols ≤ lim.space) hSpan
    light_call hCopyRun using Nat.cast_add,Nat.cast_mul with ret mid hPost
    obtain ⟨hLiveRead,hKeepLive⟩ := hPost
    have hFillRun := fill_meets (d := d+1) (μ := mid) (dst := dst+cols) (n := width-cols) (x := 0)
      hFill hSpace (by omega)
    refine Ends.callTo hFillRun ?_ (by light_side [Nat.cast_add,Nat.cast_sub hCols])
      hDepth (by light_time)
    intro _ out ⟨hTail,hKeepTail⟩
    refine ⟨fun j hj => ?_,fun z hz => ?_⟩
    · by_cases hj' : j < cols
      · exact (hKeepTail _ (by unfold Outside; omega)).trans
          (by simpa only [hLive,hj',true_and,ite_true] using hLiveRead j hj')
      · have hi : j-cols < (List.replicate (width-cols) (0 : ℤ)).length := by simp; omega
        have hTailJ := hTail.get hi
        have hAddr : dst+cols+(j-cols) = dst+j := by omega
        simpa only [hAddr,List.getElem_replicate,hLive,hj',true_and,ite_false] using hTailJ
    · unfold Outside at hz
      exact (hKeepTail _ (by unfold Outside; omega)).trans (hKeepLive _ (by unfold Outside; omega))
  · intro h
    have hDead : ¬ row < inner := by simpa [Cond.Holds,Expr.val] using h
    refine Ends.callTo (fill_meets (d := d+1) (μ := μ) (dst := dst) (n := width) (x := 0)
      hFill hSpace hDst) ?_ (by light_side) hDepth (by light_time)
    intro _ out ⟨hZeros,hFrame⟩
    refine ⟨fun j hj => ?_,hFrame⟩
    have hj' : j < (List.replicate width (0 : ℤ)).length := by simpa
    simpa only [hDead,false_and,ite_false,List.getElem_replicate] using hZeros.get hj'

def selectorLowGroupedStoredPadBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pRow [v 6,v 2,v 3,v 4,v 1,v 5 +' v 6 *' v 1] 7) ;;
  .set 0 (k 0)

def selectorLowGroupedStoredPadTime (rows width : ℕ) : ℕ :=
  rows*(selectorLowGroupedStoredPadRowTime width+40)+20

theorem selectorLowGroupedStoredPad_meets
    {lim : Limits} {P : Program} {d entry pRow pCopy pFill rows width src inner cols dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedStoredPadBody pRow))
    (hRow : P[pRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+inner*cols ≤ lim.space) (hDst : dst+rows*width ≤ lim.space)
    (hCols : cols ≤ width) (hInner : inner ≤ rows) (hRows : (rows : ℤ) ≤ lim.word)
    (_hWidth : (width : ℤ) ≤ lim.word) (hSep : Apart src (inner*cols) dst (rows*width)) :
    Meets lim P entry d [rows,width,src,inner,cols,dst] μ (selectorLowGroupedStoredPadTime rows width)
      (fun _ out =>
        (∀ i < rows, ∀ j < width, out (dst+i*width+j) =
          if i < inner ∧ j < cols then μ (src+i*cols+j) else 0) ∧
        SameOutside μ out dst (rows*width)) := by
  apply Meets.of_body he
  unfold selectorLowGroupedStoredPadBody selectorLowGroupedStoredPadTime
  let value (i j : ℕ) := if i < inner ∧ j < cols then μ (src+i*cols+j) else 0
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, ∀ t < width, mem (dst+j*width+t) = value j t) ∧
    SameOutside μ mem dst (rows*width)
  refine Ends.next (rows*(selectorLowGroupedStoredPadRowTime width+40)+10)
    (Ends.forScratch [7] Inv rows (selectorLowGroupedStoredPadRowTime width+30)
      ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) hRows ?_) ?_
  · intro i loc mem hi hInv
    let dest := dst+i*width
    have hStep := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hStep
    have hFit : dest+width ≤ lim.space := by dsimp [dest]; omega
    have hSep' : Apart src (inner*cols) dest width := by
      unfold Apart at hSep ⊢
      dsimp [dest]
      omega
    have hLiveMem (t : ℕ) (hi' : i < inner) (ht : t < cols) :
        mem (src+i*cols+t) = μ (src+i*cols+t) := by
      have hh := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hi')
      rw [Nat.succ_mul] at hh
      apply hInv.2
      unfold Apart at hSep
      unfold Outside
      omega
    have hRun := selectorLowGroupedStoredPadRow_meets (d := d+1) (μ := mem) hRow hCopy hFill
      (by omega) hSpace hSrc hFit hCols (by omega : (i : ℤ) ≤ lim.word) (by omega) hSep'
    have hProdW : (i : ℤ)*width ≤ lim.word := by
      exact (by exact_mod_cast (show i*width ≤ lim.space by dsimp [dest] at hFit; omega) :
        (i : ℤ)*width ≤ lim.space).trans hSpace
    have hAddrW : (dst : ℤ)+(i : ℤ)*width ≤ lim.word := by
      exact (by exact_mod_cast (show dest ≤ lim.space by omega) :
        (dst : ℤ)+(i : ℤ)*width ≤ lim.space).trans hSpace
    have hProd0 : 0 ≤ (i : ℤ)*width := by positivity
    refine Ends.callTo hRun ?_ (by light_side [dest,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    intro _ out ⟨hRowOut,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by
      unfold Outside at hz ⊢
      dsimp [dest]
      omega)).trans (hInv.2 z hz)⟩
    intro j hj t ht
    by_cases heq : j = i
    · subst j
      change out (dest+t) = value i t
      rw [hRowOut t ht]
      unfold value
      by_cases hj' : i < inner ∧ t < cols
      · simp only [hj',hLiveMem t hj'.1 hj'.2]
      · simp only [hj',ite_false]
    · have hj' : j < i := by omega
      have hBefore := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj')
      rw [Nat.succ_mul] at hBefore
      exact (hFrame _ (by unfold Outside; dsimp [dest]; omega)).trans (hInv.1 j hj' t ht)
  · intro loc mem h
    exact Ends.setTo 0 ⟨h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


def selectorLowPrefixLive {alloc live : ℕ} (i : Fin alloc) : Option (Fin live) :=
  if h : i.val < live then some ⟨i.val,h⟩ else none

/-- Bridge compact canonical coefficient storage to the tile layout.
Padding uses only linear copying and clearing; the last call supplies
the existing checked tensor-order permutation. -/
def selectorLowGroupedStoredPadPackBody (pPad pPack : ℕ) : Stmt :=
  .call pPad [v 3,v 4,v 5,v 6,v 7,v 8] 12 ;;
  .call pPack [v 0,v 1,v 2,v 4,v 8,v 9,v 10,v 11] 0

theorem selectorLowGroupedStoredPadPack_meets {lim : Limits} {P : Program}
    {d entry pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst M k inner cols : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (he : P[entry]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hInner : inner ≤ a^n) (hCols : cols ≤ b^n)
    (hTable : table+(a*b)^n ≤ lim.space) (hCompact : compact+inner*cols ≤ lim.space)
    (hSrc : padded+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hCompactSep : Apart compact (inner*cols) padded ((a*b)^n))
    (hSrcMap : Apart padded ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) padded ((a*b)^n))
    (hLoaded : ∀ (i : Fin inner) (j : Fin cols), μ (compact+(i.val*cols+j.val)) =
      selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot right raw (channel col)) degree i j)
    (hWord : ∀ j < inner*cols, |μ (compact+j)| ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth) :
    Meets lim P entry d [n,a,b,a^n,b^n,compact,inner,cols,padded,table,(a*b)^n,dst] μ
      (selectorLowGroupedStoredPadTime (a^n) (b^n)+
        selectorTensorMapGenerateTime a b n+45*((a*b)^n)+145) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := inner)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
          | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
              (fun col => lowRunChannelRoot right raw (channel col)) degree r c
          | _, _ => 0) ∧
        ∀ z, Outside padded ((a*b)^n) z → Outside table ((a*b)^n) z →
          Outside dst ((a*b)^n) z → out z = μ z) := by
  have hPower : (a*b)^n = a^n*b^n := mul_pow a b n
  have hPadFit : padded+a^n*b^n ≤ lim.space := hPower ▸ hSrc
  have hPadSep : Apart compact (inner*cols) padded (a^n*b^n) := hPower ▸ hCompactSep
  have hRows : a^n ≤ (a*b)^n := by rw [hPower]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hColumns : b^n ≤ (a*b)^n := by rw [hPower]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hWordsA : ((a^n : ℕ) : ℤ) ≤ lim.word := by omega
  have hWordsB : ((b^n : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowGroupedStoredPad_meets (d := d+1) (μ := μ)
    hPad hPadRow hCopy hFill (by omega) hSpace hCompact hPadFit hCols hInner hWordsA hWordsB hPadSep
  apply Meets.of_body he
  unfold selectorLowGroupedStoredPadPackBody
  light_call hRun with ret mem hPost
  obtain ⟨hPadLoad,hFrame⟩ := hPost
  have hPadLoad' (i : Fin (a^n)) (j : Fin (b^n)) :
      mem (padded+(i.val*b^n+j.val)) =
        match selectorLowPrefixLive (live := inner) i, selectorLowPrefixLive (live := cols) j with
        | some r, some c => (selectorLowGroupedStoredJob inside cap group (coordinate r) compact
          (degree c) (channel c)).value right raw
        | _, _ => 0 := by
    rw [← Nat.add_assoc,hPadLoad i.val i.isLt j.val j.isLt]
    by_cases hi : i.val < inner <;> by_cases hj : j.val < cols
    · have h := hLoaded ⟨i.val,hi⟩ ⟨j.val,hj⟩
      unfold selectorLowPrefixLive
      rw [dif_pos hi,dif_pos hj,if_pos ⟨hi,hj⟩]
      simpa only [Nat.add_assoc,selectorLowGroupedStoredJob_value] using h
    · simp [selectorLowPrefixLive,hi,hj]
    · simp [selectorLowPrefixLive,hi,hj]
    · simp [selectorLowPrefixLive,hi,hj]
  have hWord' (j : ℕ) (hj : j < (a*b)^n) : |mem (padded+j)| ≤ lim.word := by
    let p := (finProdFinEquiv : Fin (a^n) × Fin (b^n) ≃ Fin (a^n*b^n)).symm ⟨j,hPower ▸ hj⟩
    have hRank : p.1.val*b^n+p.2.val = j := by
      have heq := congrArg Fin.val ((finProdFinEquiv : Fin (a^n) × Fin (b^n) ≃
        Fin (a^n*b^n)).apply_symm_apply ⟨j,hPower ▸ hj⟩)
      change p.2.val+b^n*p.1.val = j at heq
      simpa only [Nat.mul_comm (b^n) p.1.val,Nat.add_comm p.2.val] using heq
    rw [← hRank,← Nat.add_assoc,hPadLoad p.1.val p.1.isLt p.2.val p.2.isLt]
    by_cases h : p.1.val < inner ∧ p.2.val < cols
    · rw [if_pos h,Nat.add_assoc]
      have hProd := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt h.1)
      rw [Nat.succ_mul] at hProd
      exact hWord _ (by omega)
    · simp only [if_neg h,abs_zero]
      omega
  have hPackRun := selectorLowGroupedStoredTile_meets (d := d+1) (μ := mem)
    inside cap group coordinate (selectorLowPrefixLive (live := inner)) (selectorLowPrefixLive (live := cols))
    compact degree channel right raw hPack hGenerate hStage hRow hMapCopy hPackTile
    ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc hWord' hPadLoad' hSpace (by omega)
  refine Ends.callTo hPackRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hKeep⟩
  exact ⟨hPacked,fun z hz hs ht => (hKeep z hs ht).trans (hFrame z (by simpa only [hPower] using hz))⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedPredicate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Evaluate the exact subset indicator from the active and rare lanes,
whose words are each zero or one. -/
def selectorLowGroupedPredicateBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 2) (
    .set 3 (v 3 *' (k 1 -' M (v 1 +' v 4) *' (k 1 -' M (v 0 +' v 4))))) ;;
  .set 0 (v 3)

def selectorLowGroupedPredicateTime (dim : ℕ) : ℕ := 60*dim+30

def selectorLowGroupedIndicator (active rare : ℕ → Bool) (dim : ℕ) : ℤ :=
  if ∀ i < dim, rare i = true → active i = true then 1 else 0

set_option linter.unusedSimpArgs false in
theorem selectorLowGroupedIndicator_step (active rare : ℕ → Bool) (j : ℕ) :
    selectorLowGroupedIndicator active rare (j+1) =
      selectorLowGroupedIndicator active rare j *
        (1-(if rare j then (1 : ℤ) else 0)*(1-(if active j then 1 else 0))) := by
  have he : (∀ i < j+1, rare i = true → active i = true) ↔
      (∀ i < j, rare i = true → active i = true) ∧ (rare j = true → active j = true) := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega),h j (by omega)⟩
    · intro h i hi hr
      obtain rfl | hl : i = j ∨ i < j := by omega
      · exact h.2 hr
      · exact h.1 i hl hr
  unfold selectorLowGroupedIndicator
  simp only [he]
  by_cases h : ∀ i < j, rare i = true → active i = true <;>
    cases ha : active j <;> cases hr : rare j <;> simp [h,ha,hr]

theorem selectorLowGroupedIndicator_bounds (active rare : ℕ → Bool) (j : ℕ) :
    0 ≤ selectorLowGroupedIndicator active rare j ∧ selectorLowGroupedIndicator active rare j ≤ 1 := by
  unfold selectorLowGroupedIndicator
  split <;> omega

theorem selectorLowGroupedPredicate_meets {lim : Limits} {P : Program}
    {d entry actPtr rarePtr dim : ℕ} {μ : ℕ → ℤ}
    (active rare : ℕ → Bool) (he : P[entry]? = some selectorLowGroupedPredicateBody)
    (hActive : ∀ j < dim, μ (actPtr+j) = if active j then 1 else 0)
    (hRare : ∀ j < dim, μ (rarePtr+j) = if rare j then 1 else 0)
    (hActPtr : actPtr+dim ≤ lim.space) (hRarePtr : rarePtr+dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [actPtr,rarePtr,dim] μ (selectorLowGroupedPredicateTime dim)
      (fun ret out => ret = selectorLowGroupedIndicator active rare dim ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorLowGroupedPredicateBody selectorLowGroupedPredicateTime
  light_set (1 : ℤ)
  let c := selectorLowGroupedIndicator active rare
  let state (j : ℕ) := State.mk (frame [actPtr,rarePtr,dim,c j,j]) μ
  refine Ends.next (60*dim+10) (Ends.for (fun j σ => σ = state j) dim 50
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · have h0 : c 0 = 1 := by simp [c,selectorLowGroupedIndicator]
    change (⟨Function.update (frame [↑actPtr,↑rarePtr,↑dim,1]) 4 0, μ⟩ : State) = state 0
    congr 1
    funext i
    have hframe := frame_append_zeros [↑actPtr,↑rarePtr,↑dim,1] 1
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      simp [frame]
    · simpa [state,hi,h0] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have ha : μ ((actPtr : ℤ)+(j : ℤ)).toNat = if active j then 1 else 0 := by
      rw [show ((actPtr : ℤ)+(j : ℤ)).toNat = actPtr+j by omega,hActive j hj]
    have hr : μ ((rarePtr : ℤ)+(j : ℤ)).toNat = if rare j then 1 else 0 := by
      rw [show ((rarePtr : ℤ)+(j : ℤ)).toNat = rarePtr+j by omega,hRare j hj]
    have hc := selectorLowGroupedIndicator_bounds active rare j
    have hn := selectorLowGroupedIndicator_bounds active rare (j+1)
    have hs := selectorLowGroupedIndicator_step active rare j
    refine Ends.setTo (c (j+1)) ?_ ?_ (by light_time)
    · simp [state,setLocal,update_frame_setLocal,Nat.cast_add]
    · cases ha' : active j <;> cases hr' : rare j <;> simp [ha',hr'] at ha hr hs <;>
        light_side [state,c,ha,hr,hs,hc,hn]
  · rintro _ _ rfl
    have hc := selectorLowGroupedIndicator_bounds active rare dim
    exact Ends.setTo (c dim) ⟨rfl,rfl⟩ (by light_side [state,c]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

theorem selectorLowGroupedIndicator_coordinate
    {I : Type*} [Fintype I] [DecidableEq I] {dim cap : ℕ}
    (index : Fin dim ≃ I) (active : Finset I) (rare : LowWindowCoordinate I cap) :
    selectorLowGroupedIndicator
      (fun i => if hi : i < dim then decide (index ⟨i,hi⟩ ∈ active) else false)
      (fun i => if hi : i < dim then decide (index ⟨i,hi⟩ ∈ rare.val) else false) dim =
      (lowWindowSelectorRow cap active rare : ℤ) := by
  unfold selectorLowGroupedIndicator lowWindowSelectorRow
  congr 1
  apply propext
  constructor
  · intro h i hi
    let a := index.symm i
    have he : index a = i := index.apply_symm_apply i
    simpa [a.isLt,he] using h a.val a.isLt (by simpa [a.isLt,he] using hi)
  · intro h i hi hr
    exact decide_eq_true (h (by simpa [hi] using hr)) |> fun e => by simpa [hi] using e

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedSelectorRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The selector column job takes a shared active lane and uses the
column index to locate the corresponding rare lane. -/
def selectorLowGroupedSelectorCellBody (pTest : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .call pTest [M (v 0),M (v 0 +' k 1) +' v 1 *' v 3,v 3] 4 ;;
  .store (v 2) (v 4)

theorem selectorLowGroupedSelectorCell_meets {lim : Limits} {P : Program}
    {d entry pTest ctx j dst activeBase rareBase dim : ℕ} {μ : ℕ → ℤ}
    (active rare : ℕ → Bool)
    (he : P[entry]? = some (selectorLowGroupedSelectorCellBody pTest))
    (hTest : P[pTest]? = some selectorLowGroupedPredicateBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word) (hCtx : ctx+3 ≤ lim.space)
    (hDst : dst < lim.space)
    (hActive : activeBase+dim ≤ lim.space) (hRare : rareBase+j*dim+dim ≤ lim.space)
    (hHeader : μ ctx = (activeBase : ℤ) ∧ μ (ctx+1) = (rareBase : ℤ) ∧ μ (ctx+2) = (dim : ℤ))
    (hAct : ∀ i < dim, μ (activeBase+i) = if active i then 1 else 0)
    (hRar : ∀ i < dim, μ (rareBase+j*dim+i) = if rare i then 1 else 0) :
    Meets lim P entry d [ctx,j,dst] μ (selectorLowGroupedPredicateTime dim+60)
      (fun _ out => out dst = selectorLowGroupedIndicator active rare dim ∧
        SameOutside μ out dst 1) := by
  have h1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have h2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hmul : ((j*dim : ℕ) : ℤ) ≤ lim.word := by omega
  obtain ⟨hActBase,hRareBase,hDim⟩ := hHeader
  have hCall := selectorLowGroupedPredicate_meets (d := d+1) active rare hTest hAct hRar
    hActive hRare hSpace (by omega)
  have hBounds := selectorLowGroupedIndicator_bounds active rare dim
  apply Meets.of_body he
  unfold selectorLowGroupedSelectorCellBody
  light_set (dim : ℤ) using h2,hDim
  light_call hCall using h1,hActBase,hRareBase,Nat.cast_add,Nat.cast_mul with ret out hout
  obtain ⟨rfl,rfl⟩ := hout
  light_store dst (selectorLowGroupedIndicator active rare dim)
  exact ⟨Function.update_self ..,SameOn.refl.write (by unfold Outside; omega) _⟩

/-- Materialize a row of the common selector. The active lane is shared
across the columns, and each inner coordinate supplies its rare lane. -/
theorem selectorLowGroupedSelectorRow_meets {lim : Limits} {P : Program}
    {d entry pCell pTest ctx dst activeBase rareBase dim cols : ℕ} {μ : ℕ → ℤ}
    (active : ℕ → Bool) (rare : ℕ → ℕ → Bool)
    (he : P[entry]? = some (walshDenseSweepBody pCell))
    (hCell : P[pCell]? = some (selectorLowGroupedSelectorCellBody pTest))
    (hTest : P[pTest]? = some selectorLowGroupedPredicateBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word) (hCtx : ctx+3 ≤ lim.space) (hDst : dst+cols ≤ lim.space)
    (hActive : activeBase+dim ≤ lim.space) (hRare : rareBase+cols*dim ≤ lim.space)
    (hCtxApart : Apart ctx 3 dst cols) (hActApart : Apart activeBase dim dst cols)
    (hRareApart : Apart rareBase (cols*dim) dst cols)
    (hHeader : μ ctx = (activeBase : ℤ) ∧ μ (ctx+1) = (rareBase : ℤ) ∧ μ (ctx+2) = (dim : ℤ))
    (hAct : ∀ i < dim, μ (activeBase+i) = if active i then 1 else 0)
    (hRar : ∀ j < cols, ∀ i < dim, μ (rareBase+j*dim+i) = if rare j i then 1 else 0) :
    Meets lim P entry d [cols,dst,1,ctx] μ
      (walshDenseSweepTime cols (selectorLowGroupedPredicateTime dim+60))
      (fun ret out => ret = (cols : ℤ) ∧
        (∀ j < cols, out (dst+j) = selectorLowGroupedIndicator active (rare j) dim) ∧
        ∀ z < lim.space, Outside dst cols z → out z = μ z) := by
  refine (walshDenseSweep_meets (fr := lim.space)
    (fun j _ => selectorLowGroupedIndicator active (rare j) dim) (fun _ => True)
    he (by omega) hSpace le_rfl (by simpa using hDst) (by decide) (by omega)
    (by simp) ?_).mono le_rfl ?_
  · intro j hj mem hFrame
    simp only [Nat.mul_one] at hFrame ⊢
    have hReadCtx (t : ℕ) (ht : t < 3) : mem (ctx+t) = μ (ctx+t) :=
      hFrame _ (by omega) (by unfold Outside Apart at *; omega) trivial
    have hArgs : mem ctx = (activeBase : ℤ) ∧ mem (ctx+1) = (rareBase : ℤ) ∧
        mem (ctx+2) = (dim : ℤ) := by
      exact ⟨(by simpa using (hReadCtx 0 (by decide)).trans hHeader.1),
        (hReadCtx 1 (by decide)).trans hHeader.2.1,(hReadCtx 2 (by decide)).trans hHeader.2.2⟩
    have hR := Nat.mul_le_mul_right dim (show j+1 ≤ cols by omega)
    rw [Nat.add_mul,Nat.one_mul] at hR
    refine (selectorLowGroupedSelectorCell_meets active (rare j) hCell hTest
      (by omega) hSpace hTwo hCtx (by omega) hActive (by omega) hArgs ?_ ?_).mono le_rfl ?_
    · intro i hi
      rw [hFrame _ (by omega) (by unfold Outside Apart at *; omega) trivial]
      exact hAct i hi
    · intro i hi
      rw [hFrame _ (by omega) (by unfold Outside Apart at *; omega) trivial]
      exact hRar j hj i hi
    · intro _ out hOut
      refine ⟨?_,fun z _ hOuts _ => hOut.2 z hOuts⟩
      intro f hf
      have : f = 0 := by omega
      simpa [this] using hOut.1
  · intro _ out h
    refine ⟨h.1,?_,?_⟩
    · intro j hj
      simpa using h.2.1 j hj 0 (by decide)
    · intro z hz ho
      exact h.2.2 z hz (by simpa using ho) trivial

/-- Authenticate a generated row against the same finite selector matrix
used by the shared grouped multiplication theorem. -/
theorem selectorLowGroupedSelectorRow_entry
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {rows dim cols : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside]
    (cap : ℕ) (index : Fin dim ≃ {u // inside u})
    (coordinate : Fin cols ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → N ⊕ O → Bool × Bool) (row : Fin rows)
    (active : ℕ → Bool) (rare : ℕ → ℕ → Bool)
    (hActive : ∀ i : Fin dim, active i.val = lowWindowMixedActive (labels row) (index i).val)
    (hRare : ∀ (j : Fin cols) (i : Fin dim), rare j.val i.val = decide (index i ∈ (coordinate j).val))
    (j : Fin cols) :
    selectorLowGroupedIndicator active (rare j.val) dim =
      selectorLowGroupedDegreeSelector inside cap coordinate labels row j := by
  let activeSet := Finset.univ.filter fun i : {u // inside u} =>
    lowWindowMixedActive (labels row) i.val = true
  change _ = (lowWindowSelectorRow cap activeSet (coordinate j) : ℤ)
  rw [← selectorLowGroupedIndicator_coordinate index activeSet (coordinate j)]
  unfold selectorLowGroupedIndicator
  congr 1
  apply propext
  have ha (i : ℕ) (hi : i < dim) :
      (if h : i < dim then decide (index ⟨i,h⟩ ∈ activeSet) else false) = active i := by
    simp [hi,activeSet,hActive ⟨i,hi⟩]
  have hr (i : ℕ) (hi : i < dim) :
      (if h : i < dim then decide (index ⟨i,h⟩ ∈ (coordinate j).val) else false) = rare j.val i := by
    simp [hi,hRare j ⟨i,hi⟩]
  constructor <;> intro h i hi <;> simpa only [ha i hi,hr i hi] using h i hi

end APSPResearch

end

/-! ### merged from `SelectorLowMaskedAnchorLane` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Produce a binary lane for the ordinary label outside the window.
The inside mask suppresses the otherwise unused ordinary bit. -/
def selectorLowMaskedAnchorLaneBody : Stmt :=
  .for 4 (v 2)
    (.set 3 (k 2 *' v 3 +' M (v 0 +' v 4) *' (k 1 -' M (v 1 +' v 4)))) ;;
  .set 0 (v 3)

def selectorLowMaskedAnchorLaneTime (dim : ℕ) : ℕ := 45*dim+20

theorem selectorLowMaskedAnchorLane_meets {lim : Limits} {P : Program}
    {d entry labels window dim : ℕ} {μ : ℕ → ℤ}
    (label inside : ℕ → Bool)
    (he : P[entry]? = some selectorLowMaskedAnchorLaneBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hLabels : labels+dim ≤ lim.space) (hWindow : window+dim ≤ lim.space)
    (hFit : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim, μ (labels+i) = selectorLowCoordinateBit (label i) ∧
      μ (window+i) = selectorLowCoordinateBit (inside i)) :
    Meets lim P entry d [labels,window,dim] μ (selectorLowMaskedAnchorLaneTime dim)
      (fun ret out => ret = ((selectorLowPackedCoordinateLane
        (fun i => label i && !inside i) dim : ℕ) : ℤ) ∧ out = μ) := by
  let key (i : ℕ) := selectorLowPackedCoordinateLane (fun j => label j && !inside j) i
  let args (i : ℕ) : List ℤ := [labels,window,dim,key i,i]
  let Inv (i : ℕ) (σ : State) := σ = ⟨frame (args i),μ⟩
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  have hKey (i : ℕ) (hi : i ≤ dim) : (key i : ℤ) ≤ lim.word := by
    have hl := (selectorLowPackedCoordinateLane_lt (fun j => label j && !inside j) i).le
    exact (Nat.cast_le.mpr (hl.trans (Nat.pow_le_pow_right (by decide) hi))).trans hFit
  have hBool (b : Bool) : 0 ≤ selectorLowCoordinateBit b ∧ selectorLowCoordinateBit b ≤ 1 := by
    cases b <;> decide
  apply Meets.of_body he
  unfold selectorLowMaskedAnchorLaneBody selectorLowMaskedAnchorLaneTime
  refine Ends.pieceThen (T₁ := 45*dim+10)
    (Ends.for (Q := Inv dim) Inv dim 35 ?_ ?_ ?_ ?_ hDim ?_) ?_ ?_
  · change _ = _
    rw [show args 0 = ([labels,window,dim] : List ℤ) ++ [0,0] by rfl,update_frame_setLocal]
    rfl
  · intro i σ hi _ hInv
    change σ = _ at hInv
    subst σ
    have hlAddr : ((labels : ℤ)+(i : ℤ)).toNat = labels+i := by omega
    have hwAddr : ((window : ℤ)+(i : ℤ)).toNat = window+i := by omega
    obtain ⟨hL,hW⟩ := hRead i hi
    have hLBit := hBool (label i)
    have hWBit := hBool (inside i)
    have hNext := hKey (i+1) (by omega)
    have hCurrent := hKey i hi.le
    have hStep : (key (i+1) : ℤ) = 2*(key i : ℤ)+
        selectorLowCoordinateBit (label i)*(1-selectorLowCoordinateBit (inside i)) := by
      dsimp only [key]
      rw [selectorLowPackedCoordinateLane,selectorKeyRank]
      change (((key i*2+(if label i && !inside i then 1 else 0) : ℕ)) : ℤ) = _
      rw [Nat.cast_add,Nat.cast_mul]
      cases label i <;> cases inside i <;> simp [key,selectorLowCoordinateBit,mul_comm]
    have hProduct : 0 ≤ selectorLowCoordinateBit (label i)*(1-selectorLowCoordinateBit (inside i)) :=
      mul_nonneg hLBit.1 (by omega)
    have hProductLe : selectorLowCoordinateBit (label i)*(1-selectorLowCoordinateBit (inside i)) ≤ 1 := by
      nlinarith
    have hSum : 2*(key i : ℤ)+
        selectorLowCoordinateBit (label i)*(1-selectorLowCoordinateBit (inside i)) ≤ lim.word := by
      rwa [← hStep]
    refine Ends.setTo (key (i+1) : ℤ) ?_
      (by light_side [args,hlAddr,hwAddr,hL,hW,hStep]) (by light_time)
    refine ⟨rfl,?_⟩
    simp [Inv,args,update_frame_setLocal,setLocal]
  · intro σ _ h
    exact h
  · intro i σ _ _ h
    change σ = _ at h
    subst σ
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    change σ = _ at h
    subst σ
    have hFinal := hKey dim le_rfl
    exact Ends.setTo (key dim : ℤ) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

/-- The two masked lanes are exactly the opposite bit on normal sites
and the normal bit on opposite sites, respectively. The unmasked lane
on each side remains the original label. -/
theorem selectorLowGroupAnchor_project {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (labels : Fin k ⊕ Fin k → Bool × Bool) (i : Fin k) :
    lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside labels) (.inl i) =
      ((labels (.inl i)).1,(labels (.inl i)).2 && !decide (inside (.inl i))) ∧
    lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside labels) (.inr i) =
      ((labels (.inr i)).1 && !decide (inside (.inr i)),(labels (.inr i)).2) := by
  constructor
  · by_cases hi : inside (.inl i) <;>
      simp [lowWindowMixedGroupAnchor,lowWindowMixedGroupKey,lowWindowSplit,lowWindowMixedPair,hi]
  · by_cases hi : inside (.inr i) <;>
      simp [lowWindowMixedGroupAnchor,lowWindowMixedGroupKey,lowWindowSplit,lowWindowMixedPair,hi]

end APSPResearch

end

-- ported by pkg/scripts/port.py

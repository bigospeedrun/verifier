import Submission.M32
import Submission.M33
import Submission.M37
import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M45
import Submission.M68
import Submission.M69

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorLowCoordinateFlagsSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert a group's serialized anchor and slot into the mixed-radix sparse
coordinate records. ABI `[src,flags,dst,k,scale]`. -/
def selectorLowCoordinateFlagsScheduleBody (pFlags pSchedule : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,k 2 *' v 3] 5 ;;
  .call pSchedule [v 1,v 2,v 3,v 3,v 4] 0

def selectorLowCoordinateFlagsScheduleTime (k : ℕ) : ℕ :=
  selectorLowCoordinateFlagsTime (k+k)+selectorLowCoordinateScheduleTime k k+40

theorem selectorLowCoordinateFlagsSchedule_meets {lim : Limits} {P : Program}
    {d entry pFlags pLocal pSchedule pOpposite pNormal pRow src flags dst k scale : ℕ}
    {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowCoordinateFlagsScheduleBody pFlags pSchedule))
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hSchedule : P[pSchedule]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+2 < lim.depth)
    (hSrc : src+4*(k+k) ≤ lim.space) (hFlagsSpace : flags+4*(k+k) ≤ lim.space)
    (hDst : dst+5*(k+k) ≤ lim.space)
    (hSepSrc : Apart src (4*(k+k)) flags (4*(k+k)))
    (hSepDst : Apart flags (4*(k+k)) dst (5*(k+k)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : (((4^k*3^k)*scale : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i)))) :
    Meets lim P entry d [src,flags,dst,k,scale] μ (selectorLowCoordinateFlagsScheduleTime k)
      (fun _ out => (∀ i : Fin (k+k), ∀ j < 5,
        let coord := (finSumFinEquiv.symm i : Fin k ⊕ Fin k)
        let row := selectorLowOuterRow inside cap group slot coord
        out (dst+5*i.val+j) = selectorLowSupportRowField row.1 row.2.1 row.2.2
          (selectorLowOuterWordPlace coord*scale) j) ∧
        ∀ z, Outside flags (4*(k+k)) z → Outside dst (5*(k+k)) z → out z = μ z) := by
  have hScaleWord : (scale : ℤ) ≤ lim.word := by
    apply le_trans _ hBound
    exact_mod_cast (show scale ≤ 4^k*3^k*scale by
      have h4 : 1 ≤ (4^k : ℕ) := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ (3^k : ℕ) := Nat.one_le_pow _ _ (by decide)
      have h43 : 1 ≤ (4^k*3^k : ℕ) := by
        simpa using Nat.mul_le_mul h4 h3
      simpa using Nat.mul_le_mul_right scale h43)
  have hDim : (2 : ℤ)*(k : ℤ) ≤ lim.word := by omega
  have hEq : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowCoordinateFlagsScheduleBody selectorLowCoordinateFlagsScheduleTime
  refine Ends.callToThen (selectorLowCoordinateWindowFlags_meets (d := d+1) inside cap group slot
    hFlags hLocal (by omega) hSrc hFlagsSpace hSepSrc hSpace (by omega) hData) ?_
    (by light_side [hEq]) (by omega) (by light_time)
  intro _ mid hMid
  refine Ends.callTo (selectorLowCoordinateWindow_meets (d := d+1) inside cap group slot
    hSchedule hOpposite hNormal hRow (by omega) hFlagsSpace hDst hSepDst hSpace hSmall hBound hMid.1) ?_
    (by light_side) (by omega) (by light_time)
  intro _ out hOut
  exact ⟨hOut.1,fun z hf hd => (hOut.2 z hd).trans (hMid.2 z hf)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowScheduleWordBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Appending the first supported digit at each remaining coordinate
retains the prefix index and can only increase its physical offset. -/
theorem selectorLowProductIndices_prefix_le {dim n j : ℕ}
    (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ) (seed : ℕ)
    (hPositive : ∀ i < dim, 0 < choices i) (hn : n ≤ dim)
    (hj : j < selectorLowProductCount choices n) :
    selectorLowProductIndices choices delta seed n j ≤
      selectorLowProductIndices choices delta seed dim j := by
  have hExtend (m : ℕ) (hnm : n ≤ m) (hm : m ≤ dim) :
      selectorLowProductIndices choices delta seed n j ≤
        selectorLowProductIndices choices delta seed m j := by
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hnm ih =>
      have hlt : m < dim := hm
      have hj' := hj.trans_le (selectorLowProductCount_monoOn choices hPositive hnm hlt.le)
      have hStep := (selectorLowProductArrays_step choices delta (fun _ _ => 0)
        seed 0 (hPositive m hlt) hj').1
      simp only [Nat.zero_mul,Nat.zero_add] at hStep
      rw [hStep]
      exact (ih hlt.le).trans (Nat.le_add_right ..)
  exact hExtend dim hn le_rfl

/-- A product of local sign factors cannot increase the weight seed's magnitude. -/
theorem selectorLowProductWeights_abs_le {dim n j : ℕ}
    (choices : ℕ → ℕ) (factor : ℕ → ℕ → ℤ) (scale : ℤ)
    (hFactor : ∀ i < dim, ∀ a < choices i, |factor i a| ≤ 1)
    (hn : n ≤ dim) (hj : j < selectorLowProductCount choices n) :
    |selectorLowProductWeights choices factor scale n j| ≤ |scale| := by
  rw [selectorLowProductWeights,dif_pos hj,abs_mul,Finset.abs_prod]
  have hProd : (∏ i : Fin n, |factor i.val (selectorLowProductWord choices n ⟨j,hj⟩ i).val|) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin n, (1 : ℤ) := by
        apply Finset.prod_le_prod
        · intro i _
          positivity
        · intro i _
          exact hFactor i (i.isLt.trans_le hn) _ (selectorLowProductWord choices n ⟨j,hj⟩ i).isLt
      _ = 1 := by simp
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hProd (abs_nonneg scale)

/-- Bound every schedule multiplication and address update from the
final address ceiling and the magnitude of the initial signed weight. -/
theorem selectorLowProductStep_wordFits {lim : Light.Limits} {dim : ℕ}
    (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ) (factor : ℕ → ℕ → ℤ)
    (seed : ℕ) (scale : ℤ)
    (hPositive : ∀ i < dim, 0 < choices i)
    (hFactor : ∀ i < dim, ∀ a < choices i, |factor i a| ≤ 1)
    (hFinal : ∀ j < selectorLowProductCount choices dim,
      (selectorLowProductIndices choices delta seed dim j : ℤ) ≤ lim.word)
    (hScale : |scale| ≤ lim.word) :
    ∀ i < dim, ∀ a < choices i, ∀ j < selectorLowProductCount choices i,
      (selectorLowProductIndices choices delta seed i j : ℤ)+delta i a ≤ lim.word ∧
      |selectorLowProductWeights choices factor scale i j*factor i a| ≤ lim.word := by
  intro i hi a ha j hj
  let t := a*selectorLowProductCount choices i+j
  have ht : t < selectorLowProductCount choices (i+1) := by
    change t < choices i * selectorLowProductCount choices i
    have hMul := Nat.mul_le_mul_right (selectorLowProductCount choices i) (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at hMul
    dsimp only [t]
    omega
  have hStep := selectorLowProductArrays_step choices delta factor seed scale ha hj
  have hPrefix := selectorLowProductIndices_prefix_le choices delta seed hPositive hi ht
  have hRange := ht.trans_le (selectorLowProductCount_monoOn choices hPositive hi le_rfl)
  constructor
  · rw [← Nat.cast_add, ← hStep.1]
    exact (Int.ofNat_le.mpr hPrefix).trans (hFinal t hRange)
  · rw [← hStep.2]
    exact (selectorLowProductWeights_abs_le choices factor scale hFactor hi ht).trans hScale

/-- The actual canonical schedule satisfies its per-layer word bounds
when the packed block table and initial weight fit. -/
theorem selectorLowCanonicalSteps_wordFits {lim : Light.Limits} {M k stride degree : ℕ}
    (normalRare : Fin M → Bool) (channelFactor : ℤ)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (hDegree : degree < stride)
    (hTable : (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ) ≤ lim.word)
    (hChannel : |channelFactor| ≤ lim.word) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let factor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank normalRare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*channelFactor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices factor scale
    ∀ i < dim, ∀ a < choices i, ∀ j < selectorLowProductCount choices i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word := by
  intro dim words w choices digit delta factor seed scale indices weights
  apply selectorLowProductStep_wordFits choices delta factor seed scale
  · intro i hi
    have hi' : i < k+k := hi
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi'⟩)
    simpa only [choices,w,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      selectorLowLocalRowSupport_pos row.1 row.2.1 row.2.2
  · intro i hi a ha
    have hi' : i < k+k := hi
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi'⟩)
    have hDigit : digit i a < (words i).length := by
      simpa only [digit,dif_pos ha] using
        ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨a,ha⟩).val.isLt
    have hDigit' : digit i a < (selectorLowLocalRowWords row.1 row.2.1 row.2.2).length := by
      simpa only [words,selectorLowOuterScheduleWords,dif_pos hi'] using hDigit
    simpa only [factor,w,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      selectorLowLocalRowWords_abs_le row.1 row.2.1 row.2.2 ⟨digit i a,hDigit'⟩
  · intro j hj
    have hCol := (selectorLowOuterScheduleColumns (stride := stride) (degree := degree)
      normalRare channelFactor order inside cap group slot ⟨j,hj⟩).1
    change (indices dim j : ℤ) ≤ lim.word
    rw [show indices dim j = _ from hCol]
    exact (Int.ofNat_le.mpr
      (selectorLowRootWindowOffset_lt normalRare hDegree (Fin.isLt _)).le).trans hTable
  · have hSign : |∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun i _ => by split <;> decide)
    simpa only [scale,abs_mul,hSign,one_mul] using hChannel

/-- Every job selected by the compact support has outer weight of
magnitude one. The channel factor is applied separately. -/
theorem selectorLowCanonicalOuterWeight_abs {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    ∀ j : Fin (selectorLowProductCount choices (k+k)), |selectorLowRootWindowWeight inside cap group slot
      (selectorLowOuterScheduleJob order inside cap group slot j)| = 1 := by
  intro words choices j
  let supported := selectorLowOuterScheduleSupport order inside cap group slot j
  change |selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside supported.val)| = 1
  rw [selectorLowRootWindowWeight_prod,abs_mul,Finset.abs_prod,Finset.abs_prod]
  have hSign : (∏ i ∈ slot.val, |if group.1 i then (-1 : ℤ) else 1|) = 1 :=
    Finset.prod_eq_one (fun i _ => by split <;> decide)
  rw [hSign,one_mul]
  apply Finset.prod_eq_one
  intro i _
  let row := selectorLowOuterRow inside cap group slot i
  let letter := supported.val i
  have hRow := selectorLowOuterRow_exact inside cap group slot i
  have hDigit : letter.val < (selectorLowLocalRowWords row.1 row.2.1 row.2.2).length := by
    rw [hRow.1]
    exact letter.isLt
  have hAbs := selectorLowLocalRowWords_abs_le row.1 row.2.1 row.2.2 ⟨letter.val,hDigit⟩
  have hFit : |selectorLowOuterLocalFactors inside cap group slot i letter| ≤ 1 := by
    rw [← hRow.2 letter]
    exact hAbs
  have hNonzero := supported.property i
  have h := abs_pos.mpr hNonzero
  exact le_antisymm hFit (by omega)

/-- A bound on the sum of absolute products also bounds the individual
reads when each nonzero weight has the same positive magnitude. -/
theorem selectorLowGatherWords_of_sum {terms : ℕ} {word magnitude : ℤ}
    (weight cell : ℕ → ℤ)
    (hPositive : 1 ≤ magnitude) (hFit : magnitude ≤ word)
    (hWeight : ∀ j < terms, |weight j| = magnitude)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*cell j|) ≤ word) :
    ∀ j < terms, |weight j| ≤ word ∧ |cell j| ≤ word := by
  intro j hj
  refine ⟨(hWeight j hj).trans_le hFit,?_⟩
  have hTerm : |weight j*cell j| ≤ ∑ i ∈ Finset.range terms, |weight i*cell i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (weight i*cell i)) (Finset.mem_range.mpr hj)
  have hCell : |cell j| ≤ |weight j*cell j| := by
    rw [abs_mul,hWeight j hj]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hPositive (abs_nonneg (cell j))
  exact hCell.trans (hTerm.trans hSum)

/-- A uniform channel-cell bound gives a simple sufficient budget for
the gather's absolute-product sum. -/
theorem selectorLowGatherSum_le {terms : ℕ} {magnitude cellBound : ℤ}
    (weight cell : ℕ → ℤ) (hMag : 0 ≤ magnitude)
    (hWeight : ∀ j < terms, |weight j| = magnitude)
    (hCell : ∀ j < terms, |cell j| ≤ cellBound) :
    (∑ j ∈ Finset.range terms, |weight j*cell j|) ≤ (terms : ℤ)*magnitude*cellBound := by
  calc
    _ ≤ ∑ _ ∈ Finset.range terms, magnitude*cellBound := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [abs_mul,hWeight j hj']
      exact mul_le_mul_of_nonneg_left (hCell j hj') hMag
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- The absolute-product budget of a canonical gather is the absolute
sum over supported channel coefficients. It is independent of the
request's compact enumeration order and the physical channel factor. -/
theorem selectorLowCanonicalGatherSum_eq {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (factor : ℤ) (root cell : LowRunOuterLetters k → ℤ)
    (hPacked : ∀ outer, root outer = factor * cell outer) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let terms := selectorLowProductCount choices (k+k)
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let product := fun j => if h : j < terms then
      (selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor) *
        cell ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    (∑ j ∈ Finset.range terms, |product j|) =
      ∑ outer : {word : LowRunOuterLetters k //
        ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0}, |root outer.val| := by
  classical
  intro words choices terms job product
  rw [← Fin.sum_univ_eq_sum_range]
  let e := selectorLowOuterScheduleSupport order inside cap group slot
  calc
    _ = ∑ j : Fin terms, |root (e j).val| := by
      apply Finset.sum_congr rfl
      intro j _
      have hOuter : (lowWindowSplit inside).symm (job j) = (e j).val := by
        change (lowWindowSplit inside).symm (lowWindowSplit inside (e j).val) = _
        exact Equiv.symm_apply_apply _ _
      have hWeight := selectorLowCanonicalOuterWeight_abs order inside cap group slot j
      rw [show product j.val = _ from dif_pos j.isLt, hOuter]
      simp only [abs_mul]
      change |selectorLowRootWindowWeight inside cap group slot (job j)| * |factor| *
        |cell (e j).val| = |root (e j).val|
      rw [hPacked,abs_mul]
      simpa only [job,hWeight,one_mul]
    _ = _ := Equiv.sum_comp e (fun outer => |root outer.val|)

/-- Rewrite the actual RAM cost guard using only the loaded channel-root
coefficients. The rank and weight functions are the canonical gather ABI. -/
theorem selectorLowCanonicalGatherMemorySum_eq {k base : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (factor : ℤ) (root : LowRunOuterLetters k → ℤ)
    (offset : LowRunOuterLetters k → ℕ) (mem : ℕ → ℤ)
    (hPacked : ∀ outer, root outer = factor * mem (base+offset outer)) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let terms := selectorLowProductCount choices (k+k)
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    (∑ j ∈ Finset.range terms, |weight j*mem (base+rank j)|) =
      ∑ outer : {word : LowRunOuterLetters k //
        ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0}, |root outer.val| := by
  classical
  intro words choices terms job rank weight
  refine Eq.trans ?_ (selectorLowCanonicalGatherSum_eq order inside cap group slot factor root
    (fun outer => mem (base+offset outer)) hPacked)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < selectorLowProductCount choices (k+k) := Finset.mem_range.mp hj
  simp only [rank,weight,job,terms,words,choices,dif_pos hj']

/-- A uniform bound on the mathematical root coefficients gives a
word-size charge proportional to the exact support size. -/
theorem selectorLowCanonicalRootSum_le {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (root : LowRunOuterLetters k → ℤ) (bound : ℤ)
    (hBound : ∀ outer, |root outer| ≤ bound) :
    (∑ outer : {word : LowRunOuterLetters k //
      ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0}, |root outer.val|) ≤
    (Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0} : ℤ)*bound := by
  classical
  have hCard := Fintype.card_congr (selectorLowOuterScheduleSupport order inside cap group slot)
  rw [Fintype.card_fin,selectorLowCanonicalCount_eq_support order inside cap group slot] at hCard
  calc
    _ ≤ ∑ _ : {word : LowRunOuterLetters k //
      ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0}, bound :=
      Finset.sum_le_sum (fun outer _ => hBound outer.val)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ, ← hCard]; simp only [nsmul_eq_mul]

/-- The four row encodings expose only the support sizes used by the
read ledger. Normal inside rows always have a singleton support. -/
theorem selectorLowLocalRowSupport_eq (kind : SelectorLowLocalRow) (a b : Bool) :
    let words := selectorLowLocalRowWords kind a b
    selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length =
      match kind with
      | .insideNormal => 1
      | .insideOpposite => if a then 2 else 1
      | .outsideNormal => if b then 1 else 2
      | .outsideOpposite => if a then 3 else 2 := by
  cases kind <;> cases a <;> cases b <;> decide

/-- The exact compact schedule size is a product of two powers, counting
the coordinates where two or three letters survive. -/
theorem selectorLowCanonicalCount_eq_powers {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let two := (Finset.range (k+k)).filter (fun i => choices i = 2)
    let three := (Finset.range (k+k)).filter (fun i => choices i = 3)
    selectorLowProductCount choices (k+k) = 2^two.card*3^three.card := by
  intro words choices two three
  have hChoices (i : ℕ) (hi : i < k+k) : choices i = 1 ∨ choices i = 2 ∨ choices i = 3 := by
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    have h := selectorLowLocalRowSupport_eq row.1 row.2.1 row.2.2
    have hChoice : choices i = (match row.1 with
      | .insideNormal => 1
      | .insideOpposite => if row.2.1 then 2 else 1
      | .outsideNormal => if row.2.2 then 1 else 2
      | .outsideOpposite => if row.2.1 then 3 else 2) := by
      simpa only [choices,words,selectorLowOuterScheduleWords,dif_pos hi] using h
    rw [hChoice]
    rcases row with ⟨kind,a,b⟩
    cases kind <;> cases a <;> cases b <;> decide
  have hSplit : (∏ i ∈ Finset.range (k+k), choices i) =
      ∏ i ∈ Finset.range (k+k), (if choices i = 2 then 2 else 1)*(if choices i = 3 then 3 else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    rcases hChoices i (Finset.mem_range.mp hi) with h | h | h <;> simp [h]
  rw [selectorLowProductCount_eq,hSplit,Finset.prod_mul_distrib,← Finset.prod_filter,← Finset.prod_filter]
  simp [two,three]

end APSPResearch

end

/-! ### merged from `SelectorLowSerializedCountedGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Materialize canonical support fields and evaluate the counted gather.
The serialized job has no term-count argument. -/
def selectorLowSerializedCountedGatherBody (pCoordinate pMain : ℕ) : Stmt :=
  .call pCoordinate [v 0,v 1,v 2,v 3,v 16] 18 ;;
  .call pMain [v 3 +' v 4,v 2,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 17] 0

def selectorLowSerializedCountedGatherTime (k gatherTime : ℕ) : ℕ :=
  selectorLowCoordinateFlagsScheduleTime k+gatherTime+65

/-- Evaluate one outer-window coefficient from the serialized group and slot
records and the already materialized private channel roots. -/
theorem selectorLowCanonicalCountedFlagsPipeline_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather arena capacity descriptors
      base stride pLayer pExtend pMain pRecords pCount pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights src flags pTop pFlags pLocal pCoordinate pFields
      pOpposite pNormal pCoordinateRow : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (hTop : P[pTop]? = some (selectorLowSerializedCountedGatherBody pCoordinate pMain))
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hFlagLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hCoordinate : P[pCoordinate]? = some (selectorLowCoordinateFlagsScheduleBody pFlags pFields))
    (hCoordinateFields : P[pFields]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pCoordinateRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pCoordinateRow false))
    (hCoordinateRow : P[pCoordinateRow]? = some selectorLowCoordinateFieldsBody)
    (hSrc : src+4*(k+k) ≤ lim.space) (hFlagsSpace : flags+4*(k+k) ≤ lim.space)
    (hSepSrc : Apart src (4*(k+k)) flags (4*(k+k)))
    (hSepFields : Apart flags (4*(k+k)) input (5*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hKeepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z)
    (hKeepFields : ∀ z, keep z → Outside input (5*(k+k)) z)
    (hMain : P[pMain]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed entry))
    (hCountBody : P[pCount]? = some selectorLowSupportCountBody)
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+6 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let dim := k+k
    let rankA := arena
    let weightA := arena+capacity
    let rankB := arena+2*capacity
    let weightB := arena+3*capacity
    let supportKeep := fun z => keep z ∨ ¬ Outside input (5*dim) z
    let row := fun i => if hi : i < dim then selectorLowOuterRow inside cap group slot
      (order ⟨i,hi⟩) else (.insideNormal,false,false)
    let kind := fun i => (row i).1
    let a := fun i => (row i).2.1
    let b := fun i => (row i).2.2
    let protect := fun z => supportKeep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => localWeights+4*i
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    terms ≤ capacity → arena+4*capacity ≤ lim.space →
    (∀ z, protect z → Outside arena (4*capacity) z) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ outer, keep (base+offset outer)) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ z, supportKeep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, supportKeep z → Outside scratch 4 z) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P pTop d
      [src,flags,input,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        seed,(selectorLowPrivateBuffers weightA weightB dim).1,base,((2^M*stride : ℕ) : ℤ),scale]
      μ (selectorLowSerializedCountedGatherTime k
        (selectorLowCountedSupportGatherTime dim (640*dim+20)
          (scheduleTime+selectorLowWeightedGatherTime terms+35)))
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro order dim rankA weightA rankB weightB supportKeep row kind a b protect deltaPtr factorPtr words rare factor w choices count place
    seed scale terms job offset rank weight
    hCapacity hArena hArenaKeep hPacked hRootKeep hSum
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW
    hProtected hKeepScratch
    scheduleTime
  have hLocalPos (i : ℕ) (hi : i < dim) : 0 < choices i := by
    have hi' : i < k+k := hi
    let r := selectorLowOuterRow inside cap group slot (order ⟨i,hi'⟩)
    simpa only [choices,w,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      selectorLowLocalRowSupport_pos r.1 r.2.1 r.2.2
  obtain ⟨hBuffers,hOutSep,hInSep,hKeepSep⟩ :=
    selectorLowSparseContiguousBuffers choices protect hLocalPos hCapacity hArena hArenaKeep
  obtain ⟨hRank,hWeight⟩ := hBuffers dim le_rfl
  have hOne : 1 ≤ terms :=
    selectorLowProductCount_monoOn choices hLocalPos (Nat.zero_le dim) le_rfl
  have hSeedRank : rankA < lim.space := by dsimp only [rankA]; omega
  have hSeedWeight : weightA < lim.space := by dsimp only [weightA]; omega
  have hSeedSep : rankA ≠ weightA := by dsimp only [rankA,weightA]; omega
  have hSeedProtect (z : ℕ) (hz : protect z) : z ≠ rankA ∧ z ≠ weightA := by
    have h := hArenaKeep z hz
    unfold Outside at h
    dsimp only [rankA,weightA]
    omega
  have hCount (i : ℕ) (hi : i ≤ dim) : (count i : ℤ) ≤ lim.word := by
    have hFit : count i ≤ lim.space :=
      (selectorLowProductCount_monoOn choices hLocalPos hi le_rfl).trans (by omega : terms ≤ lim.space)
    exact (Int.ofNat_le.mpr hFit).trans hSpace
  have hChoiceLen (i : ℕ) (hi : i < dim) : choices i ≤ 4 := by
    have hi' : i < k+k := hi
    let r := selectorLowOuterRow inside cap group slot (order ⟨i,hi'⟩)
    have hLen : (words i).length ≤ 4 := by
      simpa only [words,selectorLowOuterScheduleWords,dif_pos hi'] using
        selectorLowLocalRowWords_length_le r.1 r.2.1 r.2.2
    exact (selectorLowLocalSupportCount_le (w i) (words i).length).trans hLen
  have hChoices (i : ℕ) (hi : i < dim) : (choices i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hChoiceLen i hi)).trans (by omega)
  have hLocal (i : ℕ) (hi : i < dim) :
      deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space := by
    have hc := hChoiceLen i hi
    dsimp only [deltaPtr,factorPtr]
    omega
  have hTable : (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ) ≤ lim.word := by omega
  have hStride (i : ℕ) (hi : i < dim) :
      (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i : ℕ) : ℤ) ≤ lim.word := by
    let coord := order ⟨i,hi⟩
    have hRadix := (selectorLowOuterRow_exact inside cap group slot coord).1
    have hRadixPlace : coord.elim (fun _ => 4) (fun _ => 3)*selectorLowOuterWordPlace coord ≤ 4^k*3^k := by
      cases coord with
      | inl j =>
        change 4*(4^(k-1-j.val)*3^k) ≤ 4^k*3^k
        rw [← Nat.mul_assoc,Nat.mul_comm 4 (4^(k-1-j.val)),← pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      | inr j =>
        change 3*3^(k-1-j.val) ≤ 4^k*3^k
        rw [Nat.mul_comm 3,← pow_succ]
        exact (Nat.pow_le_pow_right (by decide) (show k-1-j.val+1 ≤ k by omega)).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
    have hLocal : (selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i ≤
        (4^k*3^k)*(2^M*stride) := by
      simpa only [kind,a,b,row,place,dif_pos hi,← Nat.mul_assoc,hRadix,coord] using
        Nat.mul_le_mul_right (2^M*stride) hRadixPlace
    exact (Int.ofNat_le.mpr hLocal).trans hTable
  have hCoordScale : ((2^M*stride : ℕ) : ℤ) ≤ lim.word := by
    have hN : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := by
      have h4 : 1 ≤ (4^k : ℕ) := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ (3^k : ℕ) := Nat.one_le_pow _ _ (by decide)
      have h43 : 1 ≤ (4^k*3^k : ℕ) := by simpa using Nat.mul_le_mul h4 h3
      simpa using Nat.mul_le_mul_right (2^M*stride) h43
    have hAddress : (4^k*3^k)*(2^M*stride) ≤ lim.space := by omega
    exact (Nat.cast_le.mpr (hN.trans hAddress)).trans hSpace
  obtain ⟨hFactorFit,_,_,hSeedWord⟩ :=
    selectorLowSharedDerivedSeeds_fit right channel hDegree hCoordScale
  have hFactorPositive : 0 < factor := by dsimp only [factor]; positivity
  have hWeightAbs (j : ℕ) (hj : j < terms) : |weight j| = |factor| := by
    have h := selectorLowCanonicalOuterWeight_abs order inside cap group slot ⟨j,hj⟩
    simp only [weight,dif_pos hj,abs_mul,job,h,one_mul]
  have hWord := selectorLowGatherWords_of_sum weight (fun j => μ (base+rank j))
    (magnitude := |factor|) (by have := abs_pos.mpr hFactorPositive.ne'; omega) hFactorFit hWeightAbs hSum
  have hSign : |∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => by split <;> decide)
  have hScale : |scale| ≤ lim.word := by
    simpa only [scale,abs_mul,hSign,one_mul] using hFactorFit
  have hValues := selectorLowCanonicalSteps_wordFits (degree := degree) rare factor
    order inside cap group slot hDegree hTable hFactorFit
  have hCoord := selectorLowCoordinateFlagsSchedule_meets (d := d+1) (μ := μ)
    inside cap group slot hCoordinate hFlags hFlagLocal hCoordinateFields hOpposite hNormal
    hCoordinateRow (by omega) hSrc hFlagsSpace hInput hSepSrc hSepFields hSpace hSmall
    (by omega : ((4^k*3^k*(2^M*stride) : ℕ) : ℤ) ≤ lim.word) hData
  apply Meets.of_body hTop
  unfold selectorLowSerializedCountedGatherBody selectorLowSerializedCountedGatherTime
  refine Ends.callToThen hCoord ?_ (by light_side) (by omega) (by light_time)
  intro result mid ⟨hAuth,hCoordFrame⟩
  have hFrame (z : ℕ) (hz : keep z) : mid z = μ z :=
    hCoordFrame z (hKeepFlags z hz) (hKeepFields z hz)
  have hFields' (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 5) :
      mid (input+5*i+j) = selectorLowSupportRowField (kind i) (a i) (b i) (place i) j := by
    simpa only [order,kind,a,b,row,place,dif_pos hi] using hAuth ⟨i,hi⟩ j hj
  have hLive (j : ℕ) (hj : j < terms) : keep (base+rank j) := by
    simpa only [rank,dif_pos hj] using
      hRootKeep ((lowWindowSplit inside).symm (job ⟨j,hj⟩))
  have hPacked' (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree = factor * mid (base+offset outer) := by
    rw [hFrame _ (hRootKeep outer)]
    exact hPacked outer
  have hWord' (j : ℕ) (hj : j < terms) :
      |weight j| ≤ lim.word ∧ |mid (base+rank j)| ≤ lim.word := by
    rw [hFrame _ (hLive j hj)]
    exact hWord j hj
  have hSum' : (∑ j ∈ Finset.range terms, |weight j*mid (base+rank j)|) ≤ lim.word := by
    convert hSum using 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hFrame _ (hLive j (Finset.mem_range.mp hj))])
  have hFieldKeep (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 5) :
      supportKeep (input+5*i+j) := Or.inr (by unfold Outside; omega)
  have hRun := selectorLowCanonicalCountedSupportGather_meets (d := d+1) (μ := mid) supportKeep
    right inside cap degree group slot order channel raw pBuild pRow hMain hCountBody hSeedBody hRecordsBody
    hDispatch hRecord hBuild hRow hCompact he hGather hSchedule hLayer hExtend (by omega)
    hSmall hDim hDescriptors hSpace hBase hDegree hRank hWeight hPacked'
    (fun outer => Or.inl (hRootKeep outer)) hWord' hSum' hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW hFields' hFieldKeep hProtected hKeepScratch
    hStride hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect hBuffers hOutSep
    hInSep hKeepSep hLocal hValues
  change Meets lim P pMain (d+1) [dim,input,scratch,ranks,localWeights,descriptors,rankA,weightA,
    rankB,weightB,seed,(selectorLowPrivateBuffers weightA weightB dim).1,base,scale] mid
    (selectorLowCountedSupportGatherTime dim (640*dim+20) (scheduleTime+selectorLowWeightedGatherTime terms+35)) _ at hRun
  refine Ends.callTo hRun ?_ (by light_side [dim]) (by omega) (by light_time)
  intro ret out hOut
  exact ⟨hOut.1,fun z hz => (hOut.2 z (Or.inl hz)).trans (hFrame z hz)⟩

/-- Including the runtime count pass, the serialized entry remains linear
in the number of coordinates times the exact outer support. -/
theorem selectorLowCanonicalCountedFlagsPipelineTime_le {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let count := selectorLowProductCount choices
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    let support := Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0}
    selectorLowSerializedCountedGatherTime k
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime (count dim)+35)) ≤
      dim*(155*support+1130)+55*support+470 := by
  intro dim words choices count scheduleTime support
  have hCount : count dim = support :=
    selectorLowCanonicalCount_eq_support order inside cap group slot
  have hSchedule : scheduleTime+selectorLowWeightedGatherTime (count dim)+35 ≤
      dim*(155*count dim+110)+55*count dim+70 :=
    selectorLowCanonicalGatherTime_le order inside cap group slot
  rw [hCount] at hSchedule ⊢
  unfold selectorLowSerializedCountedGatherTime selectorLowCoordinateFlagsScheduleTime
    selectorLowCoordinateFlagsTime selectorLowCoordinateScheduleTime selectorLowCoordinateAxisTime
    selectorLowCountedSupportGatherTime selectorLowSupportCountTime
  have hDim : k+k = dim := rfl
  rw [← hDim] at hSchedule ⊢
  calc
    _ ≤ 165*(k+k)+20+(190*k+20+(190*k+20)+70)+70+
        (640*(k+k)+20+(25*(k+k)+25)+((k+k)*(155*support+110)+55*support+70)+90)+65 := by omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `SelectorLowSharedDerivedSeedJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The 19 serialized fields for one computed-seed, counted gather job.
The last four fields identify the channel and coefficient degree. -/
def selectorLowSharedDerivedSeedJobArgs
    (src flags fields k scratch ranks localWeights descriptors rankA weightA rankB weightB
      liveWeight base volume channelRank stride degree : ℕ) (channelFactor : ℤ) : List ℤ :=
  [src,flags,fields,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
    liveWeight,base,volume,channelRank,stride,degree,channelFactor]

@[simp] theorem selectorLowSharedDerivedSeedJobArgs_length
    (src flags fields k scratch ranks localWeights descriptors rankA weightA rankB weightB
      liveWeight base volume channelRank stride degree : ℕ) (channelFactor : ℤ) :
    (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
      rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor).length = 19 :=
  rfl

/-- Authenticate the new packed row and run its seed calculation before the
counted gather. Its contract fits the existing shared-root batch callback. -/
theorem selectorLowSharedDerivedSeedPackedGather_meets {lim : Limits} {P : Program}
    {d entry pRank pWeight pGather context row src flags fields k scratch ranks localWeights descriptors
      rankA weightA rankB weightB liveWeight base volume channelRank stride degree
      gatherTime : ℕ} {channelFactor : ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowDerivedSeedGatherBody pRank pWeight pGather))
    (hRank : P[pRank]? = some selectorLowRankSeedBody)
    (hWeight : P[pWeight]? = some selectorLowWeightSeedBody)
    (hDepth : d < lim.depth)
    (hSrc : src+4*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFactor : |channelFactor| ≤ lim.word)
    (hChannelRank : (channelRank : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word)
    (hSeed : ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hRow : Seg μ (context+19*row)
      (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
        rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor)) :
    let seed := channelRank*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1)*channelFactor
    Meets lim P pGather (d+1)
      [src,flags,fields,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        seed,liveWeight,base,volume,scale] μ gatherTime post →
    Meets lim P entry d (selectorLowSharedRootJobArgs μ context row)
      μ (90*(k+k)+gatherTime+100) post := by
  intro seed scale hGather
  exact selectorLowSharedRootPackedGather_meets (by simp) hRow
    (selectorLowDerivedSeedGather_meets inside cap group slot he hRank hWeight hDepth
      hSrc hSpace hSmall hFactor hChannelRank hStride hSeed hData hGather)

/-- A computed-seed coefficient job needs the same 19-field loader and
exactly the same output store as the original serialized gather. -/
theorem selectorLowSharedDerivedSeedJob_meets {lim : Limits} {P : Program}
    {d entry pDerived pRank pWeight pGather context row dst src flags fields k scratch ranks
      localWeights descriptors rankA weightA rankB weightB liveWeight base volume channelRank
      stride degree gatherTime : ℕ}
    {channelFactor value : ℤ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSharedRootJobBody pDerived))
    (hDerived : P[pDerived]? = some (selectorLowDerivedSeedGatherBody pRank pWeight pGather))
    (hRank : P[pRank]? = some selectorLowRankSeedBody)
    (hWeight : P[pWeight]? = some selectorLowWeightSeedBody)
    (hDepth : d+1 < lim.depth)
    (hJobRow : context+19*row+19 ≤ lim.space) (hDst : dst < lim.space)
    (hValue : |value| ≤ lim.word) (hKeep : ¬ keep dst)
    (hSrc : src+4*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (19 : ℤ) ≤ lim.word) (hFactor : |channelFactor| ≤ lim.word)
    (hChannelRank : (channelRank : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word)
    (hSeed : ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hRow : Seg μ (context+19*row)
      (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
        rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor)) :
    let seed := channelRank*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1)*channelFactor
    Meets lim P pGather (d+2)
      [src,flags,fields,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        seed,liveWeight,base,volume,scale] μ gatherTime
      (fun r out => r = value ∧ ∀ z, keep z → out z = μ z) →
    Meets lim P entry d [context,row,dst] μ (selectorLowSharedRootJobTime (90*(k+k)+gatherTime+100))
      (fun _ out => out dst = value ∧ ∀ z, keep z → out z = μ z) := by
  intro seed scale hGather
  exact selectorLowSharedRootJob_meets keep he (by omega) hJobRow hDst hSpace hSmall hValue hKeep
    (selectorLowSharedDerivedSeedPackedGather_meets inside cap group slot hDerived hRank hWeight
      hDepth hSrc hSpace (by omega) hFactor hChannelRank hStride hSeed hData hRow hGather)

/-- Charge the counted gather and both computed seeds against the exact
outer support of the coefficient being evaluated. -/
theorem selectorLowSharedDerivedSeedTime_le {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let count := selectorLowProductCount choices
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    let support := Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0}
    90*dim+selectorLowSerializedCountedGatherTime k
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime (count dim)+35))+100 ≤
      (155*dim+55)*support+(1220*dim+570) := by
  intro order dim words choices count scheduleTime support
  have hGather : selectorLowSerializedCountedGatherTime k
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime (count dim)+35)) ≤
      dim*(155*support+1130)+55*support+470 :=
    selectorLowCanonicalCountedFlagsPipelineTime_le order inside cap group slot
  calc
    _ ≤ 90*dim+(dim*(155*support+1130)+55*support+470)+100 := by omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `SelectorLowSharedCanonicalCounted` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- A shared-root job with authenticated serialized arguments computes its
two seeds and runs the canonical counted gather in the contiguous arena. -/
theorem selectorLowSharedCanonicalCountedJob_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather arena capacity descriptors
      base stride pLayer pExtend pMain pRecords pCount pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights src flags pTop pFlags pLocal pCoordinate pFields
      pOpposite pNormal pCoordinateRow pDerived pRankSeed pWeightSeed context rowRank : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (opposite : Fin M → Fin 3)
    (hOpp : lowRunPrivateOpposite right channel = opposite)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hDerived : P[pDerived]? = some (selectorLowDerivedSeedGatherBody pRankSeed pWeightSeed pTop))
    (hRankSeed : P[pRankSeed]? = some selectorLowRankSeedBody)
    (hWeightSeed : P[pWeightSeed]? = some selectorLowWeightSeedBody)
    (hTop : P[pTop]? = some (selectorLowSerializedCountedGatherBody pCoordinate pMain))
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hFlagLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hCoordinate : P[pCoordinate]? = some (selectorLowCoordinateFlagsScheduleBody pFlags pFields))
    (hCoordinateFields : P[pFields]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pCoordinateRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pCoordinateRow false))
    (hCoordinateRow : P[pCoordinateRow]? = some selectorLowCoordinateFieldsBody)
    (hSrc : src+4*(k+k) ≤ lim.space) (hFlagsSpace : flags+4*(k+k) ≤ lim.space)
    (hSepSrc : Apart src (4*(k+k)) flags (4*(k+k)))
    (hSepFields : Apart flags (4*(k+k)) input (5*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hKeepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z)
    (hKeepFields : ∀ z, keep z → Outside input (5*(k+k)) z)
    (hMain : P[pMain]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed entry))
    (hCountBody : P[pCount]? = some selectorLowSupportCountBody)
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+7 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let dim := k+k
    let rankA := arena
    let weightA := arena+capacity
    let rankB := arena+2*capacity
    let weightB := arena+3*capacity
    let supportKeep := fun z => keep z ∨ ¬ Outside input (5*dim) z
    let protect := fun z => supportKeep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    terms ≤ capacity → arena+4*capacity ≤ lim.space →
    (∀ z, protect z → Outside arena (4*capacity) z) →
    (∀ outer, keep (base+offset outer)) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ z, supportKeep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, supportKeep z → Outside scratch 4 z) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    let gatherTime := selectorLowSerializedCountedGatherTime k
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime terms+35))
    Seg μ (context+19*rowRank)
      (selectorLowSharedDerivedSeedJobArgs src flags input k scratch ranks localWeights descriptors
        rankA weightA rankB weightB (selectorLowPrivateBuffers weightA weightB dim).1 base (2^M*stride)
        (selectorLowPrivateChannelRank rare).val stride degree factor) →
    Meets lim P pDerived d (selectorLowSharedRootJobArgs μ context rowRank)
      μ (90*dim+gatherTime+100)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro order dim rankA weightA rankB weightB supportKeep protect
    words rare factor w choices count terms job offset rank weight
    hCapacity hArena hArenaKeep hRootKeep hSum
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW hProtected hKeepScratch
    scheduleTime gatherTime hRowArgs
  have hDim : ((k+k : ℕ) : ℤ) ≤ lim.word := by omega
  have hCount : 0 < 4^k*3^k := by positivity
  have hWidthNat : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_left _ hCount
  have hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word := by omega
  obtain ⟨hFactor, hChannelRank, hStride, hSeed⟩ := selectorLowSharedDerivedSeeds_fit right channel hDegree hWidth
  have hPacked (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer) :=
    hRoots outer channel hOpp degree hDegree
  have hRun := selectorLowCanonicalCountedFlagsPipeline_meets (d := d+1) (μ := μ) keep right inside
    cap degree group slot channel raw pBuild pRow hTop hFlags hFlagLocal hCoordinate hCoordinateFields
    hOpposite hNormal hCoordinateRow hSrc hFlagsSpace hSepSrc hSepFields hData hKeepFlags hKeepFields
    hMain hCountBody hSeedBody hRecordsBody hDispatch hRecord hBuild hRow hCompact he hGather hSchedule
    hLayer hExtend (by omega) hSmall hDim hDescriptors hSpace hBase hDegree
    hCapacity hArena hArenaKeep hPacked hRootKeep hSum hInput hScratch hR hW hSep
    hSR hSW hSD hDR hDW hProtected hKeepScratch
  exact selectorLowSharedDerivedSeedPackedGather_meets inside cap group slot hDerived hRankSeed hWeightSeed
    (by omega) hSrc hSpace (by omega) hFactor hChannelRank hStride hSeed hData hRowArgs hRun

end APSPResearch

end

/-! ### merged from `SelectorLowSharedCanonicalBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- The common fixed procedure table used by every job of the shared-root
coefficient sweep. Only serialized operands vary from one job to another. -/
structure SelectorLowCanonicalJobCode (P : Program) where
  derived : ℕ
  rankSeed : ℕ
  weightSeed : ℕ
  top : ℕ
  flags : ℕ
  flagLocal : ℕ
  coordinate : ℕ
  fields : ℕ
  opposite : ℕ
  normal : ℕ
  coordinateRow : ℕ
  main : ℕ
  count : ℕ
  seed : ℕ
  records : ℕ
  dispatch : ℕ
  inNormal : ℕ
  inOpposite : ℕ
  outNormal : ℕ
  outOpposite : ℕ
  build : SelectorLowLocalRow → ℕ
  row : SelectorLowLocalRow → ℕ
  compact : ℕ
  sparse : ℕ
  gather : ℕ
  schedule : ℕ
  layer : ℕ
  extend : ℕ
  hDerived : P[derived]? = some (selectorLowDerivedSeedGatherBody rankSeed weightSeed top)
  hRankSeed : P[rankSeed]? = some selectorLowRankSeedBody
  hWeightSeed : P[weightSeed]? = some selectorLowWeightSeedBody
  hTop : P[top]? = some (selectorLowSerializedCountedGatherBody coordinate main)
  hFlags : P[flags]? = some (selectorLowCoordinateFlagsBody flagLocal)
  hFlagLocal : P[flagLocal]? = some selectorLowCoordinateFlagsLocalBody
  hCoordinate : P[coordinate]? = some (selectorLowCoordinateFlagsScheduleBody flags fields)
  hFields : P[fields]? = some (selectorLowCoordinateScaledScheduleBody opposite normal)
  hOpposite : P[opposite]? = some (selectorLowCoordinateAxisBody coordinateRow true)
  hNormal : P[normal]? = some (selectorLowCoordinateAxisBody coordinateRow false)
  hCoordinateRow : P[coordinateRow]? = some selectorLowCoordinateFieldsBody
  hMain : P[main]? = some (selectorLowCountedSupportGatherBody records count seed sparse)
  hCount : P[count]? = some selectorLowSupportCountBody
  hSeed : P[seed]? = some selectorLowScheduleSeedBody
  hRecords : P[records]? = some (selectorLowSupportWindowBody dispatch)
  hDispatch : P[dispatch]? = some (selectorLowSupportDispatchBody inNormal inOpposite outNormal outOpposite)
  hRecord : ∀ t, P[(match t with
    | .insideNormal => inNormal | .insideOpposite => inOpposite
    | .outsideNormal => outNormal | .outsideOpposite => outOpposite)]? =
      some (selectorLowLocalSupportRecordBody (build t))
  hBuild : ∀ t, P[build t]? = some (selectorLowLocalSupportBuildBody (row t) compact)
  hRow : ∀ t, P[row t]? = some (selectorLowLocalRowBody t)
  hCompact : P[compact]? = some selectorLowLocalSupportBody
  hSparse : P[sparse]? = some (selectorLowSparseGatherBody schedule gather)
  hGather : P[gather]? = some selectorLowWeightedGatherBody
  hSchedule : P[schedule]? = some (selectorLowSparseScheduleBody layer)
  hLayer : P[layer]? = some (selectorLowSparseLayerBody extend)
  hExtend : P[extend]? = some selectorLowSparseExtendBody

/-- Per-job mathematical data and the source of its serialized coordinates.
The scratch workspace and procedure table are shared by all requests. -/
structure SelectorLowCanonicalJobSpec (M k : ℕ) where
  src : ℕ
  degree : ℕ
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  group : LowWindowMixedGroup inside
  slot : LowWindowCoordinate {i // inside i} cap
  channel : Finset (LowRunSite M)

instance {M k : ℕ} (q : SelectorLowCanonicalJobSpec M k) : DecidablePred q.inside :=
  q.insideDecidable

namespace SelectorLowCanonicalJobSpec

variable {M k : ℕ} (q : SelectorLowCanonicalJobSpec M k)

def order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm

def choices (i : ℕ) : ℕ :=
  let words := selectorLowOuterScheduleWords order q.inside q.cap q.group q.slot i
  selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length

def terms : ℕ := selectorLowProductCount q.choices (k+k)

def time : ℕ :=
  let dim := k+k
  let scheduleTime := (∑ i ∈ Finset.range dim,
    (q.choices i*(80*selectorLowProductCount q.choices i+75)+110))+10
  let gatherTime := selectorLowSerializedCountedGatherTime k
    (selectorLowCountedSupportGatherTime dim (640*dim+20)
      (scheduleTime+selectorLowWeightedGatherTime q.terms+35))
  90*dim+gatherTime+100

def normalRare (right : Bool) (i : Fin M) : Bool :=
  decide ((if right then Sum.inr i else Sum.inl i) ∈ q.channel)

def channelFactor (right : Bool) : ℤ :=
  (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
    (fun i => (if right then Sum.inl i else Sum.inr i) ∉ q.channel)).card

noncomputable def outer (i : Fin q.terms) : LowRunOuterLetters k :=
  (lowWindowSplit q.inside).symm (selectorLowOuterScheduleJob order q.inside q.cap q.group q.slot i)

noncomputable def weight (i : Fin q.terms) : ℤ :=
  selectorLowRootWindowWeight q.inside q.cap q.group q.slot
    (selectorLowOuterScheduleJob order q.inside q.cap q.group q.slot i)

noncomputable def value (right : Bool) (raw : AlignedRawHalf M k → ℤ) : ℤ :=
  (lowWindowStoredVector q.cap q.group.1
    (lowWindowForward (fun i => lowWindowMixedBasis i.val)
      (lowWindowRestrictedRaw q.inside
        (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor q.inside q.group) i.val)
        (lowRunChannelRoot right raw q.channel))) q.slot).coeff q.degree

def Offset (right : Bool) (stride : ℕ) (word : LowRunOuterLetters k) : ℕ :=
  selectorLowRootWindowOffset stride (selectorLowOuterWordRank word).val (q.normalRare right) q.degree

/-- This word bound is expressed entirely in terms of the intended
channel-root coefficients, before any sweep has written memory. -/
def SumFits (lim : Limits) (right : Bool) (raw : AlignedRawHalf M k → ℤ) : Prop :=
  (∑ i : Fin q.terms, |q.weight i *
    (lowRunChannelRoot right raw q.channel (q.outer i)).coeff q.degree|) ≤ lim.word

theorem termFromRoot {right : Bool} {raw : AlignedRawHalf M k → ℤ}
    {opposite : Fin M → Fin 3} {base stride : ℕ} {mem : ℕ → ℤ}
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride mem)
    (hOpp : lowRunPrivateOpposite right q.channel = opposite) (hDegree : q.degree < stride)
    (i : Fin q.terms) :
    (q.weight i*q.channelFactor right)*mem (base+q.Offset right stride (q.outer i)) =
      q.weight i*(lowRunChannelRoot right raw q.channel (q.outer i)).coeff q.degree := by
  rw [hRoots (q.outer i) q.channel hOpp q.degree hDegree]
  exact mul_assoc _ _ _

theorem valueFits {lim : Limits} {right : Bool} {raw : AlignedRawHalf M k → ℤ}
    (h : q.SumFits lim right raw) : |q.value right raw| ≤ lim.word := by
  classical
  let f := fun idx : SelectorLowRootWindowIndex q.inside =>
    selectorLowRootWindowWeight q.inside q.cap q.group q.slot idx *
      (lowRunChannelRoot right raw q.channel ((lowWindowSplit q.inside).symm idx)).coeff q.degree
  let job := selectorLowOuterScheduleJob order q.inside q.cap q.group q.slot
  have hCover : (∑ i : Fin q.terms, f (job i)) = ∑ idx, f idx := by
    apply Fintype.sum_of_injective job job.injective
    · intro idx hNone
      have hOmit := selectorLowOuterScheduleJob_omit order q.inside q.cap q.group q.slot idx
        (fun j hj => hNone ⟨j,hj⟩)
      simp [f,hOmit]
    · intro j
      rfl
  unfold value
  rw [selectorLowRootWindow_expand]
  change |∑ idx, f idx| ≤ lim.word
  rw [← hCover]
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

theorem terms_eq_support :
    q.terms = Fintype.card {idx : SelectorLowRootWindowIndex q.inside //
      selectorLowRootWindowWeight q.inside q.cap q.group q.slot idx ≠ 0} :=
  selectorLowCanonicalCount_eq_support order q.inside q.cap q.group q.slot

theorem terms_eq_powers :
    q.terms =
      2^((Finset.range (k+k)).filter (fun i => q.choices i = 2)).card *
      3^((Finset.range (k+k)).filter (fun i => q.choices i = 3)).card :=
  selectorLowCanonicalCount_eq_powers order q.inside q.cap q.group q.slot

theorem time_le :
    q.time ≤ (155*(k+k)+55)*q.terms+(1220*(k+k)+570) := by
  rw [q.terms_eq_support]
  exact selectorLowSharedDerivedSeedTime_le q.inside q.cap q.group q.slot

theorem sumFits_of_rootBound {lim : Limits} {right : Bool} {raw : AlignedRawHalf M k → ℤ}
    {bound : ℤ} (hBound : ∀ outer,
      |(lowRunChannelRoot right raw q.channel outer).coeff q.degree| ≤ bound)
    (hBudget : (q.terms : ℤ)*bound ≤ lim.word) :
    q.SumFits lim right raw := by
  unfold SumFits
  refine le_trans ?_ hBudget
  calc
    _ ≤ ∑ _ : Fin q.terms, bound := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,show |q.weight i| = 1 from
        selectorLowCanonicalOuterWeight_abs order q.inside q.cap q.group q.slot i,one_mul]
      exact hBound (q.outer i)
    _ = _ := by simp

end SelectorLowCanonicalJobSpec

/-- Shared scratch geometry. The protected predicate may include the
root table, the entire result interval, and caller-owned metadata. -/
structure SelectorLowCanonicalJobArena (lim : Limits) (k : ℕ) (keep : ℕ → Prop) where
  arena : ℕ
  capacity : ℕ
  flags : ℕ
  input : ℕ
  scratch : ℕ
  ranks : ℕ
  localWeights : ℕ
  descriptors : ℕ
  flagsFit : flags+4*(k+k) ≤ lim.space
  inputFit : input+5*(k+k) ≤ lim.space
  scratchFit : scratch+4 ≤ lim.space
  ranksFit : ranks+4*(k+k) ≤ lim.space
  weightsFit : localWeights+4*(k+k) ≤ lim.space
  descriptorsFit : descriptors+3*(k+k) ≤ lim.space
  arenaFit : arena+4*capacity ≤ lim.space
  flagsInput : Apart flags (4*(k+k)) input (5*(k+k))
  ranksWeights : Apart ranks (4*(k+k)) localWeights (4*(k+k))
  scratchRanks : Apart scratch 4 ranks (4*(k+k))
  scratchWeights : Apart scratch 4 localWeights (4*(k+k))
  scratchDescriptors : Apart scratch 4 descriptors (3*(k+k))
  descriptorsRanks : Apart descriptors (3*(k+k)) ranks (4*(k+k))
  descriptorsWeights : Apart descriptors (3*(k+k)) localWeights (4*(k+k))
  keepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z
  keepInput : ∀ z, keep z → Outside input (5*(k+k)) z
  keepSupport : ∀ z, keep z ∨ ¬ Outside input (5*(k+k)) z →
    Outside ranks (4*(k+k)) z ∧ Outside localWeights (4*(k+k)) z ∧
      Outside descriptors (3*(k+k)) z
  keepScratch : ∀ z, keep z ∨ ¬ Outside input (5*(k+k)) z → Outside scratch 4 z
  keepArena : ∀ z, (keep z ∨ ¬ Outside input (5*(k+k)) z) ∨
    ¬ Outside ranks (4*(k+k)) z ∨ ¬ Outside localWeights (4*(k+k)) z ∨
    ¬ Outside descriptors (3*(k+k)) z → Outside arena (4*capacity) z

namespace SelectorLowCanonicalJobArena

variable {lim : Limits} {M k : ℕ} {keep : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep)

def args (q : SelectorLowCanonicalJobSpec M k) (right : Bool) (base stride : ℕ) : List ℤ :=
  selectorLowSharedDerivedSeedJobArgs q.src A.flags A.input k A.scratch A.ranks A.localWeights
    A.descriptors A.arena (A.arena+A.capacity) (A.arena+2*A.capacity) (A.arena+3*A.capacity)
    (selectorLowPrivateBuffers (A.arena+A.capacity) (A.arena+3*A.capacity) (k+k)).1
    base (2^M*stride) (selectorLowPrivateChannelRank (q.normalRare right)).val stride q.degree
    (q.channelFactor right)

end SelectorLowCanonicalJobArena

/-- Checked canonical per-job execution in the shared batch ABI. Word
fit of the gather is transferred from the mathematical root coefficients. -/
theorem selectorLowCanonicalJobSpec_meets {lim : Limits} {P : Program}
    {d M k base stride context row : ℕ} {μ : ℕ → ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hOpp : lowRunPrivateOpposite right q.channel = opposite)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+7 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (SelectorLowCanonicalJobSpec.order i))))
    (hRootKeep : ∀ outer, keep (base+q.Offset right stride outer))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity) (hSum : q.SumFits lim right raw)
    (hRow : Seg μ (context+19*row) (A.args q right base stride)) :
    Meets lim P C.derived d (selectorLowSharedRootJobArgs μ context row) μ q.time
      (fun ret out => ret = q.value right raw ∧ ∀ z, keep z → out z = μ z) := by
  let rank (j : ℕ) := if h : j < q.terms then q.Offset right stride (q.outer ⟨j,h⟩) else 0
  let weight (j : ℕ) := if h : j < q.terms then q.weight ⟨j,h⟩*q.channelFactor right else 0
  have hSumMem : (∑ j ∈ Finset.range q.terms, |weight j*μ (base+rank j)|) ≤ lim.word := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hEq (i : Fin q.terms) : weight i.val*μ (base+rank i.val) = q.weight i*
        (lowRunChannelRoot right raw q.channel (q.outer i)).coeff q.degree := by
      simpa only [rank,weight,dif_pos i.isLt] using q.termFromRoot hRoots hOpp hDegree i
    simp only [hEq]
    exact hSum
  exact selectorLowSharedCanonicalCountedJob_meets keep right q.inside q.cap q.degree q.group q.slot
    q.channel raw C.build C.row opposite hOpp hRoots C.hDerived C.hRankSeed C.hWeightSeed C.hTop C.hFlags
    C.hFlagLocal C.hCoordinate C.hFields C.hOpposite C.hNormal C.hCoordinateRow hSrc A.flagsFit
    hSrcFlags A.flagsInput hData A.keepFlags A.keepInput C.hMain C.hCount C.hSeed C.hRecords C.hDispatch
    C.hRecord C.hBuild C.hRow C.hCompact C.hSparse C.hGather C.hSchedule C.hLayer C.hExtend
    hDepth hSmall A.descriptorsFit hSpace hBase hDegree hTerms A.arenaFit A.keepArena hRootKeep
    hSumMem A.inputFit A.scratchFit A.ranksFit A.weightsFit A.ranksWeights A.scratchRanks
    A.scratchWeights A.scratchDescriptors A.descriptorsRanks A.descriptorsWeights A.keepSupport A.keepScratch hRow

/-- Jobs preserve the packed root interval and every coefficient slot.
The batch's outer store writes the current coefficient after the job returns. -/
def selectorLowCanonicalBatchKeep (keep : ℕ → Prop) (base rootSpan dst count : ℕ)
    (z : ℕ) : Prop :=
  keep z ∨ (base ≤ z ∧ z < base+rootSpan) ∨ (dst ≤ z ∧ z < dst+count)

/-- Run the existing producer-once and coefficient batch code with every
gather callback instantiated by the concrete computed-seed counted job. -/
theorem selectorLowSharedCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pBins pJobs pJob context base stride jobs dst count binTime M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pJobs))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hBins : Meets lim P pBins (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ binTime
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count] μ
      (binTime+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  let fuel := fun j => if h : j < count then (request ⟨j,h⟩).time else 0
  let support := fun j => if h : j < count then (request ⟨j,h⟩).terms else 0
  have hFuel (j : ℕ) (hj : j < count) :
      fuel j ≤ (155*(k+k)+55)*support j+(1220*(k+k)+570) := by
    simpa only [fuel,support,dif_pos hj] using (request ⟨j,hj⟩).time_le
  have hCost := selectorLowSharedRootJobsTime_le_of_affine fuel support hFuel
  have hSupport : (∑ j ∈ Finset.range count, support j) = ∑ i : Fin count, (request i).terms := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    exact dif_pos i.isLt
  rw [hSupport] at hCost
  have hTime := Nat.add_le_add_right (Nat.add_le_add_left hCost binTime) 40
  let value := fun j => if h : j < count then (request ⟨j,h⟩).value right raw else 0
  refine (selectorLowSharedRootsBatch_meets right raw opposite value fuel keep he hJobs hJob (by omega)
    hSpace hSmall hJobsFit hDst hRoot hRootDst hKeepDst (fun j hj => ?_) hBins ?_).mono hTime ?_
  · simpa only [value,dif_pos hj] using (request ⟨j,hj⟩).valueFits (hSum ⟨j,hj⟩)
  · intro j hj mid hRoots hKeep
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hDataMid (a : Fin (k+k)) : Seg mid (q.src+4*a.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group
          q.slot (SelectorLowCanonicalJobSpec.order a))) := by
      intro b hb
      have hb' : b < 4 := hb
      have ha := a.isLt
      have h := hKeep _ (hSourceKeep i (4*a.val+b) (by omega))
      rw [← Nat.add_assoc] at h
      exact h.trans (hData i a b hb)
    have hRowMid : Seg mid (jobs+19*j) (A.args q right base stride) := by
      intro b hb
      have hb' : b < 19 := hb
      exact (hKeep _ (hRecordKeep i b hb')).trans (hRow i b hb)
    have hRootKeep (word : LowRunOuterLetters k) :
        selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count
          (base+q.Offset right stride word) := by
      have h := selectorLowRootWindowOffset_lt (q.normalRare right) (hDegree i)
        (selectorLowOuterWordRank word).isLt
      exact Or.inr (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left h base⟩)
    have hJobRun := selectorLowCanonicalJobSpec_meets (d := d+3) C A q right raw opposite
      hRoots (hOpp i) hSpace (by omega) (by omega) hRoot (hSrc i) (hSrcFlags i)
      hDataMid hRootKeep (hDegree i) (hTerms i) (hSum i) hRowMid
    rw [show fuel j = q.time by simp [fuel,i,q,hj]]
    refine hJobRun.mono le_rfl ?_
    intro ret out h
    refine ⟨by simpa only [value,dif_pos hj] using h.1,?_⟩
    intro z hz
    apply h.2
    rcases hz with h | h | ⟨hl,hu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hl,by omega⟩)
  · intro ret out h
    exact ⟨fun i => by simpa only [value,dif_pos i.isLt] using h.1 i.val i.isLt,h.2⟩

/-- Total coefficient cost, including dispatch, for one precomputed
shared root table and an arbitrary list of authenticated requests. -/
theorem selectorLowCanonicalJobBatchTime_le {M k : ℕ}
    (jobs : ℕ → SelectorLowCanonicalJobSpec M k) (count : ℕ) :
    selectorLowSharedRootJobsTime count (fun j => (jobs j).time) ≤
      (155*(k+k)+55)*(∑ j ∈ Finset.range count, (jobs j).terms)+count*(1220*(k+k)+805)+5 :=
  selectorLowSharedRootJobsTime_le_of_affine _ _ (fun j _ => (jobs j).time_le)

end APSPResearch

end

/-! ### merged from `SelectorLowOuterContextRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The context layout read by the outer-block adapter, excluding the
output pointer, which the sweep computes separately. -/
def selectorLowOuterContextWords (rsrc rdst dim stride descriptor src dst powers : ℕ) :
    List ℤ :=
  [rsrc,rdst,dim,stride,descriptor,src,dst,powers,((4^dim : ℕ) : ℤ),
    ((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)]

theorem selectorLowOuterBlockArgs_of_seg
    {μ : ℕ → ℤ} {context j target rsrc rdst dim stride descriptor src dst powers : ℕ}
    (h : Seg μ (context+11*j)
      (selectorLowOuterContextWords rsrc rdst dim stride descriptor src dst powers)) :
    selectorLowOuterBlockArgs μ context j target =
      ([rsrc,rdst,dim,stride,descriptor,src,dst,powers,((4^dim : ℕ) : ℤ),target,
        ((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)] : List ℤ) := by
  have hread (i : ℕ) (hi : i < 11) := h i hi
  dsimp only [selectorLowOuterBlockArgs]
  rw [show μ (context+11*j) = (rsrc : ℤ) by simpa [selectorLowOuterContextWords] using hread 0 (by decide)]
  simp [selectorLowOuterContextWords,hread 1 (by decide),hread 2 (by decide),
    hread 3 (by decide),hread 4 (by decide),hread 5 (by decide),hread 6 (by decide),
    hread 7 (by decide),hread 8 (by decide),hread 9 (by decide),hread 10 (by decide)]

private def contextExprs : List Expr := (List.range 11).map fun i => v (i+1)

def selectorLowOuterContextRowBody : Stmt := selectorArenaEmit (v 0) 0 contextExprs

def selectorLowOuterContextRowTime : ℕ := selectorArenaEmitTime (v 0) contextExprs

theorem selectorLowOuterContextRowTime_eq : selectorLowOuterContextRowTime = 57 := rfl

/-- Emit one context row, using the existing verified arena writer. -/
theorem selectorLowOuterContextRow_meets {lim : Limits} {P : Program}
    {d entry base rsrc rdst dim stride descriptor src dst powers : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowOuterContextRowBody)
    (hDst : base+11 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ w ∈ selectorLowOuterContextWords rsrc rdst dim stride descriptor src dst powers,
      |w| ≤ lim.word) :
    Meets lim P entry d ((base : ℤ)::selectorLowOuterContextWords rsrc rdst dim stride descriptor src dst powers)
      μ selectorLowOuterContextRowTime (fun _ out =>
        Seg out base (selectorLowOuterContextWords rsrc rdst dim stride descriptor src dst powers) ∧
        SameOutside μ out base 11) := by
  let words := selectorLowOuterContextWords rsrc rdst dim stride descriptor src dst powers
  let loc := (base : ℤ)::words
  apply Meets.of_body he
  unfold selectorLowOuterContextRowBody selectorLowOuterContextRowTime
  have hLen : contextExprs.length = words.length := rfl
  refine (selectorArenaEmit_ends loc (v 0) base 0 contextExprs words μ
    hLen (by simpa [contextExprs] using hDst) hSpace
    (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hw := hWords (words.get ⟨i,by omega⟩) (List.get_mem _ _)
    have hi' : i < 11 := hi
    interval_cases i <;> light_side [contextExprs,selectorLowOuterContextWords,loc,words]
  · intro out h
    exact ⟨h.1,h.2⟩

/-- Emit consecutive context rows from consecutive weighted-descriptor
blocks. The caller supplies both the descriptor base and its row stride. -/
def selectorLowOuterContextBody (pRow : ℕ) : Stmt :=
  .for 14 (v 1)
    (.call pRow [v 0 +' k 11 *' v 14,v 2,v 3,v 4,v 5,v 6 +' v 7 *' v 14,
      v 8,v 9,v 10,v 11,v 12,v 13] 15) ;;
  .set 0 (k 0)

theorem selectorLowOuterContext_meets {lim : Limits} {P : Program}
    {d entry pRow base count rsrc rdst dim stride descriptor step src dst powers : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hDepth : d < lim.depth)
    (hDst : base+11*count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (11 : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hWords : ∀ j < count, ∀ w ∈
      selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers,
      |w| ≤ lim.word) :
    Meets lim P entry d [base,count,rsrc,rdst,dim,stride,descriptor,step,src,dst,powers,
      ((4^dim : ℕ) : ℤ),((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)]
      μ (115*count+20) (fun _ out =>
        (∀ j < count, Seg out (base+11*j)
          (selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers)) ∧
        SameOutside μ out base (11*count)) := by
  let words (j : ℕ) :=
    selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < n, Seg mem (base+11*j) (words j)) ∧ SameOutside μ mem base (11*count)
  apply Meets.of_body he
  unfold selectorLowOuterContextBody
  refine Ends.next (115*count+10) (Ends.forScratch [15] inv count 105
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_ (by simp) (by simp)
    hCount ?_) ?_
  · intro j loc mem hj hInv
    have hWord (i : ℕ) (hi : i < 11) : |(words j)[i]| ≤ lim.word :=
      hWords j hj _ (List.getElem_mem hi)
    have hDescriptor := hWord 4 (by decide)
    simp [words,selectorLowOuterContextWords,Nat.cast_add,Nat.cast_mul,abs_le] at hDescriptor
    have hProduct : 0 ≤ (step : ℤ)*(j : ℤ) := by positivity
    have hRun := selectorLowOuterContextRow_meets (d := d+1) (μ := mem)
      (base := base+11*j) hRow (by omega) hSpace (hWords j hj)
    refine Ends.callTo hRun ?_ ?_ hDepth (by rw [selectorLowOuterContextRowTime_eq]; light_time)
    · intro ret out hOut
      refine ⟨?_,?_⟩
      · intro i hi
        by_cases hij : i = j
        · simpa [hij,words] using hOut.1
        · apply (hInv.1 i (by omega)).congr
          intro x hx
          have hx' : x < 11 := hx
          exact hOut.2 _ (by unfold Outside; omega)
      · intro i hi
        exact (hOut.2 i (by unfold Outside at *; omega)).trans (hInv.2 i hi)
    · light_side [selectorLowOuterContextWords,Nat.cast_add,Nat.cast_mul]
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+105+7 ≤ 115 by decide)
    omega
  · omega

/-- Generate the context table and immediately run the outer sweep. A
descriptor block begins at `descriptor+step*j` for outer index `j`. -/
def selectorLowOuterBuildBody (pContext pSweep : ℕ) : Stmt :=
  .call pContext [v 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 15 ;;
  .call pSweep [v 0,v 1,v 2,v 13,k 0] 0

theorem selectorLowOuterBuild_meets {lim : Limits} {P : Program}
    {d entry pContext pSweep pRow context base count rsrc rdst dim stride descriptor step
      src dst powers time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowOuterBuildBody pContext pSweep))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hDepth : d+1 < lim.depth)
    (hContextFit : context+11*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (11 : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hWords : ∀ j < count, ∀ w ∈
      selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers,
      |w| ≤ lim.word)
    (hSweep : ∀ mid,
      (∀ j < count, selectorLowOuterBlockArgs mid context j (base+j*(2^dim*stride)) =
        ([rsrc,rdst,dim,stride,descriptor+step*j,src,dst,powers,((4^dim : ℕ) : ℤ),
          ((base+j*(2^dim*stride) : ℕ) : ℤ),((2^dim*stride : ℕ) : ℤ),
          ((3^dim : ℕ) : ℤ)] : List ℤ)) →
      SameOutside μ mid context (11*count) →
      Meets lim P pSweep (d+1) [context,base,count,((2^dim*stride : ℕ) : ℤ),0] mid time post) :
    Meets lim P entry d [context,base,count,rsrc,rdst,dim,stride,descriptor,step,src,dst,powers,
      ((4^dim : ℕ) : ℤ),((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)]
      μ (115*count+time+80) post := by
  have hWrite := selectorLowOuterContext_meets (d := d+1) (μ := μ)
    hContext hRow hDepth hContextFit hSpace hSmall hCount hWords
  apply Meets.of_body he
  unfold selectorLowOuterBuildBody
  refine Ends.callToThen hWrite ?_ (by light_side) (by omega) (by light_time)
  intro ret mid hMid
  have hArgs := fun j hj => selectorLowOuterBlockArgs_of_seg
    (target := base+j*(2^dim*stride)) (hMid.1 j hj)
  exact Ends.callTo (hSweep mid hArgs hMid.2) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

/-- The outer-bin builder generates its own argument rows before sweeping. -/
theorem selectorLowOuterBuildBins_meets {lim : Limits} {P : Program}
    {entry pContext pRow pSweep pBlock pRouted pRoute pLayer pChannel pInput pFill pScatter d
      context base count rsrc rdst M stride descriptor step src dst powers fr : ℕ}
    {μ : ℕ → ℤ} (fuel : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBuildBody pContext pSweep))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hSweep : P[pSweep]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pRouted))
    (hRouted : P[pRouted]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+4 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word)
    (hEnd : base+count*(2^M*stride) ≤ lim.space)
    (hRows : context+11*count ≤ lim.space)
    (hStride : M < stride)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : ∀ a < count, descriptor+step*a ≤ lim.space)
    (hST : Apart src (4^M) base (count*(2^M*stride)))
    (hDT : Apart dst (4^M) base (count*(2^M*stride)))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
      base (count*(2^M*stride)))
    (hKeepRows : ∀ a < count, ∀ i < 11, keep (context+11*a+i))
    (hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+count*(2^M*stride)) →
      i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
        Outside rsrc (3^M) i ∧ Outside rdst (3^M) i)
    (hKeepOutput : ∀ i, keep i → Outside base (count*(2^M*stride)) i)
    (hContextWords : ∀ a < count, ∀ w ∈
      selectorLowOuterContextWords rsrc rdst M stride (descriptor+step*a) src dst powers,
      |w| ≤ lim.word)
    (hWord : ∀ a < count, ∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word)
    (hAcc : ∀ a < count, ∀ j ≤ 3^M, ∀ i < 2^M*stride,
      Int.natAbs (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z a q else 0) ≤ lim.word)
    (hInput : ∀ a < count, ∀ mid,
      (∀ i, keep i → Outside context (11*count) i → mid i = μ i) →
      Meets lim P pInput (d+5) [descriptor+step*a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d [context,base,count,rsrc,rdst,M,stride,descriptor,step,src,dst,powers,
      ((4^M : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*count+((∑ a ∈ Finset.range count, (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (fuel a) (2^M*stride)+55+155))+5)+80)
      (fun _ out => (∀ a < count, ∀ i < 2^M*stride, out (base+a*(2^M*stride)+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z a q else 0) ∧
        ∀ i, keep i → Outside context (11*count) i → out i = μ i) := by
  refine selectorLowOuterBuild_meets he hContext hRow (by omega) hRows hSpace hEleven hCount
    hContextWords ?_
  intro mid hArgs hOutside
  refine (selectorLowOuterBlocksBins_meets (d := d+1) (fr := fr)
    (fun a => descriptor+step*a) fuel z keep hSweep hBlock hRouted hRoute hLayer hChannel
    hFill hScatter (by omega) hSpace hEleven hCount hWidth hEnd hRows hStride hRSrc hRDst
    hRSep hSrc hDst hPow hDesc hST hDT hRT hKeepRows hFrame hKeepOutput hArgs hWord hAcc
    ?_).mono le_rfl ?_
  · intro a ha after hKeep
    exact hInput a ha after (fun i hi hOut => (hKeep i hi).trans (hOutside i hOut))
  · intro ret out ⟨hBins,hKeep⟩
    exact ⟨hBins,fun i hi hOut => (hKeep i hi).trans (hOutside i hOut)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowSharedRootsProducer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Concrete routed private-bin producer with the shared root postcondition
required by the canonical coefficient batch. -/
theorem selectorLowSharedPackedRoots_meets {lim : Limits} {P : Program}
    {entry pBlock pRouted pRoute pLayer pChannel pInput pFill pScatter d
      context base rsrc rdst M k stride src dst powers fr : ℕ}
    {μ : ℕ → ℤ} (descriptors fuel : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (he : P[entry]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pRouted))
    (hRouted : P[pRouted]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hEnd : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRows : context+11*(4^k*3^k) ≤ lim.space)
    (hStride : M < stride)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : ∀ a < (4^k*3^k), descriptors a ≤ lim.space)
    (hST : Apart src (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hDT : Apart dst (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
      base ((4^k*3^k)*(2^M*stride)))
    (hKeepRows : ∀ a < (4^k*3^k), ∀ i < 11, keep (context+11*a+i))
    (hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+(4^k*3^k)*(2^M*stride)) →
      i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
        Outside rsrc (3^M) i ∧ Outside rdst (3^M) i)
    (hKeepOutput : ∀ i, keep i → Outside base ((4^k*3^k)*(2^M*stride)) i)
    (hArgs : ∀ a < (4^k*3^k),
      selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) =
        ([rsrc,rdst,M,stride,descriptors a,src,dst,powers,((4^M : ℕ) : ℤ),
          ((base+a*(2^M*stride) : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ))
    (hWord : ∀ a < (4^k*3^k), ∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word)
    (hAcc : ∀ a < (4^k*3^k), ∀ j ≤ 3^M, ∀ i < 2^M*stride,
      Int.natAbs (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z a q else 0) ≤ lim.word)
    (hInput : ∀ a < (4^k*3^k), ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pInput (d+4) [descriptors a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ
      ((∑ a ∈ Finset.range (4^k*3^k), (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (fuel a) (2^M*stride)+55+155))+5)
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  have hCountPos : 0 < 4^k*3^k := by positivity
  have hWidthPos : 0 < 2^M*stride := Nat.mul_pos (by positivity) (by omega)
  have hCountNat : 4^k*3^k ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_right _ hWidthPos
  have hWidthNat : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_left _ hCountPos
  have hCount : ((4^k*3^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word := by omega
  exact selectorLowSharedRootsLoaded_ofBins_meets right raw opposite z hStride hz
    (selectorLowOuterBlocksBins_meets descriptors fuel z keep he hBlock hRouted hRoute
      hLayer hChannel hFill hScatter hDepth hSpace hEleven hCount hWidth hEnd hRows hStride
      hRSrc hRDst hRSep hSrc hDst hPow hDesc hST hDT hRT hKeepRows hFrame hKeepOutput hArgs
      hWord hAcc hInput)

/-- One uniform raw bound controls the transformed entries and all
partial scatter accumulators. -/
theorem selectorLowSharedRootWordBounds {lim : Limits} {M k stride B : ℕ}
    (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) (z : ℕ → ℕ → ℤ)
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (hRaw : ∀ word, |raw word| ≤ (B : ℤ))
    (hWordBudget : ((3^M*(3^M*B) : ℕ) : ℤ) ≤ lim.word) :
    (∀ a < 4^k*3^k, ∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word) ∧
    (∀ a < 4^k*3^k, ∀ j ≤ 3^M, ∀ i, Int.natAbs
      (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z a q else 0) ≤ lim.word) := by
  let route := fun q => if h : q < 3^M then
    selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩) else 0
  have hBounds (a : ℕ) (ha : a < 4^k*3^k) :
      (∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word) ∧
      ∀ j ≤ 3^M, ∀ i, Int.natAbs
        (∑ q ∈ Finset.range j, if route q = i then z a q else 0) ≤ lim.word := by
    let rawAt := fun i => if h : i < 4^M then
      raw (lowRunJoinOuter ((selectorLowWordRank 4 M).symm ⟨i,h⟩,opposite)
        (selectorLowSharedOuterWordAt k a)) else 0
    apply selectorLowPrivateChannelWordBounds rawAt (z a) route
    · intro i hi
      simpa only [rawAt,dif_pos hi] using hRaw
        (lowRunJoinOuter ((selectorLowWordRank 4 M).symm ⟨i,hi⟩,opposite)
          (selectorLowSharedOuterWordAt k a))
    · intro j
      rw [hz a ha j]
      congr 1
      funext normal
      simp only [rawAt,dif_pos (selectorLowWordRank 4 M normal).isLt,Fin.eta,
        Equiv.symm_apply_apply]
    · exact hWordBudget
  exact ⟨fun a ha => (hBounds a ha).1,fun a ha => (hBounds a ha).2⟩

/-- A raw-entry bound also controls each mathematical root coefficient.
Retain the actual channel factor rather than charging the full block width. -/
theorem selectorLowSharedRootCoeff_abs_le {M k stride B degree : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) (z : ℕ → ℕ → ℤ)
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (hRaw : ∀ word, |raw word| ≤ (B : ℤ))
    (channel : Finset (LowRunSite M)) (hOpp : lowRunPrivateOpposite right channel = opposite)
    (hStride : M < stride) (hDegree : degree < stride) (outer : LowRunOuterLetters k) :
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    |(lowRunChannelRoot right raw channel outer).coeff degree| ≤
      factor*((3^M*(3^M*B) : ℕ) : ℤ) := by
  intro factor
  let a := selectorLowOuterWordRank outer
  have hZ (j : Fin (3^M)) : z a.val j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer))
        (selectorLowPrivateLabelsAt M j) := by
    simpa only [a,selectorLowSharedOuterWordAt_rank,hOpp] using hz a.val a.isLt j
  let bound : ℤ := ((3^M*(3^M*B) : ℕ) : ℤ)
  have hAcc := (selectorLowSharedRootWordBounds (lim := ⟨bound,0,0⟩) (stride := stride)
    raw opposite z hz hRaw (by rfl)).2 a.val a.isLt (3^M) le_rfl
  rw [selectorLowPrivateChannelRoot_eq_bin right raw outer channel hStride hDegree (z a.val) hZ,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ factor)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [factor]; positivity)
  simpa only [Int.natCast_natAbs] using hAcc _

/-- Generate the context rows in RAM and then produce the shared roots.
The frame excludes the freshly generated context workspace. -/
theorem selectorLowSharedBuiltRoots_meets {lim : Limits} {P : Program}
    {entry pContext pRow pSweep pBlock pRouted pRoute pLayer pChannel pInput pFill pScatter d
      context base rsrc rdst M k stride descriptor step src dst powers fr B : ℕ}
    {μ : ℕ → ℤ} (fuel : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (he : P[entry]? = some (selectorLowOuterBuildBody pContext pSweep))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hSweep : P[pSweep]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pRouted))
    (hRouted : P[pRouted]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+4 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hEnd : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRows : context+11*(4^k*3^k) ≤ lim.space)
    (hStride : M < stride)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : ∀ a < (4^k*3^k), (descriptor+step*a) ≤ lim.space)
    (hST : Apart src (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hDT : Apart dst (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
      base ((4^k*3^k)*(2^M*stride)))
    (hKeepRows : ∀ a < (4^k*3^k), ∀ i < 11, keep (context+11*a+i))
    (hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+(4^k*3^k)*(2^M*stride)) →
      i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
        Outside rsrc (3^M) i ∧ Outside rdst (3^M) i)
    (hKeepOutput : ∀ i, keep i → Outside base ((4^k*3^k)*(2^M*stride)) i)
    (hContextWords : ∀ a < 4^k*3^k, ∀ w ∈
      selectorLowOuterContextWords rsrc rdst M stride (descriptor+step*a) src dst powers,
      |w| ≤ lim.word)
    (hRaw : ∀ word, |raw word| ≤ (B : ℤ))
    (hWordBudget : ((3^M*(3^M*B) : ℕ) : ℤ) ≤ lim.word)
    (hInput : ∀ a < (4^k*3^k), ∀ mid,
      (∀ i, keep i → Outside context (11*(4^k*3^k)) i → mid i = μ i) →
      Meets lim P pInput (d+5) [((descriptor+step*a : ℕ) : ℤ),src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),rsrc,rdst,M,stride,descriptor,step,src,dst,powers,
        ((4^M : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*(4^k*3^k)+((∑ a ∈ Finset.range (4^k*3^k), (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (fuel a) (2^M*stride)+55+155))+5)+80)
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → Outside context (11*(4^k*3^k)) z → out z = μ z) := by
  have hCountPos : 0 < 4^k*3^k := by positivity
  have hWidthPos : 0 < 2^M*stride := Nat.mul_pos (by positivity) (by omega)
  have hCountNat : 4^k*3^k ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_right _ hWidthPos
  have hWidthNat : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_left _ hCountPos
  have hCount : ((4^k*3^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word := by omega
  obtain ⟨hWord,hAcc⟩ := selectorLowSharedRootWordBounds (stride := stride)
    raw opposite z hz hRaw hWordBudget
  exact selectorLowSharedRootsLoaded_ofBins_meets right raw opposite z hStride hz
    (selectorLowOuterBuildBins_meets fuel z keep he hContext hRow hSweep hBlock hRouted hRoute
      hLayer hChannel hFill hScatter hDepth hSpace hEleven hCount hWidth hEnd hRows hStride
      hRSrc hRDst hRSep hSrc hDst hPow hDesc hST hDT hRT hKeepRows hFrame hKeepOutput hContextWords
      hWord (fun a ha j hj i _ => hAcc a ha j hj i) hInput)

end APSPResearch

end

/-! ### merged from `SelectorLowPackedCoordinateLane` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem selectorLowBinarySpace (n : ℕ) : selectorKeySpace (fun _ => 2) n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selectorKeySpace,ih,pow_succ]

/-- Binary keys use the ordinary Horner order, with the first field as the
most significant bit. -/
def selectorLowPackedCoordinateLane (bit : ℕ → Bool) (n : ℕ) : ℕ :=
  selectorKeyRank (fun _ => 2) (fun i => if bit i then 1 else 0) n

theorem selectorLowPackedCoordinateLane_lt (bit : ℕ → Bool) (n : ℕ) :
    selectorLowPackedCoordinateLane bit n < 2^n := by
  rw [← selectorLowBinarySpace]
  apply selectorKeyRank_lt
  intro i _
  cases bit i <;> decide

theorem selectorLowPackedCoordinateLane_cons (bit : ℕ → Bool) (n : ℕ) :
    selectorLowPackedCoordinateLane bit (n+1) =
      (if bit 0 then 2^n else 0)+selectorLowPackedCoordinateLane (fun i => bit (i+1)) n := by
  unfold selectorLowPackedCoordinateLane
  induction n with
  | zero => simp [selectorKeyRank]
  | succ n ih =>
    rw [selectorKeyRank,ih,selectorKeyRank,pow_succ,Nat.add_mul]
    split <;> simp_all [Nat.add_assoc]

/-- Emit one binary digit and return the unconsumed low bits. -/
def selectorLowPackedCoordinateBitBody : Stmt :=
  .ite (v 0 <' v 1)
    (.store (v 2) (k 0))
    (.store (v 2) (k 1) ;; .set 0 (v 0 -' v 1))

theorem selectorLowPackedCoordinateBit_meets {lim : Limits} {P : Program}
    {d entry dst threshold suffix : ℕ} {μ : ℕ → ℤ}
    (bit : Bool)
    (he : P[entry]? = some selectorLowPackedCoordinateBitBody)
    (hDst : dst < lim.space) (_hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hSuffix : suffix < threshold)
    (hFit : ((if bit then threshold+suffix else suffix : ℕ) : ℤ) ≤ lim.word)
    (_hThreshold : (threshold : ℤ) ≤ lim.word) :
    Meets lim P entry d [((if bit then threshold+suffix else suffix : ℕ) : ℤ),threshold,dst] μ
      35 (fun ret out => ret = (suffix : ℤ) ∧ out = Function.update μ dst (selectorLowCoordinateBit bit)) := by
  apply Meets.of_body he
  unfold selectorLowPackedCoordinateBitBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hLt : ((if bit then threshold+suffix else suffix : ℕ) : ℤ) < threshold := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using h
    cases bit
    · light_store dst (0 : ℤ)
      exact ⟨rfl,rfl⟩
    · simp at hLt
      omega
  · intro h
    have hN : ¬ ((if bit then threshold+suffix else suffix : ℕ) : ℤ) < threshold := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using h
    cases bit
    · simp at hN
      omega
    · light_store dst (1 : ℤ)
      exact Ends.setTo (suffix : ℤ) ⟨rfl,rfl⟩
        (by light_side [Nat.cast_add]) (by light_time)

/-- Read the most significant remaining bit at each iteration and write
one strided output column. ABI `[packed,dim,powers,dstColumn]`. -/
def selectorLowPackedCoordinateLaneBody (pBit : ℕ) : Stmt :=
  .for 4 (v 1) (.call pBit
    [v 0,M (v 2 +' (v 1 -' (v 4 +' k 1))),v 3 +' k 4 *' v 4] 0)

def selectorLowPackedCoordinateLaneTime (dim : ℕ) : ℕ := 75*dim+15

theorem selectorLowPackedCoordinateLane_meets {lim : Limits} {P : Program}
    {d entry pBit dim powers dst : ℕ} {μ : ℕ → ℤ}
    (bit : ℕ → Bool)
    (he : P[entry]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFit : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+dim ≤ lim.space) (hDim : (dim : ℤ) ≤ lim.word)
    (hDst : ∀ i < dim, dst+4*i < lim.space)
    (hSep : ∀ i < dim, Outside powers dim (dst+4*i))
    (hPower : ∀ i < dim, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ),dim,powers,dst]
      μ (selectorLowPackedCoordinateLaneTime dim)
      (fun ret out => ret = 0 ∧ (∀ i < dim, out (dst+4*i) = selectorLowCoordinateBit (bit i)) ∧
        ∀ z, (∀ i < dim, z ≠ dst+4*i) → out z = μ z) := by
  let suffix (j : ℕ) := selectorLowPackedCoordinateLane (fun i => bit (j+i)) (dim-j)
  let args (j : ℕ) : List ℤ := [suffix j,dim,powers,dst,j]
  let Inv (j : ℕ) (σ : State) := ∃ (mem : ℕ → ℤ), σ = ⟨frame (args j),mem⟩ ∧
    (∀ i < j, mem (dst+4*i) = selectorLowCoordinateBit (bit i)) ∧
    (∀ z, (∀ i < j, z ≠ dst+4*i) → mem z = μ z)
  apply Meets.of_body he
  unfold selectorLowPackedCoordinateLaneBody selectorLowPackedCoordinateLaneTime
  refine Ends.for (Q := fun σ => σ.loc 0 = 0 ∧
    (∀ i < dim, σ.mem (dst+4*i) = selectorLowCoordinateBit (bit i)) ∧
      ∀ z, (∀ i < dim, z ≠ dst+4*i) → σ.mem z = μ z) Inv dim 65 ?_ ?_ ?_ ?_ hDim ?_
  · exact ⟨μ,by rw [update_frame_setLocal]; simp [args,suffix,setLocal],by simp,fun _ _ => rfl⟩
  · intro j σ hj _ hInv
    obtain ⟨mem,rfl,hDone,hFrame⟩ := hInv
    let exp := dim-(j+1)
    let threshold := 2^exp
    have hExp : exp < dim := by dsimp [exp]; omega
    have hRem : suffix (j+1) < threshold := selectorLowPackedCoordinateLane_lt _ _
    have hTail : suffix j = (if bit j then threshold+suffix (j+1) else suffix (j+1)) := by
      have hLen : dim-j = exp+1 := by dsimp [exp]; omega
      unfold suffix
      rw [hLen,selectorLowPackedCoordinateLane_cons]
      simp only [Nat.add_zero]
      have heq : (fun i => bit (j+(i+1))) = fun i => bit (j+1+i) := by
        funext i
        congr 1
        omega
      rw [heq]
      cases bit j <;> simp [threshold,exp]
    have hOldFit : (suffix j : ℤ) ≤ lim.word := by
      have hL : suffix j < 2^(dim-j) := selectorLowPackedCoordinateLane_lt _ _
      have hR : (2^(dim-j) : ℕ) ≤ 2^dim := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      exact (Nat.cast_le.mpr (hL.le.trans hR)).trans hFit
    have hThresh : (threshold : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hExp.le)).trans hFit
    have hRead : mem (powers+exp) = (threshold : ℤ) := by
      rw [hFrame _ (fun i hi => by
        have hx := hSep i (by omega)
        unfold Outside at hx
        omega)]
      exact hPower _ hExp
    have hInt : (dim : ℤ)-((j : ℤ)+1) = (exp : ℤ) := by dsimp [exp]; omega
    have hAddr : ((powers : ℤ)+(exp : ℤ)).toNat = powers+exp := by omega
    have hOutAddr : ((dst : ℤ)+4*(j : ℤ)) ≤ lim.word := by
      have hh := hDst j hj
      omega
    have hCall := selectorLowPackedCoordinateBit_meets (d := d+1) (μ := mem)
      (bit j) hBit (hDst j hj) hSpace (by omega) hRem (by rwa [← hTail]) hThresh
    rw [← hTail] at hCall
    light_call hCall using args,hInt,hAddr,hRead,Nat.cast_add,Nat.cast_mul with ret out hOut
    obtain ⟨hRet,hMem⟩ := hOut
    subst ret out
    refine ⟨rfl,Function.update mem (dst+4*j) (selectorLowCoordinateBit (bit j)),?_,?_,?_⟩
    · simp [args,update_frame_setLocal,setLocal]
    · intro i hi
      by_cases hij : i=j
      · subst i
        simp
      · rw [Function.update_of_ne (by omega)]
        exact hDone i (by omega)
    · intro z hz
      rw [Function.update_of_ne (hz j (Nat.lt_succ_self _))]
      exact hFrame z (fun i hi => hz i (by omega))
  · intro σ _ h
    obtain ⟨mem,rfl,hDone,hFrame⟩ := h
    exact ⟨by simp [args,suffix,selectorLowPackedCoordinateLane,selectorKeyRank],hDone,hFrame⟩
  · intro j σ _ _ h
    obtain ⟨mem,rfl,_,_⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    omega

end APSPResearch

end

/-! ### merged from `SelectorLowPackedCoordinateRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Decode four packed coordinate lanes into interleaved window-source
rows. ABI `[insideKey,slotKey,anchorAKey,anchorBKey,dim,powers,dst]`. -/
def selectorLowPackedCoordinateRowsBody (pLane : ℕ) : Stmt :=
  .call pLane [v 0,v 4,v 5,v 6] 7 ;;
  .call pLane [v 1,v 4,v 5,v 6 +' k 1] 7 ;;
  .call pLane [v 2,v 4,v 5,v 6 +' k 2] 7 ;;
  .call pLane [v 3,v 4,v 5,v 6 +' k 3] 0

def selectorLowPackedCoordinateRowsTime (dim : ℕ) : ℕ :=
  4*selectorLowPackedCoordinateLaneTime dim+65

theorem selectorLowPackedCoordinateRows_meets {lim : Limits} {P : Program}
    {d entry pLane pBit dim powers dst : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → Bool × Bool × Bool × Bool)
    (he : P[entry]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFit : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+dim ≤ lim.space) (hDst : dst+4*dim ≤ lim.space)
    (hBase : dst+3 ≤ lim.space)
    (hSep : Apart powers dim dst (4*dim))
    (hPower : ∀ i < dim, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d
      [((selectorLowPackedCoordinateLane (fun i => (f i).1) dim : ℕ) : ℤ),
       ((selectorLowPackedCoordinateLane (fun i => (f i).2.1) dim : ℕ) : ℤ),
       ((selectorLowPackedCoordinateLane (fun i => (f i).2.2.1) dim : ℕ) : ℤ),
       ((selectorLowPackedCoordinateLane (fun i => (f i).2.2.2) dim : ℕ) : ℤ),dim,powers,dst]
      μ (selectorLowPackedCoordinateRowsTime dim)
      (fun _ out => (∀ i < dim, Seg out (dst+4*i) (selectorLowCoordinateFourBits (f i))) ∧
        SameOutside μ out dst (4*dim)) := by
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  have hKey (bit : ℕ → Bool) : ((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (selectorLowPackedCoordinateLane_lt bit dim).le).trans hFit
  have hKey0 := hKey (fun i => (f i).1)
  have hKey1 := hKey (fun i => (f i).2.1)
  have hKey2 := hKey (fun i => (f i).2.2.1)
  have hKey3 := hKey (fun i => (f i).2.2.2)
  have hColumn (c : ℕ) (hc : c < 4) (bit : ℕ → Bool) (mem : ℕ → ℤ)
      (hp : ∀ i < dim, mem (powers+i) = ((2^i : ℕ) : ℤ)) :
      Meets lim P pLane (d+1) [((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ),dim,powers,((dst+c : ℕ) : ℤ)]
        mem (selectorLowPackedCoordinateLaneTime dim) (fun ret out =>
          ret = 0 ∧ (∀ i < dim, out (dst+c+4*i) = selectorLowCoordinateBit (bit i)) ∧
          ∀ z, (∀ i < dim, z ≠ dst+c+4*i) → out z = mem z) :=
    selectorLowPackedCoordinateLane_meets bit hLane hBit hDepth hSpace hSmall hFit hPow hDim
      (by intro i hi; omega) (by intro i hi; unfold Apart Outside at *; omega) hp
  have hLaneKeepsPower {mem out : ℕ → ℤ} {c : ℕ} (hc : c<4)
      (hp : ∀ i < dim, mem (powers+i) = ((2^i : ℕ) : ℤ))
      (hFrame : ∀ z, (∀ i < dim, z ≠ dst+c+4*i) → out z = mem z) :
      ∀ i < dim, out (powers+i) = ((2^i : ℕ) : ℤ) := by
    intro i hi
    rw [hFrame _ (by intro q hq; unfold Apart at hSep; omega),hp _ hi]
  have hPtr (c : ℕ) (hc : c<4) : (dst : ℤ)+c ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPackedCoordinateRowsBody selectorLowPackedCoordinateRowsTime
  have hCall0 := hColumn 0 (by decide) (fun i => (f i).1) μ hPower
  light_call hCall0 using Nat.add_zero with ret0 mem0 hOut0
  have hPower0 := hLaneKeepsPower (by decide : 0<4) hPower hOut0.2.2
  have hCall1 := hColumn 1 (by decide) (fun i => (f i).2.1) mem0 hPower0
  have hp1 := hPtr 1 (by decide)
  light_call hCall1 using Nat.cast_add with ret1 mem1 hOut1
  have hPower1 := hLaneKeepsPower (by decide : 1<4) hPower0 hOut1.2.2
  have hCall2 := hColumn 2 (by decide) (fun i => (f i).2.2.1) mem1 hPower1
  have hp2 := hPtr 2 (by decide)
  light_call hCall2 using Nat.cast_add with ret2 mem2 hOut2
  have hPower2 := hLaneKeepsPower (by decide : 2<4) hPower1 hOut2.2.2
  have hCall3 := hColumn 3 (by decide) (fun i => (f i).2.2.2) mem2 hPower2
  have hp3 := hPtr 3 (by decide)
  refine Ends.callTo hCall3 ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  intro _ out hOut3
  refine ⟨?_,?_⟩
  · intro i hi c hc
    have hc' : c < 4 := by simpa [selectorLowCoordinateFourBits] using hc
    have hDiff (q : ℕ) (_hq : q<dim) (c' : ℕ) (hc' : c'<4) (hn : c ≠ c') :
        dst+4*i+c ≠ dst+c'+4*q := by omega
    interval_cases c
    · dsimp only
      rw [hOut3.2.2 _ (fun q hq => hDiff q hq 3 (by decide) (by decide)),
        hOut2.2.2 _ (fun q hq => hDiff q hq 2 (by decide) (by decide)),
        hOut1.2.2 _ (fun q hq => hDiff q hq 1 (by decide) (by decide))]
      simpa [selectorLowCoordinateFourBits] using hOut0.2.1 i hi
    · dsimp only
      rw [hOut3.2.2 _ (fun q hq => hDiff q hq 3 (by decide) (by decide)),
        hOut2.2.2 _ (fun q hq => hDiff q hq 2 (by decide) (by decide))]
      simpa [selectorLowCoordinateFourBits,Nat.add_assoc,Nat.add_comm 1] using hOut1.2.1 i hi
    · dsimp only
      rw [hOut3.2.2 _ (fun q hq => hDiff q hq 3 (by decide) (by decide))]
      simpa [selectorLowCoordinateFourBits,Nat.add_assoc,Nat.add_comm 2] using hOut2.2.1 i hi
    · simpa [selectorLowCoordinateFourBits,Nat.add_assoc,Nat.add_comm 3] using hOut3.2.1 i hi
  · intro z hz
    dsimp only
    have hOutside (c : ℕ) (hc : c<4) (i : ℕ) (hi : i<dim) :
        z ≠ dst+c+4*i := by unfold Outside at hz; omega
    exact (hOut3.2.2 z (hOutside 3 (by decide))).trans
      ((hOut2.2.2 z (hOutside 2 (by decide))).trans
        ((hOut1.2.2 z (hOutside 1 (by decide))).trans
          (hOut0.2.2 z (by simpa using hOutside 0 (by decide)))))

end APSPResearch

end

/-! ### merged from `SelectorLowPackedWindowSource` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The existing finite group and slot determine four packed binary keys.
These are group-level inputs, each with one bit per coordinate. -/
def selectorLowPackedWindowSourceFields {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (j : ℕ) : Bool × Bool × Bool × Bool :=
  if hj : j<k+k then
    selectorLowCoordinateWindowSource inside cap group slot (finSumFinEquiv.symm ⟨j,hj⟩)
  else (false,false,false,false)

def selectorLowPackedWindowSourceKeys {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) : List ℤ :=
  let f := selectorLowPackedWindowSourceFields inside cap group slot
  [((selectorLowPackedCoordinateLane (fun j => (f j).1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.2.1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.2.2) (k+k) : ℕ) : ℤ)]

/-- A packed lane is the existing finite-mask catalog key of its support.
This permits a caller that already materializes finite masks to reuse its
key representation without conversion. -/
theorem selectorLowPackedCoordinateLane_eq_maskKey (bit : ℕ → Bool) (dim : ℕ) :
    ((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ) =
      selectorFiniteMaskKey ((Finset.univ : Finset (Fin dim)).filter (fun i => bit i.val)) := by
  symm
  exact selectorFiniteMaskKey_eq_digits _ (fun i => bit i) (fun x => by simp)

/-- The power table scratch is generated locally. The packed keys, dimension,
power-table scratch, and destination are the seven caller words. -/
def selectorLowPackedWindowSourceBody (pPower pRows : ℕ) : Stmt :=
  .call pPower [v 5,v 4,k 2] 7 ;;
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

def selectorLowPackedWindowSourceTime (dim : ℕ) : ℕ :=
  powTableTime dim+selectorLowPackedCoordinateRowsTime dim+45

theorem selectorLowPackedWindowSource_meets {lim : Limits} {P : Program}
    {d entry pPower pRows pLane pBit powers dst k : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hDst : dst+4*(k+k) ≤ lim.space)
    (hBase : dst+3 ≤ lim.space) (hSep : Apart powers (k+k) dst (4*(k+k))) :
    Meets lim P entry d (selectorLowPackedWindowSourceKeys inside cap group slot ++
      [((k+k : ℕ) : ℤ),powers,dst]) μ (selectorLowPackedWindowSourceTime (k+k))
      (fun _ out => (∀ i : Fin (k+k), Seg out (dst+4*i.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
          (finSumFinEquiv.symm i)))) ∧
        ∀ z, Outside powers (k+k) z → Outside dst (4*(k+k)) z → out z = μ z) := by
  let f := selectorLowPackedWindowSourceFields inside cap group slot
  let dim := k+k
  have hBound (j : ℕ) (hj : j≤dim) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hFit
  have hKey (bit : ℕ → Bool) : ((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (selectorLowPackedCoordinateLane_lt bit dim).le).trans hFit
  have hKey0 := hKey (fun i => (f i).1)
  have hKey1 := hKey (fun i => (f i).2.1)
  have hKey2 := hKey (fun i => (f i).2.2.1)
  have hKey3 := hKey (fun i => (f i).2.2.2)
  change Meets lim P entry d
    [((selectorLowPackedCoordinateLane (fun i => (f i).1) dim : ℕ) : ℤ),
     ((selectorLowPackedCoordinateLane (fun i => (f i).2.1) dim : ℕ) : ℤ),
     ((selectorLowPackedCoordinateLane (fun i => (f i).2.2.1) dim : ℕ) : ℤ),
     ((selectorLowPackedCoordinateLane (fun i => (f i).2.2.2) dim : ℕ) : ℤ),dim,powers,dst] μ _ _
  apply Meets.of_body he
  unfold selectorLowPackedWindowSourceBody selectorLowPackedWindowSourceTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (b := 2) hPower hSpace hPow hBound)
    ?_ (by light_side [dim]) (by omega) (by light_time)
  intro _ mid ⟨hTable,hMid⟩
  have hRead (i : ℕ) (hi : i < dim) : mid (powers+i) = ((2^i : ℕ) : ℤ) := by
    have hi' : i < (powList 2 dim).length := by simpa only [length_powList]
    simpa [powList] using hTable.get hi'
  have hCall := selectorLowPackedCoordinateRows_meets (d := d+1) (μ := mid) f
    hRows hLane hBit hDepth hSpace hSmall hFit hPow hDst hBase hSep hRead
  refine Ends.callTo hCall ?_ (by light_side [dim]) (by omega) (by light_time)
  intro _ out ⟨hLoaded,hFrame⟩
  refine ⟨?_,fun z hp hd => (hFrame z hd).trans (hMid z hp)⟩
  intro i
  simpa only [f,dim,selectorLowPackedWindowSourceFields,dif_pos i.isLt] using hLoaded i.val i.isLt

end APSPResearch

end

/-! ### merged from `SelectorLowSharedPackedSourceJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Prepare a packed-coordinate job and call the existing coefficient
entry with its original ABI. The header words before `context` contain the
powers scratch pointer and the parallel four-column key-table pointer. -/
def selectorLowSharedPackedSourceJobBody (pSource pJob : ℕ) : Stmt :=
  .set 3 (v 0 +' k 19 *' v 1) ;;
  .set 4 (M (v 0 -' k 2)) ;;
  .set 5 (M (v 0 -' k 1) +' k 4 *' v 1) ;;
  .set 6 (M (v 3 +' k 3)) ;;
  .call pSource [M (v 5),M (v 5 +' k 1),M (v 5 +' k 2),M (v 5 +' k 3),
    k 2 *' v 6,v 4,M (v 3)] 7 ;;
  .call pJob [v 0,v 1,v 2] 0

def selectorLowSharedPackedSourceJobTime (k jobTime : ℕ) : ℕ :=
  selectorLowPackedWindowSourceTime (k+k)+jobTime+130

theorem selectorLowSharedPackedSourceJob_meets {lim : Limits} {P : Program}
    {d entry pSource pPower pRows pLane pBit pJob context row dst powers keys src k jobTime : ℕ}
    {value : ℤ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hDst : dst < lim.space) (hContext : 2 ≤ context)
    (hJobRow : context+19*row+19 ≤ lim.space)
    (hKeys : keys+4*row+4 ≤ lim.space)
    (hHeaderPow : μ (context-2) = (powers : ℤ))
    (hHeaderKeys : μ (context-1) = (keys : ℤ))
    (hRowSrc : μ (context+19*row) = (src : ℤ))
    (hRowDim : μ (context+19*row+3) = (k : ℤ))
    (hPacked : Seg μ (keys+4*row) (selectorLowPackedWindowSourceKeys inside cap group slot))
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hSrc : src+4*(k+k) ≤ lim.space)
    (hSrcBase : src+3 ≤ lim.space) (hSep : Apart powers (k+k) src (4*(k+k)))
    (hKeep : ∀ z, keep z → Outside powers (k+k) z ∧ Outside src (4*(k+k)) z)
    (hJob : ∀ mid,
      (∀ i : Fin (k+k), Seg mid (src+4*i.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
          (finSumFinEquiv.symm i)))) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pJob (d+1) [context,row,dst] mid jobTime
        (fun _ out => out dst = value ∧ ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d [context,row,dst] μ (selectorLowSharedPackedSourceJobTime k jobTime)
      (fun _ out => out dst = value ∧ ∀ z, keep z → out z = μ z) := by
  let f := selectorLowPackedWindowSourceFields inside cap group slot
  let dim := k+k
  let a := selectorLowPackedCoordinateLane (fun i => (f i).1) dim
  let b := selectorLowPackedCoordinateLane (fun i => (f i).2.1) dim
  let c := selectorLowPackedCoordinateLane (fun i => (f i).2.2.1) dim
  let e := selectorLowPackedCoordinateLane (fun i => (f i).2.2.2) dim
  have hKey (bit : ℕ → Bool) : ((selectorLowPackedCoordinateLane bit dim : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (selectorLowPackedCoordinateLane_lt bit dim).le).trans hFit
  have ha : (a : ℤ) ≤ lim.word := hKey _
  have hb : (b : ℤ) ≤ lim.word := hKey _
  have hc : (c : ℤ) ≤ lim.word := hKey _
  have he' : (e : ℤ) ≤ lim.word := hKey _
  have hPacked' : Seg μ (keys+4*row) [a,b,c,e] := hPacked
  have hRead0 : μ (keys+4*row) = (a : ℤ) := by simpa using hPacked'.get (i := 0) (by simp)
  have hRead1 : μ (keys+4*row+1) = (b : ℤ) := hPacked'.get (i := 1) (by simp)
  have hRead2 : μ (keys+4*row+2) = (c : ℤ) := hPacked'.get (i := 2) (by simp)
  have hRead3 : μ (keys+4*row+3) = (e : ℤ) := hPacked'.get (i := 3) (by simp)
  have hAddrH1 : ((context : ℤ)-1).toNat = context-1 := by omega
  have hAddrH2 : ((context : ℤ)-2).toNat = context-2 := by omega
  have hAddrSrc : ((context : ℤ)+19*(row : ℤ)).toNat = context+19*row := by omega
  have hAddrDim : ((context : ℤ)+19*(row : ℤ)+3).toNat = context+19*row+3 := by omega
  have hKeyAddr (j : ℤ) (hj : 0 ≤ j) :
      ((keys : ℤ)+4*(row : ℤ)+j).toNat = keys+4*row+j.toNat := by omega
  have hKeyAddr0 : ((keys : ℤ)+4*(row : ℤ)).toNat = keys+4*row := by omega
  have hDimWord : ((dim : ℕ) : ℤ) ≤ lim.word := by dsimp [dim]; omega
  have hDimEq : (2 : ℤ)*(k : ℤ) = (dim : ℤ) := by dsimp [dim]; omega
  have hRun := selectorLowPackedWindowSource_meets (d := d+1) (μ := μ)
    inside cap group slot hSource hPower hRows hLane hBit hDepth hSpace (by omega)
    hFit hPow hSrc hSrcBase hSep
  change Meets lim P pSource (d+1) [a,b,c,e,dim,powers,src] μ _ _ at hRun
  apply Meets.of_body he
  unfold selectorLowSharedPackedSourceJobBody selectorLowSharedPackedSourceJobTime
  light_set ((context : ℤ)+19*(row : ℤ))
  light_set (powers : ℤ) using hAddrH2,hHeaderPow
  light_set ((keys : ℤ)+4*(row : ℤ)) using hAddrH1,hHeaderKeys
  light_set (k : ℤ) using hAddrDim,hRowDim
  light_call hRun using hAddrSrc,hRowSrc,hKeyAddr0,hKeyAddr _ (by decide : (0 : ℤ) ≤ 1),
    hKeyAddr _ (by decide : (0 : ℤ) ≤ 2),hKeyAddr _ (by decide : (0 : ℤ) ≤ 3),
    hRead0,hRead1,hRead2,hRead3,hDimEq with ret mid hOut
  have hFrame (z : ℕ) (hz : keep z) : mid z = μ z :=
    hOut.2 z (hKeep z hz).1 (hKeep z hz).2
  refine Ends.callTo (hJob mid hOut.1 hFrame) ?_ (by light_side) (by omega) (by light_time)
  intro _ out ho
  exact ⟨ho.1,fun z hz => (ho.2 z hz).trans (hFrame z hz)⟩

/-- Concrete specialization to the original serialized job loader and the
derived rank and weight seed entry. The request row is reauthenticated
after source preparation and remains available in the final state. -/
theorem selectorLowSharedPackedDerivedSeedJob_meets {lim : Limits} {P : Program}
    {d entry pSource pPower pRows pLane pBit pJob pDerived pRank pWeight pGather
      context row dst powers keys src flags fields k scratch ranks localWeights descriptors
      rankA weightA rankB weightB liveWeight base volume channelRank stride degree gatherTime : ℕ}
    {channelFactor value : ℤ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody pDerived))
    (hDerived : P[pDerived]? = some (selectorLowDerivedSeedGatherBody pRank pWeight pGather))
    (hRank : P[pRank]? = some selectorLowRankSeedBody)
    (hWeight : P[pWeight]? = some selectorLowWeightSeedBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hDst : dst < lim.space) (hContext : 2 ≤ context)
    (hJobRow : context+19*row+19 ≤ lim.space) (hKeys : keys+4*row+4 ≤ lim.space)
    (hHeaderPow : μ (context-2) = (powers : ℤ))
    (hHeaderKeys : μ (context-1) = (keys : ℤ))
    (hRow : Seg μ (context+19*row)
      (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
        rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor))
    (hPacked : Seg μ (keys+4*row) (selectorLowPackedWindowSourceKeys inside cap group slot))
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hSrc : src+4*(k+k) ≤ lim.space)
    (hSrcBase : src+3 ≤ lim.space) (hSep : Apart powers (k+k) src (4*(k+k)))
    (hKeep : ∀ z, keep z → Outside powers (k+k) z ∧ Outside src (4*(k+k)) z)
    (hKeepRow : ∀ i < 19, keep (context+19*row+i))
    (hValue : |value| ≤ lim.word) (hKeepDst : ¬ keep dst)
    (hFactor : |channelFactor| ≤ lim.word) (hChannelRank : (channelRank : ℤ) ≤ lim.word)
    (hStride : (stride : ℤ) ≤ lim.word)
    (hSeed : ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word)
    (hGather : ∀ mid,
      (∀ i : Fin (k+k), Seg mid (src+4*i.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
          (finSumFinEquiv.symm i)))) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pGather (d+3)
        [src,flags,fields,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
          ((channelRank*stride+degree : ℕ) : ℤ),liveWeight,base,volume,
          (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1)*channelFactor]
        mid gatherTime (fun r out => r = value ∧ ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d [context,row,dst] μ
      (selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime (90*(k+k)+gatherTime+100)))
      (fun _ out => out dst = value ∧ ∀ z, keep z → out z = μ z) := by
  have hRowSrc : μ (context+19*row) = (src : ℤ) := by
    simpa [selectorLowSharedDerivedSeedJobArgs] using hRow.get (i := 0) (by simp)
  have hRowDim : μ (context+19*row+3) = (k : ℤ) := by
    simpa [selectorLowSharedDerivedSeedJobArgs] using hRow.get (i := 3) (by simp)
  refine selectorLowSharedPackedSourceJob_meets inside cap group slot keep he hSource hPower hRows
    hLane hBit hDepth hSpace hSmall hDst hContext hJobRow hKeys hHeaderPow hHeaderKeys
    hRowSrc hRowDim hPacked hFit hPow hSrc hSrcBase hSep hKeep ?_
  intro mid hData hFrame
  have hRow' : Seg mid (context+19*row)
      (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
        rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor) := by
    intro i hi
    rw [hFrame _ (hKeepRow i (by simpa only [selectorLowSharedDerivedSeedJobArgs_length] using hi))]
    exact hRow i hi
  exact selectorLowSharedDerivedSeedJob_meets inside cap group slot keep hJob hDerived hRank hWeight
    (by omega) hJobRow hDst hValue hKeepDst hSrc hSpace hSmall hFactor hChannelRank hStride
    hSeed hData hRow' (hGather mid hData hFrame)

/-- The per-job dispatch, packed decode, and request store are included
in the same affine bound by exact outer support. -/
theorem selectorLowSharedPackedDerivedSeedJobTime_le {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let count := selectorLowProductCount choices
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    let support := Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0}
    selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime
      (90*dim+selectorLowSerializedCountedGatherTime k
        (selectorLowCountedSupportGatherTime dim (640*dim+20)
          (scheduleTime+selectorLowWeightedGatherTime (count dim)+35))+100)) ≤
      (155*dim+55)*support+(1537*dim+1058) := by
  intro order dim words choices count scheduleTime support
  have h := selectorLowSharedDerivedSeedTime_le inside cap group slot
  change (90*dim+selectorLowSerializedCountedGatherTime k
    (selectorLowCountedSupportGatherTime dim (640*dim+20)
      (scheduleTime+selectorLowWeightedGatherTime (count dim)+35))+100) ≤
    (155*dim+55)*support+(1220*dim+570) at h
  unfold selectorLowSharedPackedSourceJobTime selectorLowSharedRootJobTime
    selectorLowPackedWindowSourceTime selectorLowPackedCoordinateRowsTime
    selectorLowPackedCoordinateLaneTime powTableTime
  change (17*dim+8+(4*(75*dim+15)+65)+45)+
    (90*dim+selectorLowSerializedCountedGatherTime k
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime (count dim)+35))+100+180)+130 ≤ _
  omega

theorem SelectorLowCanonicalJobSpec.packed_time_le {M k : ℕ}
    (q : SelectorLowCanonicalJobSpec M k) :
    selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime q.time) ≤
      (155*(k+k)+55)*q.terms+(1537*(k+k)+1058) := by
  rw [q.terms_eq_support]
  exact selectorLowSharedPackedDerivedSeedJobTime_le q.inside q.cap q.group q.slot

/-- Packed mask keys fit whenever the shared root table fits. -/
theorem selectorLowPackedSourceKeys_fit {lim : Limits} {M k base stride : ℕ}
    (hStride : 0 < stride) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    ((2^(k+k) : ℕ) : ℤ) ≤ lim.word := by
  have hEq : (2 : ℕ)^(k+k) = 4^k := by rw [← two_mul,pow_mul]; rfl
  have hOuter : 4^k ≤ 4^k*3^k := Nat.le_mul_of_pos_right _ (by positivity)
  have hWidth : 0 < 2^M*stride := Nat.mul_pos (by positivity) hStride
  have hTable : 4^k*3^k ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_right _ hWidth
  rw [hEq]
  exact (Int.ofNat_le.mpr (hOuter.trans (hTable.trans (by omega)))).trans hSpace

/-- The packed masks, request row and shared roots suffice to run the
concrete canonical job. The source rows are generated in job scratch. -/
theorem selectorLowCanonicalPackedSourceJob_meets {lim : Limits} {P : Program}
    {d entry pSource pPower pRows pLane pBit pJob context row dst powers keys M k base stride : ℕ}
    {μ : ℕ → ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3)
    (he : P[entry]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+9 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hDst : dst < lim.space) (hKeepDst : ¬ keep dst) (hContext : 2 ≤ context)
    (hJobRow : context+19*row+19 ≤ lim.space) (hKeys : keys+4*row+4 ≤ lim.space)
    (hHeaderPow : μ (context-2) = (powers : ℤ)) (hHeaderKeys : μ (context-1) = (keys : ℤ))
    (hPacked : Seg μ (keys+4*row) (selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot))
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hSrc : q.src+4*(k+k) ≤ lim.space)
    (hSrcBase : q.src+3 ≤ lim.space) (hSep : Apart powers (k+k) q.src (4*(k+k)))
    (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hKeep : ∀ z, keep z → Outside powers (k+k) z ∧ Outside q.src (4*(k+k)) z)
    (hKeepRow : ∀ i < 19, keep (context+19*row+i))
    (hKeepRoots : ∀ z, base ≤ z → z < base+(4^k*3^k)*(2^M*stride) → keep z)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hOpp : lowRunPrivateOpposite right q.channel = opposite)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity) (hSum : q.SumFits lim right raw)
    (hRow : Seg μ (context+19*row) (A.args q right base stride)) :
    Meets lim P entry d [context,row,dst] μ
      (selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime q.time))
      (fun _ out => out dst = q.value right raw ∧ ∀ z, keep z → out z = μ z) := by
  have hRowSrc : μ (context+19*row) = (q.src : ℤ) := by
    simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs] using
      hRow.get (i := 0) (by change 0 < 19; decide)
  have hRowDim : μ (context+19*row+3) = (k : ℤ) := by
    simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs] using
      hRow.get (i := 3) (by change 3 < 19; decide)
  refine selectorLowSharedPackedSourceJob_meets q.inside q.cap q.group q.slot keep
    he hSource hPower hRows hLane hBit (by omega) hSpace hSmall hDst hContext hJobRow hKeys
    hHeaderPow hHeaderKeys hRowSrc hRowDim hPacked hFit hPow hSrc hSrcBase hSep hKeep ?_
  intro mid hData hFrame
  have hRoots' := hRoots.frame (fun z hz hEnd => hFrame z (hKeepRoots z hz hEnd))
  have hRow' : Seg mid (context+19*row) (A.args q right base stride) := by
    intro i hi
    have hi' : i < 19 := hi
    exact (hFrame _ (hKeepRow i hi')).trans (hRow i hi)
  have hKeepRead (outer : LowRunOuterLetters k) : keep (base+q.Offset right stride outer) := by
    have h := selectorLowRootWindowOffset_lt (q.normalRare right) hDegree
      (selectorLowOuterWordRank outer).isLt
    exact hKeepRoots _ (Nat.le_add_right ..) (Nat.add_lt_add_left h base)
  have hGather := selectorLowCanonicalJobSpec_meets (d := d+2) C A q right raw opposite
    hRoots' hOpp hSpace (by omega) (by omega) hBase hSrc hSrcFlags hData hKeepRead hDegree hTerms hSum hRow'
  exact selectorLowSharedRootJob_meets keep hJob (by omega) hJobRow hDst hSpace hSmall
    (q.valueFits hSum) hKeepDst hGather

end APSPResearch

end

/-! ### merged from `SelectorLowSharedPackedSourceBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

namespace SelectorLowCanonicalJobArena

/-- The same allocation serves a job whose particular output cell is no
longer in its protected predicate. The physical argument row is unchanged. -/
def restrictKeep {lim : Limits} {k : ℕ} {keep smaller : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep) (h : ∀ z, smaller z → keep z) :
    SelectorLowCanonicalJobArena lim k smaller where
  arena := A.arena
  capacity := A.capacity
  flags := A.flags
  input := A.input
  scratch := A.scratch
  ranks := A.ranks
  localWeights := A.localWeights
  descriptors := A.descriptors
  flagsFit := A.flagsFit
  inputFit := A.inputFit
  scratchFit := A.scratchFit
  ranksFit := A.ranksFit
  weightsFit := A.weightsFit
  descriptorsFit := A.descriptorsFit
  arenaFit := A.arenaFit
  flagsInput := A.flagsInput
  ranksWeights := A.ranksWeights
  scratchRanks := A.scratchRanks
  scratchWeights := A.scratchWeights
  scratchDescriptors := A.scratchDescriptors
  descriptorsRanks := A.descriptorsRanks
  descriptorsWeights := A.descriptorsWeights
  keepFlags := fun z hz => A.keepFlags z (h z hz)
  keepInput := fun z hz => A.keepInput z (h z hz)
  keepSupport := fun z hz => A.keepSupport z (hz.imp_left (h z))
  keepScratch := fun z hz => A.keepScratch z (hz.imp_left (h z))
  keepArena := fun z hz => A.keepArena z (hz.imp_left (fun hp => hp.imp_left (h z)))

end SelectorLowCanonicalJobArena

set_option maxHeartbeats 1600000 in
/-- Sweep the packed-coordinate coefficient jobs against one precomputed
root table. Each call authenticates and preserves the header, key rows,
request rows, root table, and prior coefficient outputs. -/
theorem selectorLowSharedPackedSourceSweep_meets {lim : Limits} {P : Program}
    {d entry pPacked pSource pPower pRows pLane pBit pJob jobs dst count powers keys base stride M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*count ≤ lim.space)
    (hKeys : keys+4*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin count, ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcBase : ∀ i, (request i).src+3 ≤ lim.space)
    (hSep : ∀ i, Apart powers (k+k) (request i).src (4*(k+k)))
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ i, ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst count z →
      Outside powers (k+k) z ∧ Outside (request i).src (4*(k+k)) z)
    (hPacked : ∀ i : Fin count, Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d [jobs,dst,count,1,0] μ
      ((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1537*(k+k)+1113)+5)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  let rootSpan := (4^k*3^k)*(2^M*stride)
  let rootKeep := fun z => keep z ∨ (base ≤ z ∧ z < base+rootSpan)
  let cost := fun j => if h : j<count then
    selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime (request ⟨j,h⟩).time) else 0
  let support := fun j => if h : j<count then (request ⟨j,h⟩).terms else 0
  let val := fun j => if h : j<count then (request ⟨j,h⟩).value right raw else 0
  have hTime : ((∑ j ∈ Finset.range count, (cost j+55))+5) ≤
      (155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+count*(1537*(k+k)+1113)+5 := by
    have hCost : ∀ j < count, cost j+55 ≤ (155*(k+k)+55)*support j+(1537*(k+k)+1113) := by
      intro j hj
      have h := (request ⟨j,hj⟩).packed_time_le
      simp only [cost,support,dif_pos hj]
      omega
    have hSupport : (∑ j ∈ Finset.range count, support j) = ∑ i : Fin count, (request i).terms := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      exact dif_pos i.isLt
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.range count, ((155*(k+k)+55)*support j+(1537*(k+k)+1113)) :=
        Finset.sum_le_sum (fun _ hj => hCost _ (Finset.mem_range.mp hj))
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hSupport]; simp [Nat.mul_comm]
  refine (selectorLowOuterBlocks_meets (width := 1) (fun j _ => val j) rootKeep cost he (by omega)
    (by omega) (by omega) (by simp; omega) (by omega) ?_).mono hTime ?_
  · intro j hj mid hFrame
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    let jobKeep := fun z => rootKeep z ∨ dst ≤ z ∧ z < dst+j
    have hSub (z : ℕ) (hz : jobKeep z) :
        selectorLowCanonicalBatchKeep keep base rootSpan dst count z := by
      rcases hz with (h | h) | ⟨hlo,hhi⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hlo,by omega⟩)
    let B := A.restrictKeep hSub
    have hRootMid := hRoots.frame (fun z hz hu => hFrame z (Or.inr ⟨hz,hu⟩))
    have hNoDst : ¬ jobKeep (dst+j) := by
      rintro ((h | h) | h)
      · exact hKeepDst j hj h
      · unfold Apart at hRootDst
        change base ≤ dst+j ∧ dst+j < base+rootSpan at h
        dsimp [rootSpan] at h
        omega
      · omega
    have hPackedMid : Seg mid (keys+4*j) (selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot) := by
      intro b hb
      have hb' : b<4 := hb
      exact (hFrame _ (Or.inl (hKeepKeys i b hb'))).trans (hPacked i b hb)
    have hRowMid : Seg mid (jobs+19*j) (B.args q right base stride) := by
      intro b hb
      have hb' : b<19 := hb
      exact (hFrame _ (Or.inl (hKeepRecord i b hb'))).trans (hRow i b hb)
    have hFit := selectorLowPackedSourceKeys_fit (by have := hDegree i; omega) hRoot hSpace
    have hRun := selectorLowCanonicalPackedSourceJob_meets (d := d+1) C B q right raw opposite
      hPackedJob hJob hSource hPower hRows hLane hBit (by omega) hSpace hSmall (by omega)
      hNoDst hJobsBase (by omega) (by omega)
      ((hFrame _ (Or.inl hKeepHeaderPow)).trans hHeaderPow)
      ((hFrame _ (Or.inl hKeepHeaderKeys)).trans hHeaderKeys)
      hPackedMid hFit hPow (hSrc i) (hSrcBase i) (hSep i) (hSrcFlags i)
      (fun z hz => hKeepPrepare i z (hSub z hz))
      (fun a ha => Or.inl (Or.inl (hKeepRecord i a ha)))
      (fun z hz hu => Or.inl (Or.inr ⟨hz,hu⟩)) hRootMid (hOpp i) hRoot
      (hDegree i) (hTerms i) (hSum i) hRowMid
    have hc : cost j = selectorLowSharedPackedSourceJobTime k (selectorLowSharedRootJobTime q.time) := by
      simp [cost,i,q,hj]
    rw [hc]
    simp only [Nat.mul_one]
    refine hRun.mono le_rfl ?_
    intro _ out hOut
    refine ⟨?_,?_⟩
    · intro a ha
      have : a=0 := by omega
      subst a
      simpa [val,i,q,hj] using hOut.1
    · simpa [jobKeep] using hOut.2
  · intro _ out hOut
    refine ⟨?_,hRoots.frame (fun z hz hu => hOut.2 z (Or.inr ⟨hz,hu⟩)),?_⟩
    · intro i
      simpa [val,i.isLt] using hOut.1 i.val i.isLt 0 (by decide)
    · exact fun z hz => hOut.2 z (Or.inl hz)

set_option maxHeartbeats 1600000 in
/-- Produce the shared root table once, then run the packed-coordinate
sweep under the original batch ABI. -/
theorem selectorLowSharedPackedSourceBatch_meets {lim : Limits} {P : Program}
    {d entry pBins pSweep context binTime pPacked pSource pPower pRows pLane pBit pJob jobs dst count powers keys base stride M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pSweep))
    (hSweep : P[pSweep]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*count ≤ lim.space)
    (hKeys : keys+4*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin count, ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hBins : Meets lim P pBins (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ binTime
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcBase : ∀ i, (request i).src+3 ≤ lim.space)
    (hSep : ∀ i, Apart powers (k+k) (request i).src (4*(k+k)))
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ i, ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst count z →
      Outside powers (k+k) z ∧ Outside (request i).src (4*(k+k)) z)
    (hPacked : ∀ i : Fin count, Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count] μ
      (binTime+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1537*(k+k)+1113)+5)+40)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowSharedRootsBatchBody
  refine Ends.callToThen hBins ?_ (by light_side) (by omega) (by light_time)
  intro ret loaded ⟨hRoots,hKeep⟩
  have hPacked' (i : Fin count) : Seg loaded (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot) := by
    intro j hj
    have hj' : j<4 := hj
    exact (hKeep _ (hKeepKeys i j hj')).trans (hPacked i j hj)
  have hRow' (i : Fin count) : Seg loaded (jobs+19*i.val) (A.args (request i) right base stride) := by
    intro j hj
    have hj' : j<19 := hj
    exact (hKeep _ (hKeepRecord i j hj')).trans (hRow i j hj)
  have hRun := selectorLowSharedPackedSourceSweep_meets (d := d+1) right raw opposite C request keep A
    hSweep hPackedJob hJob hSource hPower hRows hLane hBit hDepth hSpace hSmall hJobsBase hJobsFit
    hKeys hDst hRoot hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys
    ((hKeep _ hKeepHeaderPow).trans hHeaderPow) ((hKeep _ hKeepHeaderKeys).trans hHeaderKeys)
    hKeepKeys hKeepRecord hPow hRoots hOpp hDegree hTerms hSum hSrc hSrcBase hSep
    hSrcFlags hKeepPrepare hPacked' hRow'
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro result out hOut
  exact ⟨hOut.1,hOut.2.1,fun z hz => (hOut.2.2 z hz).trans (hKeep z hz)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowConcreteCanonicalBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The routed private-bin procedures executed once before the canonical
coefficient jobs. -/
structure SelectorLowPackedRootCode (P : Program) where
  bins : ℕ
  block : ℕ
  routed : ℕ
  route : ℕ
  layer : ℕ
  channel : ℕ
  input : ℕ
  fill : ℕ
  scatter : ℕ
  hBins : P[bins]? = some (selectorLowOuterBlocksBody block)
  hBlock : P[block]? = some (selectorLowOuterBlockBody routed)
  hRouted : P[routed]? = some (selectorLowPrivateRoutedChannelBody route channel)
  hRoute : P[route]? = some (selectorLowPrivateRouteDriverBody layer)
  hLayer : P[layer]? = some selectorLowPrivateRouteLayerBody
  hChannel : P[channel]? = some (selectorLowPrivateChannelBody input fill scatter)
  hFill : P[fill]? = some oracleOneFillBody
  hScatter : P[scatter]? = some selectorLowPrivateScatterBody

/-- Input and workspace state of the packed-root producer. All output
root cells are produced by the sweep. -/
structure SelectorLowPackedRootLayout (lim : Limits) (M k context base stride : ℕ)
    (keep : ℕ → Prop) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) where
  rsrc : ℕ
  rdst : ℕ
  src : ℕ
  dst : ℕ
  powers : ℕ
  fr : ℕ
  descriptors : ℕ → ℕ
  fuel : ℕ → ℕ
  z : ℕ → ℕ → ℤ
  hZ : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
    lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
      (selectorLowPrivateLabelsAt M j)
  hRows : context+11*(4^k*3^k) ≤ lim.space
  hStride : M < stride
  hRSrc : rsrc+3^M ≤ lim.space
  hRDst : rdst+3^M ≤ lim.space
  hRSep : Apart rsrc (3^M) rdst (3^M)
  hSrc : src+4^M ≤ lim.space
  hDst : dst+4^M ≤ lim.space
  hPow : powers+M ≤ lim.space
  hDesc : ∀ a < (4^k*3^k), descriptors a ≤ lim.space
  hST : Apart src (4^M) base ((4^k*3^k)*(2^M*stride))
  hDT : Apart dst (4^M) base ((4^k*3^k)*(2^M*stride))
  hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
    base ((4^k*3^k)*(2^M*stride))
  hKeepRows : ∀ a < (4^k*3^k), ∀ i < 11, keep (context+11*a+i)
  hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+(4^k*3^k)*(2^M*stride)) →
    i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
      Outside rsrc (3^M) i ∧ Outside rdst (3^M) i
  hKeepOutput : ∀ i, keep i → Outside base ((4^k*3^k)*(2^M*stride)) i
  rawBound : ℕ
  hRaw : ∀ word, |raw word| ≤ (rawBound : ℤ)
  hWordBudget : ((3^M*(3^M*rawBound) : ℕ) : ℤ) ≤ lim.word

/-- The packed sweep additionally consumes authenticated context and
private input data in the current memory. -/
structure SelectorLowPackedRootReady (lim : Limits) {P : Program}
    (C : SelectorLowPackedRootCode P) (d M k context base stride : ℕ) (μ : ℕ → ℤ)
    (keep : ℕ → Prop) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    extends SelectorLowPackedRootLayout lim M k context base stride keep raw opposite where
  hArgs : ∀ a < (4^k*3^k),
    selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) =
      ([rsrc,rdst,M,stride,descriptors a,src,dst,powers,((4^M : ℕ) : ℤ),
        ((base+a*(2^M*stride) : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ)
  hInput : ∀ a < (4^k*3^k), ∀ mid,
    (∀ i, keep i → mid i = μ i) →
    Meets lim P C.input (d+4) [descriptors a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
      (selectorLowPrivateInputTime M (fuel a))
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
          mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
          Outside powers M i → out i = mid i)

def SelectorLowPackedRootLayout.time {lim : Limits} {M k context base stride : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base stride keep raw opposite) : ℕ :=
  (∑ a ∈ Finset.range (4^k*3^k), (selectorLowPrivateRouteDriverTime M+
    selectorLowPrivateChannelTime M (L.fuel a) (2^M*stride)+55+155))+5

/-- At the natural polynomial stride, context construction and the
shared root sweep are charged to the raw base-four input volume. -/
theorem SelectorLowPackedRootLayout.context_time_le
    {lim : Limits} {M k context base : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base (M+1) keep raw opposite) :
    115*(4^k*3^k)+L.time ≤
      4^M*((∑ a ∈ Finset.range (4^k*3^k), L.fuel a)+1215*(4^k*3^k))+5 := by
  let n := 4^k*3^k
  have hThree : (3 : ℕ)^M ≤ 4^M := Nat.pow_le_pow_left (by decide) M
  have hOne : 1 ≤ (4 : ℕ)^M := Nat.one_le_pow M 4 (by decide)
  have hRoute := (selectorLowPrivateRouteDriverTime_le M).trans (Nat.mul_le_mul_left 130 hThree)
  have hConst : 325 ≤ 325*4^M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 325 hOne
  have hCost (a : ℕ) : 115+(selectorLowPrivateRouteDriverTime M+
      selectorLowPrivateChannelTime M (L.fuel a) (2^M*(M+1))+55+155) ≤
      4^M*(L.fuel a+1215) := by
    have hChannel := selectorLowPrivateChannelTime_le M (L.fuel a)
    calc
      _ ≤ 4^M*(L.fuel a+760)+130*4^M+325*4^M := by omega
      _ = _ := by ring
  change 115*n+((∑ a ∈ Finset.range n, (selectorLowPrivateRouteDriverTime M+
    selectorLowPrivateChannelTime M (L.fuel a) (2^M*(M+1))+55+155))+5) ≤ _
  calc
    _ = (∑ a ∈ Finset.range n, (115+(selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (L.fuel a) (2^M*(M+1))+55+155)))+5 := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
      omega
    _ ≤ (∑ a ∈ Finset.range n, 4^M*(L.fuel a+1215))+5 :=
      Nat.add_le_add_right (Finset.sum_le_sum (fun a _ => hCost a)) 5
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      change 4^M*((∑ a ∈ Finset.range n, L.fuel a)+n*1215)+5 =
        4^M*((∑ a ∈ Finset.range n, L.fuel a)+1215*n)+5
      rw [Nat.mul_comm n 1215]

theorem SelectorLowPackedRootLayout.context_time_uniform_le
    {lim : Limits} {M k context base : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base (M+1) keep raw opposite)
    (fuel : ℕ) (hFuel : ∀ a < 4^k*3^k, L.fuel a ≤ fuel) :
    115*(4^k*3^k)+L.time ≤ (4^M*(4^k*3^k))*(fuel+1215)+5 := by
  have hSum : (∑ a ∈ Finset.range (4^k*3^k), L.fuel a) ≤ (4^k*3^k)*fuel := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (4^k*3^k), fuel :=
        Finset.sum_le_sum (fun a ha => hFuel a (Finset.mem_range.mp ha))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ 4^M*((∑ a ∈ Finset.range (4^k*3^k), L.fuel a)+1215*(4^k*3^k))+5 :=
      L.context_time_le
    _ ≤ 4^M*((4^k*3^k)*fuel+1215*(4^k*3^k))+5 := by gcongr
    _ = _ := by ring

/-- A job's scalar word budget follows from the layout's raw-entry
bound and that job's exact compact support size and channel factor. -/
theorem SelectorLowPackedRootLayout.sumFits
    {lim : Limits} {M k context base stride : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base stride keep raw opposite)
    (right : Bool) (q : SelectorLowCanonicalJobSpec M k)
    (hOpp : lowRunPrivateOpposite right q.channel = opposite)
    (hDegree : q.degree < stride)
    (hBudget : (q.terms : ℤ)*(q.channelFactor right*((3^M*(3^M*L.rawBound) : ℕ) : ℤ)) ≤ lim.word) :
    q.SumFits lim right raw :=
  q.sumFits_of_rootBound
    (selectorLowSharedRootCoeff_abs_le right raw opposite L.z L.hZ L.hRaw q.channel
      hOpp L.hStride hDegree) hBudget

namespace SelectorLowPackedRootReady

variable {lim : Limits} {P : Program} {C : SelectorLowPackedRootCode P}
    {d M k context base stride : ℕ} {μ : ℕ → ℤ} {keep : ℕ → Prop}
    {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (R : SelectorLowPackedRootReady lim C d M k context base stride μ keep raw opposite)

theorem meets (right : Bool)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (11 : ℤ) ≤ lim.word) (hEnd : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) :
    Meets lim P C.bins d [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ R.time
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  obtain ⟨hWord,hAcc⟩ := selectorLowSharedRootWordBounds (stride := stride)
    raw opposite R.z R.hZ R.hRaw R.hWordBudget
  exact selectorLowSharedPackedRoots_meets R.descriptors R.fuel R.z keep right raw opposite R.hZ
    C.hBins C.hBlock C.hRouted C.hRoute C.hLayer C.hChannel C.hFill C.hScatter
    hDepth hSpace hSmall hEnd R.hRows R.hStride R.hRSrc R.hRDst R.hRSep R.hSrc
    R.hDst R.hPow R.hDesc R.hST R.hDT R.hRT R.hKeepRows R.hFrame R.hKeepOutput
    R.hArgs hWord (fun a ha j hj i _ => hAcc a ha j hj i) R.hInput

end SelectorLowPackedRootReady

/-- Execute the concrete packed-root producer exactly once, then the
concrete counted coefficient jobs, retaining the support-based charge. -/
theorem selectorLowConcreteCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pJobs pJob context base stride jobs dst count M k : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (keep : ℕ → Prop)
    (R : SelectorLowPackedRootReady lim rootCode (d+1) M k context base stride μ keep raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count] μ
      (R.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) :=
  selectorLowSharedCanonicalBatch_meets right raw opposite jobCode request keep A he hJobs hJob
    hDepth hSpace hSmall hJobsFit hDst hRoot hRootDst hKeepDst
    (R.meets right (by omega) hSpace (by omega) hRoot) hOpp hDegree hTerms hSum hSrc
    hSrcFlags hSourceKeep hRecordKeep hData hRow

/-- Generate the root sweep's argument rows before running the fixed
coefficient batch. The batch receives the same seven arguments as before. -/
def selectorLowContextCanonicalBatchBody (pContext pBatch : ℕ) : Stmt :=
  .call pContext [v 0,v 2,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 3,v 17] 18 ;;
  .call pBatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

theorem selectorLowContextCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pContext pRow pBatch context base outerCount jobs dst count
      rsrc rdst M stride descriptor step src scratch powers batchTime : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hDepth : d+1 < lim.depth)
    (hContextFit : context+11*outerCount ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (11 : ℤ) ≤ lim.word)
    (hCount : (outerCount : ℤ) ≤ lim.word)
    (hWords : ∀ j < outerCount, ∀ w ∈ selectorLowOuterContextWords rsrc rdst M stride
      (descriptor+step*j) src scratch powers, |w| ≤ lim.word)
    (hBatch : ∀ mid,
      (∀ j < outerCount, selectorLowOuterBlockArgs mid context j (base+j*(2^M*stride)) =
        ([rsrc,rdst,M,stride,((descriptor+step*j : ℕ) : ℤ),src,scratch,powers,
          ((4^M : ℕ) : ℤ),((base+j*(2^M*stride) : ℕ) : ℤ),
          ((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ)) →
      SameOutside μ mid context (11*outerCount) →
      Meets lim P pBatch (d+1)
        [context,base,outerCount,((2^M*stride : ℕ) : ℤ),jobs,dst,count] mid batchTime post) :
    Meets lim P entry d
      [context,base,outerCount,((2^M*stride : ℕ) : ℤ),jobs,dst,count,
        rsrc,rdst,M,stride,descriptor,step,src,scratch,powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)]
      μ (115*outerCount+batchTime+80) post := by
  have hWrite := selectorLowOuterContext_meets (d := d+1) (μ := μ)
    hContext hRow hDepth hContextFit hSpace hSmall hCount hWords
  apply Meets.of_body he
  unfold selectorLowContextCanonicalBatchBody
  refine Ends.callToThen hWrite ?_ (by light_side) (by omega) (by light_time)
  intro ret mid ⟨hRows,hOutside⟩
  have hArgs := fun j hj => selectorLowOuterBlockArgs_of_seg
    (target := base+j*(2^M*stride)) (hRows j hj)
  exact Ends.callTo (hBatch mid hArgs hOutside) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

/-- The newly written context must be protected during the batch,
along with the caller's existing data. -/
def selectorLowGeneratedContextKeep (keep : ℕ → Prop) (context outerCount : ℕ) (z : ℕ) : Prop :=
  keep z ∨ ¬ Outside context (11*outerCount) z

theorem selectorLowBuiltContextCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pContext pRow pBatch pJobs pJob context base stride jobs dst count M k descriptor step : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep (selectorLowGeneratedContextKeep keep context (4^k*3^k))
        base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hContextRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hBatch : P[pBatch]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hContextKeep : ∀ i, keep i → Outside context (11*(4^k*3^k)) i)
    (hContextDst : Apart context (11*(4^k*3^k)) dst count)
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = descriptor+step*a)
    (hInput : ∀ a < 4^k*3^k, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P rootCode.input (d+6)
        [L.descriptors a,L.src,L.dst,L.powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (L.fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers L.src L.dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.src L.dst M).1+j) = L.z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j) =
            mid ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j)) ∧
          ∀ i < L.fr, Outside L.src (4^M) i → Outside L.dst (4^M) i →
            Outside L.powers M i → out i = mid i))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count,
        L.rsrc,L.rdst,M,stride,descriptor,step,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40)+80)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  let preserve := selectorLowGeneratedContextKeep keep context (4^k*3^k)
  have hRows := L.hRows
  have hCount : ((4^k*3^k : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : 4^k*3^k ≤ lim.space)).trans hSpace
  have hVolume : 2^M*stride ≤ lim.space := by
    have h := Nat.le_mul_of_pos_left (2^M*stride) (show 0 < 4^k*3^k by positivity)
    omega
  have hStride : stride ≤ 2^M*stride := Nat.le_mul_of_pos_left _ (by positivity)
  have hContextWords (j : ℕ) (hj : j < 4^k*3^k) (w : ℤ)
      (hw : w ∈ selectorLowOuterContextWords L.rsrc L.rdst M stride (descriptor+step*j)
        L.src L.dst L.powers) : |w| ≤ lim.word := by
    have hr := L.hRSrc
    have ht := L.hRDst
    have hs := L.hSrc
    have hd := L.hDst
    have hp := L.hPow
    have hDesc := L.hDesc j hj
    rw [hDescriptor j hj] at hDesc
    have hWord (n : ℕ) (hn : n ≤ lim.space) : |(n : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (Int.natCast_nonneg n)]
      exact (Int.ofNat_le.mpr hn).trans hSpace
    simp only [selectorLowOuterContextWords,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h | h | h | h <;> subst w <;>
      apply hWord <;>
      first
      | exact (Nat.le_add_right ..).trans hr
      | exact (Nat.le_add_right ..).trans ht
      | exact (Nat.le_add_right ..).trans hs
      | exact (Nat.le_add_right ..).trans hd
      | omega
  refine selectorLowContextCanonicalBatch_meets he hContext hContextRow (by omega)
    L.hRows hSpace (by omega) hCount hContextWords ?_
  intro mid hArgs hOutside
  let R : SelectorLowPackedRootReady lim rootCode (d+2) M k context base stride mid preserve raw opposite :=
    { toSelectorLowPackedRootLayout := L
      hArgs := fun a ha => by simpa only [hDescriptor a ha] using hArgs a ha
      hInput := fun a ha after hAfter =>
        hInput a ha after (fun z hz => (hAfter z (Or.inl hz)).trans (hOutside z (hContextKeep z hz))) }
  have hDstKeep (j : ℕ) (hj : j < count) : ¬ preserve (dst+j) := by
    rintro (h | h)
    · exact hKeepDst j hj h
    · apply h
      unfold Outside Apart at *
      omega
  have hSource (i : Fin count) (j : Fin (k+k)) :
      Seg mid ((request i).src+4*j.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
          (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))) := by
    intro b hb
    have hb' : b < 4 := hb
    have h := hOutside _ (hContextKeep _ (hSourceKeep i (4*j.val+b) (by omega)))
    rw [← Nat.add_assoc] at h
    exact h.trans (hData i j b hb)
  have hRecord (i : Fin count) : Seg mid (jobs+19*i.val) (A.args (request i) right base stride) := by
    intro b hb
    have hb' : b < 19 := hb
    exact (hOutside _ (hContextKeep _ (hRecordKeep i b hb'))).trans (hRow i b hb)
  have hRun := selectorLowConcreteCanonicalBatch_meets (d := d+1) right raw opposite
    rootCode jobCode request preserve R A hBatch hJobs hJob (by omega) hSpace hSmall
    hJobsFit hDst hRoot hRootDst hDstKeep hOpp hDegree hTerms hSum hSrc hSrcFlags
    (fun i j hj => Or.inl (hSourceKeep i j hj)) (fun i j hj => Or.inl (hRecordKeep i j hj))
    hSource hRecord
  refine hRun.mono le_rfl ?_
  intro ret out h
  exact ⟨h.1,h.2.1,fun z hz => (h.2.2 z (Or.inl hz)).trans (hOutside z (hContextKeep z hz))⟩

/-- Execute the checked private-bin sweep and all packed-source
coefficient jobs in one batch. -/
theorem selectorLowConcretePackedSourceBatch_meets {lim : Limits} {P : Program}
    {d entry pSweep context pPacked pSource pPower pRows pLane pBit pJob jobs dst count powers keys base stride M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (R : SelectorLowPackedRootReady lim rootCode (d+1) M k context base stride μ keep raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody rootCode.bins pSweep))
    (hSweep : P[pSweep]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*count ≤ lim.space)
    (hKeys : keys+4*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin count, ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcBase : ∀ i, (request i).src+3 ≤ lim.space)
    (hSep : ∀ i, Apart powers (k+k) (request i).src (4*(k+k)))
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ i, ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst count z →
      Outside powers (k+k) z ∧ Outside (request i).src (4*(k+k)) z)
    (hPacked : ∀ i : Fin count, Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count] μ
      (R.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1537*(k+k)+1113)+5)+40)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) :=
  selectorLowSharedPackedSourceBatch_meets right raw opposite C request keep A he hSweep
    hPackedJob hJob hSource hPower hRows hLane hBit hDepth hSpace hSmall hJobsBase hJobsFit
    hKeys hDst hRoot hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys hHeaderPow hHeaderKeys
    hKeepKeys hKeepRecord hPow (R.meets right (by omega) hSpace (by omega) hRoot)
    hOpp hDegree hTerms hSum hSrc hSrcBase hSep hSrcFlags hKeepPrepare hPacked hRow

end APSPResearch

end

/-! ### merged from `SelectorHighWeightedInputs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A tensor leaf looks up its row-major descriptor rank, then writes the
existing weighted operand directly into the corresponding tile input cell.
The two-word context holds the descriptor-table and permutation bases. -/
def selectorHighWeightedInputJobBody (pRead : ℕ) : Stmt :=
  .call pRead [M (v 0),M (M (v 0 +' k 1) +' v 1) -' k 1,v 2] 0

theorem selectorHighWeightedInputJob_meets {lim : Limits} {P : Program}
    {d entry pRead ctx base map i j dst fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighWeightedInputJobBody pRead))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : ctx+2 ≤ lim.space) (hMap : map+i < lim.space)
    (hBase : μ ctx = (base : ℤ)) (hMapBase : μ (ctx+1) = (map : ℤ))
    (hIndex : μ (map+i) = (j : ℤ)+1) (hIndexFit : (j : ℤ) ≤ lim.word)
    (hRead : Meets lim P pRead (d+1) [base,j,dst] μ fuel post) :
    Meets lim P entry d [ctx,i,dst] μ (fuel+18) post := by
  have hc : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hm : ((map : ℤ)+(i : ℤ)).toNat = map+i := by omega
  apply Meets.of_body he
  unfold selectorHighWeightedInputJobBody
  exact Ends.callTo hRead (fun _ _ h => h)
    (by light_side [hc,hm,hBase,hMapBase,hIndex]) hDepth (by light_time)

private theorem selectorHighInputOutside {p n a b : ℕ}
    (h : Apart p n a b) {i : ℕ} (hi : i < n) : Outside a b (p+i) := by
  unfold Outside Apart at *
  omega

/-- Materialize exactly one entry per active tile input slot. Descriptors
are read in ordinary row-major order and the output follows tensor leaf
order, so the rectangular kernel can use its standard input layout. -/
theorem selectorHighWeightedInputBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pRead pOperand ctx base map dst fr fuel a b depth : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (selectorHighWeightedInputJobBody pRead))
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hBase : μ ctx = (base : ℤ)) (hMapBase : μ (ctx+1) = (map : ℤ)) :
    let count := (a*b)^depth
    let rank := @finFunctionFinEquiv (a*b) depth
    (map+count ≤ fr) → (base+7*count ≤ fr) → (dst+count ≤ fr) →
    Apart ctx 2 dst count → Apart map count dst count → Apart base (7*count) dst count →
    (∀ word, μ (map+(rank word).val) = (selectorTensorRowMajor word : ℤ)+1) →
    (∀ j < count, |value j| ≤ lim.word) →
    (∀ j < count, ∀ mem, (∀ z < fr, Outside dst count z → mem z = μ z) →
      Meets lim P pOperand (d+3) ((List.range 7).map fun k => μ (base+7*j+k))
        mem fuel (fun ret out => ret = value j ∧ Kept mem out fr)) →
    Meets lim P entry d [count,dst,1,ctx] μ
      (walshDenseSweepTime count (walshWeightedReadJobTime fuel+18))
      (fun ret out => ret = (count : ℤ) ∧
        (∀ word, out (dst+(rank word).val) = value (selectorTensorRowMajor word)) ∧
        ∀ z < fr, Outside dst count z → out z = μ z) := by
  intro count rank hMap hRows hDst hCtxApart hMapApart hRowsApart hPermutation hBound hOperand
  let atRank (i : ℕ) := if hi : i < count then value (selectorTensorRowMajor (rank.symm ⟨i,hi⟩)) else 0
  have hEval (word : Fin depth → Fin (a*b)) : atRank (rank word).val =
      value (selectorTensorRowMajor word) := by
    have hi : (rank word).val < count := (rank word).isLt
    simp only [atRank,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
  refine (walshDenseSweep_meets (fun i _ => atRank i) (fun _ => True) he (by omega)
    hSpace hFr (by simpa only [Nat.mul_one] using hDst) (by decide) (by omega)
    (fun _ _ _ => trivial) (tick := walshWeightedReadJobTime fuel+18) ?_).mono le_rfl ?_
  · intro i hi mem hFrame
    have hPres : ∀ z < fr, Outside dst count z → mem z = μ z := by
      intro z hz ho
      exact hFrame z hz (by simpa only [Nat.mul_one]) trivial
    let word := rank.symm ⟨i,hi⟩
    let j := selectorTensorRowMajor word
    have hRank : (rank word).val = i := by simp [word]
    have hj : j < count := selectorTensorRowMajor_lt word
    have hiMap : mem (map+i) = (j : ℤ)+1 := by
      rw [hPres _ (by omega) (selectorHighInputOutside hMapApart hi),← hRank]
      exact hPermutation word
    have hBaseKeep : mem ctx = (base : ℤ) := by
      have h := hPres (ctx+0) (by omega) (selectorHighInputOutside hCtxApart (by decide : 0 < 2))
      simpa only [Nat.add_zero,hBase] using h
    have hMapKeep : mem (ctx+1) = (map : ℤ) :=
      (hPres _ (by omega) (selectorHighInputOutside hCtxApart (by decide : 1 < 2))).trans hMapBase
    have hDescriptor : (List.range 7).map (fun k => mem (base+7*j+k)) =
        (List.range 7).map (fun k => μ (base+7*j+k)) := by
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range.mp hk
      have hoff : 7*j+k < 7*count := by omega
      rw [Nat.add_assoc]
      exact hPres _ (by omega) (selectorHighInputOutside hRowsApart hoff)
    have hOp := hOperand j hj mem hPres
    rw [← hDescriptor] at hOp
    have hOne := walshWeightedReadJob_meets (dst := dst+i) hRead (by omega) hSpace hFr
      (by omega) (by omega) hSmall (hBound j hj) hOp
    have hRun := selectorHighWeightedInputJob_meets hJob (by omega) hSpace (by omega)
      (by omega) (by omega) hBaseKeep hMapKeep hiMap (by omega) hOne
    simp only [Nat.mul_one]
    refine hRun.mono le_rfl ?_
    intro ret out ⟨_,hAt,hKeep⟩
    refine ⟨?_,?_⟩
    · intro f hf
      have hf' : f = 0 := by omega
      simpa [atRank,hi,hf',j,word] using hAt
    · intro z hz ho _
      apply hKeep z hz
      unfold Outside at ho
      omega
  · intro ret out hOut
    refine ⟨hOut.1,?_,?_⟩
    · intro word
      simpa only [Nat.add_zero,Nat.mul_one,hEval] using hOut.2.1 _ (rank word).isLt 0 (by decide)
    · intro z hz ho
      exact hOut.2.2 z hz (by simpa only [Nat.mul_one]) trivial

/-- Generate the tensor-to-row-major permutation in RAM and then
materialize the packed weighted inputs. The coefficient products remain
the responsibility of the existing rectangular kernel. -/
def selectorHighWeightedInputBody (pGenerate pSweep : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,k 0,v 4] 8 ;;
  .call pSweep [v 5,v 6,k 1,v 7] 0

def selectorHighWeightedInputTime (a b depth fuel : ℕ) : ℕ :=
  selectorTensorMapGenerateTime a b depth+
    walshDenseSweepTime ((a*b)^depth) (walshWeightedReadJobTime fuel+18)+25

theorem selectorHighWeightedInput_meets {lim : Limits} {P : Program}
    {d entry pGenerate pStage pRow pCopy pSweep pJob pRead pOperand ctx base map dst fr fuel a b depth : ℕ}
    {μ : ℕ → ℤ} (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighWeightedInputBody pGenerate pSweep))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hSweep : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (selectorHighWeightedInputJobBody pRead))
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (ha : 0 < a) (hb : 0 < b) (hN : (depth : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hBase : μ ctx = (base : ℤ)) (hMapBase : μ (ctx+1) = (map : ℤ)) :
    let count := (a*b)^depth
    (map+count ≤ fr) → (base+7*count ≤ fr) → (dst+count ≤ fr) →
    Apart ctx 2 dst count → Apart map count dst count → Apart base (7*count) dst count →
    Apart ctx 2 map count → Apart base (7*count) map count →
    (∀ j < count, |value j| ≤ lim.word) →
    (∀ j < count, ∀ mem, (∀ z < fr, Outside map count z → Outside dst count z → mem z = μ z) →
      Meets lim P pOperand (d+4) ((List.range 7).map fun k => μ (base+7*j+k))
        mem fuel (fun ret out => ret = value j ∧ Kept mem out fr)) →
    Meets lim P entry d [depth,a,b,b^depth,map,count,dst,ctx] μ
      (selectorHighWeightedInputTime a b depth fuel)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ word : Fin depth → Fin (a*b),
          out (dst+(finFunctionFinEquiv word).val) = value (selectorTensorRowMajor word)) ∧
        ∀ z < fr, Outside map count z → Outside dst count z → out z = μ z) := by
  intro count hMap hRows hDst hCtxDst hMapDst hRowsDst hCtxMap hRowsMap hValue hOperand
  have hCount : count ≤ lim.space := by omega
  have hMapRun := selectorTensorMapGenerate_meets (d := d+1) (src := 0) (μ := μ)
    hGenerate hStage hRow hCopy ha hb hN hA hB hAB (hMap.trans hFr)
    (by simpa using hCount) hSpace (by omega)
  apply Meets.of_body he
  unfold selectorHighWeightedInputBody selectorHighWeightedInputTime
  refine Ends.callToThen hMapRun ?_ (by light_side) (by omega) ?_
  swap
  · change 8 + selectorTensorMapGenerateTime a b depth ≤ _
    omega
  rintro ret mid ⟨hPermutation,hKeep⟩
  have hCtxBase : mid ctx = (base : ℤ) := by
    have h := hKeep (ctx+0) (selectorHighInputOutside hCtxMap (by decide : 0 < 2))
    simpa only [Nat.add_zero,hBase] using h
  have hCtxMapBase : mid (ctx+1) = (map : ℤ) :=
    (hKeep _ (selectorHighInputOutside hCtxMap (by decide : 1 < 2))).trans hMapBase
  have hPackedMap (word : Fin depth → Fin (a*b)) :
      mid (map+(finFunctionFinEquiv word).val) = (selectorTensorRowMajor word : ℤ)+1 := by
    rw [hPermutation _ (finFunctionFinEquiv word).isLt,selectorTensorOperandSource_at]
    simp
  have hSweepRun := selectorHighWeightedInputBatch_meets (d := d+1) (fuel := fuel) value hSweep hJob hRead
    (by omega) hSpace hSmall hFr hCtx hCtxBase hCtxMapBase hMap hRows hDst hCtxDst hMapDst hRowsDst
    hPackedMap hValue ?_
  · refine Ends.callTo hSweepRun ?_ ?_ (by omega) ?_
    · intro r out h
      exact ⟨h.1,h.2.1,fun z hz hm hd => (h.2.2 z hz hd).trans (hKeep z hm)⟩
    · constructor
      · intro e he'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
        rcases he' with rfl|rfl|rfl|rfl <;> first | trivial | exact hSmall.trans' (by decide)
      · rfl
    · let sweep := walshDenseSweepTime count (walshWeightedReadJobTime fuel+18)
      let generate := selectorTensorMapGenerateTime a b depth
      change 6+sweep ≤ generate+sweep+25-(8+generate)
      omega
  · intro i hi mem hMem
    have hRun := hOperand i hi mem (fun z hz hm hd => (hMem z hz hd).trans (hKeep z hm))
    have hDesc : (List.range 7).map (fun j => mid (base+7*i+j)) =
        (List.range 7).map (fun j => μ (base+7*i+j)) := by
      apply List.map_congr_left
      intro j hj
      rw [Nat.add_assoc]
      exact hKeep _ (selectorHighInputOutside hRowsMap (by have := List.mem_range.mp hj; omega))
    simpa only [hDesc] using hRun

/-- Map generation and weighted input materialization charge only the
operand volume, times the tile depth and the fixed local arithmetic factors. -/
theorem selectorHighWeightedInputTime_le {a b depth fuel : ℕ} (ha : 0 < a) (hb : 0 < b) :
    selectorHighWeightedInputTime a b depth fuel ≤
      (a*b)^depth*(fuel+223+depth*(a*(94*b+60)+105)) := by
  let count := (a*b)^depth
  have hc : 1 ≤ count := pow_pos (Nat.mul_pos ha hb) _
  have hScale (c : ℕ) : c ≤ c*count := by
    simpa using Nat.mul_le_mul_left c hc
  have hStage : selectorTensorMapStageTime a b count ≤ (a*(94*b+60)+20)*count := by
    unfold selectorTensorMapStageTime
    calc
      _ ≤ a*(b*(19*count+75*count)+60*count)+20*count := by
        gcongr <;> apply hScale
      _ = _ := by ring
  have hMap : selectorTensorMapGenerateTime a b depth ≤
      count*(depth*(a*(94*b+60)+105)+50) := by
    change depth*(selectorTensorMapStageTime a b count+85)+50 ≤ _
    calc
      _ ≤ depth*((a*(94*b+60)+20)*count+85*count)+50*count := by
        gcongr <;> first | exact hStage | apply hScale
      _ = _ := by ring
  unfold selectorHighWeightedInputTime
  have hFinal : selectorTensorMapGenerateTime a b depth+
      (count*(fuel+65+18+40)+25)+25 ≤ count*(fuel+223+depth*(a*(94*b+60)+105)) := by
    calc
      _ ≤ count*(depth*(a*(94*b+60)+105)+50)+
          (count*(fuel+65+18+40)+25*count)+25*count := by
        gcongr <;> first | exact hMap | apply hScale
      _ = count*(fuel+223+depth*(a*(94*b+60)+105)) := by ring
  exact hFinal

/-- Turn the two generated operand regions into the exact input contracts
used by the rectangular tile runner. The row-major read values are
authenticated against the matrices before this handoff. -/
theorem SelectorTileScheduledJob.inputReady_of_weightedInputs {w : ℕ}
    (J : SelectorTileScheduledJob w) {out : ℕ → ℤ} {m : ℤ → BitVec w}
    (left right : ℕ → ℤ)
    (hEncode : ∀ x : ℕ, m (x : ℤ) = BitVec.ofInt w (out x))
    (hLeft : ∀ z : Fin J.p.depth → Fin J.p.leftWidth,
      out (J.p.leftInput+(finFunctionFinEquiv z).val) = left (selectorTensorRowMajor z))
    (hRight : ∀ z : Fin J.p.depth → Fin J.p.rightWidth,
      out (J.p.rightInput+(finFunctionFinEquiv z).val) = right (selectorTensorRowMajor z))
    (hLeftValue : ∀ z : Fin J.p.depth → Fin J.p.leftWidth,
      left (selectorTensorRowMajor z) = selectorTraceReadMatrices J.A J.B (Sum.inl z))
    (hRightValue : ∀ z : Fin J.p.depth → Fin J.p.rightWidth,
      right (selectorTensorRowMajor z) = selectorTraceReadMatrices J.A J.B (Sum.inr z)) :
    (J.p.leftPhase J.h).InputReady J.inputL m ∧
    (J.p.rightPhase J.h).InputReady J.inputR m := by
  constructor
  · intro i hi
    change J.p.leftInput ≤ i ∧ i < J.p.leftInput+J.p.leftWidth^J.p.depth at hi
    let j : Fin (J.p.leftWidth^J.p.depth) := ⟨i-J.p.leftInput,by omega⟩
    let z := finFunctionFinEquiv.symm j
    have hz : J.p.leftInput+(finFunctionFinEquiv z).val = i := by
      simp [z,j,Nat.add_sub_of_le hi.1]
    rw [← hz,hEncode,hLeft,hLeftValue,J.packL]
  · intro i hi
    change J.p.rightInput ≤ i ∧ i < J.p.rightInput+J.p.rightWidth^J.p.depth at hi
    let j : Fin (J.p.rightWidth^J.p.depth) := ⟨i-J.p.rightInput,by omega⟩
    let z := finFunctionFinEquiv.symm j
    have hz : J.p.rightInput+(finFunctionFinEquiv z).val = i := by
      simp [z,j,Nat.add_sub_of_le hi.1]
    rw [← hz,hEncode,hRight,hRightValue,J.packR]

end APSPResearch

end

/-! ### merged from `SelectorHighWeightedDescriptorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOperandRecordExprs : List Expr := [1,2,3,4,5,6,7].map v

/-- Store one descriptor in the weighted reader's exact ABI. -/
def selectorHighOperandRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOperandRecordExprs

def selectorHighOperandRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorHighOperandRecordExprs

theorem selectorHighOperandRecordTime_eq : selectorHighOperandRecordTime = 37 := rfl

theorem selectorHighOperandRecord_meets {lim : Limits} {P : Program}
    {d entry dst normal opposite len powers ctx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ)
    (he : P[entry]? = some selectorHighOperandRecordBody)
    (hDst : dst+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ a ∈ walshWeightedReadWords normal opposite len right run powers ctx, |a| ≤ lim.word) :
    Meets lim P entry d ((dst : ℤ)::walshWeightedReadWords normal opposite len right run powers ctx)
      μ selectorHighOperandRecordTime (fun _ out =>
        Seg out dst (walshWeightedReadWords normal opposite len right run powers ctx) ∧
        SameOutside μ out dst 7) := by
  let words := walshWeightedReadWords normal opposite len right run powers ctx
  let loc := (dst : ℤ)::words
  apply Meets.of_body he
  unfold selectorHighOperandRecordBody selectorHighOperandRecordTime
  have hLen : selectorHighOperandRecordExprs.length = words.length := rfl
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorHighOperandRecordExprs words μ
    hLen (by simpa [selectorHighOperandRecordExprs] using hDst) hSpace
    (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hw := hWords (words.get ⟨i,by omega⟩) (List.get_mem _ _)
    have hi' : i < 7 := hi
    interval_cases i <;> light_side [selectorHighOperandRecordExprs,walshWeightedReadWords,loc,words]
  · intro out h
    exact ⟨h.1,h.2⟩

/-- Expand one compact normal-axis record against the opposite-axis
catalogue. The four invariant controls are read from the caller frame. -/
def selectorHighOperandRowBody (pRecord : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pRecord [v 3 +' k 7 *' v 9,v 0,M (v 2 +' v 9),v 4,v 5,v 6,v 7,v 8] 10) ;;
  .set 0 (k 0)

def selectorHighOperandRowTime (cols : ℕ) : ℕ := 100*cols+20

theorem selectorHighOperandRow_meets {lim : Limits} {P : Program}
    {d entry pRecord normal cols colPtr dst len powers ctx : ℕ} {μ : ℕ → ℤ}
    (opposite : ℕ → ℕ) (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorHighOperandRowBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d < lim.depth)
    (hCol : colPtr+cols ≤ lim.space) (hDst : dst+7*cols ≤ lim.space)
    (hApart : Apart colPtr cols dst (7*cols))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hColData : ∀ j < cols, μ (colPtr+j) = (opposite j : ℤ))
    (hWords : ∀ j < cols, ∀ a ∈ walshWeightedReadWords normal (opposite j) len right run powers ctx,
      |a| ≤ lim.word) :
    Meets lim P entry d [normal,cols,colPtr,dst,len,walshLocatorBitWord right,run,powers,ctx]
      μ (selectorHighOperandRowTime cols) (fun _ out =>
        (∀ j < cols, Seg out (dst+7*j) (walshWeightedReadWords normal (opposite j) len right run powers ctx)) ∧
        SameOutside μ out dst (7*cols)) := by
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < n, Seg mem (dst+7*j) (walshWeightedReadWords normal (opposite j) len right run powers ctx)) ∧
    SameOutside μ mem dst (7*cols)
  have hColsWord : (cols : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOperandRowBody selectorHighOperandRowTime
  refine Ends.next (100*cols+10) (Ends.forScratch [10] inv cols 90
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_ (by simp) (by simp)
    hColsWord ?_) ?_
  · intro i loc mem hi hInv
    have hColVal : mem (colPtr+i) = (opposite i : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hColData _ hi]
    have hAddr : ((colPtr : ℤ)+(i : ℤ)).toNat = colPtr+i := by omega
    have hRun := selectorHighOperandRecord_meets (d := d+1) (dst := dst+7*i) (μ := mem)
      right run hRecord (by omega) hSpace (hWords i hi)
    refine Ends.callTo hRun ?_ (by light_side [hAddr,hColVal,walshWeightedReadWords,Nat.cast_add,Nat.cast_mul]) hDepth
      (by rw [selectorHighOperandRecordTime_eq]; light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases hEq : j = i
      · simpa [hEq] using hOut.1
      · apply (hInv.1 j (by omega)).congr
        intro x hx
        have hx' : x < 7 := hx
        exact hOut.2 _ (by unfold Outside; omega)
    · intro z hz
      have ho : Outside (dst+7*i) 7 z := by unfold Outside at *; omega
      exact (hOut.2 z ho).trans (hInv.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left cols (show 1+90+7 ≤ 100 by omega)
    omega
  · omega

/-- Bulk expansion of the two occupied operand axes. The nested loops
visit exactly the cells of this rectangular operand, in row-major order. -/
def selectorHighOperandDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 10 (v 0)
    (.call pRow [M (v 2 +' v 10),v 1,v 3,v 4 +' v 10 *' (k 7 *' v 1),v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)

def selectorHighOperandDescriptorsTime (rows cols : ℕ) : ℕ :=
  rows*(selectorHighOperandRowTime cols+60)+25

theorem selectorHighOperandDescriptors_meets {lim : Limits} {P : Program}
    {d entry pRow pRecord rows cols rowPtr colPtr dst len powers ctx : ℕ} {μ : ℕ → ℤ}
    (normal opposite : ℕ → ℕ) (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorHighOperandDescriptorsBody pRow))
    (hRow : P[pRow]? = some (selectorHighOperandRowBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d+1 < lim.depth)
    (hRowFit : rowPtr+rows ≤ lim.space) (hColFit : colPtr+cols ≤ lim.space)
    (hDst : dst+7*(rows*cols) ≤ lim.space)
    (hRowApart : Apart rowPtr rows dst (7*(rows*cols)))
    (hColApart : Apart colPtr cols dst (7*(rows*cols)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRowData : ∀ i < rows, μ (rowPtr+i) = (normal i : ℤ))
    (hColData : ∀ j < cols, μ (colPtr+j) = (opposite j : ℤ))
    (hWords : ∀ i < rows, ∀ j < cols,
      ∀ a ∈ walshWeightedReadWords (normal i) (opposite j) len right run powers ctx, |a| ≤ lim.word) :
    Meets lim P entry d [rows,cols,rowPtr,colPtr,dst,len,walshLocatorBitWord right,run,powers,ctx]
      μ (selectorHighOperandDescriptorsTime rows cols) (fun _ out =>
        (∀ i < rows, ∀ j < cols, Seg out (dst+7*(i*cols+j))
          (walshWeightedReadWords (normal i) (opposite j) len right run powers ctx)) ∧
        SameOutside μ out dst (7*(rows*cols))) := by
  let span := 7*cols
  have hTotal : rows*span = 7*(rows*cols) := by dsimp [span]; ring
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, ∀ j < cols, Seg mem (dst+i*span+7*j)
      (walshWeightedReadWords (normal i) (opposite j) len right run powers ctx)) ∧
    SameOutside μ mem dst (rows*span)
  have hDstSpan : dst+rows*span ≤ lim.space := hTotal ▸ hDst
  have hRowSep : Apart rowPtr rows dst (rows*span) := hTotal ▸ hRowApart
  have hColSep : Apart colPtr cols dst (rows*span) := hTotal ▸ hColApart
  have hRowsWord : (rows : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOperandDescriptorsBody selectorHighOperandDescriptorsTime
  refine Ends.next (rows*(selectorHighOperandRowTime cols+60)+10)
    (Ends.forScratch [11] inv rows (selectorHighOperandRowTime cols+50)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_ (by simp) (by simp)
      hRowsWord ?_) ?_
  · intro i loc mem hi hInv
    have hNext := Nat.mul_le_mul_right span (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hNext
    have hDstRow : dst+i*span+span ≤ lim.space := by omega
    have hColRow : Apart colPtr cols (dst+i*span) span := by
      unfold Apart at *
      omega
    have hNormal : mem (rowPtr+i) = (normal i : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hRowData _ hi]
    have hColPres (j : ℕ) (hj : j < cols) : mem (colPtr+j) = (opposite j : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hColData _ hj]
    have hRun := selectorHighOperandRow_meets (d := d+1) (dst := dst+i*span) (μ := mem)
      opposite right run hRow hRecord (by omega) hColFit hDstRow hColRow hSpace hSmall
      hColPres (hWords i hi)
    have hiPtr : ((rowPtr : ℤ)+(i : ℤ)).toNat = rowPtr+i := by omega
    have hSpanLe : span ≤ lim.space := by omega
    have hSpanWord : (7 : ℤ)*cols ≤ lim.word := by
      have h : (span : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hIndexWord : (i : ℤ)*(7*(cols : ℤ)) ≤ lim.word := by
      have h : ((i*span : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hAddrWord : (dst : ℤ)+(i : ℤ)*(7*(cols : ℤ)) ≤ lim.word := by
      have h : ((dst+i*span : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hLower : 0 ≤ (7 : ℤ)*cols := by positivity
    have hLower' : 0 ≤ (i : ℤ)*(7*(cols : ℤ)) := by positivity
    refine Ends.callTo hRun ?_ (by light_side [hiPtr,hNormal,span,Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro r hr j hj
      by_cases hEq : r = i
      · simpa only [hEq] using hOut.1 j hj
      · have hEarlier := Nat.mul_le_mul_right span (show r+1 ≤ i by omega)
        rw [Nat.succ_mul] at hEarlier
        apply (hInv.1 r (by omega) j hj).congr
        intro z hz
        have hz' : z < 7 := hz
        exact hOut.2 _ (by
          unfold Outside
          left
          have hs : 7*j+z < span := by dsimp [span]; omega
          omega)
    · intro z hz
      have ho : Outside (dst+i*span) span z := by unfold Outside at *; omega
      exact (hOut.2 z ho).trans (hInv.2 z hz)
  · intro loc mem h
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨?_,hTotal ▸ h.2⟩
    intro i hi j hj
    rw [show dst+7*(i*cols+j) = dst+i*span+7*j by dsimp [span]; ring]
    exact h.1 i hi j hj
  · intro
    light_side
  · simp only [Expr.cost]
    have hf := Nat.mul_le_mul_left rows (show 1+(selectorHighOperandRowTime cols+50)+7 ≤
      selectorHighOperandRowTime cols+60 by omega)
    omega
  · omega

/-- The descriptor generator visits one cell per operand matrix location. -/
theorem selectorHighOperandDescriptorsTime_le {rows cols : ℕ} (hc : 0 < cols) :
    selectorHighOperandDescriptorsTime rows cols ≤ 180*(rows*cols)+25 := by
  unfold selectorHighOperandDescriptorsTime selectorHighOperandRowTime
  have h : 100*cols+20+60 ≤ 180*cols := by omega
  calc
    _ ≤ rows*(180*cols)+25 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring

/-- The row and column consumed by the tensor runner pick the emitted
descriptor at precisely the row-major lookup index. -/
theorem selectorHighOperandDescriptors_atTensor {a b depth dst len powers ctx : ℕ}
    {mem : ℕ → ℤ} (normal opposite : ℕ → ℕ) (right : Bool) (run : ℤ)
    (hLoad : ∀ i < a^depth, ∀ j < b^depth, Seg mem (dst+7*(i*b^depth+j))
      (walshWeightedReadWords (normal i) (opposite j) len right run powers ctx))
    (word : Fin depth → Fin (a*b)) :
    let row := (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val
    let col := (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val
    (List.range 7).map (fun k => mem (dst+7*selectorTensorRowMajor word+k)) =
      walshWeightedReadWords (normal row) (opposite col) len right run powers ctx := by
  intro row col
  have hr : row < a^depth := (finFunctionFinEquiv
    (fun s => (finProdFinEquiv.symm (word s)).1)).isLt
  have hc : col < b^depth := (finFunctionFinEquiv
    (fun s => (finProdFinEquiv.symm (word s)).2)).isLt
  have h := hLoad row hr col hc
  apply List.ext_getElem
  · rfl
  · intro k h1 h2
    simp only [List.getElem_map,List.getElem_range]
    exact h.get h2

end APSPResearch

end

/-! ### merged from `SelectorLowWeightedDescriptorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Classical APSP.PriceCertificate

/-- A private input block varies the normal locator along its base-four
axis and uses one opposite locator for the entire block. -/
def selectorLowOperandRowBody (pRecord : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pRecord [v 3 +' k 7 *' v 9,M (v 2 +' v 9),v 0,v 4,v 5,v 6,v 7,v 8] 10) ;;
  .set 0 (k 0)

theorem selectorLowOperandRow_meets {lim : Limits} {P : Program}
    {d entry pRecord opposite cols colPtr dst len powers ctx : ℕ} {μ : ℕ → ℤ}
    (normal : ℕ → ℕ) (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorLowOperandRowBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d < lim.depth)
    (hCol : colPtr+cols ≤ lim.space) (hDst : dst+7*cols ≤ lim.space)
    (hApart : Apart colPtr cols dst (7*cols))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hColData : ∀ j < cols, μ (colPtr+j) = (normal j : ℤ))
    (hWords : ∀ j < cols, ∀ a ∈ walshWeightedReadWords (normal j) opposite len right run powers ctx,
      |a| ≤ lim.word) :
    Meets lim P entry d [opposite,cols,colPtr,dst,len,walshLocatorBitWord right,run,powers,ctx]
      μ (selectorHighOperandRowTime cols) (fun _ out =>
        (∀ j < cols, Seg out (dst+7*j) (walshWeightedReadWords (normal j) opposite len right run powers ctx)) ∧
        SameOutside μ out dst (7*cols)) := by
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < n, Seg mem (dst+7*j) (walshWeightedReadWords (normal j) opposite len right run powers ctx)) ∧
    SameOutside μ mem dst (7*cols)
  have hColsWord : (cols : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowOperandRowBody selectorHighOperandRowTime
  refine Ends.next (100*cols+10) (Ends.forScratch [10] inv cols 90
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_ (by simp) (by simp)
    hColsWord ?_) ?_
  · intro i loc mem hi hInv
    have hColVal : mem (colPtr+i) = (normal i : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hColData _ hi]
    have hAddr : ((colPtr : ℤ)+(i : ℤ)).toNat = colPtr+i := by omega
    have hRun := selectorHighOperandRecord_meets (d := d+1) (dst := dst+7*i) (μ := mem)
      right run hRecord (by omega) hSpace (hWords i hi)
    refine Ends.callTo hRun ?_ (by light_side [hAddr,hColVal,walshWeightedReadWords,Nat.cast_add,Nat.cast_mul]) hDepth
      (by rw [selectorHighOperandRecordTime_eq]; light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases hEq : j = i
      · simpa [hEq] using hOut.1
      · apply (hInv.1 j (by omega)).congr
        intro x hx
        have hx' : x < 7 := hx
        exact hOut.2 _ (by unfold Outside; omega)
    · intro z hz
      have ho : Outside (dst+7*i) 7 z := by unfold Outside at *; omega
      exact (hOut.2 z ho).trans (hInv.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left cols (show 1+90+7 ≤ 100 by omega)
    omega
  · omega

/-- Translate a generated record into the exact list loaded by the weighted
input reader. -/
theorem selectorLowOperandRecordArgs_of_seg
    {μ : ℕ → ℤ} {base normal opposite len powers ctx : ℕ} {right : Bool} {run : ℤ}
    (h : Seg μ base (walshWeightedReadWords normal opposite len right run powers ctx)) :
    (List.range 7).map (fun j => μ (base+j)) =
      walshWeightedReadWords normal opposite len right run powers ctx := by
  apply List.ext_getElem
  · rfl
  · intro j hj hword
    simp only [List.getElem_map,List.getElem_range]
    exact h.get hword

/-- Sweep the opposite locator list and its matching rows of normal locator pointers. -/
def selectorLowOperandDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 10 (v 0)
    (.call pRow [M (v 2 +' v 10),v 1,v 3 +' v 10 *' v 1,v 4 +' v 10 *' (k 7 *' v 1),v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)

theorem selectorLowOperandDescriptors_meets {lim : Limits} {P : Program}
    {d entry pRow pRecord rows cols rowPtr colPtr dst len powers ctx : ℕ} {μ : ℕ → ℤ}
    (opposite : ℕ → ℕ) (normal : ℕ → ℕ → ℕ) (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorLowOperandDescriptorsBody pRow))
    (hRow : P[pRow]? = some (selectorLowOperandRowBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d+1 < lim.depth)
    (hRowFit : rowPtr+rows ≤ lim.space) (hColFit : colPtr+rows*cols ≤ lim.space)
    (hDst : dst+7*(rows*cols) ≤ lim.space)
    (hRowApart : Apart rowPtr rows dst (7*(rows*cols)))
    (hColApart : Apart colPtr (rows*cols) dst (7*(rows*cols)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRowData : ∀ i < rows, μ (rowPtr+i) = (opposite i : ℤ))
    (hColData : ∀ i < rows, ∀ j < cols, μ (colPtr+i*cols+j) = (normal i j : ℤ))
    (hWords : ∀ i < rows, ∀ j < cols,
      ∀ a ∈ walshWeightedReadWords (normal i j) (opposite i) len right run powers ctx, |a| ≤ lim.word) :
    Meets lim P entry d [rows,cols,rowPtr,colPtr,dst,len,walshLocatorBitWord right,run,powers,ctx]
      μ (selectorHighOperandDescriptorsTime rows cols) (fun _ out =>
        (∀ i < rows, ∀ j < cols, Seg out (dst+7*(i*cols+j))
          (walshWeightedReadWords (normal i j) (opposite i) len right run powers ctx)) ∧
        SameOutside μ out dst (7*(rows*cols))) := by
  let span := 7*cols
  have hTotal : rows*span = 7*(rows*cols) := by dsimp [span]; ring
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, ∀ j < cols, Seg mem (dst+i*span+7*j)
      (walshWeightedReadWords (normal i j) (opposite i) len right run powers ctx)) ∧
    SameOutside μ mem dst (rows*span)
  have hDstSpan : dst+rows*span ≤ lim.space := hTotal ▸ hDst
  have hRowSep : Apart rowPtr rows dst (rows*span) := hTotal ▸ hRowApart
  have hColSep : Apart colPtr (rows*cols) dst (rows*span) := hTotal ▸ hColApart
  have hRowsWord : (rows : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowOperandDescriptorsBody selectorHighOperandDescriptorsTime
  refine Ends.next (rows*(selectorHighOperandRowTime cols+60)+10)
    (Ends.forScratch [11] inv rows (selectorHighOperandRowTime cols+52)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_ (by simp) (by simp)
      hRowsWord ?_) ?_
  · intro i loc mem hi hInv
    have hNext := Nat.mul_le_mul_right span (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hNext
    have hDstRow : dst+i*span+span ≤ lim.space := by omega
    have hColNext := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hColNext
    have hColRowFit : colPtr+i*cols+cols ≤ lim.space := by omega
    have hColRow : Apart (colPtr+i*cols) cols (dst+i*span) span := by
      unfold Apart at *
      omega
    have hNormal : mem (rowPtr+i) = (opposite i : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hRowData _ hi]
    have hColPres (j : ℕ) (hj : j < cols) : mem (colPtr+i*cols+j) = (normal i j : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega),hColData _ hi _ hj]
    have hRun := selectorLowOperandRow_meets (d := d+1) (dst := dst+i*span) (μ := mem)
      (normal i) right run hRow hRecord (by omega) hColRowFit hDstRow hColRow hSpace hSmall
      hColPres (hWords i hi)
    have hiPtr : ((rowPtr : ℤ)+(i : ℤ)).toNat = rowPtr+i := by omega
    have hSpanLe : span ≤ lim.space := by omega
    have hSpanWord : (7 : ℤ)*cols ≤ lim.word := by
      have h : (span : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hIndexWord : (i : ℤ)*(7*(cols : ℤ)) ≤ lim.word := by
      have h : ((i*span : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hAddrWord : (dst : ℤ)+(i : ℤ)*(7*(cols : ℤ)) ≤ lim.word := by
      have h : ((dst+i*span : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hLower : 0 ≤ (7 : ℤ)*cols := by positivity
    have hLower' : 0 ≤ (i : ℤ)*(7*(cols : ℤ)) := by positivity
    have hColOffset : 0 ≤ (i : ℤ)*(cols : ℤ) := by positivity
    have hColAddrWord : (colPtr : ℤ)+(i : ℤ)*(cols : ℤ) ≤ lim.word := by
      have h : ((colPtr+i*cols : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    refine Ends.callTo hRun ?_ (by light_side [hiPtr,hNormal,span,Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro r hr j hj
      by_cases hEq : r = i
      · simpa only [hEq] using hOut.1 j hj
      · have hEarlier := Nat.mul_le_mul_right span (show r+1 ≤ i by omega)
        rw [Nat.succ_mul] at hEarlier
        apply (hInv.1 r (by omega) j hj).congr
        intro z hz
        have hz' : z < 7 := hz
        exact hOut.2 _ (by
          unfold Outside
          left
          have hs : 7*j+z < span := by dsimp [span]; omega
          omega)
    · intro z hz
      have ho : Outside (dst+i*span) span z := by unfold Outside at *; omega
      exact (hOut.2 z ho).trans (hInv.2 z hz)
  · intro loc mem h
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨?_,hTotal ▸ h.2⟩
    intro i hi j hj
    rw [show dst+7*(i*cols+j) = dst+i*span+7*j by dsimp [span]; ring]
    exact h.1 i hi j hj
  · intro
    light_side
  · simp only [Expr.cost]
    have hf := Nat.mul_le_mul_left rows (show 1+(selectorHighOperandRowTime cols+52)+7 ≤
      selectorHighOperandRowTime cols+60 by omega)
    omega
  · omega

/-- A block's descriptor base agrees with the affine pointer generated in
the outer context table. -/
theorem selectorLowOperandDescriptors_atBlock {rows cols dst len powers ctx : ℕ}
    {mem : ℕ → ℤ} (opposite : ℕ → ℕ) (normal : ℕ → ℕ → ℕ)
    (right : Bool) (run : ℤ)
    (hLoad : ∀ a < rows, ∀ i < cols, Seg mem (dst+7*(a*cols+i))
      (walshWeightedReadWords (normal a i) (opposite a) len right run powers ctx))
    {a i : ℕ} (ha : a < rows) (hi : i < cols) :
    (List.range 7).map (fun j => mem (dst+(7*cols)*a+7*i+j)) =
      walshWeightedReadWords (normal a i) (opposite a) len right run powers ctx := by
  rw [show dst+(7*cols)*a+7*i = dst+7*(a*cols+i) by ring]
  exact selectorLowOperandRecordArgs_of_seg (hLoad a ha i hi)

/-- Materialize the weighted records and immediately consume them through
the outer-bin builder. The descriptor stride is seven words per raw cell. -/
def selectorLowDescriptorBuildBody (pDescriptors pBuild : ℕ) : Stmt :=
  .call pDescriptors [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 21 ;;
  .call pBuild [v 10,v 11,v 0,v 12,v 13,v 14,v 15,v 4,k 7 *' v 1,
    v 16,v 17,v 18,v 1,v 19,v 20] 0

theorem selectorLowDescriptorBuild_meets {lim : Limits} {P : Program}
    {d entry pDescriptors pBuild pRow pRecord count rowPtr colPtr descriptor len readPowers ctx
      context base rsrc rdst M stride src dst powers time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (opposite : ℕ → ℕ) (normal : ℕ → ℕ → ℕ) (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorLowDescriptorBuildBody pDescriptors pBuild))
    (hDescriptors : P[pDescriptors]? = some (selectorLowOperandDescriptorsBody pRow))
    (hRow : P[pRow]? = some (selectorLowOperandRowBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d+2 < lim.depth)
    (hRowFit : rowPtr+count ≤ lim.space) (hColFit : colPtr+count*4^M ≤ lim.space)
    (hDst : descriptor+7*(count*4^M) ≤ lim.space)
    (hRowApart : Apart rowPtr count descriptor (7*(count*4^M)))
    (hColApart : Apart colPtr (count*4^M) descriptor (7*(count*4^M)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hStep : ((7*4^M : ℕ) : ℤ) ≤ lim.word)
    (hRowData : ∀ a < count, μ (rowPtr+a) = (opposite a : ℤ))
    (hColData : ∀ a < count, ∀ i < 4^M, μ (colPtr+a*4^M+i) = (normal a i : ℤ))
    (hWords : ∀ a < count, ∀ i < 4^M,
      ∀ w ∈ walshWeightedReadWords (normal a i) (opposite a) len right run readPowers ctx,
        |w| ≤ lim.word)
    (hBuild : ∀ mid,
      (∀ a < count, ∀ i < 4^M,
        (List.range 7).map (fun j => mid (descriptor+(7*4^M)*a+7*i+j)) =
          walshWeightedReadWords (normal a i) (opposite a) len right run readPowers ctx) →
      SameOutside μ mid descriptor (7*(count*4^M)) →
      Meets lim P pBuild (d+1)
        [context,base,count,rsrc,rdst,M,stride,descriptor,((7*4^M : ℕ) : ℤ),src,dst,powers,
          ((4^M : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] mid time post) :
    Meets lim P entry d [count,((4^M : ℕ) : ℤ),rowPtr,colPtr,descriptor,len,
      walshLocatorBitWord right,run,readPowers,ctx,context,base,rsrc,rdst,M,stride,src,dst,powers,
      ((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (selectorHighOperandDescriptorsTime count (4^M)+time+90) post := by
  have hMul : (7 : ℤ)*((4^M : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hStep
  have hNonnegative : 0 ≤ (7 : ℤ)*((4^M : ℕ) : ℤ) := by positivity
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hMul hNonnegative
  have hWrite := selectorLowOperandDescriptors_meets (d := d+1) opposite normal right run
    hDescriptors hRow hRecord (by omega) hRowFit hColFit hDst hRowApart hColApart
    hSpace hSmall hRowData hColData hWords
  apply Meets.of_body he
  unfold selectorLowDescriptorBuildBody
  refine Ends.callToThen hWrite ?_ (by light_side) (by omega) (by light_time)
  intro ret mid hMid
  have hArgs (a : ℕ) (ha : a < count) (i : ℕ) (hi : i < 4^M) :=
    selectorLowOperandDescriptors_atBlock opposite normal right run hMid.1 ha hi
  exact Ends.callTo (hBuild mid hArgs hMid.2) (fun _ _ h => h)
    (by light_side [Nat.cast_mul,Nat.cast_pow]) (by omega) (by light_time)

/-- All metadata, routing and accumulation costs are linear in the same
raw-cell inventory for the minimal degree stride. -/
theorem selectorLowDescriptorBuildTime_le (count M fuel : ℕ) (blockFuel : ℕ → ℕ)
    (hFuel : ∀ a < count, blockFuel a ≤ fuel) :
    selectorHighOperandDescriptorsTime count (4^M)+
      (115*count+((∑ a ∈ Finset.range count, (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (blockFuel a) (2^M*(M+1))+55+155))+5)+80)+90 ≤
      count*4^M*(fuel+1395)+200 := by
  have hPos : 0 < (4 : ℕ)^M := by positivity
  have hDesc := selectorHighOperandDescriptorsTime_le (rows := count) hPos
  have hEach (a : ℕ) (ha : a ∈ Finset.range count) :
      selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (blockFuel a) (2^M*(M+1))+55+155 ≤
        4^M*(fuel+1100) := by
    have hRun := (selectorLowPrivateRoutedBinsTime_le M (blockFuel a)).trans
      (Nat.mul_le_mul_left (4^M) (Nat.add_le_add_right (hFuel a (Finset.mem_range.mp ha)) 945))
    rw [show fuel+1100 = fuel+945+155 by omega,Nat.mul_add (4^M) (fuel+945) 155]
    omega
  have hSum := Finset.sum_le_sum hEach
  simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at hSum
  have hCount : count ≤ count*4^M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left count (show 1 ≤ 4^M by omega)
  rw [← Nat.mul_assoc] at hSum
  rw [Nat.mul_add (count*4^M) fuel 1100] at hSum
  rw [Nat.mul_add (count*4^M) fuel 1395]
  omega

/-- Charge concrete weighted lookup and private-channel construction
to the same inventory of base-four cells. -/
theorem selectorLowConcreteDescriptorBuildTime_logSq_le
    {n count M k maskLevels bits maskScale bitScale : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1)) :
    selectorHighOperandDescriptorsTime count (4^M)+
      (115*count+((∑ _a ∈ Finset.range count, (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (walshConcreteLocatorWeightedTime M k maskLevels bits)
          (2^M*(M+1))+55+155))+5)+80)+90 ≤
      count*4^M*((9500+140*maskScale+216*bitScale)*(Nat.log 2 n+1)^2+1395)+200 := by
  exact selectorLowDescriptorBuildTime_le count M _
    (fun _ => walshConcreteLocatorWeightedTime M k maskLevels bits)
    (fun _ _ => walshConcreteLocatorWeightedTime_logSq_le hM hk hMask hBits)

/-- A generated descriptor invokes the physical reader with the original
locator words and powers, even after earlier raw cells have been written. -/
theorem selectorLowWeightedPhysicalLookup_meets {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pRelay descriptor cell normalPtr oppositePtr powers ctx
      fr M k goodFuel relayFuel rawBase rawCount : ℕ}
    {μ mem : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hRead : P[pRead]? = some (walshPhysicalOperandRelayBody pRelay))
    (hDepth : d+1 < lim.depth)
    (hDescriptor : (List.range 7).map (fun j => μ (descriptor+7*cell+j)) =
      walshWeightedReadWords normalPtr oppositePtr (M+k) right run powers ctx)
    (hSame : ∀ i < fr, Outside rawBase rawCount i → mem i = μ i)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hNFits : normalPtr+(M+k) ≤ fr) (hOFits : oppositePtr+(M+k) ≤ fr)
    (hPowFits : powers+(M+k)+1 ≤ fr) (hCtx : ctx+30 ≤ fr)
    (hNSep : Apart normalPtr (M+k) rawBase rawCount)
    (hOSep : Apart oppositePtr (M+k) rawBase rawCount)
    (hPowSep : Apart powers (M+k+1) rawBase rawCount)
    (hCtxSep : Apart ctx 30 rawBase rawCount)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 30 ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hGood : Meets lim P pGood (d+1) [normalPtr,((M+k : ℕ) : ℤ),ctx] mem goodFuel
      (fun ret out => ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = mem))
    (hRelay : walshGlobalGood good normal → Meets lim P pRelay (d+2)
      (walshPhysicalOperandRelayArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      mem relayFuel (fun ret out =>
        ret = walshGlobalRead right good Γ Ξ band normal opposite ∧ Kept mem out fr)) :
    Meets lim P entry d ((List.range 7).map fun j => μ (descriptor+7*cell+j)) mem
      (2*walshRawCountTime (M+k)+goodFuel+walshPhysicalOperandRelayTime relayFuel+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
        Kept mem out fr) := by
  have hN' (j : Fin (M+k)) : mem (normalPtr+j.val) = ((normal j).val : ℤ) := by
    rw [hSame _ (by omega) (by unfold Apart Outside at *; omega),hN j]
  have hO' (j : Fin (M+k)) : mem (oppositePtr+j.val) = ((opposite j).val : ℤ) := by
    rw [hSame _ (by omega) (by unfold Apart Outside at *; omega),hO j]
  have hPow' (j : ℕ) (hj : j ≤ M+k) : mem (powers+j) = (2 : ℤ)^j := by
    rw [hSame _ (by omega) (by unfold Apart Outside at *; omega),hPow j hj]
  have hCtx' (i : ℕ) (hi : i < 30) : mem (ctx+i) = μ (ctx+i) :=
    hSame _ (by omega) (by unfold Apart Outside at *; omega)
  rw [hDescriptor]
  unfold walshWeightedReadWords
  refine walshPhysicalWeightedOperand_meets right run good Γ Ξ band normal opposite
    he hCount hRead hDepth hN' hO' (hNFits.trans hFr) (hOFits.trans hFr) hPow'
    hPowFits hFr hSpace hSmall (hCtx.trans hFr) hRun hWeight hOutput hGood ?_
  intro hValid
  have hArgs : walshPhysicalOperandRelayArgs normalPtr oppositePtr right (fun i => mem (ctx+i)) =
      walshPhysicalOperandRelayArgs normalPtr oppositePtr right (fun i => μ (ctx+i)) := by
    unfold walshPhysicalOperandRelayArgs
    apply List.map_congr_left
    intro i hi
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    exact hCtx' i (List.mem_range.mp hi)
  rw [hArgs]
  exact hRelay hValid

/-- The physical read for a base-four cell evaluates the aligned operand
at the matching private word, with the block's outer letters held fixed. -/
noncomputable def selectorLowRawBlock {M k : ℕ} (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) (i : ℕ) : ℤ :=
  if hi : i < 4^M then
    raw (lowRunJoinOuter ((selectorLowWordRank 4 M).symm ⟨i,hi⟩,opposite) outer)
  else 0

@[simp] theorem selectorLowRawBlock_atRank {M k : ℕ} (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) (word : Fin M → Fin 4) :
    selectorLowRawBlock raw opposite outer (selectorLowWordRank 4 M word).val =
      raw (lowRunJoinOuter (word,opposite) outer) := by
  rw [selectorLowRawBlock,dif_pos (selectorLowWordRank 4 M word).isLt]
  exact congrArg (fun inner => raw (lowRunJoinOuter (inner,opposite) outer))
    ((selectorLowWordRank 4 M).symm_apply_apply word)

theorem selectorLowRawBlock_transform {M k : ℕ} (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) (j : Fin (3^M)) :
    lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun word => selectorLowRawBlock raw opposite outer (selectorLowWordRank 4 M word).val)
      (selectorLowPrivateLabelsAt M j) =
    lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun word => raw (lowRunJoinOuter (word,opposite) outer))
      (selectorLowPrivateLabelsAt M j) := by
  simp only [selectorLowRawBlock_atRank]

/-- Align the physical locator order to the private and outer coordinates
before reading the signed-run array. -/
def selectorLowAlignedRaw {M k : ℕ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (QN QO : WalshBandBlock M k) :
    AlignedRawHalf M k → ℤ :=
  fun w => walshGlobalOperand right good Γ Ξ band run
    (w.1 ∘ (binaryLocatorIndex M k QN).symm)
    (w.2 ∘ (binaryLocatorIndex M k QO).symm)

theorem selectorLowRawBlock_aligned {M k i : ℕ} (hi : i < 4^M) (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (QN QO : WalshBandBlock M k)
    (privateOpposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) :
    let words := lowRunJoinOuter ((selectorLowWordRank 4 M).symm ⟨i,hi⟩,privateOpposite) outer
    walshGlobalOperand right good Γ Ξ band run
      (words.1 ∘ (binaryLocatorIndex M k QN).symm)
      (words.2 ∘ (binaryLocatorIndex M k QO).symm) =
      selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ band QN QO)
        privateOpposite outer i := by
  rw [selectorLowRawBlock,dif_pos hi]
  rfl

/-- Reuse the verified good-block catalog after earlier cells were computed. -/
theorem selectorLowGoodCatalog_of_frame
    {lim : Limits} {P : Program} {d entry pKey pFind pSearch pStep ptr ctx M k
      levels count keys powers payload : ℕ} {μ mem : ℕ → ℤ}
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
    (hComplete : ∀ Q ∈ good, ∃ i < count, μ (keys+i) = selectorFiniteMaskKey Q.val)
    (hStable : ∀ i,
      (ptr ≤ i ∧ i < ptr+(M+k)) ∨ (ctx ≤ i ∧ i < ctx+5) ∨
      (keys ≤ i ∧ i < keys+count) ∨ (payload ≤ i ∧ i < payload+count) ∨
      (powers ≤ i ∧ i < powers+levels) → mem i = μ i) :
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ),ctx] mem (45*(M+k)+70*levels+130) (fun ret out =>
      ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = mem) := by
  have hN (i : Fin (M+k)) : mem (ptr+i.val) = μ (ptr+i.val) :=
    hStable _ (Or.inl (by have := i.isLt; omega))
  have hC (i : ℕ) (hi : i < 5) : mem (ctx+i) = μ (ctx+i) :=
    hStable _ (Or.inr (Or.inl (by omega)))
  have hK (i : ℕ) (hi : i < count) : mem (keys+i) = μ (keys+i) :=
    hStable _ (Or.inr (Or.inr (Or.inl (by omega))))
  have hP (i : ℕ) (hi : i < count) : mem (payload+i) = μ (payload+i) :=
    hStable _ (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  have hW (i : ℕ) (hi : i < levels) : mem (powers+i) = μ (powers+i) :=
    hStable _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  apply walshGlobalGoodCatalog_meets normal good he hKey hFind hSearch hStep hDepth
    (fun j => (hN j).trans (hRead j)) hPtr hCtx hSpace hFour hCap
    ((by simpa using hC 0 (by decide) : mem ctx = μ ctx).trans hC0)
    ((hC 1 (by decide)).trans hC1) ((hC 2 (by decide)).trans hC2)
    ((hC 3 (by decide)).trans hC3) ((hC 4 (by decide)).trans hC4)
    (fun i j hij hj => by rw [hK i (by omega),hK j hj]; exact hMono i j hij hj)
    hLevels hLevelFit hFit hKeys hPay hPowers
    (fun i hi => (hW i hi).trans (hPow i hi))
    (fun i hi => by rw [hK i hi]; exact hKeysFit i hi)
    (fun i hi => (hP i hi).trans (hPayload i hi))
  · intro i hi
    rw [hK i hi]
    exact hSound i hi
  · intro Q hQ
    obtain ⟨i,hi,heq⟩ := hComplete Q hQ
    exact ⟨i,hi,(hK i hi).trans heq⟩

/-- A generated descriptor block feeds the concrete weighted reader in
base-four order, then the verified private transform. -/
theorem selectorLowWeightedDescriptorBlock_onBuffer {lim : Limits} {P : Program}
    {d entry pRead pTransform pJob pOperand pPow pDriver pLayer pStage
      descriptorBase src dst powers M k fr B routes count block readPowers ctx maskLevels bits : ℕ} {μ : ℕ → ℤ}
    (raw : AlignedRawHalf M k → ℤ) (outer : LowRunOuterLetters k)
    (privateOpposite : Fin M → Fin 3) (z : ℕ → ℤ)
    (normalPtr : ℕ → ℕ → ℕ) (oppositePtr : ℕ → ℕ)
    (normal : ℕ → Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (he : P[entry]? = some (selectorLowPrivateInputBody pRead pTransform))
    (hRead : P[pRead]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshWeightedReadJobBody pOperand))
    (hTransform : P[pTransform]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+3 < lim.depth)
    (hSrc : src+4^M ≤ fr) (hDst : dst+4^M ≤ fr) (hPow : powers+M ≤ fr)
    (hBlock : block < count)
    (hDesc : descriptorBase+(7*4^M)*block+7*4^M ≤ fr)
    (hSep : Apart src (4^M) dst (4^M))
    (hDescSep : Apart (descriptorBase+(7*4^M)*block) (7*4^M) src (4^M))
    (hSrcPow : Apart src (4^M) powers M) (hDstPow : Apart dst (4^M) powers M)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRaw : ∀ i < 4^M, |selectorLowRawBlock raw privateOpposite outer i| ≤ (B : ℤ))
    (hWord : ((3^M*B : ℕ) : ℤ) ≤ lim.word)
    (hLoad : ∀ a < count, ∀ i < 4^M, Seg μ (descriptorBase+7*(a*4^M+i))
      (walshWeightedReadWords (normalPtr a i) (oppositePtr a) (M+k) right run readPowers ctx))
    (hAligned : ∀ i < 4^M,
      walshGlobalOperand right good Γ Ξ band run (normal i) opposite =
        selectorLowRawBlock raw privateOpposite outer i)
    (hOperand : ∀ i < 4^M, ∀ mem,
      (∀ a < fr, Outside src (4^M) a → mem a = μ a) →
      Meets lim P pOperand (d+3)
        (walshWeightedReadWords (normalPtr block i) (oppositePtr block) (M+k) right run readPowers ctx)
        mem (walshConcreteLocatorWeightedTime M k maskLevels bits)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run (normal i) opposite ∧
          Kept mem out fr))
    (hRoute : routes+3^M ≤ fr)
    (hRS : Apart routes (3^M) src (4^M))
    (hRD : Apart routes (3^M) dst (4^M))
    (hRP : Apart routes (3^M) powers M)
    (hZ : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (lowRunJoinOuter (word,privateOpposite) outer)) (selectorLowPrivateLabelsAt M j)) :
    Meets lim P entry d [((descriptorBase+(7*4^M)*block : ℕ) : ℤ),src,dst,powers,M,((4^M : ℕ) : ℤ)] μ
      (selectorLowPrivateInputTime M (walshConcreteLocatorWeightedTime M k maskLevels bits))
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z j) ∧
        (∀ j < 3^M, out (routes+j) = μ (routes+j)) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
          Outside powers M i → out i = μ i) := by
  refine selectorLowPrivateWeightedInput_onBuffer (selectorLowRawBlock raw privateOpposite outer) z
    he hRead hJob hTransform hPowCode hDriver hLayer hStage hDepth hSrc hDst hPow hDesc hSep
    hDescSep hSrcPow hDstPow hFr hSpace hSmall hRaw hWord ?_ hRoute hRS hRD hRP ?_
  · intro i hi mem hFrame
    rw [selectorLowOperandDescriptors_atBlock oppositePtr normalPtr right run hLoad hBlock hi]
    exact (hOperand i hi mem hFrame).mono le_rfl (fun _ _ h => ⟨h.1.trans (hAligned i hi),h.2⟩)
  · intro j
    rw [selectorLowRawBlock_transform]
    exact hZ j

end APSPResearch

end

/-! ### merged from `SelectorLowBuiltWeightedInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The fixed weighted gather and private-transform procedures used for
each block of the built-context root producer. -/
structure SelectorLowWeightedInputCode (P : Program) (entry : ℕ) where
  read : ℕ
  transform : ℕ
  job : ℕ
  operand : ℕ
  pow : ℕ
  driver : ℕ
  layer : ℕ
  stage : ℕ
  hEntry : P[entry]? = some (selectorLowPrivateInputBody read transform)
  hRead : P[read]? = some (walshDenseSweepBody job)
  hJob : P[job]? = some (walshWeightedReadJobBody operand)
  hTransform : P[transform]? = some (selectorLowPrivateInitBody pow driver)
  hPow : P[pow]? = some powTableBody
  hDriver : P[driver]? = some (selectorLowPrivateDriverBody layer)
  hLayer : P[layer]? = some (selectorLowPrivateLayerBody stage)
  hStage : P[stage]? = some selectorLowPrivateStageBody

/-- Preserve a loaded seven-word operand record through the root sweep's
metadata writes. -/
private theorem selectorLowWeightedRecord_of_keep {μ mid : ℕ → ℤ} {addr : ℕ}
    {keep : ℕ → Prop} {args : List ℤ}
    (hLen : args.length = 7) (h : Seg μ addr args)
    (hKeep : ∀ i < 7, keep (addr+i))
    (hFrame : ∀ x, keep x → mid x = μ x) : Seg mid addr args := by
  intro i hi
  exact (hFrame _ (hKeep i (by omega))).trans (h i hi)

/-- The built-context root producer's private input is the actual weighted
descriptor reader followed by the fixed private transform. The remaining
execution premise is exactly one weighted physical read per loaded record. -/
theorem selectorLowBuiltWeightedInput_meets {lim : Limits} {P : Program}
    {d M k context base stride readPowers ctx maskLevels bits : ℕ} {μ : ℕ → ℤ}
    (rootCode : SelectorLowPackedRootCode P)
    (inputCode : SelectorLowWeightedInputCode P rootCode.input)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (QN QO : WalshBandBlock M k)
    (privateOpposite : Fin M → Fin 3) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k))
      (selectorLowAlignedRaw right run good Γ Ξ band QN QO) privateOpposite)
    (normalPtr : ℕ → ℕ → ℕ) (oppositePtr : ℕ → ℕ)
    (hDepth : d+9 < lim.depth)
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (7 : ℤ) ≤ lim.word)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a+7*4^M ≤ L.fr)
    (hDescSep : ∀ a < 4^k*3^k, Apart (L.descriptors a) (7*4^M) L.src (4^M))
    (hDescKeep : ∀ a < 4^k*3^k, ∀ i < 4^M, ∀ j < 7, keep (L.descriptors a+7*i+j))
    (hLoad : ∀ a < 4^k*3^k, ∀ i < 4^M, Seg μ (L.descriptors a+7*i)
      (walshWeightedReadWords (normalPtr a i) (oppositePtr a) (M+k) right run readPowers ctx))
    (hFuel : ∀ a < 4^k*3^k, walshConcreteLocatorWeightedTime M k maskLevels bits ≤ L.fuel a)
    (hOperand : ∀ a < 4^k*3^k, ∀ (i : Fin (4^M)) mem,
      (∀ x, keep x → mem x = μ x) →
      let letters := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,privateOpposite)
        (selectorLowSharedOuterWordAt k a)
      Meets lim P inputCode.operand (d+9)
        (walshWeightedReadWords (normalPtr a i.val) (oppositePtr a) (M+k) right run readPowers ctx)
        mem (walshConcreteLocatorWeightedTime M k maskLevels bits)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run
          (letters.1 ∘ (binaryLocatorIndex M k QN).symm)
          (letters.2 ∘ (binaryLocatorIndex M k QO).symm) ∧ Kept mem out L.fr)) :
    ∀ a < 4^k*3^k, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P rootCode.input (d+6)
        [L.descriptors a,L.src,L.dst,L.powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (L.fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers L.src L.dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.src L.dst M).1+j) = L.z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j) =
            mid ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j)) ∧
          ∀ i < L.fr, Outside L.src (4^M) i → Outside L.dst (4^M) i →
            Outside L.powers M i → out i = mid i) := by
  intro a ha mid hMid
  let raw := selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ band QN QO)
    privateOpposite (selectorLowSharedOuterWordAt k a)
  have hRawBound (i : ℕ) (hi : i < 4^M) : |raw i| ≤ (L.rawBound : ℤ) := by
    rw [show raw i = _ from dif_pos hi]
    exact L.hRaw _
  have hFit : ((3^M*L.rawBound : ℕ) : ℤ) ≤ lim.word := by
    have h : 3^M*L.rawBound ≤ 3^M*(3^M*L.rawBound) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (Int.ofNat_le.mpr h).trans L.hWordBudget
  refine selectorLowPrivateWeightedInput_onBuffer (d := d+6) (μ := mid) raw (L.z a)
    inputCode.hEntry inputCode.hRead inputCode.hJob inputCode.hTransform inputCode.hPow inputCode.hDriver
    inputCode.hLayer inputCode.hStage hDepth hSrc hDst hPow (hDescriptor a ha) hSep (hDescSep a ha)
    hSP hDP hFr hSpace hSmall hRawBound hFit ?_ hRoute hRS hRD hRP ?_
  · intro i hi mem hMem
    have hPreserve (x : ℕ) (hx : keep x) : mem x = μ x := by
      have h := L.hFrame x (Or.inl (Or.inl hx))
      exact (hMem x h.1 h.2.1).trans (hMid x hx)
    have hRecord := selectorLowWeightedRecord_of_keep
      (by rfl : (walshWeightedReadWords (normalPtr a i) (oppositePtr a) (M+k) right run readPowers ctx).length = 7)
      (hLoad a ha i hi)
      (fun j hj => by simpa [Nat.add_assoc] using hDescKeep a ha i hi j hj) hMid
    rw [selectorLowOperandRecordArgs_of_seg hRecord]
    exact (hOperand a ha ⟨i,hi⟩ mem hPreserve).mono (hFuel a ha) (fun ret out h =>
      ⟨h.1.trans (selectorLowRawBlock_aligned hi right run good Γ Ξ band QN QO privateOpposite
        (selectorLowSharedOuterWordAt k a)),h.2⟩)
  · intro j
    rw [selectorLowRawBlock_transform]
    exact L.hZ a ha j

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianProjection` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Split the exact dense order already used by the private-root sweep.
The normal suffix is the major radix and the opposite suffix is minor. -/
theorem selectorLowSharedOuterWordAt_digits {k a : ℕ} (ha : a < 4^k*3^k) :
    let w := selectorLowSharedOuterWordAt k a
    (selectorLowWordRank 4 k (fun i => w (.inl i))).val = a/3^k ∧
    (selectorLowWordRank 3 k (fun i => w (.inr i))).val = a%3^k := by
  intro w
  let n := (selectorLowWordRank 4 k (fun i => w (.inl i))).val
  let o := (selectorLowWordRank 3 k (fun i => w (.inr i))).val
  have hRank : (selectorLowOuterWordRank w).val = a := by
    dsimp [w,selectorLowSharedOuterWordAt]
    rw [dif_pos ha,Equiv.apply_symm_apply]
  change o+3^k*n = a at hRank
  have ho : o < 3^k := (selectorLowWordRank 3 k (fun i => w (.inr i))).isLt
  have hDiv : a/3^k = n := by
    rw [← hRank, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ho, zero_add]
  have hMod : a%3^k = o := by
    rw [← hRank,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
  exact ⟨hDiv.symm,hMod.symm⟩

/-- Packed ranks of the two complete words in pre-permutation coordinate
order. The final locator permutation will scatter these digits. -/
def selectorLowCartesianPackedRanks (_M k a i opposite : ℕ) : ℕ × ℕ :=
  (i*4^k+a/3^k, opposite*3^k+a%3^k)

theorem selectorLowCartesianPackedRanks_word {M k a : ℕ} (ha : a < 4^k*3^k)
    (i : Fin (4^M)) (opposite : Fin M → Fin 3) :
    let word := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,opposite)
      (selectorLowSharedOuterWordAt k a)
    selectorLowCartesianPackedRanks M k a i.val (selectorLowWordRank 3 M opposite).val =
      ((selectorLowWordRank 4 M (fun j => word.1 (.inl j))).val*4^k+
        (selectorLowWordRank 4 k (fun j => word.1 (.inr j))).val,
        (selectorLowWordRank 3 M (fun j => word.2 (.inl j))).val*3^k+
        (selectorLowWordRank 3 k (fun j => word.2 (.inr j))).val) := by
  intro word
  obtain ⟨hN,hO⟩ := selectorLowSharedOuterWordAt_digits ha
  let n : Fin k → Fin 4 := fun j => selectorLowSharedOuterWordAt k a (.inl j)
  let o : Fin k → Fin 3 := fun j => selectorLowSharedOuterWordAt k a (.inr j)
  change (selectorLowWordRank 4 k n).val = _ at hN
  change (selectorLowWordRank 3 k o).val = _ at hO
  change _ = ((selectorLowWordRank 4 M ((selectorLowWordRank 4 M).symm i)).val*4^k+
    (selectorLowWordRank 4 k n).val,
    (selectorLowWordRank 3 M opposite).val*3^k+(selectorLowWordRank 3 k o).val)
  rw [Equiv.apply_symm_apply,hN,hO]
  rfl

/-- Splitting the flattened radix word at the private/outer boundary
agrees with the multiplication and addition used by the pack routine. -/
theorem selectorLowWordRank_split {b M k : ℕ} (word : Fin (M+k) → Fin b) :
    (selectorLowWordRank b (M+k) word).val =
      (selectorLowWordRank b M (word ∘ Fin.castAdd k)).val*b^k+
        (selectorLowWordRank b k (word ∘ Fin.natAdd M)).val := by
  rw [selectorLowWordRank_sum word,Fin.sum_univ_add,selectorLowWordRank_sum,selectorLowWordRank_sum,
    Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have he : M+k-1-i.val = (M-1-i.val)+k := by omega
    simp only [Fin.val_castAdd,he,pow_add,Function.comp_apply,Nat.mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have he : M+k-1-(M+i.val) = k-1-i.val := by omega
    simp only [Fin.val_natAdd,he,Function.comp_apply]

/-- The machine words are the ranks of the complete flattened raw words.
This is the input contract of the subsequent digit decoder. -/
theorem selectorLowCartesianPackedRanks_flat {M k a : ℕ} (ha : a < 4^k*3^k)
    (i : Fin (4^M)) (opposite : Fin M → Fin 3) :
    let word := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,opposite)
      (selectorLowSharedOuterWordAt k a)
    selectorLowCartesianPackedRanks M k a i.val (selectorLowWordRank 3 M opposite).val =
      ((selectorLowWordRank 4 (M+k) (word.1 ∘ finSumFinEquiv.symm)).val,
        (selectorLowWordRank 3 (M+k) (word.2 ∘ finSumFinEquiv.symm)).val) := by
  intro word
  rw [selectorLowCartesianPackedRanks_word ha i opposite]
  rw [selectorLowWordRank_split,selectorLowWordRank_split]
  have hNormal (j : Fin M) : finSumFinEquiv.symm (Fin.castAdd k j) = Sum.inl j := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
  have hOpposite (j : Fin k) : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
  simp only [Function.comp_def,hNormal,hOpposite,word]

/-- Divide the outer rank once and join each digit stream with its private
prefix. These are two actual raw-word ranks, prior to locator permutation. -/
def selectorLowCartesianPackBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 4,v 5,v 6,v 7,v 8 +' k 1] 9 ;;
  .store (v 8) (v 1 *' v 3 +' v 9) ;;
  .store (v 8 +' k 1) (v 2 *' v 4 +' M (v 8 +' k 1)) ;;
  .set 0 (k 0)

def selectorLowCartesianPackTime (k a bits : ℕ) : ℕ :=
  selectorNatDivmodTime a (3^k) bits+85

theorem selectorLowCartesianPack_meets {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot M k a i opposite V fr powers bits dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowCartesianPackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hA : a < 4^k*3^k) (hI : i < 4^M) (hOpp : opposite < 3^M)
    (hPre : Emod.Pre lim (3^k) V fr)
    (hRank : a ≤ V) (hBits : a/(3^k) < 2^bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hNFit : ((4^M*4^k : ℕ) : ℤ) ≤ lim.word)
    (hOFit : ((3^M*3^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowersRegion : powers+bits ≤ fr)
    (hDst : dst+2 ≤ fr) :
    Meets lim P entry d [a,i,opposite,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,powers,bits,dst] μ
      (selectorLowCartesianPackTime k a bits) (fun ret out =>
        ret = 0 ∧ out dst = ((selectorLowCartesianPackedRanks M k a i opposite).1 : ℤ) ∧
        out (dst+1) = ((selectorLowCartesianPackedRanks M k a i opposite).2 : ℤ) ∧
        ∀ x < fr, Outside dst 2 x → out x = μ x) := by
  have hW := hPre.word
  have hS := hPre.space
  have hFr := hPre.free
  have hThreePos : 0 < (3 : ℕ)^k := by positivity
  have hQ := (Nat.div_lt_iff_lt_mul hThreePos).mpr hA
  have hR := Nat.mod_lt a hThreePos
  have hNormal := Nat.mul_le_mul_right (4^k) (Nat.succ_le_of_lt hI)
  have hOpposite := Nat.mul_le_mul_right (3^k) (Nat.succ_le_of_lt hOpp)
  rw [Nat.succ_mul] at hNormal hOpposite
  have hNword : ((i*4^k+a/3^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hOword : ((opposite*3^k+a%3^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hNplace : (4^k : ℕ) ≤ 4^M*4^k := Nat.le_mul_of_pos_left _ (by positivity)
  have hOplace : (3^k : ℕ) ≤ 3^M*3^k := Nat.le_mul_of_pos_left _ (by positivity)
  have hIword : i ≤ 4^M*4^k := hI.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hOppword : opposite ≤ 3^M*3^k := hOpp.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hRun := selectorNatDivmod_meets (d := d+1) (μ := μ) (dst := dst+1) hDiv hMod hQuot
    (by omega) hPre hRank hBits hMax hPowers hPowersRegion (by omega)
  apply Meets.of_body he
  unfold selectorLowCartesianPackBody selectorLowCartesianPackTime
  light_call hRun using Nat.cast_add with ret mid hPost
  obtain ⟨hr,hRem,hFrame⟩ := hPost
  subst ret
  have hRemZ : mid ((dst : ℤ)+1).toNat = ((a%3^k : ℕ) : ℤ) := by
    have hAddr : ((dst : ℤ)+1).toNat = dst+1 := by omega
    rwa [hAddr]
  have hQCast : ((a/3^k : ℕ) : ℤ) = (a : ℤ)/(3 : ℤ)^k := by
    simp only [Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat]
  have hQ0 : 0 ≤ ((a/3^k : ℕ) : ℤ) := Int.natCast_nonneg _
  have hR0 : 0 ≤ ((a%3^k : ℕ) : ℤ) := Int.natCast_nonneg _
  have hNMul : 0 ≤ (i : ℤ)*(4 : ℤ)^k := by positivity
  have hOMul : 0 ≤ (opposite : ℤ)*(3 : ℤ)^k := by positivity
  have hNZ : (i : ℤ)*(4 : ℤ)^k + ((a/3^k : ℕ) : ℤ) ≤ lim.word := by
    exact_mod_cast hNword
  have hOZ : (opposite : ℤ)*(3 : ℤ)^k + ((a%3^k : ℕ) : ℤ) ≤ lim.word := by
    exact_mod_cast hOword
  have hRCast : ((a%3^k : ℕ) : ℤ) = (a : ℤ)%(3 : ℤ)^k := by
    simp only [Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat]
  rw [hQCast] at hQ0 hNZ
  rw [hRCast] at hOZ hR0 hRem hRemZ
  light_store dst ((i*4^k+a/3^k : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hQCast
  light_store (dst+1) ((opposite*3^k+a%3^k : ℕ) : ℤ) using
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hRCast,hRem,hRemZ
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_⟩ (by light_side) (by light_time)
  · simp [selectorLowCartesianPackedRanks]
  · simp [selectorLowCartesianPackedRanks]
  · intro x hx hOut
    unfold Outside at hOut
    dsimp only
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hFrame _ hx (by omega)

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianRadixUnpack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem selectorLowWordRank_digit {b n : ℕ} (hb : 0 < b) (w : Fin n → Fin b)
    (j : Fin n) :
    (selectorLowWordRank b n w).val / b^(n-1-j.val) % b = (w j).val := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have hRank : (selectorLowWordRank b (n+1) w).val =
        (selectorLowWordRank b n (Fin.init w)).val * b + (w (Fin.last n)).val := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      rw [selectorLowWordRank_snoc]
    rw [hRank]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Nat.mod_eq_of_lt (w (Fin.last n)).isLt]
    · have he : n+1-1-(i.castSucc : Fin (n+1)).val = n-1-i.val+1 := by
        simp only [Fin.val_castSucc]
        have := i.isLt
        omega
      rw [he,pow_succ',← Nat.div_div_eq_div_mul,mul_comm _ b,Nat.mul_add_div hb,
        Nat.div_eq_of_lt (w (Fin.last n)).isLt,add_zero]
      exact ih (Fin.init w) i

/-- Read the least significant digit first, writing ranks in decreasing
logical coordinate order. -/
def selectorLowRadixUnpackBody (pDivmod : ℕ) : Stmt :=
  .for 7 (v 6)
      (.set 8 (v 6 -' k 1 -' v 7) ;;
       .call pDivmod [v 0,v 1,v 2,v 3,v 4,v 5 +' v 8] 0) ;;
  .set 0 (k 0)

def selectorLowRadixUnpackRoundTime (rankBits bits : ℕ) : ℕ :=
  43*rankBits+29*bits+200

def selectorLowRadixUnpackTime (n rankBits bits : ℕ) : ℕ :=
  n*(selectorLowRadixUnpackRoundTime rankBits bits+10)+20

private theorem selectorLowRadixUnpack_callTime {rank base bits rankBits : ℕ}
    (hrank : rank < 2^rankBits) :
    selectorNatDivmodTime rank base bits+20 ≤ selectorLowRadixUnpackRoundTime rankBits bits := by
  have hr : emodRounds rank base ≤ rankBits := by
    rw [emodRounds,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt hrank
  unfold selectorNatDivmodTime selectorLowRadixUnpackRoundTime emodTime exactQuotientTime
  omega

theorem selectorLowRadixUnpack_meets {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot b n fr powers bits dst V rankBits : ℕ} {μ : ℕ → ℤ}
    (w : Fin n → Fin b)
    (he : P[entry]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPre : Emod.Pre lim b V fr)
    (hRank : (selectorLowWordRank b n w).val ≤ V)
    (hRankBits : (selectorLowWordRank b n w).val < 2^rankBits)
    (hBits : (selectorLowWordRank b n w).val < 2^bits)
    (hMax : (b : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowersRegion : powers+bits ≤ fr)
    (hDst : dst+n ≤ fr) (hApart : Apart powers bits dst n) :
    Meets lim P entry d [(selectorLowWordRank b n w).val,b,fr,powers,bits,dst,n] μ
      (selectorLowRadixUnpackTime n rankBits bits) (fun ret out =>
        ret = 0 ∧ (∀ i : Fin n, out (dst+i.val) = ((w i).val : ℤ)) ∧
        ∀ x < fr, Outside dst n x → out x = μ x) := by
  have hS := hPre.space
  have hFr := hPre.free
  have hW := hPre.word
  have hb := hPre.mod_pos
  let r (j : ℕ) := (selectorLowWordRank b n w).val / b^j
  have hrLe (j : ℕ) : r j ≤ (selectorLowWordRank b n w).val := Nat.div_le_self _ _
  have hrStep (j : ℕ) : r (j+1) = r j/b := by
    simp only [r,pow_succ,Nat.div_div_eq_div_mul]
  apply Meets.of_body he
  let state (j : ℕ) (ix : ℤ) (mem : ℕ → ℤ) :=
    State.mk (frame [r j,b,fr,powers,bits,dst,n,j,ix]) mem
  let Inv := fun j σ => ∃ ix mem, σ = state j ix mem ∧
    (∀ i : Fin n, n-j ≤ i.val → mem (dst+i.val) = ((w i).val : ℤ)) ∧
    ∀ x < fr, Outside dst n x → mem x = μ x
  have hn : (n : ℤ) ≤ lim.word := by omega
  unfold selectorLowRadixUnpackBody selectorLowRadixUnpackTime
  refine Ends.next (n*(selectorLowRadixUnpackRoundTime rankBits bits+10)+10)
    (Ends.for Inv n (selectorLowRadixUnpackRoundTime rankBits bits) ?_ ?_ ?_ ?_ hn ?_) ?_
  · refine ⟨0,μ,?_,?_,fun _ _ _ => rfl⟩
    · simp [state,r,update_frame_setLocal,setLocal]
      exact (frame_append_zeros [↑↑((selectorLowWordRank b n) w),↑b,↑fr,↑powers,↑bits,↑dst,↑n,0] 1).symm
    · intro i hi
      have := i.isLt
      omega
  · rintro t σ ht _ ⟨ix,mem,rfl,hDone,hFrame⟩
    let j : Fin n := ⟨n-1-t, by omega⟩
    have hj := j.isLt
    have hjZ : ((n : ℤ)-1-t) = (j.val : ℤ) := by dsimp [j]; omega
    have htj : n-1-j.val = t := by dsimp [j]; omega
    have hPow : Seg mem powers (powList 2 bits) := by
      apply hPowers.congr
      intro i hi
      rw [length_powList] at hi
      exact hFrame _ (by omega) (by unfold Outside; unfold Apart at hApart; omega)
    have hDigit : r t % b = (w j).val := by
      simpa only [htj] using selectorLowWordRank_digit hb w j
    have hRun := selectorNatDivmod_meets (d := d+1) (μ := mem) (dst := dst+j.val)
      hDiv hMod hQuot hDepth hPre ((hrLe t).trans hRank)
      ((Nat.div_le_self ..).trans_lt ((hrLe t).trans_lt hBits)) hMax hPow hPowersRegion (by omega)
    have hTime := selectorLowRadixUnpack_callTime (base := b) (bits := bits) ((hrLe t).trans_lt hRankBits)
    have hrFit : (r t : ℤ) ≤ lim.word := by have := (hrLe t).trans hRank; omega
    light_set (j.val : ℤ) using state,hjZ
    light_call hRun using state,Nat.cast_add with ret out hPost
    obtain ⟨rfl,hStored,hKeep⟩ := hPost
    refine ⟨rfl,(j.val : ℤ),out,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,hrStep]
    · intro i hi
      by_cases hEq : i = j
      · subst i
        simpa only [hDigit] using hStored
      · have hNe := Fin.val_ne_of_ne hEq
        rw [hKeep _ (by have := i.isLt; omega) (by omega)]
        exact hDone i (by dsimp [j] at hNe; omega)
    · intro x hx hOut
      rw [hKeep _ hx (by unfold Outside at hOut; omega)]
      exact hFrame x hx hOut
  · rintro _ _ ⟨ix,mem,rfl,hDone,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,fun i => hDone i (by omega),hFrame⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ix,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshRawSelectorEmit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Write one digit of each supported raw selector word. The source bits
are read before either destination is changed. The affine parameters
distinguish inner digits from suffix digits. -/
def walshRawSelectorEmitBody : Stmt :=
  .set 6 (v 4 +' M (v 0)) ;;
  .set 7 (v 5 *' M (v 1)) ;;
  .store (v 2) (v 6) ;;
  .store (v 3) (v 7) ;;
  .set 0 (k 0)

def walshRawSelectorEmitTime : ℕ := 49

theorem walshRawSelectorEmit_meets
    {lim : Limits} {P : Program} {d entry srcN srcO dstN dstO addN scaleO : ℕ}
    {μ : ℕ → ℤ}
    (normalBit oppositeBit : Bool)
    (he : P[entry]? = some walshRawSelectorEmitBody)
    (hSrcN : srcN < lim.space) (hSrcO : srcO < lim.space)
    (hDstN : dstN < lim.space) (hDstO : dstO < lim.space) (hSep : dstN ≠ dstO)
    (_hSpace : (lim.space : ℤ) ≤ lim.word)
    (hAdd : (addN : ℤ)+1 ≤ lim.word) (hScale : (scaleO : ℤ) ≤ lim.word)
    (hN : μ srcN = walshLocatorBitWord normalBit)
    (hO : μ srcO = walshLocatorBitWord oppositeBit) :
    Meets lim P entry d [srcN,srcO,dstN,dstO,addN,scaleO,0,0] μ walshRawSelectorEmitTime
      (fun ret out => ret = 0 ∧
        out dstN = (addN : ℤ)+walshLocatorBitWord normalBit ∧
        out dstO = (scaleO : ℤ)*walshLocatorBitWord oppositeBit ∧
        ∀ z, z ≠ dstN → z ≠ dstO → out z = μ z) := by
  apply Meets.of_body he
  unfold walshRawSelectorEmitBody walshRawSelectorEmitTime
  cases normalBit <;> cases oppositeBit <;>
    simp only [walshLocatorBitWord, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one,
      add_zero] at hN hO ⊢ <;>
    first
    | (light_set (addN : ℤ) using hN
       first
       | (light_set 0 using hO
          light_store dstN (addN : ℤ)
          light_store dstO 0)
       | (light_set (scaleO : ℤ) using hO
          light_store dstN (addN : ℤ)
          light_store dstO (scaleO : ℤ)))
    | (light_set ((addN : ℤ)+1) using hN
       first
       | (light_set 0 using hO
          light_store dstN ((addN : ℤ)+1)
          light_store dstO 0)
       | (light_set (scaleO : ℤ) using hO
          light_store dstN ((addN : ℤ)+1)
          light_store dstO (scaleO : ℤ)))
  all_goals
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨rfl,by simp [hSep],by simp,?_⟩
    intro z hzN hzO
    simp [hzN,hzO]

/-- The inner positions in the two words may come from different selected
masks. In particular neither rank needs to be rerouted through the other mask. -/
theorem walshRawSelectorEmit_inner_meets
    {lim : Limits} {P : Program} {d entry srcN srcO dstN dstO M k : ℕ}
    {μ : ℕ → ℤ} (QN QO : WalshBandBlock M k)
    (normalBitsN normalBitsO : Fin k → Bool)
    (bitsN bitsO : (Fin M → Bool) × (Fin k → Bool)) (i : Fin M)
    (he : P[entry]? = some walshRawSelectorEmitBody)
    (hSrcN : srcN < lim.space) (hSrcO : srcO < lim.space)
    (hDstN : dstN+M+k ≤ lim.space) (hDstO : dstO+M+k ≤ lim.space)
    (hSep : Apart dstN (M+k) dstO (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hN : μ srcN = walshLocatorBitWord (bitsN.1 i))
    (hO : μ srcO = walshLocatorBitWord (bitsO.1 i)) :
    let eN := binaryLocatorIndex M k QN
    let eO := binaryLocatorIndex M k QO
    let aN := dstN+(eN (.inl i)).val
    let aO := dstO+(eO (.inl i)).val
    Meets lim P entry d [srcN,srcO,aN,aO,2,2,0,0] μ walshRawSelectorEmitTime
      (fun ret out => ret = 0 ∧
        out aN = (((alignedHalfWords normalBitsN bitsN).1 ∘ eN.symm) (eN (.inl i))).val ∧
        out aO = (((alignedHalfWords normalBitsO bitsO).2 ∘ eO.symm) (eO (.inl i))).val ∧
        ∀ z, z ≠ aN → z ≠ aO → out z = μ z) := by
  intro eN eO aN aO
  have hn := (eN (.inl i)).isLt
  have ho := (eO (.inl i)).isLt
  refine (walshRawSelectorEmit_meets (addN := 2) (scaleO := 2) (dstN := aN) (dstO := aO)
    (bitsN.1 i) (bitsO.1 i) he hSrcN hSrcO (by dsimp [aN]; omega) (by dsimp [aO]; omega)
    (by dsimp [aN,aO]; unfold Apart at hSep; omega) hSpace (by omega) (by omega)
    hN hO).mono le_rfl ?_
  intro ret out h
  obtain ⟨hr,hOn,hOo,hFrame⟩ := h
  refine ⟨hr,?_,?_,hFrame⟩
  · rw [hOn]
    cases hb : bitsN.1 i <;> simp [alignedHalfWords,walshLocatorBitWord,hb]
  · rw [hOo]
    cases hb : bitsO.1 i <;> simp [alignedHalfWords,walshLocatorBitWord,hb]

/-- The suffix normal digit uses the fixed normal bit, and the opposite digit uses the free frequency bit. -/
theorem walshRawSelectorEmit_outer_meets
    {lim : Limits} {P : Program} {d entry srcN srcO dstN dstO M k : ℕ}
    {μ : ℕ → ℤ} (QN QO : WalshBandBlock M k)
    (normalBitsN normalBitsO : Fin k → Bool)
    (bitsN bitsO : (Fin M → Bool) × (Fin k → Bool)) (i : Fin k)
    (he : P[entry]? = some walshRawSelectorEmitBody)
    (hSrcN : srcN < lim.space) (hSrcO : srcO < lim.space)
    (hDstN : dstN+M+k ≤ lim.space) (hDstO : dstO+M+k ≤ lim.space)
    (hSep : Apart dstN (M+k) dstO (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hN : μ srcN = walshLocatorBitWord (normalBitsN i))
    (hO : μ srcO = walshLocatorBitWord (bitsO.2 i)) :
    let eN := binaryLocatorIndex M k QN
    let eO := binaryLocatorIndex M k QO
    let aN := dstN+(eN (.inr i)).val
    let aO := dstO+(eO (.inr i)).val
    Meets lim P entry d [srcN,srcO,aN,aO,0,1,0,0] μ walshRawSelectorEmitTime
      (fun ret out => ret = 0 ∧
        out aN = (((alignedHalfWords normalBitsN bitsN).1 ∘ eN.symm) (eN (.inr i))).val ∧
        out aO = (((alignedHalfWords normalBitsO bitsO).2 ∘ eO.symm) (eO (.inr i))).val ∧
        ∀ z, z ≠ aN → z ≠ aO → out z = μ z) := by
  intro eN eO aN aO
  have hn := (eN (.inr i)).isLt
  have ho := (eO (.inr i)).isLt
  refine (walshRawSelectorEmit_meets (addN := 0) (scaleO := 1) (dstN := aN) (dstO := aO)
    (normalBitsN i) (bitsO.2 i) he hSrcN hSrcO (by dsimp [aN]; omega) (by dsimp [aO]; omega)
    (by dsimp [aN,aO]; unfold Apart at hSep; omega) hSpace (by omega) (by omega)
    hN hO).mono le_rfl ?_
  intro ret out h
  obtain ⟨hr,hOn,hOo,hFrame⟩ := h
  refine ⟨hr,?_,?_,hFrame⟩
  · rw [hOn]
    cases hb : normalBitsN i <;> simp [alignedHalfWords,walshLocatorBitWord,hb]
  · rw [hOo]
    cases hb : bitsO.2 i <;> simp [alignedHalfWords,walshLocatorBitWord,hb]

end APSPResearch

end

/-! ### merged from `OracleWalshRawSelectorSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Iterate once over the existing locator order. Each job receives the
shared descriptor context and coordinate number. -/
def walshRawSelectorSweepBody (pJob : ℕ) : Stmt :=
  .for 2 (v 0) (.call pJob [v 1,v 2] 3) ;;
  .set 0 (v 0)

def walshRawSelectorSweepTime (len tick : ℕ) : ℕ := len*(tick+30)+25

theorem walshRawSelectorSweep_meets
    {lim : Limits} {P : Program} {d entry pJob len ctx tick : ℕ} {μ : ℕ → ℤ}
    (addrN addrO : Fin len → ℕ) (digitN digitO : Fin len → ℤ)
    (hInjN : Function.Injective addrN) (hInjO : Function.Injective addrO)
    (hSep : ∀ i j, addrN i ≠ addrO j)
    (he : P[entry]? = some (walshRawSelectorSweepBody pJob))
    (hDepth : d < lim.depth)
    (hCount : (len : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hJob : ∀ (i : Fin len) mem,
      (∀ z, (∀ j, z ≠ addrN j) → (∀ j, z ≠ addrO j) → mem z = μ z) →
      Meets lim P pJob (d+1) [ctx,i.val] mem tick (fun _ out =>
        out (addrN i) = digitN i ∧ out (addrO i) = digitO i ∧
        ∀ z, z ≠ addrN i → z ≠ addrO i → out z = mem z)) :
    Meets lim P entry d [len,ctx] μ (walshRawSelectorSweepTime len tick) (fun ret out =>
      ret = (len : ℤ) ∧ (∀ i, out (addrN i) = digitN i) ∧ (∀ i, out (addrO i) = digitO i) ∧
      ∀ z, (∀ j, z ≠ addrN j) → (∀ j, z ≠ addrO j) → out z = μ z) := by
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame [len,ctx,i,scratch],mem⟩ ∧
      (∀ j : Fin len, j.val < i → mem (addrN j) = digitN j) ∧
      (∀ j : Fin len, j.val < i → mem (addrO j) = digitO j) ∧
      ∀ z, (∀ j, z ≠ addrN j) → (∀ j, z ≠ addrO j) → mem z = μ z
  have hLoop : Ends lim P d (.for 2 (v 0) (.call pJob [v 1,v 2] 3))
      ⟨frame [len,ctx],μ⟩ (len*(tick+30)+10) (Inv len) := by
    refine Ends.for Inv len (tick+20) ?_ ?_ ?_ ?_ hCount ?_
    · refine ⟨0,μ,?_,by simp,by simp,fun _ _ _ => rfl⟩
      simp only [update_frame_setLocal,setLocal]
      exact congrArg (fun loc => State.mk loc μ) (frame_append_zeros [↑len,↑ctx,0] 1).symm
    · intro i σ hi _ hInv
      obtain ⟨scratch,mem,rfl,hDoneN,hDoneO,hFrame⟩ := hInv
      let ix : Fin len := ⟨i,hi⟩
      have hiW : (i : ℤ) ≤ lim.word := by omega
      have hCall := hJob ix mem hFrame
      light_call hCall using ix with ret out hPost
      obtain ⟨hOutputN,hOutputO,hKeep⟩ := hPost
      refine ⟨rfl,ret,out,?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · intro j hj
        by_cases hj' : j = ix
        · subst j
          exact hOutputN
        · rw [hKeep _ (fun h => hj' (hInjN h)) (hSep _ _)]
          exact hDoneN j (by dsimp [ix] at hj'; have hNe := Fin.val_ne_of_ne hj'; dsimp [ix] at hNe; omega)
      · intro j hj
        by_cases hj' : j = ix
        · subst j
          exact hOutputO
        · rw [hKeep _ (Ne.symm (hSep _ _)) (fun h => hj' (hInjO h))]
          exact hDoneO j (by dsimp [ix] at hj'; have hNe := Fin.val_ne_of_ne hj'; dsimp [ix] at hNe; omega)
      · intro z hzN hzO
        rw [hKeep z (hzN ix) (hzO ix)]
        exact hFrame z hzN hzO
    · exact fun _ _ h => h
    · rintro i _ _ _ ⟨scratch,mem,rfl,_,_,_⟩
      light_side
    · simp only [Expr.cost]
      have h := Nat.mul_le_mul_left len (show 1+(tick+20)+7 ≤ tick+30 by omega)
      omega
  apply Meets.of_body he
  unfold walshRawSelectorSweepBody walshRawSelectorSweepTime
  refine Ends.pieceThen hLoop ?_ (by light_time)
  rintro _ ⟨scratch,mem,rfl,hN,hO,hFrame⟩
  exact Ends.setTo (len : ℤ) ⟨rfl,fun i => hN i i.isLt,fun i => hO i i.isLt,hFrame⟩
    (by light_side) (by light_time)

/-- The sweep covers both raw buffers since the two locator maps are
bijections, even when they come from different masks. -/
theorem walshRawSelectorSweep_buffers_meets
    {lim : Limits} {P : Program} {d entry pJob M k ctx tick dstN dstO : ℕ} {μ : ℕ → ℤ}
    (QN QO : WalshBandBlock M k)
    (normalBitsN normalBitsO : Fin k → Bool)
    (bitsN bitsO : (Fin M → Bool) × (Fin k → Bool))
    (he : P[entry]? = some (walshRawSelectorSweepBody pJob))
    (hDepth : d < lim.depth)
    (hCount : ((M+k : ℕ) : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hSep : Apart dstN (M+k) dstO (M+k)) :
    let eN := binaryLocatorIndex M k QN
    let eO := binaryLocatorIndex M k QO
    let coord := (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
    let normal := (alignedHalfWords normalBitsN bitsN).1 ∘ eN.symm
    let opposite := (alignedHalfWords normalBitsO bitsO).2 ∘ eO.symm
    (∀ (i : Fin (M+k)) mem,
      (∀ z, Outside dstN (M+k) z → Outside dstO (M+k) z → mem z = μ z) →
      Meets lim P pJob (d+1) [ctx,i.val] mem tick (fun _ out =>
        out (dstN+(eN (coord i)).val) = ((normal (eN (coord i))).val : ℤ) ∧
        out (dstO+(eO (coord i)).val) = ((opposite (eO (coord i))).val : ℤ) ∧
        ∀ z, z ≠ dstN+(eN (coord i)).val → z ≠ dstO+(eO (coord i)).val → out z = mem z)) →
    Meets lim P entry d [((M+k : ℕ) : ℤ),ctx] μ (walshRawSelectorSweepTime (M+k) tick)
      (fun ret out => ret = ((M+k : ℕ) : ℤ) ∧
        (∀ i : Fin (M+k), out (dstN+i.val) = ((normal i).val : ℤ)) ∧
        (∀ i : Fin (M+k), out (dstO+i.val) = ((opposite i).val : ℤ)) ∧
        ∀ z, Outside dstN (M+k) z → Outside dstO (M+k) z → out z = μ z) := by
  intro eN eO coord normal opposite hJob
  let addrN := fun i => dstN+(eN (coord i)).val
  let addrO := fun i => dstO+(eO (coord i)).val
  have hInj (dst : ℕ) (e : Fin M ⊕ Fin k ≃ Fin (M+k)) :
      Function.Injective (fun i => dst+(e (coord i)).val) := by
    intro i j h
    exact coord.injective (e.injective (Fin.ext (Nat.add_left_cancel h)))
  have hApart (i j : Fin (M+k)) : addrN i ≠ addrO j := by
    have hi := (eN (coord i)).isLt
    have hj := (eO (coord j)).isLt
    dsimp [addrN,addrO]
    unfold Apart at hSep
    omega
  refine (walshRawSelectorSweep_meets addrN addrO (fun i => (normal (eN (coord i))).val)
    (fun i => (opposite (eO (coord i))).val) (hInj dstN eN) (hInj dstO eO) hApart
    he hDepth hCount hCtx ?_).mono le_rfl ?_
  · intro i mem hFrame
    apply hJob i mem
    intro z hn ho
    apply hFrame
    · intro j
      have hj := (eN (coord j)).isLt
      unfold Outside at hn
      dsimp [addrN]
      omega
    · intro j
      have hj := (eO (coord j)).isLt
      unfold Outside at ho
      dsimp [addrO]
      omega
  · intro ret out h
    obtain ⟨hRet,hN,hO,hFrame⟩ := h
    refine ⟨hRet,?_,?_,fun z hn ho => hFrame z ?_ ?_⟩
    · intro i
      simpa [addrN] using hN (coord.symm (eN.symm i))
    · intro i
      simpa [addrO] using hO (coord.symm (eO.symm i))
    · intro j
      have hj := (eN (coord j)).isLt
      unfold Outside at hn
      dsimp [addrN]
      omega
    · intro j
      have hj := (eO (coord j)).isLt
      unfold Outside at ho
      dsimp [addrO]
      omega

/-- Each existing locator coordinate supplies its two source addresses
and two final destinations, followed by the inner or suffix coefficients. -/
def walshRawSelectorJobBody (pDigit : ℕ) : Stmt :=
  .set 2 (v 0 +' k 6 *' v 1) ;;
  .call pDigit
    [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),M (v 2 +' k 3),M (v 2 +' k 4),
      M (v 2 +' k 5),k 0,k 0] 0

def walshRawSelectorJobTime : ℕ := walshRawSelectorEmitTime+68

theorem walshRawSelectorJob_meets {lim : Limits} {P : Program}
    {d entry pDigit ctx rank srcN srcO dstN dstO addN scaleO : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshRawSelectorJobBody pDigit))
    (hDepth : d < lim.depth)
    (hRow : ctx+6*rank+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSize : 6 ≤ lim.word) (_hRank : (rank : ℤ) ≤ lim.word)
    (hLoaded : Seg μ (ctx+6*rank) [srcN,srcO,dstN,dstO,addN,scaleO])
    (hFit : ∀ a ∈ ([srcN,srcO,dstN,dstO,addN,scaleO] : List ℕ), (a : ℤ) ≤ lim.word)
    (hDigit : Meets lim P pDigit (d+1) [srcN,srcO,dstN,dstO,addN,scaleO,0,0] μ
      walshRawSelectorEmitTime post) :
    Meets lim P entry d [ctx,rank] μ walshRawSelectorJobTime post := by
  let ptr := ctx+6*rank
  have hField (i : ℕ) (hi : i < 6) :
      μ ((ptr : ℤ)+(i : ℤ)).toNat =
        ([srcN,srcO,dstN,dstO,addN,scaleO] : List ℤ).getD i 0 := by
    have hh := hLoaded i hi
    simpa [Int.toNat_add,List.getD_eq_getElem?_getD,hi] using hh
  have hm0 : μ ptr = (srcN : ℤ) := by simpa using hField 0 (by decide)
  have hm1 := hField 1 (by decide)
  have hm2 := hField 2 (by decide)
  have hm3 := hField 3 (by decide)
  have hm4 := hField 4 (by decide)
  have hm5 := hField 5 (by decide)
  simp only [Nat.cast_ofNat, List.getD_cons_succ,List.getD_cons_zero] at hm1 hm2 hm3 hm4 hm5
  have h0 := hFit srcN (by simp)
  have h1 := hFit srcO (by simp)
  have h2 := hFit dstN (by simp)
  have h3 := hFit dstO (by simp)
  have h4 := hFit addN (by simp)
  have h5 := hFit scaleO (by simp)
  have hPtr : ptr+6 ≤ lim.space := hRow
  have hPtrZ : (ptr : ℤ) = (ctx : ℤ)+6*(rank : ℤ) := by simp [ptr]
  apply Meets.of_body he
  unfold walshRawSelectorJobBody walshRawSelectorJobTime
  light_set (ptr : ℤ) using hPtrZ
  have hm1' : μ (ptr+1) = (srcO : ℤ) := hLoaded 1 (by simp)
  exact Ends.callTo hDigit (fun _ _ h => h)
    (by light_side [hm0,hm1,hm1',hm2,hm3,hm4,hm5]) hDepth (by light_time)

/-- Complete fixed scatter with authenticated decoded source bits and a
packed table of locator addresses. Both raw words are written in one pass. -/
theorem walshRawSelectorSweep_packed_meets
    {lim : Limits} {P : Program} {d entry pJob pDigit M k ctx dstN dstO : ℕ} {μ : ℕ → ℤ}
    (QN QO : WalshBandBlock M k)
    (normalBitsN normalBitsO : Fin k → Bool)
    (bitsN bitsO : (Fin M → Bool) × (Fin k → Bool))
    (srcN srcO : Fin (M+k) → ℕ)
    (he : P[entry]? = some (walshRawSelectorSweepBody pJob))
    (hj : P[pJob]? = some (walshRawSelectorJobBody pDigit))
    (hd : P[pDigit]? = some walshRawSelectorEmitBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSix : 6 ≤ lim.word)
    (hCtx : ctx+6*(M+k) ≤ lim.space)
    (hDstN : dstN+(M+k) ≤ lim.space) (hDstO : dstO+(M+k) ≤ lim.space)
    (hSep : Apart dstN (M+k) dstO (M+k))
    (hCtxN : Apart ctx (6*(M+k)) dstN (M+k))
    (hCtxO : Apart ctx (6*(M+k)) dstO (M+k))
    (hSrc : ∀ i, srcN i < lim.space ∧ srcO i < lim.space ∧
      Outside dstN (M+k) (srcN i) ∧ Outside dstO (M+k) (srcN i) ∧
      Outside dstN (M+k) (srcO i) ∧ Outside dstO (M+k) (srcO i)) :
    let eN := binaryLocatorIndex M k QN
    let eO := binaryLocatorIndex M k QO
    let coord := (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
    let coeffN := Sum.elim (fun (_ : Fin M) => (2 : ℕ)) (fun (_ : Fin k) => (0 : ℕ))
    let coeffO := Sum.elim (fun (_ : Fin M) => (2 : ℕ)) (fun (_ : Fin k) => (1 : ℕ))
    (∀ i, Seg μ (ctx+6*i.val) [srcN i,srcO i,dstN+(eN (coord i)).val,
      dstO+(eO (coord i)).val,coeffN (coord i),coeffO (coord i)]) →
    (∀ i, μ (srcN i) = walshLocatorBitWord (Sum.elim bitsN.1 normalBitsN (coord i))) →
    (∀ i, μ (srcO i) = walshLocatorBitWord (Sum.elim bitsO.1 bitsO.2 (coord i))) →
    Meets lim P entry d [((M+k : ℕ) : ℤ),ctx] μ
      (walshRawSelectorSweepTime (M+k) walshRawSelectorJobTime) (fun ret out =>
        ret = ((M+k : ℕ) : ℤ) ∧
        (∀ i : Fin (M+k), out (dstN+i.val) = (((alignedHalfWords normalBitsN bitsN).1 ∘ eN.symm) i).val) ∧
        (∀ i : Fin (M+k), out (dstO+i.val) = (((alignedHalfWords normalBitsO bitsO).2 ∘ eO.symm) i).val) ∧
        ∀ z, Outside dstN (M+k) z → Outside dstO (M+k) z → out z = μ z) := by
  intro eN eO coord coeffN coeffO hLoaded hN hO
  refine walshRawSelectorSweep_buffers_meets QN QO normalBitsN normalBitsO bitsN bitsO
    he (by omega) (by omega) (by omega) hSep ?_
  intro i mem hFrame
  let aN := dstN+(eN (coord i)).val
  let aO := dstO+(eO (coord i)).val
  have hi := i.isLt
  have hiN := (eN (coord i)).isLt
  have hiO := (eO (coord i)).isLt
  have haN : aN < lim.space := by dsimp [aN]; omega
  have haO : aO < lim.space := by dsimp [aO]; omega
  have hApart : aN ≠ aO := by dsimp [aN,aO]; unfold Apart at hSep; omega
  obtain ⟨hsN,hsO,hsNN,hsNO,hsON,hsOO⟩ := hSrc i
  have hRow : Seg mem (ctx+6*i.val) [srcN i,srcO i,aN,aO,coeffN (coord i),coeffO (coord i)] := by
    intro j hj'
    have hj'' : j < 6 := hj'
    rw [hFrame _ (by unfold Outside; unfold Apart at hCtxN; omega)
      (by unfold Outside; unfold Apart at hCtxO; omega)]
    exact hLoaded i j hj'
  have hCoefN : (coeffN (coord i) : ℤ)+1 ≤ lim.word := by
    cases coord i <;> simp [coeffN] <;> omega
  have hCoefO : (coeffO (coord i) : ℤ) ≤ lim.word := by
    cases coord i <;> simp [coeffO] <;> omega
  have hFit : ∀ a ∈ ([srcN i,srcO i,aN,aO,coeffN (coord i),coeffO (coord i)] : List ℕ),
      (a : ℤ) ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h | h | h | h | h | h <;> rw [h] <;> omega
  have hEmit := walshRawSelectorEmit_meets (d := d+2) (addN := coeffN (coord i))
    (scaleO := coeffO (coord i)) (Sum.elim bitsN.1 normalBitsN (coord i))
    (Sum.elim bitsO.1 bitsO.2 (coord i)) hd hsN hsO haN haO hApart hSpace hCoefN hCoefO
    ((hFrame _ hsNN hsNO).trans (hN i)) ((hFrame _ hsON hsOO).trans (hO i))
  refine (walshRawSelectorJob_meets hj hDepth (by omega) hSpace hSix (by omega)
    hRow hFit hEmit).mono le_rfl ?_
  intro ret out h
  obtain ⟨_,hn,ho,hFrame'⟩ := h
  refine ⟨?_,?_,hFrame'⟩
  · rw [show dstN+(eN (coord i)).val = aN from rfl, hn]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases coord i with
    | inl l => cases hb : bitsN.1 l <;> simp [hb,coeffN,alignedHalfWords,walshLocatorBitWord]
    | inr r => cases hb : normalBitsN r <;> simp [hb,coeffN,alignedHalfWords,walshLocatorBitWord]
  · rw [show dstO+(eO (coord i)).val = aO from rfl, ho]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases coord i with
    | inl l => cases hb : bitsO.1 l <;> simp [hb,coeffO,alignedHalfWords,walshLocatorBitWord]
    | inr r => cases hb : bitsO.2 r <;> simp [hb,coeffO,alignedHalfWords,walshLocatorBitWord]

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianRawScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Scatter two complete radix streams using their authenticated logical-to-physical
locator tables. The shared context contains the two source bases, followed by
the two locator bases and then the two output bases. -/
def selectorLowCartesianRawScatterJob : Stmt :=
  .set 2 (M (v 0) +' v 1) ;;
  .set 3 (M (v 0 +' k 1) +' v 1) ;;
  .set 4 (M (v 0 +' k 2) +' v 1) ;;
  .set 5 (M (v 0 +' k 3) +' v 1) ;;
  .set 6 (M (v 0 +' k 4) +' M (v 4)) ;;
  .set 7 (M (v 0 +' k 5) +' M (v 5)) ;;
  .store (v 6) (M (v 2)) ;;
  .store (v 7) (M (v 3)) ;;
  .set 0 (k 0)

def selectorLowCartesianRawScatterJobTime : ℕ := 100

theorem selectorLowCartesianRawScatterJob_meets {lim : Limits} {P : Program}
    {d entry n ctx srcN srcO locN locO dstN dstO : ℕ} {mem : ℕ → ℤ}
    (j : Fin n) (eN eO : Fin n ≃ Fin n) (normal : Fin n → Fin 4)
    (opposite : Fin n → Fin 3)
    (he : P[entry]? = some selectorLowCartesianRawScatterJob)
    (hc : ∀ i : Fin 6, mem (ctx+i.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][i.val] : ℤ))
    (hN : mem (srcN+j.val) = ((normal j).val : ℤ))
    (hO : mem (srcO+j.val) = ((opposite j).val : ℤ))
    (hLocN : mem (locN+j.val) = ((eN j).val : ℤ))
    (hLocO : mem (locO+j.val) = ((eO j).val : ℤ))
    (hCtx : ctx+6 ≤ lim.space)
    (hSrcN : srcN+n ≤ lim.space) (hSrcO : srcO+n ≤ lim.space)
    (hLocNb : locN+n ≤ lim.space) (hLocOb : locO+n ≤ lim.space)
    (hDstN : dstN+n ≤ lim.space) (hDstO : dstO+n ≤ lim.space)
    (hSepSrc : Apart dstN n srcO n) (hSep : Apart dstN n dstO n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word) :
    Meets lim P entry d [ctx,j.val] mem selectorLowCartesianRawScatterJobTime (fun ret out =>
      ret = 0 ∧ out (dstN+(eN j).val) = ((normal j).val : ℤ) ∧
      out (dstO+(eO j).val) = ((opposite j).val : ℤ) ∧
      ∀ z, z ≠ dstN+(eN j).val → z ≠ dstO+(eO j).val → out z = mem z) := by
  apply Meets.of_body he
  unfold selectorLowCartesianRawScatterJob selectorLowCartesianRawScatterJobTime
  have hj := j.isLt
  have hnj := (eN j).isLt
  have hoj := (eO j).isLt
  have hdN := (normal j).isLt
  have hdO := (opposite j).isLt
  have hc0 : mem ctx = (srcN : ℤ) := by simpa using hc ⟨0,by decide⟩
  have hc1 : mem ((ctx : ℤ)+1).toNat = (srcO : ℤ) := by
    rw [show ((ctx : ℤ)+1).toNat = ctx+1 by omega]
    exact hc ⟨1,by decide⟩
  have hcn1 : mem (ctx+1) = (srcO : ℤ) := hc ⟨1,by decide⟩
  have hc2 : mem ((ctx : ℤ)+2).toNat = (locN : ℤ) := by
    rw [show ((ctx : ℤ)+2).toNat = ctx+2 by omega]
    exact hc ⟨2,by decide⟩
  have hcn2 : mem (ctx+2) = (locN : ℤ) := hc ⟨2,by decide⟩
  have hc3 : mem ((ctx : ℤ)+3).toNat = (locO : ℤ) := by
    rw [show ((ctx : ℤ)+3).toNat = ctx+3 by omega]
    exact hc ⟨3,by decide⟩
  have hcn3 : mem (ctx+3) = (locO : ℤ) := hc ⟨3,by decide⟩
  have hc4 : mem ((ctx : ℤ)+4).toNat = (dstN : ℤ) := by
    rw [show ((ctx : ℤ)+4).toNat = ctx+4 by omega]
    exact hc ⟨4,by decide⟩
  have hcn4 : mem (ctx+4) = (dstN : ℤ) := hc ⟨4,by decide⟩
  have hc5 : mem ((ctx : ℤ)+5).toNat = (dstO : ℤ) := by
    rw [show ((ctx : ℤ)+5).toNat = ctx+5 by omega]
    exact hc ⟨5,by decide⟩
  have hcn5 : mem (ctx+5) = (dstO : ℤ) := hc ⟨5,by decide⟩
  light_set ((srcN+j.val : ℕ) : ℤ) using hc0,Nat.cast_add
  light_set ((srcO+j.val : ℕ) : ℤ) using hc1,hcn1,Nat.cast_add
  light_set ((locN+j.val : ℕ) : ℤ) using hc2,hcn2,Nat.cast_add
  light_set ((locO+j.val : ℕ) : ℤ) using hc3,hcn3,Nat.cast_add
  light_set ((dstN+(eN j).val : ℕ) : ℤ) using hc4,hcn4,hLocN,Nat.cast_add
  light_set ((dstO+(eO j).val : ℕ) : ℤ) using hc5,hcn5,hLocO,Nat.cast_add
  light_store (dstN+(eN j).val) ((normal j).val : ℤ) using hN
  have hSource : srcO+j.val ≠ dstN+(eN j).val := by unfold Apart at hSepSrc; omega
  have hO' : Function.update mem (dstN+(eN j).val) ((normal j).val : ℤ) (srcO+j.val) =
      ((opposite j).val : ℤ) := by rwa [Function.update_of_ne hSource]
  light_store (dstO+(eO j).val) ((opposite j).val : ℤ) using hO'
  light_set 0
  have hDst : dstN+(eN j).val ≠ dstO+(eO j).val := by unfold Apart at hSep; omega
  exact ⟨rfl,by simp [hDst],by simp,fun z hn ho => by simp [hn,ho]⟩


theorem selectorLowCartesianRawScatter_meets {lim : Limits} {P : Program}
    {d entry pJob n ctx srcN srcO locN locO dstN dstO : ℕ} {μ : ℕ → ℤ}
    (eN eO : Fin n ≃ Fin n) (normal : Fin n → Fin 4) (opposite : Fin n → Fin 3)
    (he : P[entry]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hDepth : d < lim.depth)
    (hc : ∀ i : Fin 6, μ (ctx+i.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][i.val] : ℤ))
    (hN : ∀ j, μ (srcN+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j, μ (srcO+j.val) = ((opposite j).val : ℤ))
    (hLocN : ∀ j, μ (locN+j.val) = ((eN j).val : ℤ))
    (hLocO : ∀ j, μ (locO+j.val) = ((eO j).val : ℤ))
    (hCtx : ctx+6 ≤ lim.space)
    (hSrcN : srcN+n ≤ lim.space) (hSrcO : srcO+n ≤ lim.space)
    (hLocNb : locN+n ≤ lim.space) (hLocOb : locO+n ≤ lim.space)
    (hDstN : dstN+n ≤ lim.space) (hDstO : dstO+n ≤ lim.space)
    (hProtect : ∀ base len, (base,len) ∈ [(ctx,6),(srcN,n),(srcO,n),(locN,n),(locO,n)] →
      Apart base len dstN n ∧ Apart base len dstO n)
    (hSep : Apart dstN n dstO n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word) :
    Meets lim P entry d [n,ctx] μ (walshRawSelectorSweepTime n selectorLowCartesianRawScatterJobTime)
      (fun ret out => ret = (n : ℤ) ∧
        (∀ j : Fin n, out (dstN+j.val) = ((normal (eN.symm j)).val : ℤ)) ∧
        (∀ j : Fin n, out (dstO+j.val) = ((opposite (eO.symm j)).val : ℤ)) ∧
        ∀ z, Outside dstN n z → Outside dstO n z → out z = μ z) := by
  let addrN (j : Fin n) := dstN+(eN j).val
  let addrO (j : Fin n) := dstO+(eO j).val
  have hInj (dst : ℕ) (e : Fin n ≃ Fin n) :
      Function.Injective (fun j => dst+(e j).val) :=
    fun _ _ h => e.injective (Fin.ext (Nat.add_left_cancel h))
  have hNe (i j : Fin n) : addrN i ≠ addrO j := by
    have := (eN i).isLt
    have := (eO j).isLt
    unfold Apart at hSep
    dsimp [addrN,addrO]
    omega
  refine (walshRawSelectorSweep_meets addrN addrO (fun j => (normal j).val)
    (fun j => (opposite j).val) (hInj dstN eN) (hInj dstO eO) hNe
    he hDepth (by omega) (by omega) ?_).mono le_rfl ?_
  · intro j mem hFrame
    have keep {base len : ℕ} (h : (base,len) ∈ [(ctx,6),(srcN,n),(srcO,n),(locN,n),(locO,n)])
        (t : Fin len) : mem (base+t.val) = μ (base+t.val) := by
      obtain ⟨hn,ho⟩ := hProtect base len h
      unfold Apart at hn ho
      refine hFrame _ (fun i => ?_) (fun i => ?_)
      · have := (eN i).isLt
        have := t.isLt
        dsimp [addrN]
        omega
      · have := (eO i).isLt
        have := t.isLt
        dsimp [addrO]
        omega
    refine (selectorLowCartesianRawScatterJob_meets j eN eO normal opposite hJob
      (fun i => (keep (by simp) i).trans (hc i))
      ((keep (by simp) j).trans (hN j)) ((keep (by simp) j).trans (hO j))
      ((keep (by simp) j).trans (hLocN j)) ((keep (by simp) j).trans (hLocO j))
      hCtx hSrcN hSrcO hLocNb hLocOb hDstN hDstO ?_ hSep hSpace hFour).mono le_rfl ?_
    · obtain ⟨hs,_⟩ := hProtect srcO n (by simp)
      exact hs.symm
    · exact fun _ _ h => h.2
  · rintro ret out ⟨hr,hn,ho,hFrame⟩
    refine ⟨hr,fun j => ?_,fun j => ?_,fun z hzN hzO => ?_⟩
    · simpa [addrN] using hn (eN.symm j)
    · simpa [addrO] using ho (eO.symm j)
    · refine hFrame z (fun j => ?_) (fun j => ?_)
      · have := (eN j).isLt
        unfold Outside at hzN
        dsimp [addrN]
        omega
      · have := (eO j).isLt
        unfold Outside at hzO
        dsimp [addrO]
        omega

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianUnpackScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Unpack both complete logical words, then scatter to their respective
physical locator orders. The two ranks are value arguments. -/
def selectorLowCartesianUnpackScatterBody (pUnpack pScatter : ℕ) : Stmt :=
  .call pUnpack [v 0,k 4,v 2,v 3,v 4,v 5,v 7] 9 ;;
  .call pUnpack [v 1,k 3,v 2,v 3,v 4,v 6,v 7] 9 ;;
  .call pScatter [v 7,v 8] 0 ;;
  .set 0 (k 0)

def selectorLowCartesianUnpackScatterTime (n rankBits bits : ℕ) : ℕ :=
  2*selectorLowRadixUnpackTime n rankBits bits+
    walshRawSelectorSweepTime n selectorLowCartesianRawScatterJobTime+100

/-- Both packed raw words fit in twice as many bits as there are
coordinates, which suffices for the two radix decoders. -/
theorem selectorLowCartesianWordRank_bits {n bits : ℕ}
    (normal : Fin n → Fin 4) (opposite : Fin n → Fin 3) (hBits : 2*n ≤ bits) :
    (selectorLowWordRank 4 n normal).val < 2^bits ∧
      (selectorLowWordRank 3 n opposite).val < 2^bits := by
  have hFour : (4 : ℕ)^n ≤ 2^bits := by
    calc
      _ = 2^(2*n) := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hBits
  exact ⟨(selectorLowWordRank 4 n normal).isLt.trans_le hFour,
    (selectorLowWordRank 3 n opposite).isLt.trans_le
      ((Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) n).trans hFour)⟩

theorem selectorLowCartesianUnpackScatter_meets {lim : Limits} {P : Program}
    {d entry pUnpack pScatter pDivmod pMod pQuot pJob n ctx srcN srcO locN locO dstN dstO
      fr powers bits rankBits V : ℕ} {μ : ℕ → ℤ}
    (eN eO : Fin n ≃ Fin n) (normal : Fin n → Fin 4) (opposite : Fin n → Fin 3)
    (he : P[entry]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hDepth : d+2 < lim.depth)
    (hPreN : Emod.Pre lim 4 V fr) (hPreO : Emod.Pre lim 3 V fr)
    (hRankN : (selectorLowWordRank 4 n normal).val ≤ V)
    (hRankO : (selectorLowWordRank 3 n opposite).val ≤ V)
    (hRankBitsN : (selectorLowWordRank 4 n normal).val < 2^rankBits)
    (hRankBitsO : (selectorLowWordRank 3 n opposite).val < 2^rankBits)
    (hBitsN : (selectorLowWordRank 4 n normal).val < 2^bits)
    (hBitsO : (selectorLowWordRank 3 n opposite).val < 2^bits)
    (hMax : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits))
    (hc : ∀ i : Fin 6, μ (ctx+i.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][i.val] : ℤ))
    (hLocN : ∀ j, μ (locN+j.val) = ((eN j).val : ℤ))
    (hLocO : ∀ j, μ (locO+j.val) = ((eO j).val : ℤ))
    (hCtx : ctx+6 ≤ fr)
    (hPow : powers+bits ≤ fr)
    (hsN : srcN+n ≤ fr) (hsO : srcO+n ≤ fr)
    (hlN : locN+n ≤ fr) (hlO : locO+n ≤ fr)
    (htN : dstN+n ≤ fr) (htO : dstO+n ≤ fr)
    (hSrc : Apart srcN n srcO n)
    (hDst : Apart dstN n dstO n)
    (hProtectUnpack : ∀ base len, (base,len) ∈ [(ctx,6),(powers,bits),(locN,n),(locO,n)] →
      Apart base len srcN n ∧ Apart base len srcO n)
    (hProtectScatter : ∀ base len, (base,len) ∈ [(ctx,6),(srcN,n),(srcO,n),(locN,n),(locO,n)] →
      Apart base len dstN n ∧ Apart base len dstO n) :
    Meets lim P entry d [(selectorLowWordRank 4 n normal).val,(selectorLowWordRank 3 n opposite).val,
      fr,powers,bits,srcN,srcO,n,ctx] μ (selectorLowCartesianUnpackScatterTime n rankBits bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin n, out (dstN+j.val) = ((normal (eN.symm j)).val : ℤ)) ∧
        (∀ j : Fin n, out (dstO+j.val) = ((opposite (eO.symm j)).val : ℤ)) ∧
        ∀ z < fr, Outside srcN n z → Outside srcO n z →
          Outside dstN n z → Outside dstO n z → out z = μ z) := by
  have hFr : fr ≤ lim.space := by have := hPreN.free; omega
  have hSpace := hPreN.space
  have hw4 : 4 ≤ lim.word := by
    have hPow1 : 1 ≤ (2 : ℤ)^bits := one_le_pow₀ (by decide)
    linarith
  have hMax3 : (3 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    have hPow0 : 0 ≤ (2 : ℤ)^bits := by positivity
    linarith
  have hRankFitN : ((selectorLowWordRank 4 n normal).val : ℤ) ≤ lim.word := by
    have := hPreN.word
    omega
  have hRankFitO : ((selectorLowWordRank 3 n opposite).val : ℤ) ≤ lim.word := by
    have := hPreO.word
    omega
  have hn (base len j : ℕ) (hj : j < len) (h : Apart base len srcN n) :
      Outside srcN n (base+j) := by unfold Apart at h; unfold Outside; omega
  have ho (base len j : ℕ) (hj : j < len) (h : Apart base len srcO n) :
      Outside srcO n (base+j) := by unfold Apart at h; unfold Outside; omega
  apply Meets.of_body he
  unfold selectorLowCartesianUnpackScatterBody selectorLowCartesianUnpackScatterTime
  have hRunN := selectorLowRadixUnpack_meets (d := d+1) (dst := srcN) normal
    hUnpack hDiv hMod hQuot (by omega) hPreN hRankN hRankBitsN hBitsN hMax hPowers hPow hsN
    (hProtectUnpack powers bits (by simp)).1
  light_call hRunN with ret memN hPost
  obtain ⟨rfl,hDigitsN,hKeepN⟩ := hPost
  have hPowers' : Seg memN powers (powList 2 bits) := by
    apply hPowers.congr
    intro j hj
    rw [length_powList] at hj
    exact hKeepN _ (by omega) (hn _ _ _ hj (hProtectUnpack powers bits (by simp)).1)
  have hRunO := selectorLowRadixUnpack_meets (d := d+1) (dst := srcO) opposite
    hUnpack hDiv hMod hQuot (by omega) hPreO hRankO hRankBitsO hBitsO hMax3 hPowers' hPow hsO
    (hProtectUnpack powers bits (by simp)).2
  light_call hRunO with ret memO hPost
  obtain ⟨rfl,hDigitsO,hKeepO⟩ := hPost
  have hDigitsN' (j : Fin n) : memO (srcN+j.val) = ((normal j).val : ℤ) :=
    (hKeepO _ (by have := j.isLt; omega) (ho _ _ _ j.isLt hSrc)).trans (hDigitsN j)
  have hInputs (base len : ℕ) (hpart :
      (base,len) ∈ [(ctx,6),(powers,bits),(locN,n),(locO,n)])
      (hBound : base+len ≤ fr) (j : Fin len) : memO (base+j.val) = μ (base+j.val) := by
    obtain ⟨hbN,hbO⟩ := hProtectUnpack base len hpart
    have hj := j.isLt
    rw [hKeepO _ (by omega) (ho _ _ _ hj hbO),hKeepN _ (by omega) (hn _ _ _ hj hbN)]
  have hRunS := selectorLowCartesianRawScatter_meets (d := d+1) eN eO normal opposite
    hScatter hJob (by omega)
    (fun i => (hInputs ctx 6 (by simp) hCtx i).trans (hc i))
    hDigitsN' hDigitsO
    (fun i => (hInputs locN n (by simp) hlN i).trans (hLocN i))
    (fun i => (hInputs locO n (by simp) hlO i).trans (hLocO i))
    (hCtx.trans hFr) (hsN.trans hFr) (hsO.trans hFr) (hlN.trans hFr) (hlO.trans hFr)
    (htN.trans hFr) (htO.trans hFr) hProtectScatter hDst hSpace hw4
  light_call hRunS with ret out hPost
  obtain ⟨rfl,hN,hO,hKeep⟩ := hPost
  light_set 0
  refine ⟨rfl,hN,hO,fun z hz hzN hzO htn hto => ?_⟩
  exact (hKeep _ htn hto).trans ((hKeepO _ hz hzO).trans (hKeepN _ hz hzN))

end APSPResearch

end

/-! ### merged from `OracleWalshPackedSelectorBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode a packed selector word into the bit cells used by the raw word
scatter. The high-to-low scan reuses the verified single-bit remainder step. -/
def walshPackedSelectorBitsBody : Stmt :=
  .for 6 (v 3)
    (.set 4 (v 3 -' k 1 -' v 6) ;;
      .set 7 (M (v 1 +' v 4)) ;;
      .set 5 (k 0) ;;
      walshMiddleXorDropBody 0 ;;
      .store (v 2 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def walshPackedSelectorBitsTime (bits : ℕ) : ℕ := 75*bits+20

private theorem walshSelectorPrefix_succ {bits : ℕ} (w : Fin bits → Bool) (j : Fin bits) :
    (walshFrequencyPrefix w (j.val+1) : ℤ) =
      (walshFrequencyPrefix w j.val : ℤ) + if w j then (2 : ℤ)^j.val else 0 := by
  have hh : walshFrequencyPrefix w (j.val+1) =
      walshFrequencyPrefix w j.val + if w j then 2^j.val else 0 := by
    unfold walshFrequencyPrefix
    rw [Finset.sum_range_succ, dif_pos j.isLt]
  rw [hh]
  cases w j <;> simp

theorem walshPackedSelectorBits_meets
    {lim : Limits} {P : Program} {d entry powers dst bits : ℕ} {μ : ℕ → ℤ}
    (w : Fin bits → Bool)
    (he : P[entry]? = some walshPackedSelectorBitsBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hDst : dst+bits ≤ lim.space)
    (hApart : Apart powers bits dst bits)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits w).val,powers,dst,bits] μ
      (walshPackedSelectorBitsTime bits) (fun ret out =>
        ret = 0 ∧ (∀ i : Fin bits, out (dst+i.val) = walshLocatorBitWord (w i)) ∧
        SameOutside μ out dst bits) := by
  apply Meets.of_body he
  let state (j : ℕ) (ix flag weight : ℤ) (mem : ℕ → ℤ) := State.mk
    (frame [walshFrequencyPrefix w (bits-j),powers,dst,bits,ix,flag,j,weight]) mem
  let Inv := fun j σ => ∃ ix flag weight mem, σ = state j ix flag weight mem ∧
    (∀ i : Fin bits, bits-j ≤ i.val → mem (dst+i.val) = walshLocatorBitWord (w i)) ∧
    SameOutside μ mem dst bits
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hLimit (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj :
      ((2^j : ℕ) : ℤ) ≤ ((2^bits : ℕ) : ℤ)).trans hBound
  have hPre (j : ℕ) (hj : j ≤ bits) :
      (walshFrequencyPrefix w j : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshFrequencyPrefix_lt w j).le : _ ≤ ((2^j : ℕ) : ℤ)).trans (hLimit j hj)
  unfold walshPackedSelectorBitsBody walshPackedSelectorBitsTime
  refine Ends.next (75*bits+10) (Ends.for Inv bits 65 ?_ ?_ ?_ ?_ hBits ?_) ?_
  · refine ⟨0,0,0,μ,?_,?_,fun _ _ => rfl⟩
    · simp [state,update_frame_setLocal,setLocal,walshFrequencyPrefix_full]
      exact (frame_append_zeros [↑↑((walshWordIndex bits) w),↑powers,↑dst,↑bits,0,0,0] 1).symm
    · intro i hi
      have := i.isLt
      omega
  · rintro i σ hi _ ⟨ix,flag,weight,mem,rfl,hDone,hFrame⟩
    let j : Fin bits := ⟨bits-1-i, by omega⟩
    have hlen : bits-i = j.val+1 := by dsimp [j]; omega
    have hnext : bits-(i+1) = j.val := by dsimp [j]; omega
    let pw := (2 : ℕ)^j.val
    have hCell : mem (powers+j.val) = (pw : ℤ) := by
      rw [hFrame _ (by have := j.isLt; unfold Outside; unfold Apart at hApart; omega)]
      exact hPowers _ j.isLt
    have hjZ : ((bits : ℤ)-1-i) = (j.val : ℤ) := by dsimp [j]; omega
    have hCellZ : mem ((powers : ℤ)+(j.val : ℤ)).toNat = (pw : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hCell
    have hPower : (pw : ℤ) ≤ lim.word := hLimit _ j.isLt.le
    have hj := j.isLt
    have hPow0 : 0 ≤ (pw : ℤ) := by positivity
    light_set (j.val : ℤ) using state,hjZ
    light_set (pw : ℤ) using state,hCellZ,hCell
    light_set 0 using state
    have hPrefix : (walshFrequencyPrefix w (bits-i) : ℤ) =
        walshFrequencyPrefix w j.val + if w j then (pw : ℤ) else 0 := by
      rw [hlen,walshSelectorPrefix_succ w j]
      norm_cast
    let loc := frame [walshFrequencyPrefix w (bits-i),powers,dst,bits,(j.val : ℤ),0,i,(pw : ℤ)]
    change Ends _ _ _ _ ⟨loc,mem⟩ _ _
    have huFit := hPre (bits-i) (Nat.sub_le _ _)
    have hDrop := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 0)
      (loc := loc) (μ := mem) (walshFrequencyPrefix w j.val) pw (w j) false
      (by decide) (by decide) (by simpa [loc] using hPrefix) rfl rfl
      (walshFrequencyPrefix_lt w j.val) hPower
      (by simpa [loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using huFit) hOne
    refine Ends.pieceThen hDrop ?_ (by light_time)
    rintro _ rfl
    let loc' := Function.update (Function.update loc 0 (walshFrequencyPrefix w j.val : ℤ)) 5
      (walshLocatorBitWord (false ^^ w j))
    have hVal : 0 ≤ walshLocatorBitWord (w j) ∧ walshLocatorBitWord (w j) ≤ lim.word := by
      cases w j <;> simp [walshLocatorBitWord] <;> omega
    change Ends _ _ _ (Stmt.store (v 2 +' v 4) (v 5)) ⟨loc',mem⟩ _ _
    have hDstVal : Expr.val ⟨loc',mem⟩ (v 2 +' v 4) = ((dst+j.val : ℕ) : ℤ) := by
      simp [loc',loc,Expr.val,Nat.cast_add]
    have hBitVal : Expr.val ⟨loc',mem⟩ (v 5) = walshLocatorBitWord (w j) := by
      simp [loc',loc,Expr.val]
    refine Ends.storeLast ?_ (by light_side [loc',loc,Nat.cast_add]) (by light_time)
    rw [hDstVal, Int.toNat_natCast, hBitVal]
    refine ⟨rfl, (j.val : ℤ), walshLocatorBitWord (w j), (pw : ℤ),Function.update mem (dst+j.val) (walshLocatorBitWord (w j)),?_,?_,?_⟩
    · simp [state,loc',loc,update_frame_setLocal,hnext,Nat.cast_add]
    · intro q hq
      by_cases hEq : q = j
      · subst q
        simp
      · have hNe := Fin.val_ne_of_ne hEq
        rw [Function.update_of_ne (by omega)]
        exact hDone q (by omega)
    · intro z hz
      unfold Outside at hz
      rw [Function.update_of_ne (by omega)]
      exact hFrame z hz
  · rintro _ _ ⟨ix,flag,weight,mem,rfl,hDone,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,fun i => hDone i (by omega),hFrame⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ix,flag,weight,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

/-- The locator positions are exactly the selected indices in decreasing
physical order, as produced by a high-to-low mask scan. -/
theorem walshRawLocator_inner_list {M k : ℕ} (Q : WalshBandBlock M k) (i : Fin M) :
    binaryLocatorIndex M k Q (.inl i) =
      (retainedIndices Q.val).get ⟨i.val, by
        rw [retainedIndices_length, Q.property]
        exact i.isLt⟩ := by
  rfl

/-- The suffix addresses use the decreasing scan of the complementary
positions of the same mask. -/
theorem walshRawLocator_suffix_list {M k : ℕ} (Q : WalshBandBlock M k) (i : Fin k) :
    binaryLocatorIndex M k Q (.inr i) =
      (retainedIndices Q.valᶜ).get ⟨i.val, by
        rw [retainedIndices_length]
        have h : Q.valᶜ.card = k := by simp [Finset.card_compl,Q.property]
        rw [h]
        exact i.isLt⟩ := by
  rfl

end APSPResearch

end

/-! ### merged from `OracleWalshMaskLocatorLists` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Read the decoded mask in descending position order and append each
position to exactly one of the selected and complementary lists. -/
def walshMaskLocatorListsBody : Stmt :=
  .for 6 (v 3)
    (.set 7 (v 3 -' k 1 -' v 6) ;;
      .ite (M (v 0 +' v 7) =' k 1)
        (.store (v 1 +' v 4) (v 7) ;; .set 4 (v 4 +' k 1))
        (.store (v 2 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1))) ;;
  .set 0 (k 0)

def walshMaskLocatorListsTime (n : ℕ) : ℕ := 75*n+20

private def maskLocatorPrefix {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : List (Fin n) :=
  (((List.finRange n).reverse).take i).filter fun j => decide (j ∈ s)

private theorem maskLocatorPrefix_append {n : ℕ} (s : Finset (Fin n)) {i : ℕ} (hi : i < n) :
    maskLocatorPrefix s (i+1) =
      maskLocatorPrefix s i ++ (if ⟨n-1-i,by omega⟩ ∈ s then [⟨n-1-i,by omega⟩] else []) := by
  have hh : i < ((List.finRange n).reverse).length := by simpa using hi
  unfold maskLocatorPrefix
  rw [List.take_succ_eq_append_getElem hh,List.filter_append]
  have hj : (List.finRange n).reverse[i] = ⟨n-1-i,by omega⟩ := by
    apply Fin.ext
    simp [List.getElem_reverse]
  rw [hj]
  by_cases h : (⟨n-1-i,by omega⟩ : Fin n) ∈ s <;> simp [h]

private theorem maskLocatorPrefix_full {n : ℕ} (s : Finset (Fin n)) :
    maskLocatorPrefix s n = retainedIndices s := by
  unfold maskLocatorPrefix retainedIndices
  rw [List.take_of_length_le (by simp), List.filter_reverse]

private theorem maskLocatorPrefix_len {n : ℕ} (s : Finset (Fin n)) {i : ℕ} (_hi : i ≤ n) :
    (maskLocatorPrefix s i).length ≤ s.card := by
  have hSub : (maskLocatorPrefix s i).Sublist (maskLocatorPrefix s n) := by
    apply List.Sublist.filter
    have hTake : (List.finRange n).reverse.take n = (List.finRange n).reverse :=
      List.take_of_length_le (by simp)
    rw [hTake]
    exact List.take_sublist _ _
  rw [maskLocatorPrefix_full] at hSub
  simpa [retainedIndices_length] using hSub.length_le

private theorem walshLocatorSeg_snoc {mem : ℕ → ℤ} {addr : ℕ} {xs : List ℤ}
    (h : Seg mem addr xs) (x : ℤ) :
    Seg (Function.update mem (addr+xs.length) x) addr (xs++[x]) := by
  intro j hj
  by_cases hOld : j < xs.length
  · rw [Function.update_of_ne (by omega)]
    simpa [List.getD_eq_getElem?_getD,hOld,
      List.getElem?_append_left hOld] using h j hOld
  · have hEq : j = xs.length := by simp at hj; omega
    subst j
    simp

private theorem walshLocatorSeg_update {mem : ℕ → ℤ} {addr dst : ℕ} {xs : List ℤ}
    (h : Seg mem addr xs) (hOut : Outside addr xs.length dst) (x : ℤ) :
    Seg (Function.update mem dst x) addr xs := by
  intro j hj
  unfold Outside at hOut
  rw [Function.update_of_ne (by omega)]
  exact h j hj

theorem walshMaskLocatorLists_meets
    {lim : Limits} {P : Program} {d entry bits chosen excluded n : ℕ} {μ : ℕ → ℤ}
    (s : Finset (Fin n))
    (he : P[entry]? = some walshMaskLocatorListsBody)
    (hBits : bits+n ≤ lim.space) (hChosen : chosen+s.card ≤ lim.space)
    (hExcluded : excluded+sᶜ.card ≤ lim.space)
    (hSep : Apart chosen s.card excluded sᶜ.card)
    (hBitChosen : Apart bits n chosen s.card)
    (hBitExcluded : Apart bits n excluded sᶜ.card)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInput : ∀ j : Fin n, μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ s))) :
    Meets lim P entry d [bits,chosen,excluded,n,0,0] μ (walshMaskLocatorListsTime n)
      (fun ret out => ret = 0 ∧
        Seg out chosen ((retainedIndices s).map fun j => (j.val : ℤ)) ∧
        Seg out excluded ((retainedIndices sᶜ).map fun j => (j.val : ℤ)) ∧
        ∀ z, Outside chosen s.card z → Outside excluded sᶜ.card z → out z = μ z) := by
  let a := fun i => (maskLocatorPrefix s i).map fun j => (j.val : ℤ)
  let b := fun i => (maskLocatorPrefix sᶜ i).map fun j => (j.val : ℤ)
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame [bits,chosen,excluded,n,(a i).length,
      (b i).length,i,scratch],mem⟩ ∧ Seg mem chosen (a i) ∧ Seg mem excluded (b i) ∧
      ∀ z, Outside chosen s.card z → Outside excluded sᶜ.card z → mem z = μ z
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold walshMaskLocatorListsBody walshMaskLocatorListsTime
  refine Ends.next (75*n+10) (Ends.for Inv n 65 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨0,μ,?_,?_,?_,fun _ _ _ => rfl⟩
    · simp [a,b,maskLocatorPrefix,update_frame_setLocal,setLocal]
      exact (frame_append_zeros [↑bits,↑chosen,↑excluded,↑n,0,0,0] 1).symm
    · simp [a,maskLocatorPrefix,Seg.nil]
    · simp [b,maskLocatorPrefix,Seg.nil]
  · rintro i σ hi _ ⟨scratch,mem,rfl,ha,hb,hFrame⟩
    let j : Fin n := ⟨n-1-i,by omega⟩
    have hj := j.isLt
    have hjZ : (n : ℤ)-1-i = (j.val : ℤ) := by dsimp [j]; omega
    have hInput' : mem (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)) := by
      rw [hFrame _ (by unfold Outside; unfold Apart at hBitChosen; omega)
        (by unfold Outside; unfold Apart at hBitExcluded; omega)]
      exact hInput j
    have hInputZ : mem ((bits : ℤ)+(j.val : ℤ)).toNat =
        walshLocatorBitWord (decide (j ∈ s)) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hInput'
    have haLen : (a i).length ≤ s.card := by
      simpa [a] using maskLocatorPrefix_len s hi.le
    have hbLen : (b i).length ≤ sᶜ.card := by
      simpa [b] using maskLocatorPrefix_len sᶜ hi.le
    have haNext : (a (i+1)).length ≤ s.card := by
      simpa [a] using maskLocatorPrefix_len s (show i+1 ≤ n by omega)
    have hbNext : (b (i+1)).length ≤ sᶜ.card := by
      simpa [b] using maskLocatorPrefix_len sᶜ (show i+1 ≤ n by omega)
    have hFlag : 0 ≤ walshLocatorBitWord (decide (j ∈ s)) ∧
        walshLocatorBitWord (decide (j ∈ s)) ≤ lim.word := by
      by_cases h : j ∈ s <;> simp [walshLocatorBitWord,h,hOne]; omega
    light_set (j.val : ℤ) using hjZ
    refine Ends.iteLast ?_ ?_ (by light_side [hInputZ,hInput']) (by light_time)
    · intro hc
      have hm : j ∈ s := by
        by_contra hn
        have hz : walshLocatorBitWord (decide (j ∈ s)) = 0 := by simp [hn,walshLocatorBitWord]
        simp [Cond.Holds,Expr.val,frame,setLocal,hInput',hz] at hc
      have hA : a (i+1) = a i ++ [(j.val : ℤ)] := by
        simp [a,maskLocatorPrefix_append s hi,j,hm]
      have hB : b (i+1) = b i := by
        simp [b,maskLocatorPrefix_append sᶜ hi,j,hm]
      have hLen : (a (i+1)).length = (a i).length+1 := by simp [hA]
      light_store (chosen+(a i).length) (j.val : ℤ) using Nat.cast_add
      refine Ends.setTo (((a i).length+1 : ℕ) : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      refine ⟨rfl,(j.val : ℤ),Function.update mem (chosen+(a i).length) (j.val : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,hLen,hB,Nat.cast_add]
      · rw [hA]
        exact walshLocatorSeg_snoc ha _
      · rw [hB]
        exact walshLocatorSeg_update hb (by unfold Outside; unfold Apart at hSep; omega) _
      · intro z hz hz'
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hFrame z hz hz'
    · intro hc
      have hm : j ∉ s := by
        intro hh
        have hz : walshLocatorBitWord (decide (j ∈ s)) = 1 := by simp [hh,walshLocatorBitWord]
        simp [Cond.Holds,Expr.val,frame,setLocal,hInput',hz] at hc
      have hA : a (i+1) = a i := by
        simp [a,maskLocatorPrefix_append s hi,j,hm]
      have hB : b (i+1) = b i ++ [(j.val : ℤ)] := by
        simp [b,maskLocatorPrefix_append sᶜ hi,j,hm]
      have hLen : (b (i+1)).length = (b i).length+1 := by simp [hB]
      light_store (excluded+(b i).length) (j.val : ℤ) using Nat.cast_add
      refine Ends.setTo (((b i).length+1 : ℕ) : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      refine ⟨rfl,(j.val : ℤ),Function.update mem (excluded+(b i).length) (j.val : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,hLen,hA,Nat.cast_add]
      · rw [hA]
        exact walshLocatorSeg_update ha (by unfold Outside; unfold Apart at hSep; omega) _
      · rw [hB]
        exact walshLocatorSeg_snoc hb _
      · intro z hz hz'
        rw [Function.update_of_ne (by unfold Outside at hz'; omega)]
        exact hFrame z hz hz'
  · rintro _ _ ⟨scratch,mem,rfl,ha,hb,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,by simpa [a,maskLocatorPrefix_full] using ha,
      by simpa [b,maskLocatorPrefix_full] using hb,hFrame⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨scratch,mem,rfl,_,_,_⟩
    light_side
  · light_time
  · light_time

/-- Place the two lists next to each other to obtain precisely the array
of locator addresses read by the raw selector row producer. -/
theorem walshMaskLocatorArray_meets
    {lim : Limits} {P : Program} {d entry bits dst M k : ℕ} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k)
    (he : P[entry]? = some walshMaskLocatorListsBody)
    (hBits : bits+(M+k) ≤ lim.space) (hDst : dst+(M+k) ≤ lim.space)
    (hApart : Apart bits (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInput : ∀ j : Fin (M+k), μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ Q.val))) :
    Meets lim P entry d [bits,dst,((dst+M : ℕ) : ℤ),((M+k : ℕ) : ℤ),0,0] μ
      (walshMaskLocatorListsTime (M+k)) (fun ret out => ret = 0 ∧
        (∀ j : Fin (M+k), out (dst+j.val) =
          ((binaryLocatorIndex M k Q (finSumFinEquiv.symm j)).val : ℤ)) ∧
        SameOutside μ out dst (M+k)) := by
  have hc : Q.val.card = M := Q.property
  have hcc : Q.valᶜ.card = k := by simp [Finset.card_compl,hc]
  have hSep : Apart dst Q.val.card (dst+M) Q.valᶜ.card := by
    unfold Apart
    omega
  have hBitA : Apart bits (M+k) dst Q.val.card := by
    unfold Apart at hApart ⊢
    omega
  have hBitB : Apart bits (M+k) (dst+M) Q.valᶜ.card := by
    unfold Apart at hApart ⊢
    omega
  refine (walshMaskLocatorLists_meets Q.val he hBits (by omega) (by omega)
    hSep hBitA hBitB hSpace hOne hInput).mono le_rfl ?_
  intro ret out h
  obtain ⟨hRet,ha,hb,hFrame⟩ := h
  refine ⟨hRet,?_,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl i =>
      have hi : i.val < ((retainedIndices Q.val).map fun j => (j.val : ℤ)).length := by
        simp [retainedIndices_length,hc]
      rw [walshRawLocator_inner_list]
      simpa using ha i.val hi
    | inr i =>
      have hi : i.val < ((retainedIndices Q.valᶜ).map fun j => (j.val : ℤ)).length := by
        simp [retainedIndices_length,hcc]
      rw [walshRawLocator_suffix_list]
      simpa [Nat.add_assoc] using hb i.val hi
  · intro z hz
    apply hFrame z <;> unfold Outside at * <;> omega

/-- Decode the word-rank representation of a mask and build its packed
locator array with the existing high-to-low scan. -/
def walshPackedMaskLocatorBody (pBits pLists : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 4 +' v 5] 6 ;;
  .call pLists [v 2,v 3,v 3 +' v 4,v 4 +' v 5,k 0,k 0] 0

def walshPackedMaskLocatorTime (M k : ℕ) : ℕ :=
  walshPackedSelectorBitsTime (M+k)+walshMaskLocatorListsTime (M+k)+65

theorem walshPackedMaskLocator_meets
    {lim : Limits} {P : Program} {d entry pBits pLists powers scratch dst M k : ℕ}
    {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k)
    (he : P[entry]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hDst : dst+(M+k) ≤ lim.space)
    (hPowSep : Apart powers (M+k) scratch (M+k))
    (hDstSep : Apart scratch (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,
      powers,scratch,dst,M,k] μ (walshPackedMaskLocatorTime M k) (fun ret out =>
        ret = 0 ∧ (∀ j : Fin (M+k), out (dst+j.val) =
          ((binaryLocatorIndex M k Q (finSumFinEquiv.symm j)).val : ℤ)) ∧
        ∀ z, Outside scratch (M+k) z → Outside dst (M+k) z → out z = μ z) := by
  apply Meets.of_body he
  unfold walshPackedMaskLocatorBody walshPackedMaskLocatorTime
  let word := fun j : Fin (M+k) => decide (j ∈ Q.val)
  have hRank : ((walshWordIndex (M+k) word).val : ℤ) ≤ lim.word := by
    have h := (walshWordIndex (M+k) word).isLt
    omega
  have hBits := walshPackedSelectorBits_meets (d := d+1) word hB hPowers hPow hScratch
    hPowSep hSpace hOne hBound
  light_call hBits using word,Nat.cast_add with ret mem hPost
  obtain ⟨_,hDecoded,hFrame⟩ := hPost
  have hList := walshMaskLocatorArray_meets (d := d+1) Q hL hScratch hDst hDstSep hSpace
    hOne hDecoded
  refine Ends.callTo hList ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro r out h
  exact ⟨h.1,h.2.1,fun z hs hd => (h.2.2 z hd).trans (hFrame z hs)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianRawWords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Convert the actual Cartesian row and private-column indices into
physical raw words. The pack call and the unpack/scatter communicate
through a two-word rank buffer. -/
def selectorLowCartesianRawWordsBody (pPack pDecode : ℕ) : Stmt :=
  .call pPack [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pDecode [M (v 8),M (v 8 +' k 1),v 5,v 6,v 7,v 9,v 10,v 11,v 12] 0

theorem selectorLowCartesianRawWords_meets
    {lim : Limits} {P : Program}
    {d entry pPack pDecode pDivmod pMod pQuot M k a V fr powers bits ranks srcN srcO ctx
      rankBits : ℕ} {μ : ℕ → ℤ}
    (ha : a < 4^k*3^k) (i : Fin (4^M)) (o : Fin M → Fin 3)
    (he : P[entry]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hPre : Emod.Pre lim (3^k) V fr)
    (hRank : a ≤ V) (hBits : a/(3^k) < 2^bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hNFit : ((4^M*4^k : ℕ) : ℤ) ≤ lim.word)
    (hOFit : ((3^M*3^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPow : powers+bits ≤ fr)
    (hRanks : ranks+2 ≤ fr) (_hsN : srcN+(M+k) ≤ fr)
    (_hsO : srcO+(M+k) ≤ fr) (hCtx : ctx+6 ≤ fr)
    (Goal : ℤ → (ℕ → ℤ) → Prop)
    (hDecode :
      let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
        (selectorLowSharedOuterWordAt k a)
      let normal := w.1 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
      let opposite := w.2 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
      ∀ mem, (∀ x < fr, Outside ranks 2 x → mem x = μ x) →
        Meets lim P pDecode (d+1)
          [(selectorLowWordRank 4 (M+k) normal).val,(selectorLowWordRank 3 (M+k) opposite).val,
            fr,powers,bits,srcN,srcO,M+k,ctx] mem
          (selectorLowCartesianUnpackScatterTime (M+k) rankBits bits) Goal) :
    Meets lim P entry d
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,ctx] μ
      (selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80) Goal := by
  have hS := hPre.space
  have hFr := hPre.free
  have hW := hPre.word
  have hi := i.isLt
  have hO := (selectorLowWordRank 3 M o).isLt
  have hpN : (4^k : ℕ) ≤ 4^M*4^k := Nat.le_mul_of_pos_left _ (by positivity)
  have hpO : (3^k : ℕ) ≤ 3^M*3^k := Nat.le_mul_of_pos_left _ (by positivity)
  have hiFit : ((i.val : ℕ) : ℤ) ≤ lim.word := by
    have := hi.le.trans (Nat.le_mul_of_pos_right (4^M) (by positivity : 0 < 4^k))
    omega
  have hoFit : ((selectorLowWordRank 3 M o).val : ℤ) ≤ lim.word := by
    have := hO.le.trans (Nat.le_mul_of_pos_right (3^M) (by positivity : 0 < 3^k))
    omega
  have hRun := selectorLowCartesianPack_meets (d := d+1) hPack hDiv hMod hQuot
    (by omega) ha hi hO hPre hRank hBits hMax hNFit hOFit hPowers hPow hRanks
  apply Meets.of_body he
  unfold selectorLowCartesianRawWordsBody
  light_call hRun with ret mem hPost
  obtain ⟨rfl,hN,hO',hFrame⟩ := hPost
  have hFlat := selectorLowCartesianPackedRanks_flat ha i o
  let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
    (selectorLowSharedOuterWordAt k a)
  let normal := w.1 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  let opposite := w.2 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  have hN' : mem ranks = ((selectorLowWordRank 4 (M+k) normal).val : ℤ) := by
    rw [hN,hFlat]
  have hO'' : mem ((ranks : ℤ)+1).toNat = ((selectorLowWordRank 3 (M+k) opposite).val : ℤ) := by
    rw [show ((ranks : ℤ)+1).toNat = ranks+1 by omega,hO',hFlat]
  have hOn : mem (ranks+1) = ((selectorLowWordRank 3 (M+k) opposite).val : ℤ) := by
    rw [hO',hFlat]
  have hNF : ((selectorLowWordRank 4 (M+k) normal).val : ℤ) ≤ lim.word := by
    have hlt := (selectorLowWordRank 4 (M+k) normal).isLt
    have hlt' := hlt.trans_eq (pow_add _ _ _)
    omega
  have hOF : ((selectorLowWordRank 3 (M+k) opposite).val : ℤ) ≤ lim.word := by
    have hlt := (selectorLowWordRank 3 (M+k) opposite).isLt
    have hlt' := hlt.trans_eq (pow_add _ _ _)
    omega
  have hNext := hDecode mem hFrame
  light_call hNext using hN',hO'',hOn,normal,opposite,w,Nat.cast_add with ret out hPost
  exact hPost

/-- Disjoint storage for the two packed ranks, the two flat digit streams,
the two physical words, and the metadata they read. -/
def SelectorLowCartesianRawLayout
    (n fr bits ranks srcN srcO dstN dstO locN locO ctx powers : ℕ) : Prop :=
  let metadata := [(ctx,6),(powers,bits),(locN,n),(locO,n)]
  let output := [(ranks,2),(srcN,n),(srcO,n),(dstN,n),(dstO,n)]
  (∀ base len, (base,len) ∈ metadata++output → base+len ≤ fr) ∧
  (∀ base len ptr sz, (base,len) ∈ metadata → (ptr,sz) ∈ output → Apart base len ptr sz) ∧
  output.Pairwise (fun u v => Apart u.1 u.2 v.1 v.2)

theorem selectorLowCartesianPhysicalWords_meets
    {lim : Limits} {P : Program}
    {d entry pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob M k a V fr powers bits
      ranks srcN srcO dstN dstO locN locO ctx rankBits : ℕ} {μ : ℕ → ℤ}
    (ha : a < 4^k*3^k) (i : Fin (4^M)) (o : Fin M → Fin 3)
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hDepth : d+3 < lim.depth)
    (hPre : Emod.Pre lim (3^k) V fr)
    (hPreN : Emod.Pre lim 4 V fr) (hPreO : Emod.Pre lim 3 V fr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits))
    (hc : ∀ j : Fin 6, μ (ctx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), μ (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), μ (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) fr bits ranks srcN srcO
      dstN dstO locN locO ctx powers) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
        (selectorLowSharedOuterWordAt k a)
    Meets lim P entry d
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,ctx] μ
      (selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (M+k), out (dstN+j.val) = ((w.1 ((binaryLocatorIndex M k QN).symm j)).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (dstO+j.val) = ((w.2 ((binaryLocatorIndex M k QO).symm j)).val : ℤ)) ∧
        ∀ z < fr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
          Outside dstN (M+k) z → Outside dstO (M+k) z → out z = μ z) := by
  intro w
  obtain ⟨hBound,hMetadata,hPair⟩ := hLayout
  simp [List.pairwise_cons] at hPair
  obtain ⟨⟨_,_,_,_⟩,⟨hNO,hNDN,hNDO⟩,⟨hODN,hODO⟩,hDST⟩ := hPair
  let eN := finSumFinEquiv.symm.trans (binaryLocatorIndex M k QN)
  let eO := finSumFinEquiv.symm.trans (binaryLocatorIndex M k QO)
  let normal := w.1 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  let opposite := w.2 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  have h43 : (3 : ℕ)^(M+k) ≤ 4^(M+k) := Nat.pow_le_pow_left (by decide) _
  have h4 : (4 : ℕ)^(M+k) = 2^(2*(M+k)) := by rw [pow_mul]; rfl
  have hnWord := (selectorLowWordRank 4 (M+k) normal).isLt
  have hoWord := (selectorLowWordRank 3 (M+k) opposite).isLt.trans_le h43
  have hWord := hPre.word
  have hVS : (V : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ ((3^k : ℕ) : ℤ) := by positivity
    omega
  have hFitN : ((4^M*4^k : ℕ) : ℤ) ≤ lim.word := by
    rw [← pow_add]
    exact (by exact_mod_cast hSize : ((4^(M+k) : ℕ) : ℤ) ≤ V).trans hVS
  have hFitO : ((3^M*3^k : ℕ) : ℤ) ≤ lim.word := by
    rw [← pow_add]
    exact (by exact_mod_cast h43.trans hSize : ((3^(M+k) : ℕ) : ℤ) ≤ V).trans hVS
  have hBits' : 4^(M+k) ≤ 2^bits := h4 ▸ Nat.pow_le_pow_right (by decide) hBits
  have hRankBits' : 4^(M+k) ≤ 2^rankBits := h4 ▸ Nat.pow_le_pow_right (by decide) hRankBits
  have hADiv : a/3^k < 2^bits := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (ha.trans_le (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) (Nat.le_add_left k M)).trans hBits')))
  refine selectorLowCartesianRawWords_meets ha i o he hPack hDiv hMod hQuot (by omega)
    hPre hRank hADiv hMax hFitN hFitO hPowers (hBound powers bits (by simp)) (hBound ranks 2 (by simp))
    (hBound srcN (M+k) (by simp)) (hBound srcO (M+k) (by simp)) (hBound ctx 6 (by simp)) _ ?_
  dsimp only
  intro mem hFrame
  have hMem {base len j : ℕ}
      (hm : (base,len) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)])
      (hj : j < len) : mem (base+j) = μ (base+j) := by
    have hMem' : (base,len) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)] ++
        [(ranks,2),(srcN,M+k),(srcO,M+k),(dstN,M+k),(dstO,M+k)] :=
      List.mem_append_left _ hm
    have hB := hBound base len hMem'
    have hApart := hMetadata base len ranks 2 hm (by simp)
    unfold Apart at hApart
    exact hFrame _ (by omega) (by unfold Outside; omega)
  have hPowers' : Seg mem powers (powList 2 bits) := by
    apply hPowers.congr
    intro j hj
    rw [length_powList] at hj
    exact hMem (by simp) hj
  refine (selectorLowCartesianUnpackScatter_meets (d := d+1) eN eO normal opposite
    hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega) hPreN hPreO
    (hnWord.le.trans hSize) (hoWord.le.trans hSize)
    (hnWord.trans_le hRankBits') (hoWord.trans_le hRankBits')
    (hnWord.trans_le hBits') (hoWord.trans_le hBits') hMax4 hPowers'
    (fun j => (hMem (by simp) j.isLt).trans (hc j))
    (fun j => (hMem (by simp) j.isLt).trans (hLocN j))
    (fun j => (hMem (by simp) j.isLt).trans (hLocO j))
    (hBound ctx 6 (by simp)) (hBound powers bits (by simp)) (hBound srcN (M+k) (by simp))
    (hBound srcO (M+k) (by simp)) (hBound locN (M+k) (by simp)) (hBound locO (M+k) (by simp))
    (hBound dstN (M+k) (by simp)) (hBound dstO (M+k) (by simp))
    hNO hDST ?_ ?_).mono le_rfl ?_
  · exact fun base len h => ⟨hMetadata base len _ _ h (by simp),hMetadata base len _ _ h (by simp)⟩
  · intro base len h
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h :
      (base,len) = (ctx,6) ∨ (base,len) = (srcN,M+k) ∨
      (base,len) = (srcO,M+k) ∨ (base,len) = (locN,M+k) ∨
      (base,len) = (locO,M+k)) with hc'|hn'|ho'|hl'|hr'
    · exact ⟨hMetadata base len _ _ (by simp [hc']) (by simp),
        hMetadata base len _ _ (by simp [hc']) (by simp)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hn'
      exact ⟨hNDN,hNDO⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ho'
      exact ⟨hODN,hODO⟩
    · exact ⟨hMetadata base len _ _ (by simp [hl']) (by simp),
        hMetadata base len _ _ (by simp [hl']) (by simp)⟩
    · exact ⟨hMetadata base len _ _ (by simp [hr']) (by simp),
        hMetadata base len _ _ (by simp [hr']) (by simp)⟩
  · rintro ret out ⟨hr,hn,ho,hKeep⟩
    refine ⟨hr,?_,?_,fun z hz hR hSN hSO hDN hDO => (hKeep z hz hSN hSO hDN hDO).trans (hFrame z hz hR)⟩
    · simpa [normal,eN,Equiv.trans_apply] using hn
    · simpa [opposite,eO,Equiv.trans_apply] using ho

end APSPResearch

end

/-! ### merged from `SelectorLowConcreteOperandFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The fixed physical reader code shared by the weighted low operand jobs. -/
structure SelectorLowConcreteOperandCode (P : Program) (entry : ℕ) (sourceGates : Bool := false) where
  pCount : ℕ
  pGood : ℕ
  pContextRead : ℕ
  pOperandLookup : ℕ
  pPack : ℕ
  pRead : ℕ
  pMask : ℕ
  pNormal : ℕ
  pFrequency : ℕ
  pFreqRow : ℕ
  pMaskKey : ℕ
  pMaskFind : ℕ
  pMaskSearch : ℕ
  pMaskStep : ℕ
  pRelay : ℕ
  pDecode : ℕ
  pDivmod : ℕ
  pMod : ℕ
  pQuot : ℕ
  pDescriptor : ℕ
  pWrite : ℕ
  pPrepared : ℕ
  pPrepare : ℕ
  pLookup : ℕ
  pRank : ℕ
  pRow : ℕ
  pContext : ℕ
  pRoute : ℕ
  pXor : ℕ
  pGate : ℕ
  pSink : ℕ
  he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead)
  hCount : P[pCount]? = some walshRawCountBody
  hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask)
  hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup)
  hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead)
  hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency)
  pSource : ℕ := pRelay
  hRead : if sourceGates then
    P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pSource) ∧
      P[pSource]? = some (walshSourceRouteRelayBody pRelay)
    else P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay)
  hMaskCode : P[pMask]? = some (walshGlobalGoodCatalogBody pMaskKey pMaskFind)
  hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody
  hMaskFind : P[pMaskFind]? = some (selectorMaskCatalogFindBody pMaskSearch)
  hMaskSearch : P[pMaskSearch]? = some (selectorMaskLookupBody pMaskStep)
  hMaskStep : P[pMaskStep]? = some selectorMaskLookupStepBody
  hNormalCode : P[pNormal]? = some walshCompactNormalRankBody
  hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow)
  hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody
  hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared)
  hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod)
  hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot)
  hMod : P[pMod]? = some emodBody
  hQuot : P[pQuot]? = some exactQuotientBody
  hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite)
  hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody
  hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup)
  hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody
  hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext)
  hRank : P[pRank]? = some (walshLocatorRankBody pRow)
  hRow : P[pRow]? = some walshLocatorParityRowBody
  hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute)
  hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate)
  hx : P[pXor]? = some walshMiddleXorBody
  hg : P[pGate]? = some (walshTranslationPairGateBody pSink)
  hSink : P[pSink]? = some walshPhysicalBandLookupBody

/-- Read-only regions needed by the physical operand reader. Fresh route
and lookup descriptors are excluded because the reader writes them. -/
def selectorLowConcreteOperandReadRegions
    (gamma xi powers left right base width shiftL shiftR lenL lenR
      decode bits maskCtx keys payload count maskPowers levels ctx weightPowers M k : ℕ) :
    List (ℕ × ℕ) :=
  [(gamma,M*(M+k)),(xi,k*(M+k)),(powers,M),
    (left,2^M),(right,2^M),(base,(2^M*2^M)*width),(shiftL,lenL),(shiftR,lenR),
    (decode,bits),(maskCtx,5),(keys,count),(payload,count),(maskPowers,levels),
    (ctx,43),(weightPowers,M+k+1)]

private theorem selectorLowOperandMatrixAddr_lt {rows cols : ℕ}
    (i : Fin rows) (j : Fin cols) : i.val*cols+j.val < rows*cols := by
  have hh := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hh
  have hj := j.isLt
  omega

private theorem selectorLowOperandBandOffset_lt {M k : ℕ}
    {good : Finset (WalshBandBlock M k)} (Q : ↥good) (n f : Fin k → Bool)
    (middle : FoldMiddle M) :
    (walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
      (selectorPhysicalSortedSuffixRank good (Q,n,f)).val <
        (2^M*2^M)*selectorPhysicalBandWidth good := by
  have hm := (walshMiddleLayout M middle).isLt
  have hf := (selectorPhysicalSortedSuffixRank good (Q,n,f)).isLt
  have hh := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hm)
  rw [Nat.succ_mul] at hh
  change _ < selectorPhysicalBandWidth good at hf
  omega

theorem selectorWalshPhysicalContextFrame_of_seg {μ : ℕ → ℤ}
    {ctx : ℕ} {args : List ℤ} (hLen : args.length = 43) (hSeg : Seg μ ctx args) :
    ∀ a < 43, a ≠ 0 → a ≠ 25 → a ≠ 4 → a ≠ 26 → a ≠ 31 → μ (ctx+a) = frame args a := by
  intro a ha _ _ _ _ _
  have h := show a < args.length by omega
  rw [hSeg.get h]
  simp [frame,List.getD_eq_getElem?_getD,h]

/-- Invoke the actual concrete reader in a later memory state. The
metadata is authenticated in the initial heap. The locator words are
authenticated directly in the current heap so a caller can generate them. -/
theorem selectorLowConcreteOperand_of_frame_meets
    {lim : Limits} {P : Program}
    {d entry M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ mem : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (C : SelectorLowConcreteOperandCode P entry)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ a : Fin (M+k), mem (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), mem (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+5 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMask0 : μ maskCtx = (maskLevels : ℤ))
    (hMask1 : μ (maskCtx+1) = (maskCount : ℤ))
    (hMask2 : μ (maskCtx+2) = (maskKeys : ℤ))
    (hMask3 : μ (maskCtx+3) = (maskPowers : ℤ))
    (hMask4 : μ (maskCtx+4) = (maskPayload : ℤ))
    (hMaskMono : ∀ a b, a ≤ b → b < maskCount → μ (maskKeys+a) ≤ μ (maskKeys+b))
    (hMaskLevels : maskCount < 2^maskLevels)
    (hMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (hMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (hMaskKeys : maskKeys+maskCount ≤ lim.space)
    (hMaskPay : maskPayload+maskCount ≤ lim.space)
    (hMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (hMaskPow : ∀ a < maskLevels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hMaskKeysFit : ∀ a < maskCount, |μ (maskKeys+a)| ≤ lim.word)
    (hMaskPayFit : ∀ a < maskCount, |μ (maskPayload+a)| ≤ lim.word)
    (hMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (hContextFit : ctx+43 ≤ lim.space) (hLarge : (43 : ℤ) ≤ lim.word)
    (hWeightPow : ∀ a ≤ M+k, μ (weightPowers+a) = (2 : ℤ)^a)
    (hWeightRegion : weightPowers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hRun : |run| ≤ lim.word) (hWeight : (2 : ℤ)^(M+k) ≤ lim.word) :
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get i) (shiftsR.get j))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ a < 43, a ≠ 0 → a ≠ 25 → a ≠ 4 → a ≠ 26 → a ≠ 31 →
      μ (ctx+a) = frame args a) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →
    (∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions gamma xi
      powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k →
      ∀ off < n, mem (p+off) = μ (p+off)) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] mem
      (walshConcreteLocatorWeightedTime M k maskLevels bits)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ masked run normal opposite ∧
        Kept mem out fr) := by
  intro frequency masked args hLoad hRanks hOutput hStable
  have hKeep (p n off : ℕ) (hRegion : (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k) (hOff : off < n) :
      mem (p+off) = μ (p+off) := hStable p n hRegion off hOff
  have hGamma' (a : Fin M) (b : Fin (M+k)) :
      mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have heq := hKeep gamma (M*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΓ a b
  have hXi' (a : Fin k) (b : Fin (M+k)) :
      mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have heq := hKeep xi (k*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΞ a b
  have hPowers' (r : ℕ) (hr : r < M) : mem (powers+r) = ((2^r : ℕ) : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hr).trans (hPowers r hr)
  have hLeft' : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift) := fun w =>
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hLeft w)
  have hRight' : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift) := fun w =>
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hRight w)
  have hLoaded' : WalshPhysicalBandTableLoaded mem base good table := by
    intro Q n f middle
    rw [← hLoaded Q n f middle]
    unfold walshPhysicalBandCell
    rw [Nat.add_assoc]
    exact hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions])
      (selectorLowOperandBandOffset_lt Q n f middle)
  have hShiftL' (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) a.isLt).trans (hShiftL a)
  have hShiftR' (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) b.isLt).trans (hShiftR b)
  have hDecodePow' : Seg mem decodePowers (powList 2 bits) := by
    intro off hoff
    have hh : off < bits := by simpa only [length_powList] using hoff
    exact (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hh).trans
      (hDecodePow off hoff)
  have hMaskCtx' (a : ℕ) (ha : a < 5) : mem (maskCtx+a) = μ (maskCtx+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hKeys' (a : ℕ) (ha : a < maskCount) : mem (maskKeys+a) = μ (maskKeys+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hPayload' (a : ℕ) (ha : a < maskCount) : mem (maskPayload+a) = μ (maskPayload+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hWordPow' (a : ℕ) (ha : a ≤ M+k) : mem (weightPowers+a) = (2 : ℤ)^a :=
    (hKeep weightPowers (M+k+1) a (by simp [selectorLowConcreteOperandReadRegions])
      (by omega)).trans (hWeightPow a ha)
  refine walshConcreteLocatorWeightedOperand_meets (μ := mem) right run good table Γ Ξ normal opposite
    QL QR shiftsL shiftsR i j capL capR C.he C.hCount C.hGuard C.hContextRead C.hLookupEntry C.hPack
    C.hRead C.hMaskCode C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep C.hNormalCode
    C.hFrequencyCode C.hFrequencyRow C.hRelay C.hDecode C.hDiv C.hMod C.hQuot C.hDescriptor
    C.hWrite C.hPrepared C.hPrepare C.hLookupCode C.hRank C.hRow C.hContext C.hRouteCode C.hx C.hg
    C.hSink hDepth hN hO hGamma' hXi' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    hPowers' hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    hRegion hLoaded' hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL' hShiftR'
    hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow'
    hDecodeRegion hDecodeSep hBeforeRoute hMaskCtx hMaskCap
    ((by simpa only [Nat.add_zero] using hMaskCtx' 0 (by decide) : mem maskCtx = μ maskCtx).trans hMask0)
    ((hMaskCtx' 1 (by decide)).trans hMask1) ((hMaskCtx' 2 (by decide)).trans hMask2)
    ((hMaskCtx' 3 (by decide)).trans hMask3) ((hMaskCtx' 4 (by decide)).trans hMask4)
    (fun a b hab hb => by rw [hKeys' a (by omega),hKeys' b hb]; exact hMaskMono a b hab hb)
    hMaskLevels hMaskLevelFit hMaskFit hMaskKeys hMaskPay hMaskPowers
    (fun a ha => (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha).trans (hMaskPow a ha))
    (fun a ha => by rw [hKeys' a ha]; exact hMaskKeysFit a ha)
    (fun a ha => by rw [hPayload' a ha]; exact hMaskPayFit a ha)
    ?_ ?_ hContextFit hLarge hWordPow' hWeightRegion hFr hRun hWeight ?_ hRanks hOutput
  · intro a ha
    rw [hKeys' a ha,hPayload' a ha]
    exact hMaskSound a ha
  · intro Q
    obtain ⟨a,ha,heq⟩ := hMaskComplete Q
    exact ⟨a,ha,(hKeys' a ha).trans heq⟩
  · intro a ha _ _ _ _ _
    exact (hKeep ctx 43 a (by simp [selectorLowConcreteOperandReadRegions]) ha).trans
      (hLoad a ha ‹a ≠ 0› ‹a ≠ 25› ‹a ≠ 4› ‹a ≠ 26› ‹a ≠ 31›)

structure SelectorLowNativeOperandCode (P : Program) (entry : ℕ) where
  pCount : ℕ
  pGood : ℕ
  pContextRead : ℕ
  pOperandLookup : ℕ
  pPack : ℕ
  pRead : ℕ
  pMask : ℕ
  pNormal : ℕ
  pFrequency : ℕ
  pFreqRow : ℕ
  pMaskKey : ℕ
  pRelay : ℕ
  pDecode : ℕ
  pDivmod : ℕ
  pMod : ℕ
  pQuot : ℕ
  pDescriptor : ℕ
  pWrite : ℕ
  pPrepared : ℕ
  pPrepare : ℕ
  pLookup : ℕ
  pRank : ℕ
  pRow : ℕ
  pContext : ℕ
  pRoute : ℕ
  pXor : ℕ
  pGate : ℕ
  pSink : ℕ
  he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead)
  hCount : P[pCount]? = some walshRawCountBody
  hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask)
  hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup)
  hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead)
  hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency)
  hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay)
  hMaskCode : P[pMask]? = some (walshFixedPhaseMaskRankBody pMaskKey)
  hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody
  hNormalCode : P[pNormal]? = some walshCompactNormalRankBody
  hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow)
  hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody
  hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared)
  hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod)
  hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot)
  hMod : P[pMod]? = some emodBody
  hQuot : P[pQuot]? = some exactQuotientBody
  hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite)
  hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody
  hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup)
  hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody
  hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext)
  hRank : P[pRank]? = some (walshLocatorRankBody pRow)
  hRow : P[pRow]? = some walshLocatorParityRowBody
  hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute)
  hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate)
  hx : P[pXor]? = some walshMiddleXorBody
  hg : P[pGate]? = some (walshTranslationPairGateBody pSink)
  hSink : P[pSink]? = some walshPhysicalBandLookupBody


/-- Static memory used by the phase-local weighted reader. -/
def selectorLowNativeOperandReadRegions
    (gamma xi powers left right base width shiftL shiftR lenL lenR
      decode bits maskCtx ctx weightPowers M k : ℕ) : List (ℕ × ℕ) :=
  [(gamma,M*(M+k)),(xi,k*(M+k)),(powers,M),
    (left,2^M),(right,2^M),(base,(2^M*2^M)*width),(shiftL,lenL),(shiftR,lenR),
    (decode,bits),(maskCtx,2),(ctx,43),(weightPowers,M+k+1)]

private theorem selectorLowNativeOperandBandOffset_lt {M k : ℕ}
    {good : Finset (WalshBandBlock M k)} (order : ↥good ≃ Fin good.card) (Q : ↥good) (n f : Fin k → Bool)
    (middle : FoldMiddle M) :
    (walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
      (selectorPhysicalSuffixRankOf order (Q,n,f)).val <
        (2^M*2^M)*selectorPhysicalBandWidth good := by
  have hm := (walshMiddleLayout M middle).isLt
  have hf := (selectorPhysicalSuffixRankOf order (Q,n,f)).isLt
  have hh := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hm)
  rw [Nat.succ_mul] at hh
  change _ < selectorPhysicalBandWidth good at hf
  omega

set_option maxHeartbeats 1000000 in
theorem selectorLowNativeOperand_of_frame_meets
    {lim : Limits} {P : Program}
    {d entry M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx ctx weightPowers : ℕ} {μ mem : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (table : WalshBandTransform ℤ M k) (phase : ↥good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (C : SelectorLowNativeOperandCode P entry)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ a : Fin (M+k), mem (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), mem (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+2 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPhaseKey : μ maskCtx = selectorFiniteMaskKey phase.val.val)
    (hPhaseRank : μ (maskCtx+1) = ((order phase).val : ℤ)+1)
    (hPhaseKeyWord : |selectorFiniteMaskKey phase.val.val| ≤ lim.word)
    (hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hPhaseRankWord : ((order phase).val : ℤ)+1 ≤ lim.word)
    (hContextFit : ctx+43 ≤ lim.space) (hLarge : (43 : ℤ) ≤ lim.word)
    (hWeightPow : ∀ a ≤ M+k, μ (weightPowers+a) = (2 : ℤ)^a)
    (hWeightRegion : weightPowers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hRun : |run| ≤ lim.word) (hWeight : (2 : ℤ)^(M+k) ≤ lim.word) :
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get i) (shiftsR.get j))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ a < 43, a ≠ 0 → a ≠ 25 → a ≠ 4 → a ≠ 26 → a ≠ 31 →
      μ (ctx+a) = frame args a) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = phase.val),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSuffixRankOf order
          (walshAcceptedNormalSuffix good normal hc (hg.symm ▸ phase.property) frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood {phase.val} normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right {phase.val} Γ Ξ masked normal opposite)| ≤ lim.word) →
    (∀ p n, (p,n) ∈ selectorLowNativeOperandReadRegions gamma xi
      powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx ctx weightPowers M k →
      ∀ off < n, mem (p+off) = μ (p+off)) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] mem
      (walshNativeLocatorWeightedTime M k bits)
      (fun ret out => ret = walshGlobalOperand right {phase.val} Γ Ξ masked run normal opposite ∧
        Kept mem out fr) := by
  intro frequency masked args hLoad hRanks hOutput hStable
  have hKeep (p n off : ℕ) (hRegion : (p,n) ∈ selectorLowNativeOperandReadRegions
      gamma xi powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx ctx weightPowers M k) (hOff : off < n) :
      mem (p+off) = μ (p+off) := hStable p n hRegion off hOff
  have hGamma' (a : Fin M) (b : Fin (M+k)) :
      mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have heq := hKeep gamma (M*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowNativeOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΓ a b
  have hXi' (a : Fin k) (b : Fin (M+k)) :
      mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have heq := hKeep xi (k*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowNativeOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΞ a b
  have hPowers' (r : ℕ) (hr : r < M) : mem (powers+r) = ((2^r : ℕ) : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) hr).trans (hPowers r hr)
  have hLeft' : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift) := fun w =>
    (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hLeft w)
  have hRight' : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift) := fun w =>
    (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hRight w)
  have hLoaded' : WalshPhysicalBandTableLoadedOf mem base order table := by
    intro Q n f middle
    rw [← hLoaded Q n f middle]
    unfold walshPhysicalBandCellOf
    rw [Nat.add_assoc]
    exact hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions])
      (selectorLowNativeOperandBandOffset_lt order Q n f middle)
  have hShiftL' (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) a.isLt).trans (hShiftL a)
  have hShiftR' (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) b.isLt).trans (hShiftR b)
  have hDecodePow' : Seg mem decodePowers (powList 2 bits) := by
    intro off hoff
    have hh : off < bits := by simpa only [length_powList] using hoff
    exact (hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) hh).trans
      (hDecodePow off hoff)
  have hMaskCtx' (a : ℕ) (ha : a < 2) : mem (maskCtx+a) = μ (maskCtx+a) :=
    hKeep _ _ _ (by simp [selectorLowNativeOperandReadRegions]) ha
  have hWordPow' (a : ℕ) (ha : a ≤ M+k) : mem (weightPowers+a) = (2 : ℤ)^a :=
    (hKeep weightPowers (M+k+1) a (by simp [selectorLowNativeOperandReadRegions])
      (by omega)).trans (hWeightPow a ha)
  refine walshNativeLocatorWeightedOperand_meets (μ := mem) right run good order table phase Γ Ξ normal opposite
    QL QR shiftsL shiftsR i j capL capR C.he C.hCount C.hGuard C.hContextRead C.hLookupEntry C.hPack
    C.hRead C.hMaskCode C.hMaskKey C.hNormalCode
    C.hFrequencyCode C.hFrequencyRow C.hRelay C.hDecode C.hDiv C.hMod C.hQuot C.hDescriptor
    C.hWrite C.hPrepared C.hPrepare C.hLookupCode C.hRank C.hRow C.hContext C.hRouteCode C.hx C.hg
    C.hSink hDepth hN hO hGamma' hXi' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    hPowers' hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    hRegion hLoaded' hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL' hShiftR'
    hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow'
    hDecodeRegion hDecodeSep hBeforeRoute hMaskCtx hMaskCap
    ((by simpa only [Nat.add_zero] using hMaskCtx' 0 (by decide) : mem maskCtx = μ maskCtx).trans hPhaseKey)
    ((hMaskCtx' 1 (by decide)).trans hPhaseRank) hPhaseKeyWord hKeyWord hPhaseRankWord
    hContextFit hLarge hWordPow' hWeightRegion hFr hRun hWeight ?_ hRanks hOutput
  · intro a ha _ _ _ _ _
    exact (hKeep ctx 43 a (by simp [selectorLowNativeOperandReadRegions]) ha).trans
      (hLoad a ha ‹a ≠ 0› ‹a ≠ 25› ‹a ≠ 4› ‹a ≠ 26› ‹a ≠ 31›)

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianRawBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Generating the raw words and evaluating the weighted physical
operand together have a squared-logarithmic per-cell charge. -/
theorem selectorLowCartesianOperandTime_logSq_le
    {n M k a rankBits bits maskLevels rankScale bitScale maskScale : ℕ}
    (ha : a < 4^k*3^k)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1)) :
    selectorLowCartesianPackTime k a bits+
      selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80+
      walshConcreteLocatorWeightedTime M k maskLevels bits ≤
      (13723+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hSq : L ≤ L^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hOne := hL.trans hSq
  have hOuter : a < 2^(4*k) := ha.trans_le (calc
    _ ≤ 4^k*4^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← mul_pow,pow_mul]; rfl)
  have hRounds : emodRounds a (3^k) ≤ 4*k := by
    rw [emodRounds,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt hOuter
  have hPack : selectorLowCartesianPackTime k a bits ≤ (678+29*bitScale)*L^2 := by
    unfold selectorLowCartesianPackTime selectorNatDivmodTime emodTime exactQuotientTime
    calc
      _ ≤ 43*(12*L)+29*(bitScale*L)+162 := by dsimp [L] at *; omega
      _ = (516+29*bitScale)*L+162 := by ring
      _ ≤ (516+29*bitScale)*L^2+162*L^2 := by
        have hConst : 162 ≤ 162*L^2 := by simpa using Nat.mul_le_mul_left 162 hOne
        gcongr
      _ = _ := by ring
  have hDim : M+k ≤ 6*L := by dsimp [L]; omega
  have hRow : 43*rankBits+29*bits+210 ≤ (43*rankScale+29*bitScale+210)*L := by
    have hConst : 210 ≤ 210*L := by simpa using Nat.mul_le_mul_left 210 hL
    calc
      _ ≤ 43*(rankScale*L)+29*(bitScale*L)+210*L := by
        change rankBits ≤ rankScale*L at hRankBits
        change bits ≤ bitScale*L at hBits
        omega
      _ = _ := by ring
  have hUnpack : selectorLowCartesianUnpackScatterTime (M+k) rankBits bits ≤
      (3465+516*rankScale+348*bitScale)*L^2 := by
    unfold selectorLowCartesianUnpackScatterTime selectorLowRadixUnpackTime
      selectorLowRadixUnpackRoundTime walshRawSelectorSweepTime selectorLowCartesianRawScatterJobTime
    calc
      _ = (2*(M+k))*(43*rankBits+29*bits+210)+130*(M+k)+165 := by ring
      _ ≤ (12*L)*((43*rankScale+29*bitScale+210)*L)+780*L+165 := by
        have hDouble : 2*(M+k) ≤ 12*L := by omega
        have hTail : 130*(M+k) ≤ 780*L := by omega
        gcongr
      _ = (2520+516*rankScale+348*bitScale)*L^2+780*L+165 := by ring
      _ ≤ (2520+516*rankScale+348*bitScale)*L^2+780*L^2+165*L^2 := by
        have hConst : 165 ≤ 165*L^2 := by simpa using Nat.mul_le_mul_left 165 hOne
        gcongr
      _ = _ := by ring
  have hReader := walshConcreteLocatorWeightedTime_logSq_le hM hk hMask hBits
  change _ ≤ (9500+140*maskScale+216*bitScale)*L^2 at hReader
  have hCall : 80 ≤ 80*L^2 := by simpa using Nat.mul_le_mul_left 80 hOne
  change _ ≤ (13723+516*rankScale+593*bitScale+140*maskScale)*L^2
  calc
    _ ≤ (678+29*bitScale)*L^2+(3465+516*rankScale+348*bitScale)*L^2+80*L^2+
        (9500+140*maskScale+216*bitScale)*L^2 := by omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianRawSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Reserve one shared bit scratch array, two locator arrays, and a
six-cell scatter context in this order. The two locator words are
computed from the packed masks in the caller arguments. -/
def selectorLowCartesianRawSetupBody (pLocator : ℕ) : Stmt :=
  .set 10 (v 4 +' v 5) ;;
  .set 11 (v 3 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;;
  .set 13 (v 12 +' v 10) ;;
  .call pLocator [v 0,v 2,v 3,v 11,v 4,v 5] 14 ;;
  .call pLocator [v 1,v 2,v 3,v 12,v 4,v 5] 14 ;;
  .store (v 13) (v 6) ;;
  .store (v 13 +' k 1) (v 7) ;;
  .store (v 13 +' k 2) (v 11) ;;
  .store (v 13 +' k 3) (v 12) ;;
  .store (v 13 +' k 4) (v 8) ;;
  .store (v 13 +' k 5) (v 9) ;;
  .set 0 (k 0)

def selectorLowCartesianRawSetupTime (M k : ℕ) : ℕ :=
  2*walshPackedMaskLocatorTime M k+200

theorem selectorLowCartesianRawSetup_meets
    {lim : Limits} {P : Program} {d entry pLocator pBits pLists powers arena M k
      srcN srcO dstN dstO : ℕ} {μ : ℕ → ℤ}
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space)
    (hArena : arena+3*(M+k)+6 ≤ lim.space)
    (hPowSep : Apart powers (M+k) arena (3*(M+k)+6))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hSrcN : (srcN : ℤ) ≤ lim.word) (_hSrcO : (srcO : ℤ) ≤ lim.word)
    (_hDstN : (dstN : ℤ) ≤ lim.word) (_hDstO : (dstO : ℤ) ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    let locN := arena+(M+k)
    let locO := locN+(M+k)
    let ctx := locO+(M+k)
    Meets lim P entry d
      [(walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,
        (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,
        powers,arena,M,k,srcN,srcO,dstN,dstO] μ
      (selectorLowCartesianRawSetupTime M k) (fun ret out => ret = 0 ∧
        (∀ j : Fin 6, out (ctx+j.val) =
          ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ)) ∧
        (∀ j : Fin (M+k), out (locN+j.val) =
          ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (locO+j.val) =
          ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ)) ∧
        SameOutside μ out arena (3*(M+k)+6)) := by
  intro locN locO ctx
  have hLocN : locN = arena+(M+k) := rfl
  have hLocO : locO = locN+(M+k) := rfl
  have hCtx : ctx = locO+(M+k) := rfl
  have hScratchSep : Apart powers (M+k) arena (M+k) := by
    unfold Apart at hPowSep ⊢
    omega
  have hRunN := walshPackedMaskLocator_meets (d := d+1) (scratch := arena) (dst := locN)
    QN hLocator hB hL (by omega) hPowers hPow (by omega) (by omega) hScratchSep
    (by unfold Apart; omega) hSpace hOne hBound
  apply Meets.of_body he
  unfold selectorLowCartesianRawSetupBody selectorLowCartesianRawSetupTime
  light_set ((M+k : ℕ) : ℤ) using Nat.cast_add
  light_set (locN : ℤ) using hLocN,Nat.cast_add
  light_set (locO : ℤ) using hLocO,Nat.cast_add
  light_set (ctx : ℤ) using hCtx,Nat.cast_add
  light_call hRunN using Nat.cast_add with ret memN hPost
  obtain ⟨rfl,hN,hKeepN⟩ := hPost
  have hPowers' (i : ℕ) (hi : i < M+k) : memN (powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hKeepN _ (by unfold Outside; unfold Apart at hPowSep; omega)
      (by unfold Outside; unfold Apart at hPowSep; omega)]
    exact hPowers i hi
  have hRunO := walshPackedMaskLocator_meets (d := d+1) (scratch := arena) (dst := locO)
    QO hLocator hB hL (by omega) hPowers' hPow (by omega) (by omega) hScratchSep
    (by unfold Apart; omega) hSpace hOne hBound
  light_call hRunO using Nat.cast_add with ret memO hPost
  obtain ⟨rfl,hO,hKeepO⟩ := hPost
  light_store ctx (srcN : ℤ)
  light_store (ctx+1) (srcO : ℤ) using Nat.cast_add
  light_store (ctx+2) (locN : ℤ) using Nat.cast_add
  light_store (ctx+3) (locO : ℤ) using Nat.cast_add
  light_store (ctx+4) (dstN : ℤ) using Nat.cast_add
  light_store (ctx+5) (dstO : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp
  · intro j
    have hj := j.isLt
    have hz (t : ℕ) : locN+j.val ≠ ctx+t := by omega
    have hz0 : locN+j.val ≠ ctx := by omega
    simp only [Function.update_of_ne (hz _),Function.update_of_ne hz0]
    rw [hKeepO (locN+j.val) (by unfold Outside; omega) (by unfold Outside; omega)]
    exact hN j
  · intro j
    have hj := j.isLt
    have hz (t : ℕ) : locO+j.val ≠ ctx+t := by omega
    have hz0 : locO+j.val ≠ ctx := by omega
    simpa only [State.mem,Function.update_of_ne (hz _),Function.update_of_ne hz0] using hO j
  · intro z hz
    unfold Outside at hz
    have hz' (t : ℕ) (ht : t < 6) : z ≠ ctx+t := by omega
    have hz0 : z ≠ ctx := by omega
    simp only [Function.update_of_ne (hz' 1 (by decide)),
      Function.update_of_ne (hz' 2 (by decide)), Function.update_of_ne (hz' 3 (by decide)),
      Function.update_of_ne (hz' 4 (by decide)), Function.update_of_ne (hz' 5 (by decide)),
      Function.update_of_ne hz0]
    rw [hKeepO z (by unfold Outside; omega) (by unfold Outside; omega),
      hKeepN z (by unfold Outside; omega) (by unfold Outside; omega)]

/-- Decode the two locator arrays from the masks in a six-word phase
metadata record. The remaining arguments match the raw scatter setup. -/
def selectorLowCartesianRawSetupFromMetaBody (pRaw : ℕ) : Stmt :=
  .call pRaw [M (v 0 +' k 2),M (v 0 +' k 3),v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

theorem selectorLowCartesianRawSetupFromMeta_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pRaw pLocator pBits pLists metadata powers arena M k srcN srcO dstN dstO : ℕ}
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowCartesianRawSetupFromMetaBody pRaw))
    (hRaw : P[pRaw]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+2 < lim.depth)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hArena : arena+3*(M+k)+6 ≤ lim.space)
    (hPowSep : Apart powers (M+k) arena (3*(M+k)+6))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hMeta : metadata+6 ≤ lim.space)
    (hMaskN : μ (metadata+2) = (selectorPhysicalGoodMask QN : ℤ))
    (hMaskO : μ (metadata+3) = (selectorPhysicalGoodMask QO : ℤ))
    (hWords : ∀ z ∈ ([metadata,powers,arena,M,k,srcN,srcO,dstN,dstO] : List ℤ), |z| ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    let locN := arena+(M+k)
    let locO := locN+(M+k)
    let ctx := locO+(M+k)
    Meets lim P entry d [metadata,powers,arena,M,k,srcN,srcO,dstN,dstO] μ
      (selectorLowCartesianRawSetupTime M k+65) (fun ret out => ret = 0 ∧
        (∀ j : Fin 6, out (ctx+j.val) =
          ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ)) ∧
        (∀ j : Fin (M+k), out (locN+j.val) =
          ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (locO+j.val) =
          ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ)) ∧
        SameOutside μ out arena (3*(M+k)+6)) := by
  intro locN locO ctx
  have hArgs (a : ℕ) (h : (a : ℤ) ∈ ([metadata,powers,arena,M,k,srcN,srcO,dstN,dstO] : List ℤ)) :
      (a : ℤ) ≤ lim.word := by simpa using hWords (a : ℤ) h
  have hA0 := hArgs metadata (by simp)
  have hA1 := hArgs powers (by simp)
  have hA2 := hArgs arena (by simp)
  have hA3 := hArgs M (by simp)
  have hA4 := hArgs k (by simp)
  have hA5 := hArgs srcN (by simp)
  have hA6 := hArgs srcO (by simp)
  have hA7 := hArgs dstN (by simp)
  have hA8 := hArgs dstO (by simp)
  have hMaskN' : μ ((metadata : ℤ)+2).toNat = (selectorPhysicalGoodMask QN : ℤ) := by
    rwa [show ((metadata : ℤ)+2).toNat = metadata+2 by omega]
  have hMaskO' : μ ((metadata : ℤ)+3).toNat = (selectorPhysicalGoodMask QO : ℤ) := by
    rwa [show ((metadata : ℤ)+3).toNat = metadata+3 by omega]
  have hMaskNWord : (selectorPhysicalGoodMask QN : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).isLt.le).trans hBound
  have hMaskOWord : (selectorPhysicalGoodMask QO : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).isLt.le).trans hBound
  have hRun := selectorLowCartesianRawSetup_meets (d := d+1) QN QO hRaw hLocator hB hL
    (by omega) hPowers hPow hArena hPowSep hSpace hOne hA5 hA6 hA7 hA8 hBound
  change Meets lim P pRaw (d+1)
    [(selectorPhysicalGoodMask QN : ℤ),(selectorPhysicalGoodMask QO : ℤ),
      powers,arena,M,k,srcN,srcO,dstN,dstO] μ _ _ at hRun
  apply Meets.of_body he
  unfold selectorLowCartesianRawSetupFromMetaBody
  refine Ends.callTo hRun (fun _ _ h => h) ?_ (by omega) (by light_time)
  light_side [hMaskN',hMaskO']

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianOperand` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Prepare one Cartesian row's physical word buffers and immediately
consume them with the weighted reader. The last six arguments supply the
two output word bases and the reader's fixed request data. -/
def selectorLowCartesianOperandBody (pWords pRead : ℕ) : Stmt :=
  .call pWords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 19 ;;
  .call pRead [v 13,v 14,v 11,v 15,v 16,v 17,v 18] 0

def selectorLowCartesianOperandTime (M k a rankBits bits maskLevels : ℕ) : ℕ :=
  selectorLowCartesianPackTime k a bits+
    selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80+
    walshConcreteLocatorWeightedTime M k maskLevels bits+50

set_option maxHeartbeats 800000 in
theorem selectorLowCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels : ℕ} {μ : ℕ → ℤ}
    (readerExtra : ℕ) (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run value : ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (hDepth : d < lim.depth)
    (hKeep : ∀ z, keep z → z < fr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := fun j => w.1 ((binaryLocatorIndex M k QN).symm j)
    let opposite := fun j => w.2 ((binaryLocatorIndex M k QO).symm j)
    (Meets lim P pWords (d+1)
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx] μ
      (selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80)
      (fun _ out =>
        (∀ j : Fin (M+k), out (dstN+j.val) = ((normal j).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (dstO+j.val) = ((opposite j).val : ℤ)) ∧
        ∀ z < fr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
          Outside dstN (M+k) z → Outside dstO (M+k) z → out z = μ z)) →
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshConcreteLocatorWeightedTime M k maskLevels bits+readerExtra)
        (fun ret out => ret = value ∧ ∀ z, keep z → out z = mid z)) →
    Meets lim P entry d
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,walshLocatorBitWord right,run,
        weightPowers,readerCtx] μ (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+readerExtra)
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  intro w normal opposite hWords hRead
  apply Meets.of_body he
  unfold selectorLowCartesianOperandBody selectorLowCartesianOperandTime
  refine Ends.callToThen hWords ?_ (by light_side) hDepth (by light_time)
  intro _ mid ⟨hN,hO,hFrame⟩
  have hSaved (z : ℕ) (hz : keep z) : mid z = μ z := by
    obtain ⟨hf,hr,hn,ho,hdn,hdo⟩ := hKeep z hz
    exact hFrame z hf hr hn ho hdn hdo
  refine Ends.callTo (hRead mid hN hO hSaved) ?_ (by light_side) hDepth (by light_time)
  intro ret out ⟨hValue,hOut⟩
  exact ⟨hValue,fun z hz => (hOut z hz).trans (hSaved z hz)⟩

theorem selectorLowCartesianOperandTime_le {n M k a rankBits bits maskLevels rankScale bitScale maskScale : ℕ}
    (ha : a < 4^k*3^k)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1)) :
    selectorLowCartesianOperandTime M k a rankBits bits maskLevels ≤
      (13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2 := by
  have h := selectorLowCartesianOperandTime_logSq_le ha hM hk hRankBits hBits hMask
  have hOne : 1 ≤ (Nat.log 2 n+1)^2 := Nat.one_le_pow 2 _ (by omega)
  have hExtra := Nat.mul_le_mul_left 50 hOne
  simp only [Nat.mul_one] at hExtra
  unfold selectorLowCartesianOperandTime
  calc
    _ ≤ (13723+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+
        50*(Nat.log 2 n+1)^2 := Nat.add_le_add h hExtra
    _ = _ := by ring

/-- Both locator arrays and the scatter context are shared by every raw
cell for a fixed pair of masks, so setup is charged once. -/
theorem selectorLowCartesianOperandGridTime_le
    {n M k rankBits bits maskLevels rankScale bitScale maskScale loopOverhead : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1)) :
    selectorLowCartesianRawSetupTime M k+
      (∑ a ∈ Finset.range (4^k*3^k), ∑ _ ∈ Finset.range (4^M),
        (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+loopOverhead)) ≤
      (4^k*3^k)*(4^M)*((13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+
        loopOverhead)+2210*(Nat.log 2 n+1) := by
  let L := Nat.log 2 n+1
  let cell := (13773+516*rankScale+593*bitScale+140*maskScale)*L^2+loopOverhead
  have hSetup : selectorLowCartesianRawSetupTime M k ≤ 2210*L := by
    unfold selectorLowCartesianRawSetupTime walshPackedMaskLocatorTime
      walshPackedSelectorBitsTime walshMaskLocatorListsTime
    dsimp [L] at *
    omega
  have hReads :
      (∑ a ∈ Finset.range (4^k*3^k), ∑ _ ∈ Finset.range (4^M),
        (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+loopOverhead)) ≤
      (4^k*3^k)*(4^M)*cell := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (4^k*3^k), ∑ _ ∈ Finset.range (4^M), cell := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.add_le_add_right
          (selectorLowCartesianOperandTime_le (Finset.mem_range.mp ha) hM hk hRankBits hBits hMask) _
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_assoc]
  exact (Nat.add_le_add hSetup hReads).trans_eq (Nat.add_comm _ _)

/-- Charge the source-row relay once for each evaluated Cartesian cell. -/
theorem selectorLowSourceGatedCartesianOperandGridTime_le
    {n M k rankBits bits maskLevels rankScale bitScale maskScale loopOverhead : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1)) :
    selectorLowCartesianRawSetupTime M k+
      (∑ a ∈ Finset.range (4^k*3^k), ∑ _ ∈ Finset.range (4^M),
        (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+80+loopOverhead)) ≤
      (4^k*3^k)*(4^M)*((13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+
        (80+loopOverhead))+2210*(Nat.log 2 n+1) := by
  simpa only [Nat.add_assoc] using
    selectorLowCartesianOperandGridTime_le (loopOverhead := 80+loopOverhead) hM hk hRankBits hBits hMask

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianOperandRow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowOperandRowExpr (j : ℕ) : Expr :=
  if j = 1 then v 1 else M (v 0 +' k (if j = 0 then 0 else j-1))

/-- Load the shared row arguments and insert the current private index.
The sweep gives each call its final raw-buffer address. -/
def selectorLowOperandRowJobBody (pRead : ℕ) : Stmt :=
  .call pRead ((List.range 19).map selectorLowOperandRowExpr) 3 ;;
  .store (v 2) (v 3) ;;
  .set 0 (k 0)

def selectorLowOperandRowArgs (mem : ℕ → ℤ) (ctx i : ℕ) : List ℤ :=
  (List.range 19).map fun j => if j = 1 then i else mem (ctx+(if j = 0 then 0 else j-1))

theorem selectorLowOperandRowJob_meets {lim : Limits} {P : Program}
    {d entry pRead ctx i dst fuel : ℕ} {μ : ℕ → ℤ} {value : ℤ}
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOperandRowJobBody pRead))
    (hDepth : d < lim.depth)
    (hCtx : ctx+18 ≤ lim.space) (hDst : dst < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hI : (i : ℤ) ≤ lim.word)
    (hValue : |value| ≤ lim.word)
    (hRead : Meets lim P pRead (d+1) (selectorLowOperandRowArgs μ ctx i) μ fuel
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [ctx,i,dst] μ (fuel+180)
      (fun _ out => out dst = value ∧ ∀ z, z ≠ dst → keep z → out z = μ z) := by
  have hSafe (j : ℕ) (hj : j < 19) :
      (selectorLowOperandRowExpr j).Safe lim ⟨frame [ctx,i,dst],μ⟩ := by
    by_cases hJ : j = 1
    · simp [selectorLowOperandRowExpr,hJ,Expr.Safe]
    · have hOff : (if j = 0 then 0 else j-1) < 18 := by split <;> omega
      simp [selectorLowOperandRowExpr,hJ,Expr.Safe,Limits.Addr,abs_le]
      omega
  have hLoad (j : ℕ) :
      (selectorLowOperandRowExpr j).val ⟨frame [ctx,i,dst],μ⟩ =
        if j = 1 then (i : ℤ) else μ (ctx+(if j = 0 then 0 else j-1)) := by
    by_cases hJ : j = 1
    · simp [selectorLowOperandRowExpr,hJ,Expr.val]
    · simp only [selectorLowOperandRowExpr,hJ,ite_false,Expr.val,Op.eval]
      change μ ((ctx : ℤ)+↑(if j = 0 then 0 else j-1 : ℕ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  have hCost : (List.map (Expr.cost ∘ selectorLowOperandRowExpr) (List.range 19)).sum ≤ 150 := by
    decide +kernel
  have hBound := abs_le.mp hValue
  apply Meets.of_body he
  unfold selectorLowOperandRowJobBody
  refine Ends.callToThen hRead ?_ ?_ hDepth ?_
  · intro ret mid ⟨hRet,hFrame⟩
    subst ret
    light_store dst value
    refine Ends.setTo 0 ⟨Function.update_self ..,?_⟩ (by light_side) (by light_time)
    intro z hz hk
    change Function.update mid dst value z = μ z
    rw [Function.update_of_ne hz]
    exact hFrame z hk
  · constructor
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact hSafe j (List.mem_range.mp hj)
    · unfold selectorLowOperandRowArgs
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => hLoad j)
  · simp only [List.map_map]
    omega

/-- Produce an entire base-four row using one shared context. The raw
read sees the private index from the sweep rather than a descriptor per cell. -/
theorem selectorLowCartesianOperandRow_meets {lim : Limits} {P : Program}
    {d entry pJob pRead M ctx dst fr fuel : ℕ} {μ : ℕ → ℤ}
    (raw : ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (selectorLowOperandRowJobBody pRead))
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hTable : dst+4^M ≤ fr) (hCtx : ctx+18 ≤ fr)
    (hCtxSep : Apart ctx 18 dst (4^M))
    (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hKeepTable : ∀ z < fr, ¬ Outside dst (4^M) z → keep z)
    (hWord : ∀ i < 4^M, |raw i| ≤ lim.word)
    (hRead : ∀ i < 4^M, ∀ mem,
      (∀ z < fr, Outside dst (4^M) z → keep z → mem z = μ z) →
      Meets lim P pRead (d+2) (selectorLowOperandRowArgs μ ctx i) mem fuel
        (fun ret out => ret = raw i ∧ ∀ z < fr, keep z → out z = mem z)) :
    Meets lim P entry d [((4^M : ℕ) : ℤ),dst,1,ctx] μ
      (walshDenseSweepTime (4^M) (fuel+180))
      (fun ret out => ret = ((4^M : ℕ) : ℤ) ∧
        (∀ i < 4^M, out (dst+i) = raw i) ∧
        ∀ z < fr, Outside dst (4^M) z → keep z → out z = μ z) := by
  refine (walshDenseSweep_meets (fun i _ => raw i) keep he (by omega) hSpace hFr
    (by simpa only [Nat.mul_one] using hTable) (by decide) (by omega)
    (by simpa only [Nat.mul_one] using hKeepTable) ?_).mono le_rfl ?_
  · intro i hi mid hFrame
    have hReadArgs : selectorLowOperandRowArgs mid ctx i = selectorLowOperandRowArgs μ ctx i := by
      unfold selectorLowOperandRowArgs
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      by_cases h : j = 1
      · simp [h]
      · have hOff : (if j = 0 then 0 else j-1) < 18 := by split <;> omega
        simp only [h,ite_false]
        apply hFrame _ (by omega) _ (hCtxKeep _ hOff)
        unfold Apart at hCtxSep
        simp only [Nat.mul_one]
        unfold Outside
        omega
    have hRun := hRead i hi mid (by simpa only [Nat.mul_one] using hFrame)
    rw [← hReadArgs] at hRun
    have hJobRun := selectorLowOperandRowJob_meets (d := d+1) (μ := mid)
      (dst := dst+i) (fun z => z < fr ∧ keep z) hJob (by omega)
      (hCtx.trans hFr) (by omega) hSpace (by omega) (hWord i hi)
      (hRun.mono le_rfl (fun ret out h => ⟨h.1,fun z hz => h.2 z hz.1 hz.2⟩))
    simp only [Nat.mul_one]
    refine hJobRun.mono le_rfl ?_
    intro _ out h
    refine ⟨?_,fun z hz hOutside hk => h.2 z ?_ ⟨hz,hk⟩⟩
    · intro f hf
      have hf' : f = 0 := by omega
      simpa [hf'] using h.1
    · unfold Outside at hOutside
      omega
  · intro ret out h
    refine ⟨h.1,fun i hi => ?_,?_⟩
    · simpa using h.2.1 i hi 0 (by decide)
    · simpa only [Nat.mul_one] using h.2.2

/-- Feed the shared-context raw row into the existing private transform.
The fixed input entry uses its former descriptor pointer as the row
context pointer. The extra per-cell loading cost is charged in the fuel. -/
theorem selectorLowCartesianPrivateInput_meets {lim : Limits} {P : Program}
    {d entry pRead pTransform pJob pOperand pPow pDriver pLayer pStage
      ctx src dst powers dim fr B fuel : ℕ} {μ : ℕ → ℤ}
    (raw : ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowPrivateInputBody pRead pTransform))
    (hRead : P[pRead]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (selectorLowOperandRowJobBody pOperand))
    (hTransform : P[pTransform]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+3 < lim.depth)
    (hSrc : src+4^dim ≤ fr) (hDst : dst+4^dim ≤ fr) (hPow : powers+dim ≤ fr)
    (hCtx : ctx+18 ≤ fr) (hCtxSep : Apart ctx 18 src (4^dim))
    (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hTableKeep : ∀ z < fr, ¬ Outside src (4^dim) z → keep z)
    (hSep : Apart src (4^dim) dst (4^dim))
    (hSrcPow : Apart src (4^dim) powers dim) (hDstPow : Apart dst (4^dim) powers dim)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ (B : ℤ))
    (hWord : ((3^dim*B : ℕ) : ℤ) ≤ lim.word)
    (hOperand : ∀ i < 4^dim, ∀ mem,
      (∀ z < fr, Outside src (4^dim) z → keep z → mem z = μ z) →
      Meets lim P pOperand (d+3) (selectorLowOperandRowArgs μ ctx i)
        mem fuel (fun ret out => ret = raw i ∧ ∀ z < fr, keep z → out z = mem z)) :
    Meets lim P entry d [ctx,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ
      (selectorLowPrivateInputTime dim (fuel+115))
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ suffix : Fin dim → Option Bool,
          out ((selectorLowPrivateBuffers src dst dim).1+
            (selectorLowWordRank 3 dim (selectorLowPrivateDigit ∘ suffix)).val) =
          lowWindowForward (fun _ => selectorLowPrivateBasis)
            (fun word => raw (selectorLowWordRank 4 dim word).val) suffix) ∧
        ∀ z < fr, Outside src (4^dim) z → Outside dst (4^dim) z → Outside powers dim z →
          keep z → out z = μ z) := by
  have hB : (B : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left B (by positivity : 0 < (3 : ℕ)^dim))).trans hWord
  have hReads := selectorLowCartesianOperandRow_meets (d := d+1) (M := dim) raw keep
    hRead hJob (by omega) hSpace hFr hSrc hCtx hCtxSep hCtxKeep hTableKeep
    (fun i hi => (hRaw i hi).trans hB) hOperand
  apply Meets.of_body he
  unfold selectorLowPrivateInputBody selectorLowPrivateInputTime
  rw [show walshWeightedReadJobTime (fuel+115) = fuel+180 by unfold walshWeightedReadJobTime; omega]
  refine Ends.callToThen hReads ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨_,hIn,hSweepFrame⟩
  refine Ends.callTo (selectorLowPrivateInit_meets (d := d+1) raw hTransform hPowCode hDriver
    hLayer hStage (by omega) (hSrc.trans hFr) (hDst.trans hFr) hSep hSpace (by omega)
    (hPow.trans hFr) hSrcPow hDstPow hIn hRaw hWord) ?_ (by light_side) (by omega) (by light_time)
  intro ret out ⟨hRet,hData,hFrame⟩
  exact ⟨hRet,hData,fun z hz hs hd hp hk => (hFrame z hs hd hp).trans (hSweepFrame z hz hs hk)⟩

/-- Reuse a context immediately before the raw buffer. Save and restore
its outer-rank word so the root sweep can keep its original frame. -/
def selectorLowCartesianSharedInputBody (pInput : ℕ) : Stmt :=
  .set 6 (M (v 1 -' k 18)) ;;
  .store (v 1 -' k 18) (v 0) ;;
  .call pInput [v 1 -' k 18,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .store (v 1 -' k 18) (v 6)

theorem selectorLowCartesianSharedInput_meets {lim : Limits} {P : Program}
    {d entry pInput a ctx src dst powers dim fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowCartesianSharedInputBody pInput))
    (hDepth : d < lim.depth)
    (hCtx : ctx+18 = src) (hFit : src ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRank : (a : ℤ) ≤ lim.word)
    (hSaved : |μ ctx| ≤ lim.word)
    (hInput : Meets lim P pInput (d+1) [ctx,src,dst,powers,dim,((4^dim : ℕ) : ℤ)]
      (Function.update μ ctx (a : ℤ)) fuel
      (fun ret out => post ret (Function.update out ctx (μ ctx)))) :
    Meets lim P entry d [a,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ (fuel+50) post := by
  have hAddr : (src : ℤ)-18 = (ctx : ℤ) := by omega
  have hLoad : μ ((src : ℤ)-18).toNat = μ ctx := by rw [hAddr, Int.toNat_natCast]
  apply Meets.of_body he
  unfold selectorLowCartesianSharedInputBody
  light_set (μ ctx) using hAddr,hLoad,hSaved
  light_store ctx (a : ℤ) using hAddr
  refine Ends.callToThen hInput ?_ (by light_side [hAddr]) hDepth (by light_time)
  intro ret out h
  exact Ends.storeTo ctx (μ ctx) h (by light_side [hAddr,hSaved]) (by light_time)

/-- Restoring the reusable context preserves the private input's numeric
buffer and the root sweep's entire protected frame. -/
theorem selectorLowCartesianSharedInput_onBuffer_meets {lim : Limits} {P : Program}
    {d entry pInput a ctx src dst powers dim fr fuel routes : ℕ} {μ : ℕ → ℤ}
    (z : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowCartesianSharedInputBody pInput))
    (hDepth : d < lim.depth)
    (hCtx : ctx+18 = src) (hFit : src ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRank : (a : ℤ) ≤ lim.word)
    (hSaved : |μ ctx| ≤ lim.word)
    (hCtxRaw : Outside (selectorLowPrivateBuffers src dst dim).1 (3^dim) ctx)
    (hInput : Meets lim P pInput (d+1) [ctx,src,dst,powers,dim,((4^dim : ℕ) : ℤ)]
      (Function.update μ ctx (a : ℤ)) fuel
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ j < 3^dim, out ((selectorLowPrivateBuffers src dst dim).1+j) = z j) ∧
        (∀ j < 3^dim, out (routes+j) = Function.update μ ctx (a : ℤ) (routes+j)) ∧
        ∀ i < fr, Outside src (4^dim) i → Outside dst (4^dim) i → Outside powers dim i →
          out i = Function.update μ ctx (a : ℤ) i)) :
    Meets lim P entry d [a,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ (fuel+50)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ j < 3^dim, out ((selectorLowPrivateBuffers src dst dim).1+j) = z j) ∧
        (∀ j < 3^dim, out (routes+j) = μ (routes+j)) ∧
        ∀ i < fr, Outside src (4^dim) i → Outside dst (4^dim) i → Outside powers dim i →
          out i = μ i) := by
  refine selectorLowCartesianSharedInput_meets he hDepth hCtx hFit hSpace hRank hSaved
    (hInput.mono le_rfl ?_)
  intro ret out ⟨hRet,hValues,hRoutes,hFrame⟩
  have hRestore (i : ℕ) (h : out i = Function.update μ ctx (a : ℤ) i) :
      Function.update out ctx (μ ctx) i = μ i := by
    by_cases hi : i = ctx
    · subst i
      simp
    · simpa only [Function.update_of_ne hi] using h
  refine ⟨hRet,?_,fun j hj => hRestore _ (hRoutes j hj),fun i hi hs hd hp => hRestore _ (hFrame i hi hs hd hp)⟩
  intro j hj
  have hNe : (selectorLowPrivateBuffers src dst dim).1+j ≠ ctx := by
    unfold Outside at hCtxRaw
    omega
  rw [Function.update_of_ne hNe]
  exact hValues j hj

/-- Materializing the current outer rank only changes one argument of
the loaded Cartesian-cell record. -/
theorem selectorLowOperandRowArgs_update_outer (μ : ℕ → ℤ) (ctx i : ℕ) (a : ℤ) :
    selectorLowOperandRowArgs (Function.update μ ctx a) ctx i =
      a :: (selectorLowOperandRowArgs μ ctx i).drop 1 := by
  apply List.ext_get
  · simp [selectorLowOperandRowArgs]
  · intro j hj hj'
    have hLen : j < 19 := by simpa [selectorLowOperandRowArgs] using hj
    cases j with
    | zero => simp [selectorLowOperandRowArgs]
    | succ j =>
      have hTail : j+1 < 19 := hLen
      by_cases h : j = 0
      · subst j
        simp [selectorLowOperandRowArgs]
      · simp [selectorLowOperandRowArgs, h, Function.update_of_ne (show ctx+j ≠ ctx by omega)]

end APSPResearch

end

/-! ### merged from `OracleWalshInverseWeightRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- Convert the existing frequency decoder's signs to dense Boolean words
in place, without inspecting any padded entries. -/
def walshSignsToBitsBody : Stmt :=
  .for 2 (v 1)
    (.ite (M (v 0 +' v 2) <' k 0)
      (.store (v 0 +' v 2) (k 1))
      (.store (v 0 +' v 2) (k 0))) ;;
  .set 0 (k 0)

theorem walshSignsToBits_meets
    {lim : Limits} {P : Program} {d entry dst bits : ℕ} {μ : ℕ → ℤ}
    (word : Fin bits → Bool)
    (he : P[entry]? = some walshSignsToBitsBody)
    (hRead : ∀ i : Fin bits, μ (dst+i.val) = if word i then -1 else 1)
    (hRegion : dst+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [dst,bits] μ (35*bits+20) (fun _ out =>
      (∀ i : Fin bits, out (dst+i.val) = walshLocatorBitWord (word i)) ∧
      SameOutside μ out dst bits) := by
  apply Meets.of_body he
  let f : ℕ → ℤ := fun j => if hj : j < bits then walshLocatorBitWord (word ⟨j,hj⟩) else 0
  let Inv := fun j (mem : ℕ → ℤ) => mem = wrote μ dst f j
  unfold walshSignsToBitsBody
  refine Ends.next _ (Ends.forFrame Inv bits wrote_zero.symm ?_ ?_
    (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hInv
    let i : Fin bits := ⟨j,hj⟩
    have heq : mem (dst+j) = if word i then -1 else 1 := by
      change mem = _ at hInv
      rw [hInv,wrote_rest (by unfold Outside; omega)]
      exact hRead i
    have heqZ : mem ((dst : ℤ)+(j : ℤ)).toNat = if word i then -1 else 1 := by
      change mem ((dst+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using heq
    have hv : |mem (dst+j)| ≤ lim.word := by rw [heq]; split <;> simp <;> omega
    have hvZ : |mem ((dst : ℤ)+(j : ℤ)).toNat| ≤ lim.word := by rw [heqZ]; split <;> simp <;> omega
    have hw1 : f j = walshLocatorBitWord (word i) := by simp [f,hj,i]
    refine Ends.iteLast ?_ ?_ (by light_side [heqZ,heq]) (by light_time)
    · intro hh
      have ht : word i = true := by
        have hm : mem (dst+j) < 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Int.toNat_add,Int.toNat_natCast] using hh
        rw [heq] at hm
        cases hw : word i <;> simp [hw] at hm ⊢
      refine Ends.storeTo (dst+j) 1 ⟨rfl,?_⟩ (by light_side) (by light_time)
      change Function.update mem (dst+j) 1 = wrote μ dst f (j+1)
      rw [hInv, ← wrote_succ]
      simp [hw1, ht, walshLocatorBitWord]
    · intro hh
      have ht : word i = false := by
        have hm : ¬ mem (dst+j) < 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Int.toNat_add,Int.toNat_natCast] using hh
        rw [heq] at hm
        cases hw : word i <;> simp [hw] at hm ⊢
      refine Ends.storeTo (dst+j) 0 ⟨rfl,?_⟩ (by light_side) (by light_time)
      change Function.update mem (dst+j) 0 = wrote μ dst f (j+1)
      rw [hInv, ← wrote_succ]
      simp [hw1, ht, walshLocatorBitWord]
  · intro mem hInv
    change mem = wrote μ dst f bits at hInv
    refine Ends.setTo 0 ⟨?_,?_⟩ (by light_side) (by light_time)
    · intro i
      change mem (dst+i.val) = _
      rw [hInv]
      simpa [f,i.isLt] using (wrote_done (μ := μ) (dst := dst) (f := f) i.isLt)
    · change SameOutside μ mem dst bits
      rw [hInv]
      exact sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := bits) le_rfl

private def walshDenseBit (b : Bool) : Fin 2 := if b then 1 else 0

private theorem walshDenseBit_val (b : Bool) :
    ((walshDenseBit b).val : ℤ) = walshLocatorBitWord b := by
  cases b <;> rfl

private theorem walshDenseBit_test (b : Bool) :
    decide (walshDenseBit b = 1) = b := by
  cases b <;> decide

private theorem walshDenseBit_weight {bits : ℕ} (word : Fin bits → Bool) :
    (Finset.univ.filter (fun j => walshDenseBit (word j) = 1)).card =
      binaryWeight (walshVectorEquiv bits word) := by
  unfold binaryWeight
  congr 1
  ext i
  have hv : (walshVectorEquiv bits word) i = walshBitEquiv (word i) := rfl
  rw [Finset.mem_filter,Finset.mem_filter,hv]
  cases word i <;> simp [walshDenseBit,walshBitEquiv]

/-- Write the inverse-decoded bits in place. Regional counters can use
this column directly with masks in retained-coordinate order. -/
def walshInverseDecodeBody (pFactors pConvert pRank : ℕ) : Stmt :=
  .call pFactors [v 0,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pRank [v 4,v 1,v 3,k 1,v 3] 6 ;;
  .call pFactors [v 6,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .set 0 (k 0)

def walshInverseDecodeTime (bits : ℕ) : ℕ :=
  2*(70*bits+10)+2*(35*bits+20)+walshLocatorRankTime bits bits+150

theorem walshInverseDecode_meets
    {lim : Limits} {P : Program}
    {d entry pFactors pFactor pConvert pRank pRow scratch powers matrix bits : ℕ}
    {μ : ℕ → ℤ} (B : Matrix (Fin bits) (Fin bits) (ZMod 2)) (word : Fin bits → Bool)
    (he : P[entry]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+1 < lim.depth)
    (hScratch : scratch+bits ≤ lim.space) (hPowers : powers+bits ≤ lim.space)
    (hMatrix : matrix+bits*bits ≤ lim.space)
    (hSepPowers : Apart scratch bits powers bits)
    (hSepMatrix : Apart scratch bits matrix (bits*bits))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hPowFit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hData : ∀ i j : Fin bits, μ (matrix+i.val*bits+j.val) = ((B i j).val : ℤ)) :
    Meets lim P entry d [(walshWordIndex bits word).val,scratch,powers,bits,matrix] μ
      (walshInverseDecodeTime bits) (fun ret out =>
        ret = 0 ∧
        (∀ j : Fin bits, out (scratch+j.val) =
          walshLocatorBitWord (decide ((B *ᵥ walshVectorEquiv bits word) j ≠ 0))) ∧
        SameOutside μ out scratch bits) := by
  apply Meets.of_body he
  have hPowersOutside (j : ℕ) (hj : j < bits) : Outside scratch bits (powers+j) := by
    unfold Apart at hSepPowers
    unfold Outside
    omega
  have hMatrixOutside (i j : Fin bits) : Outside scratch bits (matrix+i.val*bits+j.val) := by
    have hlt : i.val*bits+j.val < bits*bits := by
      have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hh
      have := j.isLt
      omega
    unfold Apart at hSepMatrix
    unfold Outside
    omega
  let decoded := (walshVectorEquiv bits).symm (B *ᵥ walshVectorEquiv bits word)
  have hv : (fun j => walshBitEquiv (decide (walshDenseBit (word j) = 1))) =
      walshVectorEquiv bits word := by
    funext j
    change _ = walshBitEquiv (word j)
    rw [walshDenseBit_test]
  unfold walshInverseDecodeBody walshInverseDecodeTime
  light_call (walshFrequencyFactors_meets (d := d+1) word hFactors hFactor hScratch hPowers
    hSepPowers hSpace hPowFit hDepth hPow) with r1 m1 h1
  obtain ⟨hr1,hs1,hf1⟩ := h1
  subst r1
  light_call (walshSignsToBits_meets (d := d+1) word hConvert hs1 hScratch hSpace
    (by omega)) with r2 m2 h2
  obtain ⟨hw2,hf2⟩ := h2
  have hRead2 (j : Fin bits) : m2 (scratch+j.val) = ((walshDenseBit (word j)).val : ℤ) :=
    (hw2 j).trans (walshDenseBit_val _).symm
  have hp2 (j : ℕ) (hj : j < bits) : m2 (powers+j) = ((2^j : ℕ) : ℤ) :=
    (hf2 _ (hPowersOutside j hj)).trans ((hf1 _ (hPowersOutside j hj)).trans (hPow j hj))
  have hm2 (i j : Fin bits) : m2 (matrix+i.val*bits+j.val) = ((B i j).val : ℤ) :=
    (hf2 _ (hMatrixOutside i j)).trans ((hf1 _ (hMatrixOutside i j)).trans (hData i j))
  have hMat := walshLocatorRank_matvec_meets (d := d+1) (fun j => walshDenseBit (word j))
    B 1 hRank hRow hDepth hRead2 hm2 hTwo hScratch hMatrix hSpace (by omega) hPowFit
  dsimp only at hMat
  rw [hv] at hMat
  light_call hMat with r3 m3 h3
  obtain ⟨hr3,hm3⟩ := h3
  subst r3 m3
  light_call (walshFrequencyFactors_meets (d := d+1) decoded hFactors hFactor
    hScratch hPowers hSepPowers hSpace hPowFit hDepth hp2) using decoded with r4 m4 h4
  obtain ⟨hr4,hs4,hf4⟩ := h4
  subst r4
  light_call (walshSignsToBits_meets (d := d+1) decoded hConvert hs4 hScratch hSpace
    (by omega)) with r5 m5 h5
  obtain ⟨hw5,hf5⟩ := h5
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro j
    change m5 (scratch+j.val) = _
    rw [hw5]
    congr 1
    have hEq : walshBitEquiv (decoded j) = (B *ᵥ walshVectorEquiv bits word) j :=
      congrFun ((walshVectorEquiv bits).apply_symm_apply _) j
    rw [← hEq]
    generalize decoded j = a
    cases a <;> decide
  · exact fun j hj => (hf5 _ hj).trans ((hf4 _ hj).trans ((hf2 _ hj).trans (hf1 _ hj)))

/-- One exact weight query, using a reusable dense scratch word. -/
def walshInverseWeightBody (pFactors pConvert pRank pCount : ℕ) : Stmt :=
  .call pFactors [v 0,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pRank [v 4,v 1,v 3,k 1,v 3] 6 ;;
  .call pFactors [v 6,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pCount [v 1,v 3,k 1] 0

def walshInverseWeightTime (bits : ℕ) : ℕ :=
  2*(70*bits+10)+2*(35*bits+20)+walshLocatorRankTime bits bits+
    walshRawCountTime bits+150

theorem walshInverseWeight_meets
    {lim : Limits} {P : Program}
    {d entry pFactors pFactor pConvert pRank pRow pCount scratch powers matrix bits : ℕ}
    {μ : ℕ → ℤ} (B : Matrix (Fin bits) (Fin bits) (ZMod 2)) (word : Fin bits → Bool)
    (he : P[entry]? = some (walshInverseWeightBody pFactors pConvert pRank pCount))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hDepth : d+1 < lim.depth)
    (hScratch : scratch+bits ≤ lim.space) (hPowers : powers+bits ≤ lim.space)
    (hMatrix : matrix+bits*bits ≤ lim.space)
    (hSepPowers : Apart scratch bits powers bits)
    (hSepMatrix : Apart scratch bits matrix (bits*bits))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hPowFit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hData : ∀ i j : Fin bits, μ (matrix+i.val*bits+j.val) = ((B i j).val : ℤ)) :
    Meets lim P entry d [(walshWordIndex bits word).val,scratch,powers,bits,matrix] μ
      (walshInverseWeightTime bits) (fun ret out =>
        ret = (binaryWeight (B *ᵥ walshVectorEquiv bits word) : ℤ) ∧
        SameOutside μ out scratch bits) := by
  apply Meets.of_body he
  have hPowersOutside (j : ℕ) (hj : j < bits) : Outside scratch bits (powers+j) := by
    unfold Apart at hSepPowers
    unfold Outside
    omega
  have hMatrixOutside (i j : Fin bits) : Outside scratch bits (matrix+i.val*bits+j.val) := by
    have hlt : i.val*bits+j.val < bits*bits := by
      have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hh
      have := j.isLt
      omega
    unfold Apart at hSepMatrix
    unfold Outside
    omega
  let decoded := (walshVectorEquiv bits).symm (B *ᵥ walshVectorEquiv bits word)
  have hv : (fun j => walshBitEquiv (decide (walshDenseBit (word j) = 1))) =
      walshVectorEquiv bits word := by
    funext j
    change _ = walshBitEquiv (word j)
    rw [walshDenseBit_test]
  unfold walshInverseWeightBody walshInverseWeightTime
  light_call (walshFrequencyFactors_meets (d := d+1) word hFactors hFactor hScratch hPowers
    hSepPowers hSpace hPowFit hDepth hPow) with r1 m1 h1
  obtain ⟨hr1,hs1,hf1⟩ := h1
  subst r1
  light_call (walshSignsToBits_meets (d := d+1) word hConvert hs1 hScratch hSpace
    (by omega)) with r2 m2 h2
  obtain ⟨hw2,hf2⟩ := h2
  have hRead2 (j : Fin bits) : m2 (scratch+j.val) = ((walshDenseBit (word j)).val : ℤ) :=
    (hw2 j).trans (walshDenseBit_val _).symm
  have hp2 (j : ℕ) (hj : j < bits) : m2 (powers+j) = ((2^j : ℕ) : ℤ) :=
    (hf2 _ (hPowersOutside j hj)).trans ((hf1 _ (hPowersOutside j hj)).trans (hPow j hj))
  have hm2 (i j : Fin bits) : m2 (matrix+i.val*bits+j.val) = ((B i j).val : ℤ) :=
    (hf2 _ (hMatrixOutside i j)).trans ((hf1 _ (hMatrixOutside i j)).trans (hData i j))
  have hMat := walshLocatorRank_matvec_meets (d := d+1) (fun j => walshDenseBit (word j))
    B 1 hRank hRow hDepth hRead2 hm2 hTwo hScratch hMatrix hSpace (by omega) hPowFit
  dsimp only at hMat
  rw [hv] at hMat
  light_call hMat with r3 m3 h3
  obtain ⟨hr3,hm3⟩ := h3
  subst r3 m3
  light_call (walshFrequencyFactors_meets (d := d+1) decoded hFactors hFactor
    hScratch hPowers hSepPowers hSpace hPowFit hDepth hp2) using decoded with r4 m4 h4
  obtain ⟨hr4,hs4,hf4⟩ := h4
  subst r4
  light_call (walshSignsToBits_meets (d := d+1) decoded hConvert hs4 hScratch hSpace
    (by omega)) with r5 m5 h5
  obtain ⟨hw5,hf5⟩ := h5
  have hRead5 (j : Fin bits) : m5 (scratch+j.val) = ((walshDenseBit (decoded j)).val : ℤ) :=
    (hw5 j).trans (walshDenseBit_val _).symm
  have hc := walshRawCount_fin_meets (d := d+1) (fun j => walshDenseBit (decoded j)) 1
    hCount hRead5 hTwo hScratch hSpace (by omega)
  refine Ends.callTo hc ?_ (by light_side) (by omega) (by light_time)
  · intro ret mem hpost
    obtain ⟨hr,hmem⟩ := hpost
    subst mem
    refine ⟨?_,fun j hj => (hf5 _ hj).trans ((hf4 _ hj).trans ((hf2 _ hj).trans (hf1 _ hj)))⟩
    rw [hr, walshDenseBit_weight, show walshVectorEquiv bits decoded =
      B *ᵥ walshVectorEquiv bits word from Equiv.apply_symm_apply _ _]
    rfl

/-- The single-axis table is traversed in the native rank order. -/
def walshInverseWeightTableBody (pWeight : ℕ) : Stmt :=
  .for 6 (v 5)
    (.call pWeight [v 6,v 3,v 4,v 1,v 2] 7 ;;
      .store (v 0 +' v 6) (v 7)) ;;
  .set 0 (k 0)

def walshInverseWeightTableTime (bits : ℕ) : ℕ :=
  2^bits*(walshInverseWeightTime bits+35)+25

theorem walshInverseWeightTable_meets
    {lim : Limits} {P : Program}
    {d entry pWeight pFactors pFactor pConvert pRank pRow pCount dst scratch powers matrix bits : ℕ}
    {μ : ℕ → ℤ} (B : Matrix (Fin bits) (Fin bits) (ZMod 2))
    (he : P[entry]? = some (walshInverseWeightTableBody pWeight))
    (hWeight : P[pWeight]? = some (walshInverseWeightBody pFactors pConvert pRank pCount))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hDepth : d+2 < lim.depth)
    (hDst : dst+2^bits ≤ lim.space)
    (hScratch : scratch+bits ≤ lim.space) (hPowers : powers+bits ≤ lim.space)
    (hMatrix : matrix+bits*bits ≤ lim.space)
    (hSepPowers : Apart scratch bits powers bits)
    (hSepMatrix : Apart scratch bits matrix (bits*bits))
    (hDstScratch : Apart dst (2^bits) scratch bits)
    (hDstPowers : Apart dst (2^bits) powers bits)
    (hDstMatrix : Apart dst (2^bits) matrix (bits*bits))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hData : ∀ i j : Fin bits, μ (matrix+i.val*bits+j.val) = ((B i j).val : ℤ)) :
    Meets lim P entry d [dst,bits,matrix,scratch,powers,((2^bits : ℕ) : ℤ)] μ
      (walshInverseWeightTableTime bits) (fun _ out =>
        WalshTranslationWeightTableLoaded out dst B ∧
        ∀ x, Outside dst (2^bits) x → Outside scratch bits x → out x = μ x) := by
  apply Meets.of_body he
  let count := 2^bits
  let value (i : ℕ) (hi : i < count) : ℕ :=
    binaryWeight (B *ᵥ walshVectorEquiv bits ((walshWordIndex bits).symm ⟨i,hi⟩))
  let inv (j : ℕ) (mem : ℕ → ℤ) : Prop :=
    (∀ i (hi : i < count), i < j → mem (dst+i) = (value i hi : ℤ)) ∧
    ∀ x, Outside dst count x → Outside scratch bits x → mem x = μ x
  have hFit : (count : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [count]; omega : count ≤ lim.space)).trans hSpace
  have hOne : 1 ≤ lim.word := by omega
  have hInit : inv 0 μ := ⟨by omega,fun _ _ _ => rfl⟩
  unfold walshInverseWeightTableBody walshInverseWeightTableTime
  change Ends lim P d _ _ (count*(walshInverseWeightTime bits+35)+25) _
  refine Ends.next (count*(walshInverseWeightTime bits+35)+15)
    (Ends.forScratch [7] inv count (walshInverseWeightTime bits+25)
      hInit ?_ ?_ (by intros; light_side [← Int.natCast_pow, count]) (by simp) (by simp)
      (by simpa only [Int.natCast_pow, count]) ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    let word := (walshWordIndex bits).symm ⟨i,hi⟩
    have hRankVal : (walshWordIndex bits word).val = i :=
      congrArg Fin.val (Equiv.apply_symm_apply (walshWordIndex bits) ⟨i,hi⟩)
    have hp (j : ℕ) (hj : j < bits) : mem (powers+j) = ((2^j : ℕ) : ℤ) := by
      rw [hFrame]
      · exact hPow j hj
      · unfold Apart at hDstPowers; unfold Outside; omega
      · unfold Apart at hSepPowers; unfold Outside; omega
    have hm (a b : Fin bits) : mem (matrix+a.val*bits+b.val) = ((B a b).val : ℤ) := by
      have hlt : a.val*bits+b.val < bits*bits := by
        have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt a.isLt)
        rw [Nat.succ_mul] at hh
        have := b.isLt
        omega
      rw [hFrame]
      · exact hData a b
      · unfold Apart at hDstMatrix; unfold Outside; omega
      · unfold Apart at hSepMatrix; unfold Outside; omega
    have hc := walshInverseWeight_meets (d := d+1) B word hWeight hFactors hFactor
      hConvert hRank hRow hCount (by omega) hScratch hPowers hMatrix
      hSepPowers hSepMatrix hSpace hTwo hFit hp hm
    rw [hRankVal] at hc
    change Meets lim P pWeight (d+1) _ mem _ (fun ret out =>
      ret = (value i hi : ℤ) ∧ SameOutside mem out scratch bits) at hc
    have hval : value i hi ≤ bits := by
      unfold value binaryWeight
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    light_call hc using value with ret out hPost
    obtain ⟨hrt,hOut⟩ := hPost
    subst ret
    light_store (dst+i) ((value i hi : ℕ) : ℤ) using value
    change inv (i+1) (Function.update out (dst+i) (value i hi : ℤ))
    refine ⟨?_,?_⟩
    · intro j hj hj'
      by_cases heq : j = i
      · subst j
        simp
      · rw [Function.update_of_ne (by omega),hOut]
        · exact hDone j hj (by omega)
        · unfold Apart at hDstScratch; unfold Outside; omega
    · intro x hx hs
      rw [Function.update_of_ne, hOut x hs, hFrame x hx hs]
      unfold Outside at hx
      omega
  · intro loc mem hm
    refine Ends.setTo 0 ⟨?_,hm.2⟩ (by light_side) (by light_time)
    intro word
    let index := walshWordIndex bits word
    have h := hm.1 index.val index.isLt index.isLt
    simpa [value,index] using h
  · light_time
  · light_time

theorem walshInverseWeightTableTime_exact (bits : ℕ) :
    walshInverseWeightTableTime bits = 2^bits*(60*bits^2+325*bits+295)+25 := by
  unfold walshInverseWeightTableTime walshInverseWeightTime walshLocatorRankTime
    walshLocatorParityRowTime walshRawCountTime
  ring

end APSPResearch

end

/-! ### merged from `OracleWalshAxisTranslationRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- Generate inverse weights and then publish first-hit ordinals on one axis. -/
def walshAxisTranslationBody (pWeights pOrdinals : ℕ) : Stmt :=
  .call pWeights [v 0,v 1,v 2,v 3,v 4,v 5] 10 ;;
  .call pOrdinals [v 6,v 5,v 7,v 8,v 9] 0

def walshAxisTranslationTime (bits shifts : ℕ) : ℕ :=
  walshInverseWeightTableTime bits+
    2^bits*(walshFindTranslationTime shifts (80*bits+75)+35)+60

theorem walshAxisTranslation_meets
    {lim : Limits} {P : Program}
    {d entry pWeights pWeight pFactors pFactor pConvert pRank pRow pCount
     pOrdinals pFind pTest pXor weights ordinals scratch powers matrix M k shiftTable ctx cap : ℕ}
    {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2)) (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (walshAxisTranslationBody pWeights pOrdinals))
    (hWeights : P[pWeights]? = some (walshInverseWeightTableBody pWeight))
    (hWeight : P[pWeight]? = some (walshInverseWeightBody pFactors pConvert pRank pCount))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hOrdinals : P[pOrdinals]? = some (walshTranslationTableBody pFind))
    (hFind : P[pFind]? = some (walshFindTranslationBody pTest))
    (hTest : P[pTest]? = some (walshBinaryTranslationTestBody pXor))
    (hXor : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d+3 < lim.depth)
    (hGood : goodRestriction (binaryLocatorIndex M k block) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ block) *ᵥ (B *ᵥ z) = z)
    (hWeightsRegion : weights+2^M ≤ lim.space) (hOrdRegion : ordinals+2^M ≤ lim.space)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hMatrix : matrix+M*M ≤ lim.space) (hShifts : shiftTable+shifts.length ≤ lim.space)
    (hCtx : ctx+4 ≤ lim.space)
    (hScratchPowers : Apart scratch M powers M)
    (hScratchMatrix : Apart scratch M matrix (M*M))
    (hWeightsScratch : Apart weights (2^M) scratch M)
    (hWeightsPowers : Apart weights (2^M) powers M)
    (hWeightsMatrix : Apart weights (2^M) matrix (M*M))
    (hOrdWeights : Apart ordinals (2^M) weights (2^M))
    (hOrdPowers : Apart ordinals (2^M) powers M)
    (hWeightsShifts : Apart weights (2^M) shiftTable shifts.length)
    (hScratchShifts : Apart scratch M shiftTable shifts.length)
    (hOrdShifts : Apart ordinals (2^M) shiftTable shifts.length)
    (hWeightsCtx : Apart weights (2^M) ctx 4)
    (hScratchCtx : Apart scratch M ctx 4)
    (hOrdCtx : Apart ordinals (2^M) ctx 4)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hCap : (cap : ℤ) ≤ lim.word)
    (hPow : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hData : ∀ i j : Fin M, μ (matrix+i.val*M+j.val) = ((B i j).val : ℤ))
    (hShiftData : ∀ i : Fin shifts.length, μ (shiftTable+i.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shifts.get i r))).val : ℤ))
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (weights : ℤ)) (hC : μ (ctx+3) = (cap : ℤ)) :
    Meets lim P entry d
      [weights,M,matrix,scratch,powers,((2^M : ℕ) : ℤ),ordinals,shifts.length,shiftTable,ctx] μ
      (walshAxisTranslationTime M shifts.length) (fun _ out =>
        (∀ word, out (ordinals+(walshWordIndex M word).val) =
          (walshTranslationOrdinal shifts (fun q shift =>
            binaryTranslationGood (binaryLocatorIndex M k block) Γ 0
              (walshVectorEquiv M q) cap shift) word : ℤ)) ∧
        WalshTranslationWeightTableLoaded out weights B ∧
        ∀ x, Outside ordinals (2^M) x → Outside weights (2^M) x →
          Outside scratch M x → out x = μ x) := by
  apply Meets.of_body he
  let count := 2^M
  have hFit : (count : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [count]; omega : count ≤ lim.space)).trans hSpace
  let accept := fun q shift => binaryTranslationGood (binaryLocatorIndex M k block) Γ 0
    (walshVectorEquiv M q) cap shift
  let ordinal (i : ℕ) : ℕ :=
    if hi : i < count then walshTranslationOrdinal shifts accept ((walshWordIndex M).symm ⟨i,hi⟩)
    else shifts.length
  have hOrd (i : ℕ) (hi : i < count) : ordinal i ≤ shifts.length := by
    simp only [ordinal, dif_pos hi, walshTranslationOrdinal]
    exact List.findIdx_le_length
  have hw := walshInverseWeightTable_meets (d := d+1) B hWeights hWeight hFactors hFactor hConvert
    hRank hRow hCount (by omega) hWeightsRegion hScratch hPowers hMatrix hScratchPowers
    hScratchMatrix hWeightsScratch hWeightsPowers hWeightsMatrix hSpace (by omega) hPow hData
  unfold walshAxisTranslationBody walshAxisTranslationTime
  light_call hw using count with ret mem hwPost
  obtain ⟨hwLoaded,hwFrame⟩ := hwPost
  have hCtxFrame (j : ℕ) (hj : j < 4) : mem (ctx+j) = μ (ctx+j) := by
    apply hwFrame <;> unfold Outside
    · unfold Apart at hWeightsCtx; omega
    · unfold Apart at hScratchCtx; omega
  have hroute (i : ℕ) (hi : i < count) (current : ℕ → ℤ)
      (hframe : SameOutside mem current ordinals count) :
      Meets lim P pFind (d+2) [shifts.length,shiftTable,i,ctx] current
        (walshFindTranslationTime shifts.length (80*M+75))
        (fun r out => r = (ordinal i : ℤ) ∧ out = current) := by
    let word := (walshWordIndex M).symm ⟨i,hi⟩
    have hrv : (walshWordIndex M word).val = i :=
      congrArg Fin.val (Equiv.apply_symm_apply (walshWordIndex M) ⟨i,hi⟩)
    have hc (j : ℕ) (hj : j < 4) : current (ctx+j) = μ (ctx+j) :=
      (hframe _ (by unfold Outside; unfold Apart at hOrdCtx; omega)).trans (hCtxFrame j hj)
    have hS (j : Fin shifts.length) : current (shiftTable+j.val) =
        ((walshWordIndex M (fun r => walshBitEquiv.symm (shifts.get j r))).val : ℤ) := by
      have := j.isLt
      rw [hframe _ (by unfold Outside; unfold Apart at hOrdShifts; omega),
        hwFrame _ (by unfold Outside; unfold Apart at hWeightsShifts; omega)
          (by unfold Outside; unfold Apart at hScratchShifts; omega)]
      exact hShiftData j
    have hPw (j : ℕ) (hj : j < M) : current (powers+j) = ((2^j : ℕ) : ℤ) := by
      rw [hframe _ (by unfold Outside; unfold Apart at hOrdPowers; omega),
        hwFrame _ (by unfold Outside; unfold Apart at hWeightsPowers; omega)
          (by unfold Outside; unfold Apart at hScratchPowers; omega)]
      exact hPow j hj
    have hWt : WalshTranslationWeightTableLoaded current weights B := by
      intro q
      have := (walshWordIndex M q).isLt
      rw [hframe _ (by unfold Outside; unfold Apart at hOrdWeights; omega)]
      exact hwLoaded q
    have hfind := walshFindBinaryTranslation_meets (d := d+2) Γ block B word shifts
      hFind hTest hXor (by omega) hGood hInverse hS hShifts hPw hPowers hWt hWeightsRegion hCtx
      ((by simpa using hc 0 (by decide) : current ctx = μ ctx).trans hM)
      ((hc 1 (by decide)).trans hP) ((hc 2 (by decide)).trans hT) ((hc 3 (by decide)).trans hC)
      hCap hSpace hThree hFit
    rw [hrv] at hfind
    simpa [ordinal, hi, word, accept] using hfind
  have ho := walshTranslationTable_meets (d := d+1) ordinal hOrdinals (by omega) hOrdRegion hSpace
    (by omega) (by omega) (by omega) (by omega) hOrd hroute
  refine Ends.callTo ho ?_ (by light_side [count]) (by omega) (by light_time)
  intro r out hPost
  obtain ⟨hOrdLoaded,hOrdFrame⟩ := hPost
  refine ⟨?_,?_,fun x h1 h2 h3 => (hOrdFrame x h1).trans (hwFrame x h2 h3)⟩
  · intro word
    let rank := walshWordIndex M word
    have h := hOrdLoaded rank.val rank.isLt
    have hr : (walshWordIndex M word).val < count := rank.isLt
    simpa [ordinal, accept, rank, hr] using h
  · intro word
    have := (walshWordIndex M word).isLt
    exact (hOrdFrame _ (by unfold Outside; unfold Apart at hOrdWeights; omega)).trans
      (hwLoaded word)

theorem walshAxisTranslationTime_exact (bits shifts : ℕ) :
    walshAxisTranslationTime bits shifts =
      2^bits*(60*bits^2+325*bits+360+shifts*(80*bits+130))+85 := by
  unfold walshAxisTranslationTime walshFindTranslationTime
  rw [walshInverseWeightTableTime_exact]
  ring

end APSPResearch

end

-- ported by pkg/scripts/port.py

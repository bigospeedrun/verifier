import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.NumberTheory.Chebyshev
import Submission.M29
import Submission.M35
import Submission.M4
import Submission.M44
import Submission.M45
import Submission.M51

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorLowResidualWeights` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2

/-- In reverse degree order, both binomial arguments increase by one and
the sign alternates from +1. The Pascal buffer is shared by all degrees. -/
def selectorLowResidualWeightsBody (pBinom : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 2)
    (.call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
      .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
      .set 4 (k 0 -' v 4)) ;;
  .set 0 (k 0)

def selectorLowResidualWeightsTime (sites cutoff : ℕ) : ℕ :=
  cutoff*(30*(sites+1)^2+65)+25

private theorem lowResidualWeight_searchOrder {sites cutoff j : ℕ} (hc : cutoff ≤ sites) (hj : j < cutoff) :
    lowRunResidualWeight sites (cutoff-1-j) cutoff =
      (-1 : ℤ)^j*((sites-cutoff+j).choose j : ℕ) := by
  unfold lowRunResidualWeight
  rw [show cutoff-(cutoff-1-j)-1 = j by omega,
    show sites-(cutoff-1-j)-1 = sites-cutoff+j by omega]

theorem selectorLowResidualWeights_meets
    {lim : Limits} {P : Program} {d entry pBinom weights sites cutoff pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody)
    (std : Std lim) (hdepth : d < lim.depth) (hc : cutoff ≤ sites)
    (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space)
    (hSep : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [weights,sites,cutoff,pas] μ (selectorLowResidualWeightsTime sites cutoff)
      (fun _ mem => (∀ j < cutoff, mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
        SameOutside2 μ mem weights cutoff pas (sites+2)) := by
  apply Meets.of_body he
  have hspace := std.space_le
  have hconst := std.const_le
  let b := 30*(sites+1)^2
  let sign (j : ℕ) : ℤ := (-1)^j
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (ret : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [weights,sites,cutoff,pas,sign j,j,ret],mem⟩ ∧
      (∀ i < j, mem (weights+(cutoff-1-i)) = lowRunResidualWeight sites (cutoff-1-i) cutoff) ∧
      SameOutside2 μ mem weights cutoff pas (sites+2)
  have hsignAbs (j : ℕ) : |sign j| = 1 := by simp [sign,abs_pow]
  have hSitesW : (sites : ℤ) ≤ lim.word := by omega
  have hCutW : (cutoff : ℤ) ≤ lim.word := by omega
  unfold selectorLowResidualWeightsBody selectorLowResidualWeightsTime
  light_set (1 : ℤ) using b
  have hloop :
      Ends lim P d (.for 5 (v 2)
        (.call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
          .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
          .set 4 (k 0 -' v 4)))
        ⟨frame [weights,sites,cutoff,pas,1],μ⟩ (cutoff*(b+65)+6) (Inv cutoff) := by
    refine Ends.for Inv cutoff (b+55) ?_ ?_ ?_ ?_ hCutW ?_
    · refine ⟨0,μ,?_,by simp,SameOutside2.refl⟩
      simp only [update_frame_setLocal]
      simpa [sign,setLocal] using congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑weights,↑sites,↑cutoff,↑pas,(1 : ℤ),0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨ret,mem,rfl,hValues,hKeep⟩ := hInv
      let L := sites-cutoff+j
      let off := cutoff-1-j
      have hL : L ≤ sites := by dsimp [L]; omega
      have hL2 : ((2^L : ℕ) : ℤ) ≤ lim.word :=
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hL :
          ((2^L : ℕ) : ℤ) ≤ ((2^sites : ℕ) : ℤ)).trans hWord
      have hPas' : pas+(L+2) ≤ lim.space := by omega
      have hjL : j ≤ L := Nat.le_add_left _ _
      have hCall : Meets lim P pBinom (d+1) [L,j,pas] mem (30*(L+1)^2)
          (fun result out => result = (L.choose j : ℕ) ∧ SameOutside mem out pas (L+2)) :=
        Meets.of_body hb (binom_spec (μ := mem) (L := L) (m := j)
        (pas := pas) (d := d+1) std hPas' hjL hL2)
      have hCallTime : 30*(L+1)^2 ≤ b := by
        unfold b
        exact Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (by omega) _)
      have hLCast : (L : ℤ) = (sites : ℤ)-cutoff+j := by simp [L,Nat.cast_sub hc]
      have hOffCast : (off : ℤ) = (cutoff : ℤ)-1-j := by
        have hc1 : 1 ≤ cutoff := by omega
        have hj' : j ≤ cutoff-1 := by omega
        simp only [off,Nat.cast_sub hc1,Nat.cast_sub hj',Nat.cast_one]
      have hsW := abs_le.mp (hsignAbs j).le
      have hnext : sign (j+1) = -sign j := by simp [sign,pow_succ]
      have hNextW := abs_le.mp (hsignAbs (j+1)).le
      light_call hCall using hLCast,hCallTime,b with result out hPost
      obtain ⟨hResult,hKeepOut⟩ := hPost
      have hResult' : result = ((L.choose j : ℕ) : ℤ) := hResult
      have hResultW : result ≤ lim.word := by
        rw [hResult']
        exact (by exact_mod_cast Nat.choose_le_two_pow L j :
          ((L.choose j : ℕ) : ℤ) ≤ ((2^L : ℕ) : ℤ)).trans hL2
      have hResult0 : 0 ≤ result := by rw [hResult']; positivity
      have hMul : |sign j*result| ≤ lim.word := by
        rw [abs_mul,hsignAbs,one_mul,abs_of_nonneg hResult0]
        exact hResultW
      have hMulW := abs_le.mp hMul
      have hWordEq : sign j*result = lowRunResidualWeight sites off cutoff := by
        rw [hResult',lowResidualWeight_searchOrder hc hj]
      have hOffLt : off < cutoff := by dsimp [off]; omega
      light_store (weights+off) (sign j*result) using hOffCast,Nat.cast_add,hCallTime,b
      light_set (sign (j+1)) using hnext,hCallTime,b
      refine ⟨rfl, result, Function.update out (weights+off) (sign j*result), ?_, ?_, ?_⟩
      · simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · intro i hi
        by_cases hEq : i=j
        · subst i
          rw [show cutoff-1-j = off from rfl,Function.update_self,hWordEq]
        · have hOutside : Outside pas (L+2) (weights+(cutoff-1-i)) := by
            unfold Outside Apart at *
            omega
          rw [Function.update_of_ne (by dsimp [off]; omega),hKeepOut _ hOutside,hValues _ (by omega)]
      · intro i hi
        obtain ⟨hW,hP⟩ := hi
        rw [Function.update_of_ne (by unfold Outside at hW; omega),
          hKeepOut _ (by unfold Outside at *; omega)]
        exact hKeep i ⟨hW,hP⟩
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨ret,mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      have hMul := Nat.mul_le_mul_left cutoff (show 1+(b+55)+7 ≤ b+65 by omega)
      omega
  refine Ends.pieceThen hloop ?_ (by light_time [b])
  rintro _ ⟨ret,mem,rfl,hWeights',hKeep⟩
  light_set (0 : ℤ) using b
  refine ⟨?_,hKeep⟩
  intro i hi
  have h := hWeights' (cutoff-1-i) (by omega)
  simpa only [show cutoff-1-(cutoff-1-i) = i by omega] using h

/-- A single residual weight fits in the same word bound as the Pascal routine. -/
theorem lowRunResidualWeight_abs_le (sites degree cutoff : ℕ) :
    |lowRunResidualWeight sites degree cutoff| ≤ ((2^sites : ℕ) : ℤ) := by
  unfold lowRunResidualWeight
  rw [abs_mul, abs_pow, show |(-1 : ℤ)| = 1 by decide, one_pow, one_mul,
    abs_of_nonneg (by positivity)]
  exact_mod_cast
    (Nat.choose_le_two_pow (sites-degree-1) (cutoff-degree-1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem selectorLowResidualWeightsTime_le {sites cutoff : ℕ} (hc : cutoff ≤ sites) :
    selectorLowResidualWeightsTime sites cutoff ≤ 120*(sites+1)^3 := by
  unfold selectorLowResidualWeightsTime
  calc
    cutoff*(30*(sites+1)^2+65)+25 ≤ (sites+1)*(30*(sites+1)^2+65)+25 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ 120*(sites+1)^3 := by nlinarith

end APSPResearch

end

/-! ### merged from `SelectorLowEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2

/-- Compute the residual coefficients, write the signed weights, and contract
the two arrays. The result is returned in local zero. -/
def selectorLowEntryBody (pBatch pWeights pDot : ℕ) : Stmt :=
  .call pBatch [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pWeights [v 5,v 6,v 0,v 7] 8 ;;
  .call pDot [v 5,v 4,v 0] 0

def selectorLowEntryTime (sites cutoff : ℕ) (len : ℕ → ℕ) : ℕ :=
  selectorLowCoefficientBatchTime cutoff len +
    selectorLowResidualWeightsTime sites cutoff + selectorLowDotTime cutoff + 100

theorem selectorLowEntry_meets
    {lim : Limits} {P : Program}
    {d entry pBatch pWeights pDot pBinom cutoff lefts rights lengths dst weights pas M k : ℕ}
    {μ : ℕ → ℤ}
    (factors : LowRunFactors ℤ M k) (left right len : ℕ → ℕ)
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val)
    (hLeftLoad : ∀ (i : Fin cutoff) (j : Fin (len i.val)), μ (left i.val+j.val) =
      (lowRunChannelPolynomial false factors.left (order i j).1.val).coeff (order i j).2.val)
    (hRightLoad : ∀ (i : Fin cutoff) (j : Fin (len i.val)), μ (right i.val+j.val) =
      (lowRunChannelPolynomial true factors.right (order i j).1.val).coeff
        (i.val-(order i j).1.val.card-(order i j).2.val))
    (he : P[entry]? = some (selectorLowEntryBody pBatch pWeights pDot))
    (hBatch : P[pBatch]? = some (selectorLowCoefficientBatchBody pDot))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hDot : P[pDot]? = some selectorLowDotBody)
    (hBinom : P[pBinom]? = some binomBody)
    (std : Std lim) (hDepth : d+1 < lim.depth)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (hWord : ((2^Fintype.card (LowRunSite M) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : ∀ i < cutoff, μ (lefts+i) = (left i : ℤ))
    (hRight : ∀ i < cutoff, μ (rights+i) = (right i : ℤ))
    (hLen : ∀ i < cutoff, μ (lengths+i) = (len i : ℤ))
    (hFit : ∀ i < cutoff, left i+len i ≤ lim.space ∧ right i+len i ≤ lim.space)
    (hInputs : ∀ i < cutoff, ∀ j < len i, |μ (left i+j)| ≤ lim.word ∧ |μ (right i+j)| ≤ lim.word)
    (hAcc : ∀ i < cutoff, (∑ j ∈ Finset.range (len i), |μ (left i+j)*μ (right i+j)|) ≤ lim.word)
    (hLeftSpace : lefts+cutoff ≤ lim.space) (hRightSpace : rights+cutoff ≤ lim.space)
    (hLenSpace : lengths+cutoff ≤ lim.space) (hDst : dst+cutoff ≤ lim.space)
    (hWeightsSpace : weights+cutoff ≤ lim.space)
    (hPas : pas+(Fintype.card (LowRunSite M)+2) ≤ lim.space)
    (hLeftSep : Apart dst cutoff lefts cutoff) (hRightSep : Apart dst cutoff rights cutoff)
    (hLenSep : Apart dst cutoff lengths cutoff)
    (hOperandsSep : ∀ i < cutoff, Apart dst cutoff (left i) (len i) ∧ Apart dst cutoff (right i) (len i))
    (hDstWeights : Apart dst cutoff weights cutoff)
    (hDstPas : Apart dst cutoff pas (Fintype.card (LowRunSite M)+2))
    (hWeightsPas : Apart weights cutoff pas (Fintype.card (LowRunSite M)+2))
    (hCoeffW : ∀ j < cutoff, |(lowRunResidualPolynomial factors).coeff j| ≤ lim.word)
    (hNumeratorW : (∑ j ∈ Finset.range cutoff,
      |lowRunResidualWeight (Fintype.card (LowRunSite M)) j cutoff *
        (lowRunResidualPolynomial factors).coeff j|) ≤ lim.word) :
    Meets lim P entry d [cutoff,lefts,rights,lengths,dst,weights,Fintype.card (LowRunSite M),pas] μ
      (selectorLowEntryTime (Fintype.card (LowRunSite M)) cutoff len)
      (fun result out => result = lowRunNumerator factors cutoff ∧
        (∀ j < cutoff, out (dst+j) = (lowRunResidualPolynomial factors).coeff j) ∧
        (∀ j < cutoff, out (weights+j) = lowRunResidualWeight (Fintype.card (LowRunSite M)) j cutoff) ∧
        (∀ a, Outside dst cutoff a → Outside weights cutoff a →
          Outside pas (Fintype.card (LowRunSite M)+2) a → out a = μ a)) := by
  apply Meets.of_body he
  let sites := Fintype.card (LowRunSite M)
  have hSpace := std.space_le
  have hConst := std.const_le
  have hB := selectorLowCoefficientBatch_residuals factors left right len order hLeftLoad hRightLoad
    (selectorLowCoefficientBatch_meets (d := d+1) left right len hBatch hDot
      hLeft hRight hLen hFit hInputs hAcc hLeftSpace hRightSpace hLenSpace hDst
      hLeftSep hRightSep hLenSep hOperandsSep hSpace hDepth)
  unfold selectorLowEntryBody selectorLowEntryTime
  light_call hB using sites with ret temp hPostB
  obtain ⟨hCoeff,hKeepB⟩ := hPostB
  have hW := selectorLowResidualWeights_meets (μ := temp) (d := d+1)
    hWeights hBinom std hDepth hc hWeightsSpace hPas hWeightsPas hWord
  light_call hW using sites with ret out hPostW
  obtain ⟨hWeight,hKeepW⟩ := hPostW
  have hCoeffOut (j : ℕ) (hj : j < cutoff) :
      out (dst+j) = (lowRunResidualPolynomial factors).coeff j := by
    rw [hKeepW _ ⟨?_,?_⟩, hCoeff j hj]
    · unfold Apart Outside at *
      omega
    · unfold Apart Outside at *
      omega
  have hIn (j : ℕ) (hj : j < cutoff) : |out (weights+j)| ≤ lim.word ∧ |out (dst+j)| ≤ lim.word := by
    rw [hWeight j hj, hCoeffOut j hj]
    exact ⟨(lowRunResidualWeight_abs_le sites j cutoff).trans hWord,hCoeffW j hj⟩
  have hSum : (∑ j ∈ Finset.range cutoff, |out (weights+j)*out (dst+j)|) ≤ lim.word := by
    convert hNumeratorW using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hWeight j (Finset.mem_range.mp hj),hCoeffOut j (Finset.mem_range.mp hj)]
  have hD := selectorLowDot_numerator_meets (d := d+1) factors hc hDot hSpace
    hWeightsSpace hDst hIn hSum hWeight hCoeffOut
  refine Ends.callTo hD ?_ (by light_side) (by omega) (by light_time [sites])
  rintro result _ ⟨hResult,rfl⟩
  refine ⟨hResult,hCoeffOut,hWeight,?_⟩
  intro a ha hb hp
  exact (hKeepW a ⟨hb,hp⟩).trans (hKeepB a ha)

end APSPResearch

end

/-! ### merged from `SelectorLowEntryBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter

open APSP.PriceCertificate in
/-- The exact channel set follows the normalized binary entropy rate at
the trial threshold, with only the finite cutoff factor. -/
theorem selectorLowChannels_le_entropyRate (M cutoff : ℕ) (v : ℝ)
    (hcut : 0 < cutoff) (hhalf : cutoff-1 ≤ M) (hv : v ≤ 1/2)
    (hratio : ((cutoff-1 : ℕ) : ℝ)/(2*M : ℕ) ≤ v) :
    ((lowRunChannels M cutoff).card : ℝ) ≤
      (cutoff : ℝ)*((2 : ℝ)^(2*M : ℕ))^(binomialEntropy 1 v) := by
  let N := 2*M
  let z := ((cutoff-1 : ℕ) : ℝ)/N
  have hz : 0 ≤ z := by unfold z; positivity
  have hzv : z ≤ v := hratio
  have hv0 : 0 ≤ v := hz.trans hzv
  have hvHalf : v ≤ (2 : ℝ)⁻¹ := by simpa only [one_div] using hv
  have hm := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨hz,hzv.trans hvHalf⟩ ⟨hv0,hvHalf⟩ hzv
  have hN : cutoff-1 ≤ N := by unfold N; omega
  have hentropy : selectionEntropy N (cutoff-1) ≤ (N : ℝ)*Real.binEntropy v := by
    rw [selectionEntropy_eq_binary _ _ hN]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      z, neg_mul, sub_eq_add_neg] using hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : Real.exp ((N : ℝ)*Real.binEntropy v) = ((2 : ℝ)^N)^(binomialEntropy 1 v) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    rw [binomialEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [div_one, one_mul]
    field_simp
    simp only [Real.negMulLog]
    ring
  calc
    _ ≤ (cutoff : ℝ)*Real.exp (selectionEntropy N (cutoff-1)) := lowRunChannels_entropy_upper M cutoff hcut hhalf
    _ ≤ (cutoff : ℝ)*Real.exp ((N : ℝ)*Real.binEntropy v) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hentropy) (by positivity)
    _ = _ := by rw [hscale]

open APSP.PriceCertificate in
/-- Substitute the actual rounded block size and witness prime product into
the low-channel entropy bound, including the padded middle volume. -/
theorem selectorWitnessLowChannels_le {x : OracleInst} {index cutoff gapBits threshold : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hmodulus : x.p ≤ factors.prod)
    (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ q ∈ factors, q ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds))
    (ht : 0 < threshold) (hhalf : threshold-1 ≤ (oracleUnitPackedLayout x index hp).middleBits)
    (hratio : ((threshold-1 : ℕ) : ℝ)/(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ) ≤
      (8024864471460624/10^17 : ℝ)) :
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    ((lowRunChannels (oracleUnitPackedLayout x index hp).middleBits threshold).card : ℝ) ≤
      (threshold : ℝ)*(8*A)^ψ*(x.n : ℝ)^((fullFoldWitnessBlockExponent+phase)*ψ) := by
  intro A phase ψ
  let M := (oracleUnitPackedLayout x index hp).middleBits
  have hA : 0 ≤ A := by unfold A; positivity
  have hψ : 0 ≤ ψ := by
    unfold ψ binomialEntropy
    simp only [div_one, one_mul]
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have he := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      neg_mul, sub_eq_add_neg] using he
  have hnR : (0 : ℝ) < x.n := by exact_mod_cast (show 0 < x.n by omega)
  obtain ⟨_,hprod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcut hgap factors hlen hpool
  have hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase := (by exact_mod_cast hmodulus : (x.p : ℝ) ≤ factors.prod).trans hprod
  have hsR : (x.s : ℝ) ≤ 2*(x.n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hblock : (x.s : ℝ) ≤ fullFoldWitnessBlock x.n).trans (fullFoldWitnessBlock_bounds hn).2.1
  have hpad := (oracleUnitPackedLayout_volume (index := index) (by omega) hs hp).2
  change 2^M*2^M < 4*x.s*x.p at hpad
  have hvolume : (2 : ℝ)^(2*M : ℕ) ≤ (8*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase) := by
    calc
      _ = (2 : ℝ)^M*(2 : ℝ)^M := by rw [two_mul, pow_add]
      _ ≤ 4*(x.s : ℝ)*x.p := by exact_mod_cast hpad.le
      _ ≤ 4*(2*(x.n : ℝ)^fullFoldWitnessBlockExponent)*(A*(x.n : ℝ)^phase) := by gcongr
      _ = _ := by rw [Real.rpow_add hnR]; ring
  calc
    _ ≤ (threshold : ℝ)*((2 : ℝ)^(2*M : ℕ))^ψ :=
      selectorLowChannels_le_entropyRate M threshold _ ht hhalf (by norm_num) hratio
    _ ≤ (threshold : ℝ)*((8*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase))^ψ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hvolume hψ) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hnR.le, mul_assoc]

open APSP.PriceCertificate in
/-- The low scalar contraction spends the binary channel entropy. The
saved low-read ledger also pays the nonnegative selector-shape loss. -/
theorem selectorLowChannelRate_le_saved (phase poolCharge : ℝ) (hphase : 0 ≤ phase) :
    let b := fullFoldWitnessBlockExponent
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    (3-b-poolCharge)+(b+phase)*ψ ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-poolCharge := by
  intro b ψ
  have he : 0 ≤ b+phase := by unfold b fullFoldWitnessBlockExponent; positivity
  have hsmall : 0 ≤ (b+phase)*(1/10^13) := mul_nonneg he (by norm_num)
  simp only [savedFullFoldPhaseSavings]
  norm_num [b, ψ, fullFoldWitnessBlockExponent] at hsmall ⊢
  linarith only [hsmall, hphase]

/-- The rounded witness blocking gives at most twice the unrounded
block count. -/
theorem selectorWitnessBlockCount_le {n : ℕ} (hn : 1 ≤ n) :
    (walshNativeBlockCount n (fullFoldWitnessBlock n) : ℝ) ≤
      2*(n : ℝ)^(1-fullFoldWitnessBlockExponent) := by
  let b := fullFoldWitnessBlockExponent
  let s := fullFoldWitnessBlock n
  let blocks := walshNativeBlockCount n s
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hsLower,_,hsPos,hsLe⟩ := fullFoldWitnessBlock_bounds hn
  have hcap := walshNativeBlockCount_mul_cap_le (show 0 < n by omega) (show 0 < s from hsPos)
  rw [min_eq_left hsLe] at hcap
  change (blocks : ℝ) ≤ 2*(n : ℝ)^(1-b)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hnR b)
  calc
    (blocks : ℝ)*(n : ℝ)^b ≤ (blocks : ℝ)*s := mul_le_mul_of_nonneg_left hsLower (by positivity)
    _ ≤ 2*(n : ℝ) := by exact_mod_cast hcap
    _ = (2*(n : ℝ)^(1-b))*(n : ℝ)^b := by
      rw [mul_assoc, ← Real.rpow_add hnR, sub_add_cancel, Real.rpow_one]

/-- A schedule with one request per block and matrix position has the
unmodified block-major request exponent. -/
theorem selectorWitnessBlockMajorRequests_le {n : ℕ} (hn : 1 ≤ n) :
    ((walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n : ℕ) : ℝ) ≤
      2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let b := fullFoldWitnessBlockExponent
  let blocks := walshNativeBlockCount n (fullFoldWitnessBlock n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hblockR : (blocks : ℝ) ≤ 2*(n : ℝ)^(1-b) := selectorWitnessBlockCount_le hn
  calc
    _ = (blocks : ℝ)*(n : ℝ)^2 := by push_cast; ring
    _ ≤ (2*(n : ℝ)^(1-b))*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hblockR (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hnR]
      congr 2
      unfold b
      ring

theorem selectorLowPoolAllowance_le {δ : ℝ} (hδ : δ ≤ 1/10^13) :
    δ+fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds ≤ 1/(2*10^12) := by
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hδ ⊢
  linarith

open APSP.PriceCertificate in
/-- Sum the witness channel count over the requests actually scheduled in
one prime trial. The logarithmic factor is the finite entropy prefactor. -/
theorem selectorWitnessLowScheduleCount_le {Job : Type*} {x : OracleInst} {cutoff gapBits : ℕ}
    (hp : 0 < x.p) (hn : 2 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (hpn : x.p ≤ x.n^2)
    (factors : List ℕ) (hmodulus : x.p ≤ factors.prod) (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ q ∈ factors, q ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds))
    (calls : Finset Job) (index threshold : Job → ℕ) (C baseRate : ℝ)
    (hcount : (calls.card : ℝ) ≤ C*(x.n : ℝ)^baseRate)
    (ht : ∀ j ∈ calls, 0 < threshold j)
    (hhalf : ∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits)
    (hratio : ∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
      (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)) :
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    (∑ j ∈ calls, ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ)) ≤
      (C*(14*(2/Real.log 2))*(8*A)^ψ)*(x.n : ℝ)^(baseRate+(fullFoldWitnessBlockExponent+phase)*ψ)*Real.log x.n := by
  intro A phase ψ
  let L := Nat.log 2 x.n+1
  let exponent := (fullFoldWitnessBlockExponent+phase)*ψ
  let D := (14*(2/Real.log 2))*(8*A)^ψ
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < x.n := zero_lt_one.trans_le hnR
  have hsn : x.s ≤ x.n := hblock.trans (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hA : 0 ≤ A := by unfold A; positivity
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log x.n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show x.n ≤ x.n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hterm (j : Job) (hj : j ∈ calls) :
      ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ) ≤
        D*(x.n : ℝ)^exponent*Real.log x.n := by
    let M := (oracleUnitPackedLayout x (index j) hp).middleBits
    let c := (lowRunChannels M (threshold j)).card
    have hc : 1 ≤ c := by
      apply Finset.one_le_card.mpr
      exact ⟨∅, by simp [lowRunChannels, ht j hj]⟩
    have hM : M ≤ 3*L := (walshUnitLocatorDim_le (index := index j) hp (by omega) hsn hpn).1
    have htL : threshold j ≤ 7*L := by
      have hf : threshold j-1 ≤ M := hhalf j hj
      have hL : 1 ≤ L := by unfold L; omega
      omega
    have htR : (threshold j : ℝ) ≤ 7*(L : ℝ) := by exact_mod_cast htL
    have hrate : (c : ℝ) ≤ (threshold j : ℝ)*(8*A)^ψ*(x.n : ℝ)^exponent :=
      selectorWitnessLowChannels_le hp hn1 hs hblock hcut hgap factors hmodulus hlen hpool
        (ht j hj) (hhalf j hj) (hratio j hj)
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    change (c : ℝ)+1 ≤ _
    calc
      _ ≤ 2*(c : ℝ) := by linarith
      _ ≤ 2*((threshold j : ℝ)*(8*A)^ψ*(x.n : ℝ)^exponent) := by gcongr
      _ ≤ 2*(7*(2/Real.log 2*Real.log x.n)*(8*A)^ψ*(x.n : ℝ)^exponent) := by gcongr; exact htR.trans (by gcongr)
      _ = _ := by unfold D; ring
  calc
    _ ≤ ∑ _j ∈ calls, D*(x.n : ℝ)^exponent*Real.log x.n := Finset.sum_le_sum hterm
    _ = (calls.card : ℝ)*(D*(x.n : ℝ)^exponent*Real.log x.n) := by simp
    _ ≤ (C*(x.n : ℝ)^baseRate)*(D*(x.n : ℝ)^exponent*Real.log x.n) := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [Real.rpow_add hn0]; unfold D exponent; ring

/-- Count the exact low-channel set, including all degree and split
positions, plus the binomial weights and final signed contraction. -/
theorem selectorLowEntryTime_le (M cutoff : ℕ) (len : ℕ → ℕ)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val) :
    selectorLowEntryTime (Fintype.card (LowRunSite M)) cutoff len ≤
      400*((lowRunChannels M cutoff).card+1)*(Fintype.card (LowRunSite M)+1)^3 := by
  let S := Fintype.card (LowRunSite M)+1
  let C := (lowRunChannels M cutoff).card
  have hS : 1 ≤ S := by unfold S; omega
  have hcut : cutoff ≤ S := hc.trans (Nat.le_succ _)
  have hdot := selectorLowCoefficientBatchTime_le M cutoff len order
  have hweights := selectorLowResidualWeightsTime_le hc
  have hpoly : cutoff*(48*(C*cutoff)+75) ≤ S*(48*(C*S)+75) := by
    gcongr
  have hS3 : S ≤ S^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < S by omega) (by decide : 1 ≤ 3)
  have hS23 : C*S^2 ≤ C*S^3 := Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (show 0 < S by omega) (by decide : 2 ≤ 3))
  have hOne := hS.trans hS3
  have hCS : 0 ≤ C*S^3 := Nat.zero_le _
  calc
    _ ≤ S*(48*(C*S)+75)+20+120*S^3+(48*S+25)+100 := by
      unfold selectorLowEntryTime selectorLowDotTime
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (hdot.trans (Nat.add_le_add_right hpoly _)) hweights) (by omega)) _
    _ ≤ _ := by
      change S*(48*(C*S)+75)+20+120*S^3+(48*S+25)+100 ≤ 400*(C+1)*S^3
      nlinarith only [hS3,hS23,hOne,hCS]

/-- Charge the actual low scalar entry at any positive part of the
overhead reserve, given the scheduled low-channel count. -/
theorem selectorLowEntryScheduleFuel_le {Job : Type*} (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset Job) (M cutoff : Job → ℕ) (len : Job → ℕ → ℕ)
      (rate : ℝ),
      (∀ j ∈ calls, M j ≤ 3*(Nat.log 2 n+1)) →
      (∀ j ∈ calls, cutoff j ≤ Fintype.card (LowRunSite (M j))) →
      (∀ j ∈ calls, ∀ i : Fin (cutoff j), Fin (len j i.val) ≃ SelectorLowDotJob (M j) i.val) →
      (∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)) ≤ C*(n : ℝ)^rate →
      (∑ j ∈ calls, (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ)) ≤
        (C*(137200*(2/Real.log 2)^3))*(n : ℝ)^(rate+δ) := by
  let D : ℝ := 137200*(2/Real.log 2)^3
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro calls M cutoff len rate hdim hc horder hcount
  let L := Nat.log 2 n+1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnlog : (Real.log n)^3 ≤ (n : ℝ)^δ := by
    have hnonneg : 0 ≤ (n : ℝ)^δ := Real.rpow_nonneg hpos.le _
    have he : (Real.log (n : ℝ))^(3 : ℝ) = (Real.log (n : ℝ))^(3 : ℕ) :=
      Real.rpow_natCast _ 3
    apply (le_abs_self _).trans
    simpa only [he, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsmall
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hscale : (137200 : ℝ)*(L : ℝ)^3 ≤ D*(Real.log n)^3 := by
    rw [show D*(Real.log n)^3 = 137200*(2/Real.log 2*Real.log n)^3 by unfold D; ring]
    gcongr
  have hsingle (j : Job) (hj : j ∈ calls) :
      (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ) ≤
        ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)*(137200*(L : ℝ)^3) := by
    have hS : Fintype.card (LowRunSite (M j))+1 ≤ 7*L := by
      have hM : M j ≤ 3*L := hdim j hj
      have hL : 1 ≤ L := by unfold L; omega
      simp only [LowRunSite, Fintype.card_sum, Fintype.card_fin]
      omega
    let S := Fintype.card (LowRunSite (M j))+1
    let B := (lowRunChannels (M j) (cutoff j)).card+1
    have hb : selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) ≤
        400*B*(7*L)^3 :=
      (selectorLowEntryTime_le (M j) (cutoff j) (len j) (hc j hj) (horder j hj)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
    have hbR : (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ) ≤
        400*(B : ℝ)*(7*(L : ℝ))^3 := by exact_mod_cast hb
    exact hbR.trans_eq (by simp only [B, Nat.cast_add, Nat.cast_one]; ring)
  calc
    _ ≤ ∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)*(137200*(L : ℝ)^3) :=
      Finset.sum_le_sum hsingle
    _ = (∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ))*(137200*(L : ℝ)^3) :=
      (Finset.sum_mul ..).symm
    _ ≤ (C*(n : ℝ)^rate)*(D*(n : ℝ)^δ) := by
      exact mul_le_mul hcount (hscale.trans (mul_le_mul_of_nonneg_left hnlog hD)) (by positivity) (by positivity)
    _ = (C*D)*(n : ℝ)^(rate+δ) := by rw [Real.rpow_add hpos]; ring

open APSP.PriceCertificate in
/-- Exact executable scalar low fuel at the witness prime phases. The
request count is the remaining schedule premise. -/
theorem selectorWitnessLowEntryFuel_le {Job : Type*} (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (C δ poolCharge : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 0 < x.s → x.s ≤ fullFoldWitnessBlock n → x.p ≤ factors.prod →
        factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        ∀ (calls : Finset Job) (index threshold : Job → ℕ) (len : Job → ℕ → ℕ),
          (∀ j ∈ calls, 0 < threshold j) →
          (∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits) →
          (∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
            (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)) →
          (∀ j ∈ calls, threshold j ≤ Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits)) →
          (∀ j ∈ calls, ∀ i : Fin (threshold j), Fin (len j i.val) ≃
            SelectorLowDotJob (oracleUnitPackedLayout x (index j) hp).middleBits i.val) →
          let b := fullFoldWitnessBlockExponent
          let η := b/fullFoldWitnessPrimeRounds
          let phase := η*(factors.length : ℝ)
          (calls.card : ℝ) ≤ C*(n : ℝ)^(3-b-poolCharge) →
          (∑ j ∈ calls, (selectorLowEntryTime
            (Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits))
            (threshold j) (len j) : ℝ)) ≤
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-poolCharge+δ) := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let ψ := binomialEntropy 1 (8024864471460624/10^17)
  let C' := C*(14*(2/Real.log 2))*(8*A)^ψ
  let K := C'*(137200*(2/Real.log 2)^3)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hδ2 : 0 < δ/2 := half_pos hδ
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ2).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  refine ⟨K,hK,?_⟩
  filter_upwards [hlogNat,hlarge,eventually_ge_atTop (2 : ℕ),
    selectorLowEntryScheduleFuel_le (Job := Job) C' (δ/2) hC' hδ2] with n hnLog hnLarge hn hfuel
  intro x hp factors hx hs hblock hmodulus hlen hpool calls index threshold len ht hhalf hratio hc horder b η phase hcount
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnLog' : Real.log n ≤ (n : ℝ)^(δ/2) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hnLog)
  have hpn := walshWitnessTrialModulus_le_sq hn1 hcut hgap hnLarge factors hmodulus hlen hpool
  have hphase : fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds = phase := by
    dsimp [phase, η, b]
    ring
  have hphase0 : 0 ≤ phase := by unfold phase η b fullFoldWitnessBlockExponent; positivity
  let rate := (3-b-poolCharge)+(b+phase)*ψ
  have hrows := selectorWitnessLowScheduleCount_le hp (by omega) hs (by simpa only [hx] using hblock)
    hcut hgap (by simpa only [hx] using hpn) factors hmodulus hlen (by simpa only [hx] using hpool)
    calls index threshold C (3-b-poolCharge) (by simpa only [hx] using hcount) ht hhalf hratio
  dsimp only at hrows
  rw [hx,hphase] at hrows
  have hrows' : (∑ j ∈ calls,
       ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ)) ≤
      C'*(n : ℝ)^(rate+δ/2) := by
    change _ ≤ C'*(n : ℝ)^rate*Real.log n at hrows
    calc
      _ ≤ C'*(n : ℝ)^rate*Real.log n := hrows
      _ ≤ C'*(n : ℝ)^rate*(n : ℝ)^(δ/2) := mul_le_mul_of_nonneg_left hnLog' (by positivity)
      _ = _ := by
        rw [show (n : ℝ)^(rate+δ/2) = (n : ℝ)^rate*(n : ℝ)^(δ/2) from Real.rpow_add hn0 _ _]
        ring
  have hsn := hblock.trans (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hrun := hfuel calls (fun j => (oracleUnitPackedLayout x (index j) hp).middleBits) threshold len
    (rate+δ/2) (fun j _ => by
      have hd := (walshUnitLocatorDim_le (index := index j) hp (by omega) (by simpa only [hx] using hsn)
        (by simpa only [hx] using hpn)).1
      simpa only [hx] using hd) hc horder hrows'
  refine hrun.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hK)
  have hrate := selectorLowChannelRate_le_saved phase poolCharge hphase0
  change rate ≤ _ at hrate
  linarith only [hrate]

end APSPResearch

end

/-! ### merged from `FullFoldHostCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open Filter

/-- Uniform charge for a round starting with at most `Q` live primes. -/
def fullFoldRoundTime (N blocks Q oracleTime : ℕ) : ℕ :=
  Q*(oracleTime+tAggr N blocks+150)+tArgmin N Q+180

theorem fullFoldRoundTime_mono {q Q : ℕ} (hq : q ≤ Q) (N blocks oracleTime : ℕ) :
    fullFoldRoundTime N blocks q oracleTime ≤ fullFoldRoundTime N blocks Q oracleTime := by
  unfold fullFoldRoundTime tArgmin
  gcongr

/-- Exact stage charge with a uniform per-oracle bound, including initialization
and marking. The greedy cost uses the initial pool size for every round. -/
def fullFoldStageTime (N blocks floor Q rounds guard oracleTime : ℕ) : ℕ :=
  let len := blocks*N
  dyadicCeilTime guard+foldedStageInitTime floor len+14+
    (((rounds*(fullFoldRoundTime N blocks Q oracleTime+100)+20)+
      (oracleTime+(trialMinScanTime (Q-rounds) len oracleTime+trialClassifyTime len+25)+60)+80)+
      2*(blocks*(45*N+80)+20)+100)+80

theorem fullFoldStageTime_affine (N blocks floor Q rounds guard oracleTime : ℕ) :
    fullFoldStageTime N blocks floor Q rounds guard oracleTime =
      fullFoldStageTime N blocks floor Q rounds guard 0+
        (rounds*Q+(Q-rounds)+1)*oracleTime := by
  simp only [fullFoldStageTime,fullFoldRoundTime,trialMinScanTime]
  ring

/-- Total host charge from prepared parameters, up to the terminal flag copy. -/
def fullFoldFlagTime (N blocks floor Q rounds guard oracleTime : ℕ) : ℕ :=
  let len := blocks*N
  blockBitsTime len+(fillTime len+fillTime N+
    (Nat.log 2 len+1)*(fullFoldStageTime N blocks floor Q rounds guard oracleTime+70)+115)+
    45+copyTime N+60

theorem fullFoldFlagTime_affine (N blocks floor Q rounds guard oracleTime : ℕ) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime =
      fullFoldFlagTime N blocks floor Q rounds guard 0+
        (Nat.log 2 (blocks*N)+1)*(rounds*Q+(Q-rounds)+1)*oracleTime := by
  unfold fullFoldFlagTime
  rw [fullFoldStageTime_affine N blocks floor Q rounds guard oracleTime]
  ring

theorem fullFoldFlagTime_le {N blocks floor Q rounds guard oracleTime : ℕ} (hQ : Q ≤ floor) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      fullFoldFlagTime N blocks floor Q rounds guard 0+
        (Nat.log 2 (blocks*N)+1)*((rounds+1)*floor+1)*oracleTime := by
  rw [fullFoldFlagTime_affine]
  have h : rounds*Q+(Q-rounds)+1 ≤ (rounds+1)*floor+1 := by
    rw [Nat.add_mul, Nat.one_mul]
    have hm := Nat.mul_le_mul_left rounds hQ
    have hs := Nat.sub_le Q rounds
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _


/-- Bound the host's work exclusive of counting calls. Keeping both block
dimensions visible lets the bound apply before specialization to a witness. -/
theorem fullFoldStageTime_without_oracle_le {N blocks floor Q rounds guard : ℕ} (hQ : Q ≤ floor) :
    fullFoldStageTime N blocks floor Q rounds guard 0 ≤
      1000*(rounds+1)*(floor+1)*
        (blocks*N+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1) := by
  let len := blocks*N
  let lg := Nat.log 2 (2*floor)
  let ell := Nat.clog 2 guard
  have hArg : tArgmin N Q ≤ floor*(30*N+30)+10 := by
    unfold tArgmin
    gcongr
  have hRound : fullFoldRoundTime N blocks Q 0+100 ≤
      floor*(30*len+60*N+190)+290 := by
    unfold fullFoldRoundTime tAggr
    have hStep : Q*(0+(N*(30*blocks+30)+10)+150) ≤
        floor*(30*len+30*N+160) := by
      rw [show 0+(N*(30*blocks+30)+10)+150 = 30*len+30*N+160 by dsimp [len]; ring]
      gcongr
    have hSplit : floor*(30*len+30*N+160)+floor*(30*N+30) =
        floor*(30*len+60*N+190) := by ring
    omega
  have hSieve : sieveTime (2*floor-1) ≤ 30*floor*(lg+5)+35 := by
    unfold sieveTime
    rw [show 30*floor = 15*(2*floor) by ring]
    gcongr
    all_goals first | exact Nat.sub_le _ _ | exact Nat.log_mono_right (Nat.sub_le _ _)
  have hInit : foldedStageInitTime floor len ≤ 30*floor*(lg+5)+60*floor+13*len+83 := by
    unfold foldedStageInitTime tPoolFilter fillTime
    have hEq : 30*(2*floor) = 60*floor := by ring
    omega
  have hMin : trialMinScanTime (Q-rounds) len 0 ≤ floor*(32*len+44)+6 := by
    unfold trialMinScanTime trialMinUpdateTime
    have h := Nat.mul_le_mul_right (32*len+44) ((Nat.sub_le Q rounds).trans hQ)
    simpa only [zero_add,add_assoc] using Nat.add_le_add_right h 6
  have hUpdate : 2*(blocks*(45*N+80)+20)+100 = 90*len+160*blocks+140 := by
    dsimp [len]
    ring
  have hRtimes := Nat.mul_le_mul_left rounds hRound
  have hMain : fullFoldStageTime N blocks floor Q rounds guard 0 ≤
      12*ell+8+(30*floor*(lg+5)+60*floor+13*len+83)+14+
      (rounds*(floor*(30*len+60*N+190)+290)+20)+
      (floor*(32*len+44)+6+(48*len+6)+25+60)+80+(90*len+160*blocks+140)+80 := by
    unfold fullFoldStageTime dyadicCeilTime trialClassifyTime
    change 12*ell+8+foldedStageInitTime floor len+14+
      (((rounds*(fullFoldRoundTime N blocks Q 0+100)+20)+
      (0+(trialMinScanTime (Q-rounds) len 0+(48*len+6)+25)+60)+80)+
      2*(blocks*(45*N+80)+20)+100)+80 ≤ _
    rw [show ∀ a : ℕ, a+2*(blocks*(45*N+80)+20)+100 = a+(90*len+160*blocks+140) by
      intro a
      rw [Nat.add_assoc,hUpdate]]
    omega
  refine hMain.trans ?_
  change _ ≤ 1000*(rounds+1)*(floor+1)*(len+N+blocks+lg+ell+1)
  ring_nf
  omega


set_option maxRecDepth 4000 in
theorem fullFoldFlagTime_combined_le {N blocks floor Q rounds guard oracleTime : ℕ}
    (hQ : Q ≤ floor) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      2000*(Nat.log 2 (blocks*N)+1)*(rounds+1)*(floor+1)*
        (oracleTime+blocks*N+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1) := by
  let len := blocks*N
  let k := Nat.log 2 len+1
  let L := len+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1
  let charge := 1000*(rounds+1)*(floor+1)*L
  have hStage : fullFoldStageTime N blocks floor Q rounds guard 0 ≤ charge :=
    fullFoldStageTime_without_oracle_le hQ
  have hMul := Nat.mul_le_mul_left k hStage
  have hBits : Nat.size len ≤ k :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) len)
  have hBase : fullFoldFlagTime N blocks floor Q rounds guard 0 ≤ k*charge+90*k+13*len+29*N+252 := by
    unfold fullFoldFlagTime
    change blockBitsTime len+(fillTime len+fillTime N+
      k*(fullFoldStageTime N blocks floor Q rounds guard 0+70)+115)+45+copyTime N+60 ≤ _
    rw [Nat.mul_add]
    simp only [blockBitsTime,fillTime,copyTime]
    omega
  have hBound : fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      k*charge+90*k+13*len+29*N+252+k*((rounds+1)*floor+1)*oracleTime := by
    apply (fullFoldFlagTime_le hQ).trans
    exact Nat.add_le_add_right hBase _
  have hRest : k*charge+90*k+13*len+29*N+252+
      k*((rounds+1)*floor+1)*oracleTime ≤ 2000*k*(rounds+1)*(floor+1)*(oracleTime+L) := by
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hz : len+N+1 ≤ L := by dsimp [L]; omega
    have hg := Nat.mul_le_mul_left k hz
    have hp := Nat.mul_le_mul_right len hk
    have hn := Nat.mul_le_mul_right N hk
    have ho := Nat.mul_le_mul_right oracleTime hk
    dsimp only [charge]
    ring_nf at hg hp hn ho ⊢
    omega
  exact Nat.le_trans hBound (by simpa only [k,L,len,add_assoc] using hRest)


/-- Once the witness size bounds are applied, the host work has strict
headroom at the target endpoint. The constant absorbs the fixed round count
and the constants in the prime-window and logarithm bounds. -/
theorem fullFoldFlagTime_witnessOverhead_le
    {n blocks floor Q guard : ℕ} {C : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C) (hQ : Q ≤ floor)
    (hBlocks : blocks = (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n)
    (hWindow : (floor : ℝ)+1 ≤ C*(n : ℝ)^(1/100 : ℝ))
    (hLog : ((Nat.log 2 (blocks*(n*n))+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^(1/100 : ℝ))
    (hOther : ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤
      C*(n : ℝ)^(1/100 : ℝ)) :
    (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard 0 : ℝ) ≤
      (2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C))*(n : ℝ)^(2.98 : ℝ) := by
  have hLen : ((blocks*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    simpa only [hBlocks,walshNativeBlockCount,Nat.mul_assoc] using selectorWitnessBlockMajorRequests_le hn
  let b := fullFoldWitnessBlockExponent
  let rate := (3 : ℝ)-b
  let e : ℝ := 1/100
  let R : ℕ := fullFoldWitnessPrimeRounds-1
  let k := Nat.log 2 (blocks*(n*n))+1
  let L := blocks*(n*n)+n*n+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate2 : (2 : ℝ) ≤ rate := by norm_num [rate,b,fullFoldWitnessBlockExponent]
  have hRateE : e ≤ rate := by norm_num [e,rate,b,fullFoldWitnessBlockExponent]
  have hN : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hnR hRate2
  have hB : (blocks : ℝ) ≤ 2*(n : ℝ)^rate := by
    have hLe : blocks ≤ blocks*(n*n) := Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.cast_le.2 hLe).trans hLen
  have hL : (L : ℝ) ≤ (5+C)*(n : ℝ)^rate := by
    have hLogLe := hOther.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR hRateE) hC)
    change ((blocks*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^rate at hLen
    dsimp only [L]
    push_cast at hLogLe hLen ⊢
    linarith only [hLen,hN,hB,hLogLe]
  have hCharge : (fullFoldFlagTime (n*n) blocks floor Q R guard 0 : ℝ) ≤
      2000*(k : ℝ)*(R+1)*(floor+1)*(L : ℝ) := by
    have h := fullFoldFlagTime_combined_le (N := n*n) (blocks := blocks)
      (rounds := R) (guard := guard) (oracleTime := 0) hQ
    exact_mod_cast (show fullFoldFlagTime (n*n) blocks floor Q R guard 0 ≤
      2000*k*(R+1)*(floor+1)*L by simpa only [zero_add] using h)
  have hR : (R : ℝ)+1 = (fullFoldWitnessPrimeRounds : ℝ) := by norm_num [R,fullFoldWitnessPrimeRounds]
  rw [hR] at hCharge
  refine hCharge.trans ?_
  calc
    _ ≤ 2000*(C*(n : ℝ)^e)*(fullFoldWitnessPrimeRounds : ℝ)*
        (C*(n : ℝ)^e)*((5+C)*(n : ℝ)^rate) := by gcongr
    _ = (2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C))*(n : ℝ)^(e+e+rate) := by
      rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hnR
      norm_num [e,rate,b,fullFoldWitnessBlockExponent]

/-- A polynomial gap-bit bound at exponent (1/200) leaves ample room
for the pool interval at exponent (1/100). -/
theorem fullFoldWitnessPrimeWindow_le {n cutoff gapBits : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hc : 2 ≤ cutoff) (hC : 0 ≤ C)
    (hgap : (gapBits : ℝ) ≤ C*(n : ℝ)^(1/200 : ℝ)) :
    (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n)
      fullFoldWitnessPrimeRounds : ℝ)+1 ≤
      (2*cutoff+72*C+1)*(n : ℝ)^(1/100 : ℝ) := by
  obtain ⟨_, hs, hp, _⟩ := fullFoldWitnessBlock_bounds hn
  let b := fullFoldWitnessBlockExponent
  let e : ℝ := b / fullFoldWitnessPrimeRounds
  have hb : 0 ≤ b := by norm_num [b, fullFoldWitnessBlockExponent]
  have hx := foldedPrimePoolStart_le_scale cutoff gapBits (fullFoldWitnessBlock n)
    fullFoldWitnessPrimeRounds n b hc (by omega) (by decide) hn hb hs
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : e ≤ (1/200 : ℝ) := by
    norm_num [e, b, fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds]
  have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/100)
  have hm : 72*(gapBits : ℝ)*(n : ℝ)^e ≤ 72*C*(n : ℝ)^(1/100 : ℝ) := by
    calc
      _ ≤ 72*(C*(n : ℝ)^(1/200 : ℝ))*(n : ℝ)^(1/200 : ℝ) := by
        gcongr
      _ = _ := by
        rw [← mul_assoc (72 : ℝ) C, mul_assoc, mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
        ring
  have hc' := mul_le_mul_of_nonneg_left hOne (by positivity : (0 : ℝ) ≤ 2*cutoff+1)
  change _ ≤ 2*cutoff+72*gapBits*(n : ℝ)^e at hx
  linarith only [hx, hm, hc']

/-- Both prime-schedule logarithms are absorbed by the interval bound. -/
theorem fullFoldWitnessPrimeWindow_logs_le {floor guard : ℕ}
    (hf : floor = 2 ^ Nat.clog 2 guard) :
    Nat.log 2 (2*floor)+Nat.clog 2 guard+1 ≤ 3*(floor+1) := by
  have hl := Nat.log_le_self 2 (2*floor)
  have hc : Nat.clog 2 guard ≤ floor := hf ▸
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  omega

/-- A uniform subpower bound for the bit lengths of polynomially bounded
integers. The same constant serves the gap bound and the host arena. -/
theorem fullFoldHostPolyBits_le (degree : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      ((Nat.log 2 u+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^δ := by
  let C := ((degree : ℝ)+1)/Real.log 2
  have hC : 0 ≤ C := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  refine ⟨C,hC,?_⟩
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  filter_upwards [hlog,eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro u hu
  have hlog' : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn)
  exact (APSP.PriceCertificate.equalityStageBudget_log_le hn2 hu).trans
    (mul_le_mul_of_nonneg_left hlog' hC)

/-- The polynomial input restriction suffices for a uniform exponent bound
on the actual prime window and its associated logarithmic charges. -/
theorem fullFoldWitnessSchedulePoly_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2 ^ Nat.clog 2 guard
      (floor : ℝ)+1 ≤ C*(n : ℝ)^(1/100 : ℝ) ∧
        ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤
          C*(n : ℝ)^(1/100 : ℝ) := by
  obtain ⟨D,hD,hD'⟩ := fullFoldHostPolyBits_le degree (δ := 1/200) (by norm_num)
  let A : ℝ := 2*cutoff+72*((inflation : ℝ)*D)+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨3*A,by positivity,?_⟩
  filter_upwards [hD',eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro u hu guard floor
  have hs : Nat.size u ≤ Nat.log 2 u+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) u)
  have hg : (scheduleGapBits inflation u : ℝ) ≤
      ((inflation : ℝ)*D)*(n : ℝ)^(1/200 : ℝ) := by
    rw [scheduleGapBits, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hs).trans (hn u hu)) (by positivity)
  have hf := fullFoldWitnessPrimeWindow_le hn1 hc (show 0 ≤ (inflation : ℝ)*D by positivity) hg
  rw [foldedPrimePoolStart_eq_scheduleGuard] at hf
  change (floor : ℝ)+1 ≤ A*(n : ℝ)^(1/100 : ℝ) at hf
  have hl : ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤ 3*((floor : ℝ)+1) := by
    exact_mod_cast fullFoldWitnessPrimeWindow_logs_le (show floor = 2^Nat.clog 2 guard from rfl)
  constructor
  · exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · linarith only [hl,hf]

theorem fullFoldWitnessArena_le {n : ℕ} (hn : 1 ≤ n) :
    ((n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n)*(n*n) ≤ n^3 := by
  have hs := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hb : (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n ≤ n := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [Nat.succ_mul]
    have hm : n ≤ n*fullFoldWitnessBlock n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (n*n) hb

/-- All internal host work other than oracle execution has strict exponent
headroom for the actual witness schedule and block count. -/
theorem fullFoldFlagTime_schedulePoly_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n
      ∀ Q ≤ floor,
        (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard 0 : ℝ) ≤
          K*(n : ℝ)^(2.98 : ℝ) := by
  obtain ⟨A,hA,hSchedule⟩ := fullFoldWitnessSchedulePoly_le cutoff inflation degree hc
  obtain ⟨B,hB,hArena⟩ := fullFoldHostPolyBits_le 3 (δ := 1/100) (by norm_num)
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C),by positivity,?_⟩
  filter_upwards [hSchedule,hArena,eventually_ge_atTop (1 : ℕ)] with n hn hnArena hn1
  intro u hu guard floor blocks Q hQ
  have hLen : blocks*(n*n) ≤ n^3 := fullFoldWitnessArena_le hn1
  have ⟨hf,hl⟩ := hn u hu
  have hAp := mul_le_mul_of_nonneg_right (le_max_left A B)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ))
  have hBp := mul_le_mul_of_nonneg_right (le_max_right A B)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ))
  exact fullFoldFlagTime_witnessOverhead_le hn1 hC hQ rfl (hf.trans hAp)
    ((hnArena _ hLen).trans hBp) (hl.trans hAp)

/-- The dyadic prime window retains its exact power charge, with an
arbitrarily small positive allowance for the input bit length. -/
theorem fullFoldWitnessSchedulePoly_sharp (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      (floor : ℝ)+1 ≤ C*(n : ℝ)^(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+δ) := by
  obtain ⟨D,hD,hD'⟩ := fullFoldHostPolyBits_le degree hδ
  let η : ℝ := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  let A : ℝ := 2*cutoff+72*((inflation : ℝ)*D)+1
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [hD',eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro u hu guard floor
  have hs : Nat.size u ≤ Nat.log 2 u+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) u)
  have hg : (scheduleGapBits inflation u : ℝ) ≤ ((inflation : ℝ)*D)*(n : ℝ)^δ := by
    rw [scheduleGapBits, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hs).trans (hn u hu)) (by positivity)
  obtain ⟨_,hs',hp,_⟩ := fullFoldWitnessBlock_bounds hn1
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by norm_num [fullFoldWitnessBlockExponent]
  have hf := foldedPrimePoolStart_le_scale cutoff (scheduleGapBits inflation u)
    (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds n fullFoldWitnessBlockExponent
    hc (by omega) (by decide) hn1 hb hs'
  rw [foldedPrimePoolStart_eq_scheduleGuard] at hf
  change (floor : ℝ) ≤ 2*cutoff+72*(scheduleGapBits inflation u : ℝ)*(n : ℝ)^η at hf
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hOne : 1 ≤ (n : ℝ)^(η+δ) :=
    Real.one_le_rpow hnR (add_nonneg (by dsimp [η]; positivity) hδ.le)
  have hm : 72*(scheduleGapBits inflation u : ℝ)*(n : ℝ)^η ≤
      72*((inflation : ℝ)*D)*(n : ℝ)^(η+δ) := by
    calc
      _ ≤ 72*(((inflation : ℝ)*D)*(n : ℝ)^δ)*(n : ℝ)^η := by gcongr
      _ = _ := by rw [Real.rpow_add (by positivity)]; ring
  have hc' := mul_le_mul_of_nonneg_left hOne (by positivity : (0 : ℝ) ≤ 2*cutoff+1)
  change (floor : ℝ)+1 ≤ A*(n : ℝ)^(η+δ)
  dsimp only [A]
  linarith only [hf,hm,hc']

/-- Combine the host charge and the uniform bound for one oracle call,
retaining separate exponents for the schedule and the stage count. -/
theorem fullFoldFlagTime_transfer_le {n N blocks floor Q rounds guard oracleTime : ℕ}
    {A B C K α β γ target : ℝ} (hn : 1 ≤ n) (hQ : Q ≤ floor)
    (hbase : (fullFoldFlagTime N blocks floor Q rounds guard 0 : ℝ) ≤ K*(n : ℝ)^(2.98 : ℝ))
    (hwindow : (floor : ℝ)+1 ≤ A*(n : ℝ)^α)
    (hstages : ((Nat.log 2 (blocks*N)+1 : ℕ) : ℝ) ≤ B*(n : ℝ)^β)
    (horacle : (oracleTime : ℝ) ≤ C*(n : ℝ)^γ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : (2.98 : ℝ) ≤ target) (hsum : β+α+γ ≤ target) :
    (fullFoldFlagTime N blocks floor Q rounds guard oracleTime : ℝ) ≤
      (K+B*((rounds : ℝ)+1)*A*C)*(n : ℝ)^target := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : ((rounds+1)*floor+1 : ℕ) ≤ (rounds+1)*(floor+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h0 : (fullFoldFlagTime N blocks floor Q rounds guard oracleTime : ℝ) ≤
      (fullFoldFlagTime N blocks floor Q rounds guard 0 : ℝ)+
        ((Nat.log 2 (blocks*N)+1 : ℕ) : ℝ)*(((rounds : ℝ)+1)*((floor : ℝ)+1))*oracleTime := by
    exact_mod_cast (fullFoldFlagTime_le (N := N) (blocks := blocks) (rounds := rounds)
      (guard := guard) (oracleTime := oracleTime) hQ).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)) _)
  refine h0.trans ?_
  calc
    _ ≤ K*(n : ℝ)^(2.98 : ℝ)+
        (B*(n : ℝ)^β)*(((rounds : ℝ)+1)*(A*(n : ℝ)^α))*(C*(n : ℝ)^γ) := by gcongr
    _ = K*(n : ℝ)^(2.98 : ℝ)+(B*((rounds : ℝ)+1)*A*C)*(n : ℝ)^(β+α+γ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := by
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hsmall) hK
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hsum) (by positivity)

/-- The certified per-call allowance suffices for the actual flag host.
One quarter of the spare exponent pays for the input-dependent prime window,
and one quarter pays for the equality-stage count. -/
theorem fullFoldFlagTime_certified_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n
      ∀ Q ≤ floor, ∀ time : ℕ,
        (time : ℝ) ≤ C*(n : ℝ)^(29913519478954/10^13 -
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) : ℝ) →
        (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard time : ℝ) ≤
          K*(n : ℝ)^(29913519478954/10^13-1/(4*10^12) : ℝ) := by
  let δ : ℝ := 1/(8*10^12)
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨K,hK,hBase⟩ := fullFoldFlagTime_schedulePoly_le cutoff inflation degree hc
  obtain ⟨A,hA,hWindow⟩ := fullFoldWitnessSchedulePoly_sharp cutoff inflation degree hc hδ
  obtain ⟨B,hB,hStage⟩ := fullFoldHostPolyBits_le 3 hδ
  let R := fullFoldWitnessPrimeRounds-1
  have hR : 0 ≤ (R : ℝ)+1 := by positivity
  refine ⟨K+B*((R : ℝ)+1)*A*C,
    add_nonneg hK (mul_nonneg (mul_nonneg (mul_nonneg hB hR) hA) hC),?_⟩
  filter_upwards [hBase,hWindow,hStage,eventually_ge_atTop (1 : ℕ)] with n hb hw hs hn
  intro u hu guard floor blocks Q hQ time ht
  have hSum : δ+(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+δ)+
      (29913519478954/10^13-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds-
        1/(2*10^12)) ≤ (29913519478954/10^13-1/(4*10^12) : ℝ) := by
    dsimp only [δ]
    linarith only
  exact fullFoldFlagTime_transfer_le (rounds := R) hn hQ (hb u hu Q hQ) (hw u hu)
    (hs (blocks*(n*n)) (fullFoldWitnessArena_le hn)) ht hK hA hB hC (by norm_num) hSum

end APSPResearch

end

/-! ### merged from `FullFoldLinkedHost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp
open Filter

/-- Setup and launch ticks outside the flag host. -/
def fullFoldNativeSetupTime (n u s floor guard exponent : ℕ) : ℕ :=
  let target := n+(s-1)+u
  let bits := Nat.size target
  fullFoldBlockWidthTime n 4460277595135337 100000000000000000+
    scheduleCutoffGuardTime u s fullFoldWitnessPrimeRounds+dyadicCeilTime guard+
    blockBitsTime target+powTableTime bits+
    selectorNatDivmodTime (n+(s-1)) s bits+
    log2Time u+log2Time floor+selectorNatDivmodTime (Nat.log 2 u) exponent bits+660

theorem fullFoldNativeSetupTime_le {n u s floor guard exponent L : ℕ}
    (hL : 1 ≤ L) (hn : Nat.size (n^4460277595135337) ≤ L)
    (hs : Nat.size (4*s) ≤ L) (hu : Nat.size u ≤ L)
    (ht : Nat.size (n+(s-1)+u) ≤ L)
    (hf : Nat.log 2 floor ≤ L) (hg : Nat.clog 2 guard ≤ L) :
    fullFoldNativeSetupTime n u s floor guard exponent ≤ 3000000000000000000*L := by
  have hr : Nat.size ((n+(s-1))/s) ≤ L :=
    (Nat.size_le_size ((Nat.div_le_self ..).trans (Nat.le_add_right ..))).trans ht
  have hlu : Nat.log 2 u ≤ Nat.size u := by
    by_cases h : u = 0
    · simp [h]
    · have hp := Nat.pow_log_le_self 2 h
      have hlt : u < 2^Nat.size u := Nat.size_le.mp le_rfl
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hp.trans_lt hlt) |>.le
  have hq : Nat.size (Nat.log 2 u/exponent) ≤ L :=
    (Nat.size_le_size ((Nat.div_le_self ..).trans (Nat.log_le_self ..))).trans hu
  have hlog := hlu.trans hu
  unfold fullFoldNativeSetupTime fullFoldBlockWidthTime scheduleCutoffGuardTime dyadicCeilTime
    blockBitsTime powTableTime selectorNatDivmodTime emodTime emodRounds exactQuotientTime
    log2Time cutoffRootTime cappedPowerTime fullFoldWitnessPrimeRounds
  dsimp only
  norm_num1
  omega

private theorem fullFoldNativeSetupMagnitude {n u s degree : ℕ}
    (hn : 2 ≤ n) (hu : u ≤ n^degree) (hs : s ≤ n) :
    let M := n^(max 4460277595135337 (degree+3))
    u ≤ M ∧ 4*s ≤ M ∧ n+(s-1)+u ≤ M := by
  let D := max 4460277595135337 (degree+3)
  have hn1 : 1 ≤ n := by omega
  have hpow {k : ℕ} (hk : k ≤ D) : n^k ≤ n^D := Nat.pow_le_pow_right hn1 hk
  have hnu : u ≤ n^D := hu.trans (hpow (by dsimp [D]; omega))
  have hn4 : 4*s ≤ n^D := by
    have hm : 4 ≤ n*n := by nlinarith
    exact ((Nat.mul_le_mul_left 4 hs).trans (show 4*n ≤ n^3 by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_right n hm)).trans
      (hpow (by dsimp [D]; omega))
  have ht : n+(s-1)+u ≤ n^D := by
    let k := max 1 degree
    have hk₁ : n ≤ n^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn1 (le_max_left 1 degree)
    have hk₂ : u ≤ n^k := hu.trans (Nat.pow_le_pow_right hn1 (le_max_right 1 degree))
    have hfour : 4 ≤ n^2 := by nlinarith
    calc
      _ ≤ 4*n^k := by omega
      _ ≤ n^(k+2) := by rw [pow_add, Nat.mul_comm (n^k)]; exact Nat.mul_le_mul_right _ hfour
      _ ≤ _ := hpow (by dsimp [D,k]; omega)
  exact ⟨hnu,hn4,ht⟩

theorem fullFoldNativeSetupTime_schedulePoly_le (cutoff inflation degree : ℕ)
    (hc : 2 ≤ cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, ∀ exponent,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard cutoff inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      (fullFoldNativeSetupTime n u s floor guard exponent : ℝ) ≤ K*(n : ℝ)^(1/100 : ℝ) := by
  let D := max 4460277595135337 (degree+3)
  obtain ⟨A,hA,hbits⟩ := fullFoldHostPolyBits_le D (δ := 1/100) (by norm_num)
  obtain ⟨B,hB,hwindow⟩ := fullFoldWitnessSchedulePoly_le cutoff inflation degree hc
  refine ⟨3000000000000000000*(1+4*A+2*B),by positivity,?_⟩
  filter_upwards [hbits,hwindow,eventually_ge_atTop (2 : ℕ)] with n hnBits hnWindow hn
  intro u hu exponent s guard floor
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hnu,hn4,ht⟩ := fullFoldNativeSetupMagnitude hn hu (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hSize (w : ℕ) (hw : w ≤ n^D) : (Nat.size w : ℝ) ≤ A*(n : ℝ)^(1/100 : ℝ) :=
    (Nat.cast_le.2 (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) w))).trans (hnBits w hw)
  let a := Nat.size (n^4460277595135337)
  let b := Nat.size (4*s)
  let c := Nat.size u
  let d := Nat.size (n+(s-1)+u)
  let f := Nat.log 2 floor
  let g := Nat.clog 2 guard
  let L := 1+a+b+c+d+f+g
  have hTarget : n^4460277595135337 ≤ n^D :=
    Nat.pow_le_pow_right hn1 (show 4460277595135337 ≤ D from le_max_left ..)
  have ha := hSize (n^4460277595135337) hTarget
  have hb := hSize (4*s) hn4
  have hcu := hSize u hnu
  have hd := hSize (n+(s-1)+u) ht
  have ⟨hf,hg⟩ := hnWindow u hu
  have hf' : (f : ℝ) ≤ B*(n : ℝ)^(1/100 : ℝ) :=
    (show (f : ℝ) ≤ (floor : ℝ)+1 by
      exact_mod_cast (Nat.log_le_self 2 floor).trans (Nat.le_add_right ..)).trans hf
  have hg' : (g : ℝ) ≤ B*(n : ℝ)^(1/100 : ℝ) :=
    (show (g : ℝ) ≤ ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) by
      exact_mod_cast (show g ≤ Nat.log 2 (2*floor)+Nat.clog 2 guard+1 by dsimp [g]; omega)).trans hg
  have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/100)
  have hL : (L : ℝ) ≤ (1+4*A+2*B)*(n : ℝ)^(1/100 : ℝ) := by
    dsimp only [L]
    push_cast
    linarith only [hOne,ha,hb,hcu,hd,hf',hg']
  have hticks := fullFoldNativeSetupTime_le (n := n) (u := u) (s := s) (floor := floor)
    (guard := guard) (exponent := exponent)
    (L := L) (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega)
  calc
    _ ≤ 3000000000000000000*(L : ℝ) := by exact_mod_cast hticks
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The complete entry charge at the certified endpoint, given a uniform
oracle runtime bound at the rate required by the host. -/
theorem fullFoldNativeCharge_certified_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, ∀ exponent,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard cutoff inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+s-1)/s
      ∀ Q ≤ floor, ∀ time : ℕ,
        (time : ℝ) ≤ C*(n : ℝ)^(29913519478954/10^13 -
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) : ℝ) →
        ((fullFoldNativeSetupTime n u s floor guard exponent+
          fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard time : ℕ) : ℝ) ≤
          K*(n : ℝ)^(29913519478954/10^13-1/(4*10^12) : ℝ) := by
  obtain ⟨A,hA,hSetup⟩ := fullFoldNativeSetupTime_schedulePoly_le cutoff inflation degree hc
  obtain ⟨B,hB,hFlag⟩ := fullFoldFlagTime_certified_le cutoff inflation degree hc C hC
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hSetup,hFlag,eventually_ge_atTop (1 : ℕ)] with n hs hf hn
  intro u hu exponent s guard floor blocks Q hQ time ht
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hnR
    (by norm_num : (1/100 : ℝ) ≤ 29913519478954/10^13-1/(4*10^12))
  rw [Nat.cast_add, add_mul]
  exact add_le_add ((hs u hu exponent).trans (mul_le_mul_of_nonneg_left hpow hA)) (hf u hu Q hQ time ht)

/-- Fixed runtime parameters satisfying the host's live-prime and
contraction obligations throughout the certified schedule. -/
theorem fullFoldWitnessNativeSchedule_exists :
    ∃ threshold inflation : ℕ, 2 ≤ threshold ∧ 1 ≤ inflation ∧
      ∀ n u : ℕ, 1 ≤ n → 0 < u →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation u s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        let Q := (foldedPrimePoolList floor).length
        let cutoff := Nat.log floor u
        let R := fullFoldWitnessGreedyRounds
        let rate : ℝ := 1/(rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds : ℝ)
        2 ≤ floor ∧ R < Q ∧ u < floor^(cutoff+1) ∧
          0 ≤ rate ∧ rate ≤ 1/2 ∧ 4*(s : ℝ)*rate^(R+1) ≤ 1 ∧
          (cutoff : ℝ) ≤ rate*(Q-R : ℕ) ∧ cutoff ≤ Q-R := by
  obtain ⟨c,hc,threshold,hT,hSchedule⟩ := fullFoldNativeSchedule_bounds fullFoldWitnessGreedyRounds
  obtain ⟨inflation,hI,hbits⟩ := scheduleGapBits_sufficient c hc
  refine ⟨threshold,inflation,hT,hI,?_⟩
  intro n u hn hu
  have hs : 0 < fullFoldWitnessBlock n := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hRounds : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
  have h := hSchedule u (scheduleGapBits inflation u) (fullFoldWitnessBlock n) hu hs (hbits hu)
  dsimp only at h ⊢
  rw [hRounds, foldedPrimePoolStart_eq_scheduleGuard] at h
  simpa only [hRounds] using h

/-- The certified phase bounds give a uniform charge on the moduli that
the linked host can actually pass to the oracle. -/
theorem fullFoldScheduledOracleTime_le {n floor : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C) (time : ℕ → ℕ)
    (hphase : ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
      let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      let phase := η*(factors.length : ℝ)
      (time factors.prod : ℝ) ≤
        ∑ term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length,
          C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get term-
            η+1/(2*10^12))) :
    ∀ m, FullFoldScheduledModulus floor (fullFoldWitnessGreedyRounds+1) m →
      (time m : ℝ) ≤ (11*C)*(n : ℝ)^(29913519478954/10^13 -
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) : ℝ) := by
  intro m hm
  obtain ⟨factors,hLen,rfl,hPool⟩ := hm
  have hRounds : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
  rw [hRounds] at hLen
  let η : ℝ := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  let phase := η*(factors.length : ℝ)
  let E : ℝ := 29913519478954/10^13-η-1/(2*10^12)
  let savings := APSP.PriceCertificate.savedFullFoldPhaseSavings phase
  have hη : 0 ≤ η := by norm_num [η,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hp0 : 0 ≤ phase := by dsimp [phase]; positivity
  have hpMax : phase ≤ ((4460277595135337/10^17 : ℚ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hLen) hη
    refine h.trans_eq ?_
    norm_num [η,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (hphase factors hLen hPool).trans ?_
  change (∑ term : Fin savings.length, C*(n : ℝ)^(3-savings.get term-η+1/(2*10^12))) ≤ _
  calc
    _ ≤ ∑ _term : Fin savings.length, C*(n : ℝ)^E := by
      apply Finset.sum_le_sum
      intro term _
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hC
      have h := APSP.PriceCertificate.savedFullFoldPhaseSavings_lower phase hp0 hpMax
        (savings.get term) (List.get_mem savings term)
      dsimp only [E]
      linarith only [h]
    _ = _ := by
      have hlen : savings.length = 11 := rfl
      simp [hlen,E,η,mul_assoc]

/-- The native host's arena fits a cubic space bound. -/
theorem fullFoldNativeArena_le (threshold inflation degree : ℕ) (hT : 2 ≤ threshold) :
    ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard threshold inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+s-1)/s
      floor ≤ n ∧ 5*(blocks*(n*n))+n*n+6*floor+floor*(n*n) ≤ 13*n^3 := by
  obtain ⟨C,hC,hWindow⟩ := fullFoldWitnessSchedulePoly_le threshold inflation degree hT
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max 2 (C^2)))
  filter_upwards [hWindow,hLarge,eventually_ge_atTop (2 : ℕ)] with n hw hlarge hn
  intro u hu s guard floor blocks
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hroot : C ≤ (n : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt hC (by positivity)]
    exact (le_max_right _ _).trans hlarge
  have hpow := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1/100 : ℝ) ≤ 1/2)
  have hsquare : (n : ℝ)^(1/2 : ℝ)*(n : ℝ)^(1/2 : ℝ) = n := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hf : floor ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (floor : ℝ) ≤ (floor : ℝ)+1 := by linarith
      _ ≤ C*(n : ℝ)^(1/100 : ℝ) := (hw u hu).1
      _ ≤ (n : ℝ)^(1/2 : ℝ)*(n : ℝ)^(1/2 : ℝ) := by gcongr
      _ = n := hsquare
  have hb : blocks*(n*n) ≤ n^3 := fullFoldWitnessArena_le hn1
  have hF := Nat.mul_le_mul_right (n*n) hf
  have hN2 : n*n ≤ n^3 := by simpa [pow_succ] using Nat.pow_le_pow_right hn1 (by decide : 2 ≤ 3)
  have hN1 : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn1 (by decide : 1 ≤ 3)
  have hN3 : n*(n*n) = n^3 := by ring
  exact ⟨hf,by omega⟩

/-- Even the largest admitted trial modulus eventually fits within the
matrix dimension for every polynomial input range. -/
theorem fullFoldNativeTrialCap_le (threshold inflation degree : ℕ) (hT : 2 ≤ threshold) :
    ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard threshold inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      (2*floor)^fullFoldWitnessPrimeRounds ≤ n := by
  let R := fullFoldWitnessPrimeRounds
  let δ : ℝ := 1/(4*(R : ℝ))
  let η : ℝ := fullFoldWitnessBlockExponent/R
  have hδ : 0 < δ := by norm_num [δ,R,fullFoldWitnessPrimeRounds]
  have hExp : η+δ+δ ≤ (1 : ℝ)/R := by
    norm_num [η,δ,R,fullFoldWitnessPrimeRounds,fullFoldWitnessBlockExponent]
  obtain ⟨C,hC,hSchedule⟩ := fullFoldWitnessSchedulePoly_sharp threshold inflation degree hT hδ
  have hLarge := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2*C))
  filter_upwards [hSchedule,hLarge,eventually_ge_atTop (1 : ℕ)] with n hs hlarge hn
  intro u hu guard floor
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hF : (2 : ℝ)*floor ≤ (n : ℝ)^((1 : ℝ)/R) := by
    have h := mul_le_mul_of_nonneg_left (hs u hu) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ (2*C)*(n : ℝ)^(η+δ) := by
        change 2*((floor : ℝ)+1) ≤ 2*(C*(n : ℝ)^(η+δ)) at h
        linarith only [h]
      _ ≤ (n : ℝ)^δ*(n : ℝ)^(η+δ) :=
        mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = (n : ℝ)^(η+δ+δ) := by rw [mul_comm, ← Real.rpow_add (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR hExp
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2*floor) hF R
  rw [← Real.rpow_mul_natCast (by positivity)] at h
  have hR : (R : ℝ) ≠ 0 := by norm_num [R,fullFoldWitnessPrimeRounds]
  rw [show (1 : ℝ)/R*R = 1 by field_simp, Real.rpow_one] at h
  exact_mod_cast h

/-- Scheduled moduli are positive and obey the native trial cap. -/
private theorem fullFoldPrimeProduct_bounds {floor : ℕ} (hf : 0 < floor)
    (factors : List ℕ) (hPool : ∀ p ∈ factors, p ∈ foldedPrimePoolList floor) :
    0 < factors.prod ∧ factors.prod ≤ (2*floor)^factors.length := by
  induction factors with
  | nil => simp
  | cons p xs ih =>
    have hp := (mem_foldedPrimePoolList hf).mp (hPool p List.mem_cons_self)
    obtain ⟨hpos,hprod⟩ := ih (fun q hq => hPool q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact ⟨Nat.mul_pos hp.1.pos hpos,Nat.mul_le_mul hp.2.2.le hprod⟩

theorem FullFoldScheduledModulus.bounds {floor rounds modulus : ℕ} (hf : 0 < floor)
    (hm : FullFoldScheduledModulus floor rounds modulus) :
    0 < modulus ∧ modulus ≤ (2*floor)^rounds := by
  obtain ⟨factors,hLen,rfl,hPool⟩ := hm
  obtain ⟨hpos,hprod⟩ := fullFoldPrimeProduct_bounds hf factors hPool
  exact ⟨hpos,hprod.trans (Nat.pow_le_pow_right (by omega) hLen)⟩

/-- With actual input bit lengths, every phase has its certified lower
power and an upper power with arbitrarily small positive slack. -/
theorem fullFoldNativeTrialPhase_le (threshold inflation degree : ℕ)
    (hT : 2 ≤ threshold) (hI : 1 ≤ inflation) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, 0 < u →
      let guard := scheduleCutoffGuard threshold inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (n : ℝ)^phase ≤ factors.prod ∧ (factors.prod : ℝ) ≤ (n : ℝ)^(phase+ε) := by
  let R := fullFoldWitnessPrimeRounds
  let δ : ℝ := ε/(2*(R : ℝ))
  let η : ℝ := fullFoldWitnessBlockExponent/R
  have hR : (0 : ℝ) < R := by norm_num [R,fullFoldWitnessPrimeRounds]
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C,_,hSchedule⟩ := fullFoldWitnessSchedulePoly_sharp threshold inflation degree hT hδ
  have hLarge := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2*C))
  filter_upwards [hSchedule,hLarge,eventually_ge_atTop (1 : ℕ)] with n hs hlarge hn
  intro u hu hu0 guard floor factors hLen hPool phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 < floor := by dsimp [floor]; positivity
  have hGap : 1 ≤ scheduleGapBits inflation u := by
    have hSize : 0 < Nat.size u := Nat.size_pos.2 (by omega)
    exact Nat.mul_pos (by omega) hSize
  have hEq : foldedPrimePoolStart threshold (scheduleGapBits inflation u)
      (fullFoldWitnessBlock n) R = floor := foldedPrimePoolStart_eq_scheduleGuard ..
  have hlo := (fullFoldWitnessSchedule_rate hn hT hGap factors
    (fun p hp => hEq ▸ hPool p hp)).1
  have hPhase : fullFoldWitnessBlockExponent*(factors.length : ℝ)/R = phase := by
    dsimp only [phase]
    ring
  rw [hPhase] at hlo
  refine ⟨hlo, ?_⟩
  have hF : (2 : ℝ)*floor ≤ (n : ℝ)^(η+δ+δ) := by
    have h := mul_le_mul_of_nonneg_left (hs u hu) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ (2*C)*(n : ℝ)^(η+δ) := by
        change 2*((floor : ℝ)+1) ≤ 2*(C*(n : ℝ)^(η+δ)) at h
        linarith only [h]
      _ ≤ (n : ℝ)^δ*(n : ℝ)^(η+δ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [mul_comm, ← Real.rpow_add (by positivity)]
  have hProd : (factors.prod : ℝ) ≤ ((2 : ℝ)*floor)^factors.length := by
    exact_mod_cast (fullFoldPrimeProduct_bounds hf factors hPool).2
  refine hProd.trans ((pow_le_pow_left₀ (by positivity) hF _).trans ?_)
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hnR
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hLen) (show 0 ≤ δ+δ by positivity)
  have hδR : (δ+δ)*(R : ℝ) = ε := by dsimp [δ]; field_simp; ring
  rw [hδR] at h
  change (η+δ+δ)*(factors.length : ℝ) ≤ η*(factors.length : ℝ)+ε
  linarith only [h]

/-- One polynomial modulus budget and one call-depth allowance cover all
three oracle entry points in the native host. -/
theorem fullFoldNativeOracleNeeds {lim : Limits} {need : List ℕ → Need}
    {n U s floor blocks frame d : ℕ}
    (hArena : 5*(blocks*(n*n))+n*n+6*floor+floor*(n*n) ≤ 13*n^3)
    (hModuli : (2*floor)^fullFoldWitnessPrimeRounds ≤ n)
    (hNeed : ∀ m ≤ n,
      (need [n,U,s,m]).Ok lim (frame+13*n^3) (d+15)) :
    let top := frame+5*(blocks*(n*n))+n*n+6*floor+floor*(n*n)
    ∀ m ≤ (2*floor)^(fullFoldWitnessGreedyRounds+1), ∀ depth ≤ d+15,
      (need [n,U,s,m]).Ok lim top depth := by
  intro top m hm depth hd
  have hRounds : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
  rw [hRounds] at hm
  exact (hNeed m (hm.trans hModuli)).mono le_rfl
    (Nat.add_le_add_right (by dsimp [top]; omega) _) (Nat.add_le_add_right hd _)

/-- Word bounds for counters, array lengths, and non-modulus products
after the native host launch. -/
theorem fullFoldNativeCounterWords_le {n floor guard cutoff scale : ℕ}
    (hn : 1 ≤ n) (hns : n ≤ scale) (hf : 1 ≤ floor) (hfn : floor ≤ scale) (hg : guard ≤ floor)
    (hc : cutoff ≤ (foldedPrimePoolList floor).length-fullFoldWitnessGreedyRounds) :
    let s := fullFoldWitnessBlock n
    let blocks := (n+s-1)/s
    let Q := (foldedPrimePoolList floor).length
    ∀ w ∈ [n,s,blocks,guard,floor,Q,4*floor+1,2*floor,
      (n*n)*(blocks*s)+(n*n)+Q+1,blocks*s+blocks+1,
      ((Q-fullFoldWitnessGreedyRounds)+cutoff+1)*(s+1),
      2^Nat.size (blocks*(n*n)),Nat.size (blocks*(n*n))], w ≤ 6*scale^3 := by
  intro s blocks Q w hw
  have hn1 : 1 ≤ n := by omega
  have hs : 1 ≤ s := (fullFoldWitnessBlock_bounds hn1).2.2.1
  have hsn : s ≤ n := (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hQ : Q ≤ scale := (foldedPrimePoolList_length_le hf).trans hfn
  have hS : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
  have hb : blocks ≤ n := by
    change (n+s-1)/s ≤ n
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [Nat.succ_mul]
    have hm : n ≤ n*s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hLen : blocks*(n*n) ≤ n^3 := fullFoldWitnessArena_le hn1
  have hN2 : n*n ≤ n^3 := by
    simpa [pow_succ] using Nat.pow_le_pow_right hn1 (by decide : 2 ≤ 3)
  have hN1 : n ≤ n^3 := by
    simpa using Nat.pow_le_pow_right hn1 (by decide : 1 ≤ 3)
  have hScore := Nat.mul_le_mul_left (n*n) (show blocks*s ≤ 2*n by omega)
  have hc' : cutoff ≤ Q-fullFoldWitnessGreedyRounds := hc
  have hProd : ((Q-fullFoldWitnessGreedyRounds)+cutoff+1)*(s+1) ≤ 6*(scale*scale) := by
    calc
      _ ≤ (3*scale)*(2*scale) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hPow : 2^Nat.size (blocks*(n*n)) ≤ 2*n^3 := by
    let L := blocks*(n*n)
    have hSize : Nat.size L ≤ Nat.log 2 L+1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) L)
    have hp : 2^Nat.log 2 L ≤ n^3 := by
      by_cases hL : L = 0
      · rw [hL,Nat.log_zero_right,pow_zero]
        exact hn1.trans hN1
      · exact (Nat.pow_log_le_self 2 hL).trans hLen
    calc
      _ ≤ 2^(Nat.log 2 L+1) := Nat.pow_le_pow_right (by decide) hSize
      _ ≤ _ := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp
  have hBits : Nat.size (blocks*(n*n)) ≤ 2^Nat.size (blocks*(n*n)) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hReassoc : (n*n)*(2*n) = 2*n^3 := by ring
  rw [hReassoc] at hScore
  have hCube : n^3 ≤ scale^3 := Nat.pow_le_pow_left hns _
  have hScale1 : 1 ≤ scale := hn.trans hns
  have hScale3 : scale ≤ scale^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hScale1 (by decide : 1 ≤ 3)
  have hScale2 : scale*scale ≤ scale^3 := by
    simpa only [pow_two] using Nat.pow_le_pow_right hScale1 (by decide : 2 ≤ 3)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem fullFoldBitTable_le {v M : ℕ} (hv : v ≤ M) (hM : 1 ≤ M) :
    2^Nat.size v ≤ 2*M := by
  have hs : Nat.size v ≤ Nat.log 2 v+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) v)
  have hp : 2^Nat.log 2 v ≤ M := by
    by_cases hz : v = 0
    · simpa [hz] using hM
    · exact (Nat.pow_log_le_self 2 hz).trans hv
  exact (Nat.pow_le_pow_right (by decide) hs).trans (by
    rw [pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp)

/-- A single magnitude bound for the setup inputs supplies the native
root, binary table, and division resource premises. -/
theorem fullFoldNativeSetupResources {lim : Limits} {frame n u s guard M : ℕ}
    (hs : 1 ≤ s) (hg : 2 ≤ guard) (hM : 1 ≤ M)
    (hInputs : ∀ v ∈ [n^4460277595135337,4*s,u,n+(s-1)+u,2^Nat.clog 2 guard], v ≤ M)
    (hWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word)
    (hSpace : frame+3+2*M+3 ≤ lim.space) (hAddresses : (lim.space : ℤ) ≤ lim.word) :
    let target := n^4460277595135337
    let rank := n+(s-1)
    let V := rank+u
    let bits := Nat.size V
    let free := frame+3+bits
    let exponent := Nat.clog 2 guard
    let floor : ℕ := 2^exponent
    frame+3+Nat.size target ≤ lim.space ∧
      (target : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size u ≤ lim.word ∧ (Nat.size u : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      free ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word ∧
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧
      rank ≤ V ∧ Nat.log 2 u ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*u+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word := by
  intro target rank V bits free exponent floor
  have hs' : s ≤ M := by have := hInputs (4*s) (by simp); omega
  have hV : V ≤ M := hInputs _ (by simp [V,rank])
  have hu : u ≤ M := hInputs u (by simp)
  have hf : floor ≤ M := hInputs _ (by simp [floor,exponent])
  have he : exponent ≤ M := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hf
  have he0 : 1 ≤ exponent := by
    by_contra! hz
    have heq : exponent = 0 := by omega
    have h := Nat.le_pow_clog (by decide : 1 < 2) guard
    change guard ≤ 2^exponent at h
    simp [heq] at h
    omega
  have hSize (v : ℕ) (hv : v ≤ M) : Nat.size v ≤ M :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hv
  have hNatWord {z : ℕ} (hz : z ≤ 16*(M+1)^2) : (z : ℤ) ≤ lim.word := by
    apply le_trans _ hWord
    exact_mod_cast hz
  have hPowerWord (v : ℕ) (hv : v ≤ M) : (2 : ℤ)^Nat.size v ≤ lim.word := by
    exact_mod_cast hNatWord ((fullFoldBitTable_le hv hM).trans (by nlinarith))
  have hRootWord (v : ℕ) (hv : v ≤ M) : (v : ℤ)*(2*2^Nat.size v) ≤ lim.word := by
    have h := Nat.mul_le_mul hv (Nat.mul_le_mul_left 2 (fullFoldBitTable_le hv hM))
    exact_mod_cast hNatWord (h.trans (by nlinarith))
  have hTimesWord (v : ℕ) (hv : v ≤ M) : (v : ℤ)*2^bits ≤ lim.word := by
    have h := Nat.mul_le_mul hv (fullFoldBitTable_le hV hM)
    exact_mod_cast hNatWord (h.trans (by nlinarith))
  have hFree : free+ (Nat.log 2 (V+1)+2) ≤ lim.space := by
    have hb : bits ≤ M := hSize V hV
    have hl := Nat.log_le_self 2 (V+1)
    dsimp only [free]
    omega
  have hMod (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) : Emod.Pre lim a V free := by
    refine ⟨ha,hAddresses,?_,hFree⟩
    exact_mod_cast hNatWord (show 4*V+4*a+16 ≤ 16*(M+1)^2 by nlinarith)
  have ht : target ≤ M := hInputs _ (by simp [target])
  have h4 : 4*s ≤ M := hInputs _ (by simp)
  exact ⟨by have := hSize target ht; omega,hRootWord target ht,hPowerWord u hu,
    hNatWord (by have := hSize u hu; nlinarith),
    by have := hSize (4*s) h4; omega,hRootWord (4*s) h4,by omega,hPowerWord V hV,
    hMod s hs hs',hMod exponent he0 he,Nat.le_add_right ..,
    (Nat.log_le_self 2 u).trans (Nat.le_add_left ..),hTimesWord s hs',
    hTimesWord exponent he,hNatWord (by nlinarith),hNatWord (by nlinarith)⟩

/-- Instantiate the setup magnitude bound for the schedule used by the
native entry point, including the intermediate product in its guard. -/
theorem fullFoldNativeSetupScheduledMagnitude (threshold inflation degree : ℕ)
    (hT : 2 ≤ threshold) :
    ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard threshold inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let M := n^(max 4460277595135337 (degree+3))
      1 ≤ s ∧ 2 ≤ guard ∧ 1 ≤ M ∧
        ∀ v ∈ [n^4460277595135337,4*s,u,n+(s-1)+u,floor,guard,
          4*scheduleGapBits inflation u*rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds],
          v ≤ M := by
  filter_upwards [fullFoldNativeArena_le threshold inflation degree hT,
    eventually_ge_atTop (2 : ℕ)] with n hnArena hn
  intro u hu s guard floor M
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_,_,hs,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  obtain ⟨hU,h4,hV⟩ := fullFoldNativeSetupMagnitude hn hu hsn
  have hF : floor ≤ n := (hnArena u hu).1
  have hg : guard ≤ floor := Nat.le_pow_clog (by decide) guard
  have ht : threshold ≤ guard := le_max_left ..
  have hp : 4*scheduleGapBits inflation u*rationalPowerBlockSize
      (4*s) 1 fullFoldWitnessPrimeRounds ≤ guard :=
    (le_max_right ..).trans (le_max_right ..)
  have hN : n ≤ M := by
    simpa only [pow_one] using Nat.pow_le_pow_right hn1
      (show 1 ≤ max 4460277595135337 (degree+3) by omega)
  have hTarget : n^4460277595135337 ≤ M :=
    Nat.pow_le_pow_right hn1
      (show 4460277595135337 ≤ max 4460277595135337 (degree+3) from le_max_left ..)
  refine ⟨hs,hT.trans ht,hn1.trans hN,?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hTarget
  · exact h4
  · exact hU
  · exact hV
  · exact hF.trans hN
  · exact hg.trans (hF.trans hN)
  · exact hp.trans (hg.trans (hF.trans hN))

/-- The host procedures are placed after the modular-count solver.
Each local call targets a fixed slot relative to that prefix. -/
def fullFoldHostProcedures (offset pOracle threshold inflation : ℕ) : Program :=
  [fullFoldHostEntryBody (offset+2) (offset+1) threshold inflation,
   fullFoldHostLaunchPreparedBody (offset+19) (offset+8) (offset+9),
   fullFoldSieveParametersBody (offset+3) (offset+4) (offset+27),
   fullFoldBlockWidthBody (offset+5) (offset+19) (offset+8) (offset+6),
   scheduleCutoffGuardBody (offset+19) (offset+8) (offset+6),
   fullFoldPowerBody,
   cutoffRootBody (offset+7),
   cappedPowerBody,
   powTableBody,
   fullFoldHostLaunchBody (offset+10) (offset+13) (offset+15),
   selectorNatDivmodBody (offset+11) (offset+12),
   emodBody,
   exactQuotientBody,
   fullFoldGapCutoffBody (offset+14) (offset+10),
   log2Body,
   fullFoldHostArenaBody (offset+16),
   primeEqualityCopyOutBody (offset+18) (offset+17),
   copyBody,
   primeEqualityAutoBody (offset+19) (offset+20),
   blockBitsBody,
   primeEqualityHostBody (offset+21) (offset+23),
   primeEqualityInitBody (offset+22),
   fillBody,
   primeEqualityLoopBody (offset+24),
   primeInitializedStageBody (offset+26) (offset+25),
   primeEqualityStageBody (offset+32) (offset+47),
   foldedStageInitFromGuardBody (offset+27) (offset+28),
   dyadicCeilBody,
   foldedStageInitBody (offset+29) (offset+30) (offset+31),
   sieveBody,
   poolFilterBody,
   fillBody,
   primeStageBody (offset+34) (offset+33),
   primeFinishBody pOracle (offset+43),
   primeGreedyLoopBody (offset+35),
   primeGreedyRoundBody (offset+36) (offset+39),
   primeTrialScanBody (offset+37),
   primeTrialRowBody pOracle (offset+38),
   aggrBody,
   primeChooseBody (offset+40) (offset+41),
   argminBody,
   primeSelectBody (offset+42),
   primeEraseBody,
   finalTrialCertBody (offset+44) (offset+46),
   trialMinScanBody pOracle (offset+45),
   trialMinUpdateBody,
   trialClassifyBody,
   equalityUpdateBody (offset+48) (offset+49),
   equalityMarkAllBody (offset+50),
   equalityPruneAllBody (offset+51),
   equalityMarkBlockBody,
   equalityPruneBlockBody]

/-- Check procedure linkage and execution from the standard task ABI. -/
theorem fullFoldNativeEntry_linked {P₀ R : Program} {lim : Limits}
    {threshold inflation V exponent initGuard pOracle d s cutoff
      time blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hsEq : s = fullFoldWitnessBlock x.n)
    (hGuardEq : initGuard = scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds)
    (hExpEq : exponent = Nat.clog 2 initGuard)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hParamBounds : let target := x.n^4460277595135337
      frame+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+14 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+15))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ (fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R)) P₀.length d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (fullFoldNativeSetupTime x.n (3*x.U) s floor initGuard exponent+
        fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time)
      (Light.Sec3.aeTask.Post x μ frame) := by
  let arenaTime := fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time+250
  let target := x.n+(s-1)+3*x.U
  let bits := Nat.size target
  let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
    (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
    arenaTime+100
  let paramsTime := fullFoldBlockWidthTime x.n 4460277595135337 100000000000000000+
    scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime initGuard+100
  have hcharge : fullFoldNativeSetupTime x.n (3*x.U) s floor initGuard exponent+
      fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time =
      paramsTime+(blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)+70 := by
    unfold fullFoldNativeSetupTime
    dsimp only [arenaTime,target,bits,launchTime,paramsTime]
    ring
  rw [hcharge]
  refine fullFoldNativeEntry_of_oracle (R := fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R)
    (pPrepared := P₀.length+1)
    (pParams := P₀.length+2)
    (pWidth := P₀.length+3)
    (pGuard := P₀.length+4)
    (pPower := P₀.length+5)
    (pRoot := P₀.length+6)
    (pCapped := P₀.length+7)
    (pTable := P₀.length+8)
    (pLaunch := P₀.length+9)
    (pDiv := P₀.length+10)
    (pMod := P₀.length+11)
    (pQuot := P₀.length+12)
    (pCutoff := P₀.length+13)
    (pLog := P₀.length+14)
    (pArena := P₀.length+15)
    (pArenaHost := P₀.length+16)
    (pCopy := P₀.length+17)
    (pAuto := P₀.length+18)
    (pBits := P₀.length+19)
    (pHost := P₀.length+20)
    (pStateInit := P₀.length+21)
    (pStateFill := P₀.length+22)
    (pOuterLoop := P₀.length+23)
    (pOuterStage := P₀.length+24)
    (pInitialized := P₀.length+25)
    (pInit := P₀.length+26)
    (pCeil := P₀.length+27)
    (pSieveInit := P₀.length+28)
    (pSieve := P₀.length+29)
    (pFilter := P₀.length+30)
    (pFill := P₀.length+31)
    (pStage := P₀.length+32)
    (pFinish := P₀.length+33)
    (pLoop := P₀.length+34)
    (pRound := P₀.length+35)
    (pTrialScan := P₀.length+36)
    (pRow := P₀.length+37)
    (pAggr := P₀.length+38)
    (pChoose := P₀.length+39)
    (pArgmin := P₀.length+40)
    (pSelect := P₀.length+41)
    (pErase := P₀.length+42)
    (pCert := P₀.length+43)
    (pScan := P₀.length+44)
    (pMin := P₀.length+45)
    (pClassify := P₀.length+46)
    (pUpdate := P₀.length+47)
    (pMark := P₀.length+48)
    (pPrune := P₀.length+49)
    (pMarkBlock := P₀.length+50)
    (pPruneBlock := P₀.length+51)
    x hBlocks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsEq hGuardEq hExpEq hConst hThreshold hInflation hParamBounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hCutEq hRoundEq hFloorPow hScalar hThree hBounds hQuotBounds hSpace ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hxFrame hMax hSize ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfloorEq hsize hlive hQword ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hQeq hprimeWord hscoreWord haggrWord (fun q hq => fullFoldRoundTime_mono hq _ _ _) ?_ ?_ ?_ ?_ horacle hdepth hs hsN hneedRound hneedWin hneedTrial htime hwords htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough ?_ ?_ ?_ ?_ ?_ hblocks
  all_goals
    rw [List.getElem?_append_right (by omega)]
    simp [fullFoldHostProcedures]

/-- Link the oracle using shared host word, space, and depth budgets. -/
theorem fullFoldNativeEntry_budgeted {P₀ R : Program} {lim : Limits}
    {threshold inflation pOracle d time frame M scale cap arenaBound : ℕ} {μ : ℕ → ℤ}
    {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) (hn : 1 ≤ x.n) (hScale : x.n ≤ scale) (hx : x.Pre μ frame)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word)
    (hCountWord : ((6*scale^3 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+3+2*M+3 ≤ lim.space)
    (hAddresses : (lim.space : ℤ) ≤ lim.word) (hDepth : d+15 ≤ lim.depth) :
    let s := fullFoldWitnessBlock x.n
    let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
    let exponent := Nat.clog 2 guard
    let floor : ℕ := 2^exponent
    let blocks := (x.n+s-1)/s
    let Q := (foldedPrimePoolList floor).length
    let cutoff := Nat.log floor (3*x.U)
    let rounds := fullFoldWitnessGreedyRounds
    let rate : ℝ := 1/(rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds : ℝ)
    (2 ≤ guard ∧ 1 ≤ M ∧
      ∀ v ∈ [x.n^4460277595135337,4*s,3*x.U,x.n+(s-1)+3*x.U,floor,
        4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds],
        v ≤ M) →
    (floor ≤ scale ∧ 5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ arenaBound) →
    (2*floor)^fullFoldWitnessPrimeRounds ≤ cap →
    (cap : ℤ) ≤ lim.word →
    (rounds < Q ∧ 3*x.U < floor^(cutoff+1) ∧ 0 ≤ rate ∧ rate ≤ 1/2 ∧
      4*(s : ℝ)*rate^(rounds+1) ≤ 1 ∧ (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ) ∧ cutoff ≤ Q-rounds) →
    frame+arenaBound ≤ lim.space →
    (∀ m ≤ cap, (need [x.n,x.U,s,m]).Ok lim (frame+arenaBound) (d+15)) →
    (∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time) →
    Meets lim (P₀ ++ (fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R))
      P₀.length d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (fullFoldNativeSetupTime x.n (3*x.U) s floor guard exponent+
        fullFoldFlagTime (x.n*x.n) blocks floor Q rounds guard time)
      (Light.Sec3.aeTask.Post x μ frame) := by
  intro s guard exponent floor blocks Q cutoff rounds rate
    ⟨hg,hM,hMagnitude⟩ ⟨hFn,hArena⟩ hCap hCapWord
    ⟨hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ hArenaSpace hNeed hTime
  obtain ⟨_,_,hs,hsN⟩ := fullFoldWitnessBlock_bounds (by omega : 1 ≤ x.n)
  have hf : 1 ≤ floor := Nat.succ_le_of_lt (by dsimp only [floor]; positivity)
  have hgf : guard ≤ floor := Nat.le_pow_clog (by decide) guard
  obtain ⟨htSpace,htWord,huPower,huSize,h4Space,h4Word,hFree,hPower,
    hModS,hModE,hRank,hLog,hSWord,hEWord,hGapWord,hFloorWord⟩ :=
    fullFoldNativeSetupResources (frame := frame) (n := x.n) (u := 3*x.U) (s := s)
      hs hg hM (fun v hv => hMagnitude v (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
        exact hv.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))
      hWord hSpace hAddresses
  have hCounter := fullFoldNativeCounterWords_le hn hScale hf hFn hgf hCut
  have hCW (v : ℕ) (hv : v ≤ 6*scale^3) : (v : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hv).trans hCountWord
  have hMW (v : ℕ) (hv : v ≤ M) : (v : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hv).trans ((show (M : ℤ) ≤ 16*((M : ℤ)+1)^2 by
      have h : (0 : ℤ) ≤ M := Int.natCast_nonneg M
      nlinarith only [h,sq_nonneg (M : ℤ)]).trans hWord)
  have hRounds : rounds+1 = fullFoldWitnessPrimeRounds := by decide
  have hNeedAll (m : ℕ) (hm : m ≤ (2*floor)^(rounds+1)) (depth : ℕ) (hd : depth ≤ d+15) :
      (need [x.n,x.U,s,m]).Ok lim
        (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) depth := by
    rw [hRounds] at hm
    exact (hNeed m (hm.trans hCap)).mono le_rfl
      (Nat.add_le_add_right (by omega) _) (Nat.add_le_add_right hd _)
  have hRoundCap : (2*floor)^rounds ≤ (2*floor)^(rounds+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hScalar : ∀ i ∈ [x.n,3*x.U,s,guard,floor,rounds], (i : ℤ) ≤ lim.word := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hCW _ (hCounter _ (by simp))
    · exact hMW _ (hMagnitude _ (by simp))
    · exact hCW _ (hCounter _ (by simp [s]))
    · exact hCW _ (hCounter _ (by simp [guard]))
    · exact hCW _ (hCounter _ (by simp [floor]))
    · exact (by decide : (999999999999 : ℤ) ≤ 100000000000000000).trans hConst
  have hTrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word := by
    rw [hRounds]
    exact (Int.ofNat_le.mpr hCap).trans hCapWord
  exact fullFoldNativeEntry_linked (V := x.n+(s-1)+3*x.U) (rounds := rounds) (rate := rate)
    x rfl rfl rfl rfl hConst hThreshold hInflation
    ⟨htSpace,htWord,huPower,huSize,h4Space,h4Word,hMW _ (hMagnitude _ (by simp))⟩
    rfl rfl rfl hScalar (by omega) ⟨hFree,hPower⟩
    ⟨hModS,hModE,hRank,hLog,hSWord,hEWord,hGapWord,hFloorWord⟩
    (by omega) hx (by exact_mod_cast hCW _ (hCounter _ (by simp [blocks,s])))
    (hCW _ (hCounter _ (by simp [blocks,s]))) rfl
    (hCW _ (hCounter _ (by simp [floor]))) hLive
    (hCW _ (hCounter _ (by simp [Q,floor]))) rfl
    (hCW _ (hCounter _ (by simp [floor])))
    (hCW _ (hCounter _ (by simp [blocks,s,Q,floor])))
    (hCW _ (hCounter _ (by simp [blocks,s]))) horacle (by omega) hs hsN
    (fun m hm => hNeedAll m (hm.trans hRoundCap) _ le_rfl)
    (fun m hm => hNeedAll m hm _ (by omega))
    (fun m hm => hNeedAll m hm _ (by omega))
    hTime hAddresses (by omega)
    (hCW _ (hCounter _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
    hCut hGap hTrialWord hRate hHalf hRatio hEnough
    (hCW _ (hCounter _ (by simp [blocks,s])))

/-- Conditional end-to-end native host at the certified exponent. The
supplied oracle is responsible for the modular count, its polynomial
resource requirement, and the uniform charge on scheduled moduli. -/
theorem fullFoldNativeHost_certified (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ threshold inflation : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (x : Light.Sec3.AEInst), x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree →
        ∀ (P₀ R : Program) (lim : Limits) (pOracle d time frame : ℕ) (μ : ℕ → ℤ)
          (To : List ℕ → ℕ) (need : List ℕ → Need),
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
        let exponent := Nat.clog 2 guard
        let floor : ℕ := 2^exponent
        let blocks := (n+s-1)/s
        let Q := (foldedPrimePoolList floor).length
        let rounds := fullFoldWitnessGreedyRounds
        let M := n^(max 4460277595135337 (degree+3))
        let charge := fullFoldNativeSetupTime n (3*x.U) s floor guard exponent+
          fullFoldFlagTime (n*n) blocks floor Q rounds guard time
        x.Pre μ frame →
        SolvesN oracleTask P₀ pOracle To need →
        (100000000000000000 : ℤ) ≤ lim.word →
        (threshold : ℤ) ≤ lim.word → (inflation : ℤ) ≤ lim.word →
        (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word →
        ((6*n^3 : ℕ) : ℤ) ≤ lim.word →
        frame+3+2*M+3 ≤ lim.space → frame+13*n^3 ≤ lim.space →
        (lim.space : ℤ) ≤ lim.word → d+15 ≤ lim.depth →
        (∀ m ≤ n, (need [n,x.U,s,m]).Ok lim (frame+13*n^3) (d+15)) →
        (∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [n,x.U,s,m] ≤ time) →
        (time : ℝ) ≤ C*(n : ℝ)^(29913519478954/10^13 -
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) : ℝ) →
        Meets lim (P₀ ++ (fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R))
          P₀.length d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ charge
          (Light.Sec3.aeTask.Post x μ frame) ∧
        (charge : ℝ) ≤ K*(n : ℝ)^(29913519478954/10^13-1/(4*10^12) : ℝ) := by
  obtain ⟨threshold,inflation,hT,_,hSchedule⟩ := fullFoldWitnessNativeSchedule_exists
  obtain ⟨K,hK,hCharge⟩ := fullFoldNativeCharge_certified_le threshold inflation degree hT C hC
  refine ⟨threshold,inflation,K,hK,?_⟩
  filter_upwards [hCharge,fullFoldNativeSetupScheduledMagnitude threshold inflation degree hT,
    fullFoldNativeArena_le threshold inflation degree hT,
    fullFoldNativeTrialCap_le threshold inflation degree hT,eventually_ge_atTop (2 : ℕ)]
    with n hCharge hMagnitude hArena hCap hn
  intro x hxN hU hu P₀ R lim pOracle d time frame μ To need s guard exponent floor
    blocks Q rounds M charge hx hOracle hConst hThreshold hInflation hWord hCountWord
    hSpace hArenaSpace hAddresses hDepth hNeed hTime hTimeBound
  subst n
  have hS := hSchedule x.n (3*x.U) (by omega) (by omega)
  obtain ⟨hFloor,hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ := hS
  change 2 ≤ floor at hFloor
  obtain ⟨_,hGuard,hM,hMag⟩ := hMagnitude (3*x.U) hu
  have hQ : Q ≤ floor := foldedPrimePoolList_length_le (by omega)
  refine ⟨?_, hCharge (3*x.U) hu exponent Q hQ time hTimeBound⟩
  have hCapWord : (x.n : ℤ) ≤ lim.word := by
    have h : x.n ≤ 6*x.n^3 := by
      have h' := Nat.pow_le_pow_right (by omega : 1 ≤ x.n) (by decide : 1 ≤ 3)
      rw [pow_one] at h'
      omega
    exact (Int.ofNat_le.mpr h).trans hCountWord
  refine fullFoldNativeEntry_budgeted x (by omega) le_rfl hx hOracle hConst hThreshold hInflation
    hWord hCountWord hSpace hAddresses hDepth ⟨hGuard,hM,?_⟩
    (hArena (3*x.U) hu) (hCap (3*x.U) hu) hCapWord
    ⟨hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ hArenaSpace hNeed hTime
  intro v hv
  apply hMag v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
  exact hv.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inr))))

end APSPResearch

end

/-! ### merged from `FullFoldHostNeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- A common magnitude bound valid for all input weights, including
weights outside the polynomial windows used in the runtime estimate. -/
def fullFoldHostMagnitude (threshold inflation n U : ℕ) : ℕ :=
  1+n^4460277595135337+4*n+(2*n+3*U)+
    2*(threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n)

theorem fullFoldHostMagnitude_bounds (threshold inflation n U : ℕ)
    (hn : 1 ≤ n) (hT : 2 ≤ threshold) :
    let s := fullFoldWitnessBlock n
    let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
    let floor : ℕ := 2^Nat.clog 2 guard
    let M := fullFoldHostMagnitude threshold inflation n U
    2 ≤ guard ∧ 1 ≤ M ∧
      ∀ v ∈ [n^4460277595135337,4*s,3*U,n+(s-1)+3*U,floor,
        4*scheduleGapBits inflation (3*U)*rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds],
        v ≤ M := by
  intro s guard floor M
  have hs := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hsn := (fullFoldWitnessBlock_bounds hn).2.2.2
  let g := scheduleGapBits inflation (3*U)
  let r := rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds
  let B := threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n
  have hG : g ≤ inflation*(3*U) := Nat.mul_le_mul_left _
    (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hr : r ≤ 4*s :=
    (rationalPowerBlockSize_bounds (4*s) 1 fullFoldWitnessPrimeRounds
      (by omega) (by decide) (by decide)).2
  have hp : 4*g*r ≤ 16*(inflation*(3*U))*n := by
    calc
      _ ≤ 4*(inflation*(3*U))*(4*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hG) (hr.trans (Nat.mul_le_mul_left _ hsn))
      _ = _ := by ring
  have hguard : guard ≤ B := by
    change max threshold (max (8*g) (4*g*r)) ≤ B
    have h8 := Nat.mul_le_mul_left 8 hG
    dsimp only [B]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hFloor : floor ≤ 2*B := by
    have h := (foldedPrimePoolStart_bounds threshold g s fullFoldWitnessPrimeRounds hT
      (by omega) (by decide)).2.2
    exact h.le.trans (Nat.mul_le_mul_left 2 hguard)
  have hMin : threshold ≤ guard := le_max_left ..
  refine ⟨hT.trans hMin, by dsimp [M,fullFoldHostMagnitude]; omega,?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have h4 := Nat.mul_le_mul_left 4 hsn
  dsimp only [g,r] at hp
  change v ≤ 1+n^4460277595135337+4*n+(2*n+3*U)+2*B
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Polynomial need for the fixed host and any oracle with a declared
polynomial envelope. The prime cap here is valid on all inputs. -/
private def fullFoldHostNeedOf (M : ℕ → ℕ → ℕ)
    (rounds threshold inflation strength power n U : ℕ) : Need :=
  let M := M n U
  let cap := (2*M)^rounds
  let oracle := polyBound strength power [n,U,n,cap]
  ⟨100000000000000000+threshold+inflation+16*(M+1)^2+6*M^3+cap+oracle,
    6+2*M+5*n^3+n*n+6*M+M*(n*n)+13*n^3+oracle,15+oracle⟩

def fullFoldHostNeed (threshold inflation strength power : ℕ) : ℕ → ℕ → Need :=
  fullFoldHostNeedOf (fullFoldHostMagnitude threshold inflation)
    fullFoldWitnessPrimeRounds threshold inflation strength power

private theorem fullFoldHostNeedOf_poly {M : ℕ → ℕ → ℕ} (hM : PolyBounded M)
    (rounds threshold inflation strength power : ℕ) :
    PolyNeed (fullFoldHostNeedOf M rounds threshold inflation strength power) := by
  have const (k : ℕ) : PolyBounded (fun _ _ => k) :=
    (Scale.SoftO.const k).mono (fun i => i.elim0)
  have mul {A B : ℕ → ℕ → ℕ} (ha : PolyBounded A) (hb : PolyBounded B) :
      PolyBounded (fun n U => A n U * B n U) :=
    (ha.mul hb).mono (fun i => i.elim0)
  have pow {A : ℕ → ℕ → ℕ} (ha : PolyBounded A) (e : ℕ) :
      PolyBounded (fun n U => A n U ^ e) :=
    (ha.pow e).mono (fun i => i.elim0)
  have add {A B : ℕ → ℕ → ℕ} (ha : PolyBounded A) (hb : PolyBounded B) :
      PolyBounded (fun n U => A n U + B n U) := ha.add_le hb
  have hn := PolyBounded.fst
  have hU := PolyBounded.snd
  have hCap := pow (mul (const 2) hM) rounds
  have hOracle : PolyBounded (fun n U => polyBound strength power
      [n,U,n,(2*M n U)^rounds]) := by
    simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact mul (const (2^strength)) (pow (mul (add hn (const 1)) (mul (add hU (const 1))
      (mul (add hn (const 1)) (add hCap (const 1))))) power)
  have hn3 := pow hn 3
  have hn2 := mul hn hn
  exact PolyBounded.polyNeed
    (add (add (add (add (add (add (const 100000000000000000) (const threshold)) (const inflation))
      (mul (const 16) (pow (add hM (const 1)) 2))) (mul (const 6) (pow hM 3))) hCap) hOracle)
    (add (add (add (add (add (add (add (const 6) (mul (const 2) hM)) (mul (const 5) hn3))
      hn2) (mul (const 6) hM)) (mul hM hn2)) (mul (const 13) hn3)) hOracle)
    (add (const 15) hOracle)

private theorem fullFoldHostMagnitude_poly (threshold inflation : ℕ) :
    PolyBounded (fullFoldHostMagnitude threshold inflation) := by
  have h (e : ℕ) : PolyBounded (fun n U =>
      1+n^e+4*n+(2*n+3*U)+2*(threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n)) := by
    growth_poly []
  exact h 4460277595135337

theorem fullFoldHostNeed_poly (threshold inflation strength power : ℕ) :
    PolyNeed (fullFoldHostNeed threshold inflation strength power) :=
  fullFoldHostNeedOf_poly (fullFoldHostMagnitude_poly threshold inflation)
    fullFoldWitnessPrimeRounds threshold inflation strength power

private noncomputable def fullFoldOracleTimeOf (To : List ℕ → ℕ)
    (n U s floor rounds : ℕ) : ℕ := by
  classical
  exact ((Finset.range ((2*floor)^rounds+1)).filter
    (FullFoldScheduledModulus floor rounds)).sup
    (fun m => To [n,U,s,m])

private theorem fullFoldOracleTimeOf_le (To : List ℕ → ℕ) {n U s floor rounds m : ℕ}
    (hf : 0 < floor) (hm : FullFoldScheduledModulus floor rounds m) :
    To [n,U,s,m] ≤ fullFoldOracleTimeOf To n U s floor rounds := by
  classical
  exact Finset.le_sup (s := (Finset.range ((2*floor)^rounds+1)).filter
    (FullFoldScheduledModulus floor rounds)) (f := fun m => To [n,U,s,m])
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.bounds hf).2),hm⟩)

noncomputable def fullFoldHostOracleTime (To : List ℕ → ℕ) (n U s floor : ℕ) : ℕ :=
  fullFoldOracleTimeOf To n U s floor fullFoldWitnessPrimeRounds

theorem fullFoldHostOracleTime_upper (To : List ℕ → ℕ) {n U s floor : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (htime : ∀ m, FullFoldScheduledModulus floor fullFoldWitnessPrimeRounds m →
      (To [n,U,s,m] : ℝ) ≤ B) :
    (fullFoldHostOracleTime To n U s floor : ℝ) ≤ B := by
  classical
  apply (Nat.le_floor_iff hB).mp
  unfold fullFoldHostOracleTime fullFoldOracleTimeOf
  apply Finset.sup_le
  intro m hm
  exact Nat.le_floor (htime m (Finset.mem_filter.mp hm).2)

noncomputable def fullFoldHostFuel (threshold inflation : ℕ) (To : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  let s := fullFoldWitnessBlock n
  let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
  let exponent := Nat.clog 2 guard
  let floor : ℕ := 2^exponent
  let blocks := (n+s-1)/s
  let Q := (foldedPrimePoolList floor).length
  fullFoldNativeSetupTime n (3*U) s floor guard exponent+
    fullFoldFlagTime (n*n) blocks floor Q fullFoldWitnessGreedyRounds guard
      (fullFoldHostOracleTime To n U s floor)

private theorem fullFoldOracleNeed_ok {lim : Limits} {need : List ℕ → Need}
    {strength power n U s cap m fr d : ℕ}
    (hPoly : ∀ ps : List ℕ, (need ps).word ≤ polyBound strength power ps ∧
      (need ps).cells ≤ polyBound strength power ps ∧
      (need ps).depth ≤ polyBound strength power ps)
    (hs : s ≤ n) (hm : m ≤ cap)
    (hw : (polyBound strength power [n,U,n,cap] : ℤ) ≤ lim.word)
    (hc : fr+polyBound strength power [n,U,n,cap] ≤ lim.space)
    (hAddresses : (lim.space : ℤ) ≤ lim.word)
    (hd : d+polyBound strength power [n,U,n,cap] ≤ lim.depth) :
    (need [n,U,s,m]).Ok lim fr d := by
  have hB : polyBound strength power [n,U,s,m] ≤ polyBound strength power [n,U,n,cap] := by
    simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    gcongr
  obtain ⟨ha,hb,hc'⟩ := hPoly [n,U,s,m]
  exact ⟨(Int.ofNat_le.mpr (ha.trans hB)).trans hw,
    (Nat.add_le_add_left (hb.trans hB) fr).trans hc,
    hAddresses,(Nat.add_le_add_left (hc'.trans hB) d).trans hd⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Conditional correctness of the fixed linked all-edges solver for every
valid input, including the large-weight inputs outside the fast regime. -/
theorem fullFoldHost_solves {P : Program} {pOracle : ℕ} {To : List ℕ → ℕ}
    {need : List ℕ → Need} (hOracle : SolvesN oracleTask P pOracle To need)
    (hPoly : PolyNeedN need) :
    ∃ threshold inflation : ℕ, 2 ≤ threshold ∧ 1 ≤ inflation ∧
      ∃ strength power : ℕ,
        Solves Light.Sec3.aeTask (P ++ fullFoldHostProcedures P.length pOracle threshold inflation)
          P.length (fullFoldHostFuel threshold inflation To)
          (fullFoldHostNeed threshold inflation strength power) := by
  obtain ⟨threshold,inflation,hT,hI,hSchedule⟩ := fullFoldWitnessNativeSchedule_exists
  obtain ⟨strength,power,hPoly⟩ := hPoly
  refine ⟨threshold,inflation,hT,hI,strength,power,
    fullFoldHostEntryBody (P.length+2) (P.length+1) threshold inflation,?_,?_⟩
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  intro R lim d x μ frame hx hok
  let s := fullFoldWitnessBlock x.n
  let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
  let exponent := Nat.clog 2 guard
  let floor : ℕ := 2^exponent
  let blocks := (x.n+s-1)/s
  let M := fullFoldHostMagnitude threshold inflation x.n x.U
  let cap := (2*M)^fullFoldWitnessPrimeRounds
  let arena := 5*x.n^3+x.n*x.n+6*M+M*(x.n*x.n)
  let B := polyBound strength power [x.n,x.U,x.n,cap]
  let W := 100000000000000000+threshold+inflation+16*(M+1)^2+6*M^3+cap+B
  let X := 6+2*M+arena+13*x.n^3+B
  have hn := hx.toPre.n_pos
  have hU := hx.toPre.U_pos
  have hsN : s ≤ x.n := (fullFoldWitnessBlock_bounds hn).2.2.2
  obtain ⟨hg,hM,hMagnitude⟩ := fullFoldHostMagnitude_bounds threshold inflation x.n x.U hn hT
  have hNM : x.n ≤ M := by dsimp [M,fullFoldHostMagnitude]; omega
  have hfM : floor ≤ M := hMagnitude _ (by
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hArena : 5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ arena := by
    have hb : blocks*(x.n*x.n) ≤ x.n^3 := fullFoldWitnessArena_le hn
    have hm := Nat.mul_le_mul_right (x.n*x.n) hfM
    dsimp only [arena]
    omega
  have hCap : (2*floor)^fullFoldWitnessPrimeRounds ≤ cap :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hfM) _
  have hW : (W : ℤ) ≤ lim.word := hok.word
  have hX : frame+X ≤ lim.space := by
    have h := hok.cells
    change frame+(6+2*M+5*x.n^3+x.n*x.n+6*M+M*(x.n*x.n)+13*x.n^3+B) ≤ lim.space at h
    dsimp only [X,arena]
    omega
  have hD : d+(15+B) ≤ lim.depth := hok.depth
  have hw (w : ℕ) (hw : w ≤ W) : (w : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hw).trans hW
  have hNeed (m : ℕ) (hm : m ≤ cap) :
      (need [x.n,x.U,s,m]).Ok lim (frame+arena) (d+15) := by
    have hbW : (B : ℤ) ≤ lim.word := hw B (by dsimp only [W]; omega)
    have hbX : frame+arena+B ≤ lim.space := by dsimp only [X] at hX; omega
    have hbD : d+15+B ≤ lim.depth := by omega
    exact fullFoldOracleNeed_ok hPoly hsN hm hbW hbX hok.space hbD
  have hTime (m : ℕ) (hm : FullFoldScheduledModulus floor (fullFoldWitnessGreedyRounds+1) m) :
      To [x.n,x.U,s,m] ≤ fullFoldHostOracleTime To x.n x.U s floor := by
    have hR : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
    rw [hR] at hm
    have hf : 0 < floor := by dsimp only [floor]; positivity
    exact fullFoldOracleTimeOf_le To hf hm
  have ⟨_,hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ :=
    hSchedule x.n (3*x.U) hn (by omega)
  have hConst : (100000000000000000 : ℤ) ≤ lim.word := by
    exact_mod_cast hw 100000000000000000 (by dsimp only [W]; omega)
  have hRootWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word := by
    exact_mod_cast hw (16*(M+1)^2) (by dsimp only [W]; omega)
  have hRun := fullFoldNativeEntry_budgeted (P₀ := P) (R := R) (scale := M)
    (threshold := threshold) (inflation := inflation) (M := M) (cap := cap) (arenaBound := arena)
    (pOracle := pOracle) (d := d) (time := fullFoldHostOracleTime To x.n x.U s floor)
    x hn hNM hx hOracle hConst
    (hw _ (by dsimp only [W]; omega)) (hw _ (by dsimp only [W]; omega))
    hRootWord
    (hw _ (by dsimp only [W]; omega))
    (by dsimp only [X] at hX; omega) hok.space (by omega)
    ⟨hg,hM,hMagnitude⟩ ⟨hfM,hArena⟩ hCap (hw _ (by dsimp only [W]; omega))
    ⟨hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩
    (by dsimp only [X] at hX; omega) hNeed hTime
  obtain ⟨body,hBody,hEnds⟩ := hRun
  have hEntry : (P ++ (fullFoldHostProcedures P.length pOracle threshold inflation ++ R))[P.length]? =
      some (fullFoldHostEntryBody (P.length+2) (P.length+1) threshold inflation) := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [hEntry] at hBody
  cases Option.some.inj hBody
  rw [List.append_assoc]
  change Ends lim _ d _ _ (fullFoldHostFuel threshold inflation To x.n x.U) _
  exact hEnds

end APSPResearch

end

/-! ### merged from `OracleWalshRedistributionLCM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The binomial denominators divide a common least common multiple. -/
theorem walshRedistribution_choose_dvd_lcm {a d H : ℕ} (ha : a ≤ d) (hd : d ≤ H) :
    d.choose a ∣ Nat.lcmUpto H := by
  apply (Chebyshev.choose_dvd_lcmUpto ha).trans
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro j hj
  exact Finset.dvd_lcm (show j ∈ Finset.Icc 1 H by
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1,hj.2.trans hd⟩)

theorem walshRedistribution_lcmWeight_exact {a d H : ℕ} (ha : a ≤ d) (hd : d ≤ H) :
    Nat.lcmUpto H / d.choose a * d.choose a = Nat.lcmUpto H :=
  Nat.div_mul_cancel (walshRedistribution_choose_dvd_lcm ha hd)

/-- The common multiple uses a linear number of bits. -/
theorem walshRedistribution_lcm_le (H : ℕ) : Nat.lcmUpto H ≤ 2^(10*H) := by
  have hlog := Chebyshev.psi_le_const_mul_self (x := (H : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hcoeff : Real.log 4 + 4 ≤ 10*Real.log 2 := by rw [hfour]; linarith
  have h : Real.log (Nat.lcmUpto H : ℝ) ≤ Real.log ((2 : ℝ)^(10*H)) := by
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ (Real.log 4+4)*(H : ℝ) := hlog
      _ ≤ (10*Real.log 2)*(H : ℝ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  exact_mod_cast (Real.log_le_log_iff
    (by exact_mod_cast Nat.lcmUpto_pos H) (by positivity)).mp h

/-- The common multiple fits a polynomial magnitude bound at the
canonical private-site ceiling. -/
theorem walshRedistribution_lcm_poly_le {n H : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) : Nat.lcmUpto H ≤ (2*n)^60 := by
  have he : 10*H ≤ (Nat.log 2 n+1)*60 := by omega
  have hbase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  calc
    _ ≤ 2^(10*H) := walshRedistribution_lcm_le H
    _ ≤ 2^((Nat.log 2 n+1)*60) := Nat.pow_le_pow_right (by decide) he
    _ = (2^(Nat.log 2 n+1))^60 := pow_mul _ _ _
    _ ≤ (2*n)^60 := Nat.pow_le_pow_left hbase _

@[simp] theorem walshRedistribution_lcm_zero : Nat.lcmUpto 0 = 1 := by
  simp [Nat.lcmUpto]

/-- The executable loop extends the common multiple by one integer. -/
theorem walshRedistribution_lcm_succ (H : ℕ) :
    Nat.lcmUpto (H+1) = Nat.lcm (H+1) (Nat.lcmUpto H) := by
  have h : Finset.Icc 1 (H+1) = insert (H+1) (Finset.Icc 1 H) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold Nat.lcmUpto
  rw [h,Finset.lcm_insert]
  rfl

/-- The exact quotient routine can use this product and positive GCD
to implement one LCM update. -/
theorem walshRedistribution_lcmStep_exact (j : ℕ) :
    0 < Nat.gcd (Nat.lcmUpto j) (j+1) ∧
      Nat.lcmUpto j*(j+1) =
        Nat.gcd (Nat.lcmUpto j) (j+1) * Nat.lcmUpto (j+1) := by
  refine ⟨Nat.gcd_pos_of_pos_right _ (by omega),?_⟩
  rw [walshRedistribution_lcm_succ, Nat.lcm_comm]
  exact (Nat.gcd_mul_lcm _ _).symm

open Classical in
/-- The intermediate descendants recover the high total at the LCM scale. -/
theorem alignedLabeledRedistribution_lcmSum {I : Type*} [Fintype I] [DecidableEq I]
    (a t : ℕ) (hat : a ≤ t) (value : (I → Option (Bool × Bool)) → ℤ) :
    (∑ b : I → Option (Bool × Bool),
      ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card),
        if (ordinaryLeafSites b).card = a ∧ AlignedDescends b u then
          (( Nat.lcmUpto (Fintype.card I) / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u
        else 0) =
      (Nat.lcmUpto (Fintype.card I) : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := alignedIntermediateDescendant_card u a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [hcard]
  have hweight := walshRedistribution_lcmWeight_exact (hat.trans (Finset.mem_filter.mp hu).2)
    (Finset.card_le_univ (ordinaryLeafSites u))
  have hcast : ((ordinaryLeafSites u).card.choose a : ℤ) *
      ((Nat.lcmUpto (Fintype.card I) / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) =
        (Nat.lcmUpto (Fintype.card I) : ℤ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans hweight
  rw [← mul_assoc, hcast]

/-- The quotient probes and the scaled signed low and high values share
a polynomial magnitude envelope. -/
theorem walshRedistribution_lcmEnvelope_le {n H m k s : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hmk : m+k ≤ 6*(Nat.log 2 n+1))
    (hs : s ≤ n) :
    Nat.lcmUpto H * 2^(max (12*(m+k)) (2*(m+k)+Nat.size s)) ≤ (2*n)^132 := by
  let L := Nat.log 2 n+1
  have hsize : Nat.size s ≤ L :=
    (Nat.size_le_size hs).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have he : max (12*(m+k)) (2*(m+k)+Nat.size s) ≤ L*72 := by
    apply max_le <;> omega
  have hbase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hpow : 2^(max (12*(m+k)) (2*(m+k)+Nat.size s)) ≤ (2*n)^72 := calc
    _ ≤ 2^(L*72) := Nat.pow_le_pow_right (by decide) he
    _ = (2^L)^72 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hbase _
  calc
    _ ≤ (2*n)^60*(2*n)^72 := Nat.mul_le_mul (walshRedistribution_lcm_poly_le hn hH) hpow
    _ = _ := (pow_add (2*n) 60 72).symm

/-- One Euclidean loop step; a finished pair stutters. The second
component is the measure for the finite executable loop. -/
def walshGcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2,p.1%p.2)

theorem walshGcdStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (walshGcdStep p).1 (walshGcdStep p).2 = Nat.gcd p.1 p.2 := by
  unfold walshGcdStep
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm p.2 (p.1%p.2), ← Nat.gcd_rec]
    exact Nat.gcd_comm _ _

open Light Light.Filter2

/-- Update the two Euclidean operands in place. The existing verified
remainder routine uses only scratch above the supplied free pointer. -/
def walshGcdStepBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 1,v 2] 3 ;;
  .set 0 (v 1) ;;
  .set 1 (v 3)

theorem walshGcdStep_ends
    {lim : Limits} {P : Program} {d pMod a b fr V : ℕ} {σ : State}
    (hm : P[pMod]? = some emodBody) (hdepth : d < lim.depth)
    (hmod : Emod.Pre lim b V fr) (ha : a ≤ V)
    (hA : σ.loc 0 = (a : ℤ)) (hB : σ.loc 1 = (b : ℤ)) (hFr : σ.loc 2 = (fr : ℤ)) :
    Ends lim P d (walshGcdStepBody pMod) σ (emodTime a b+40)
      (fun out => out.loc 0 = (b : ℤ) ∧ out.loc 1 = ((a%b : ℕ) : ℤ) ∧
        out.loc 2 = (fr : ℤ) ∧ Kept σ.mem out.mem fr) := by
  have habs : |(a : ℤ)| ≤ (V : ℤ) := by simpa using (show (a : ℤ) ≤ V by exact_mod_cast ha)
  obtain ⟨body,hCode,out,t,hExec,hTime,hRet,hKeep⟩ :=
    emod_meets (μ := σ.mem) (d := d+1) hm hmod habs
  rw [hm,Option.some.injEq] at hCode
  subst body
  have hRet' : out.loc 0 = ((a%b : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hRet
  unfold walshGcdStepBody
  refine Ends.seq (emodTime a b+5) 4 ?_ (by omega)
  refine Ends.call (emodTime a b) ?_ hm hdepth ?_ (by simp [Expr.cost, Nat.add_comm])
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp only [List.map_cons,List.map_nil,Expr.val,hA,hB,hFr]
    refine ⟨out,t,hExec,by simpa using hTime,?_⟩
    refine Ends.seq 2 2 ?_ (by decide)
    refine Ends.set trivial (by decide) ?_
    refine Ends.set trivial (by decide) ?_
    simp [Expr.val,Function.update_of_ne,hB,hFr,hRet',hKeep]

def walshGcdBody (pMod : ℕ) : Stmt := .while (k 0 <' v 1) (walshGcdStepBody pMod)

def walshGcdTime (b V : ℕ) : ℕ := b*(43*(Nat.log 2 (V+1)+1)+90)+10

theorem walshGcd_ends
    {lim : Limits} {P : Program} {d pMod a b fr V : ℕ} {σ : State}
    (hm : P[pMod]? = some emodBody) (hdepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (8*V+16 : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (ha : a ≤ V) (hb : b ≤ V)
    (hA : σ.loc 0 = (a : ℤ)) (hB : σ.loc 1 = (b : ℤ)) (hFr : σ.loc 2 = (fr : ℤ)) :
    Ends lim P d (walshGcdBody pMod) σ (walshGcdTime b V)
      (fun out => out.loc 0 = (Nat.gcd a b : ℤ) ∧ Kept σ.mem out.mem fr) := by
  induction b using Nat.strong_induction_on generalizing a σ with
  | h b ih =>
    have hbW : (b : ℤ) ≤ lim.word := by omega
    by_cases hz : b = 0
    · subst b
      unfold walshGcdBody
      refine Ends.whileDone ?_ ?_ ?_ ?_
      · exact ⟨by change (0 : ℤ) ≤ lim.word; omega,trivial⟩
      · simp [Cond.Holds,hB,Expr.val]
      · simpa using And.intro hA (show Kept σ.mem σ.mem fr from fun _ _ => rfl)
      · simp [walshGcdTime,Cond.cost,Expr.cost]
    · have hp : 0 < b := by omega
      have hPre : Emod.Pre lim b V fr := ⟨hp,hSpace,by omega,hFree⟩
      have hstep := walshGcdStep_ends hm hdepth hPre ha hA hB hFr
      unfold walshGcdBody
      refine Ends.whileStep (emodTime a b+40) (walshGcdTime (a%b) V)
        (by exact ⟨by change (0 : ℤ) ≤ lim.word; omega,trivial⟩) ?_ ?_ ?_
      · simpa [Cond.Holds,hB,Expr.val] using hp
      · refine hstep.mono le_rfl ?_
        intro out hOut
        obtain ⟨h0,h1,h2,hKeep⟩ := hOut
        have hlt := Nat.mod_lt a hp
        have hTail := ih _ hlt hb (hlt.le.trans hb) h0 h1 h2
        have hg : Nat.gcd b (a%b) = Nat.gcd a b := by
          have h := walshGcdStep_gcd (a,b)
          simpa [walshGcdStep,hz] using h
        exact hTail.mono le_rfl (fun _ h => ⟨by simpa only [hg] using h.1,hKeep.trans h.2⟩)
      · have hlt := Nat.mod_lt a hp
        have hc := emodRounds_le (M := b) ha
        unfold walshGcdTime
        simp only [emodTime,Cond.cost,Expr.cost]
        have hMul := Nat.mul_le_mul_right (43*(Nat.log 2 (V+1)+1)+90) (show a%b+1 ≤ b by omega)
        rw [Nat.add_mul,one_mul] at hMul
        omega

/-- The LCM loop shares one power table for exact quotient probes. -/
def walshLCMStepBody (pGcd pQuot : ℕ) : Stmt :=
  .call pGcd [v 4,v 5 +' k 1,v 1] 6 ;;
  .call pQuot [v 4 *' (v 5 +' k 1),v 6,v 2,v 3] 4

def walshLCMBody (pGcd pQuot : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 0) (walshLCMStepBody pGcd pQuot) ;;
  .set 0 (v 4)

def walshLCMTime (H V bits : ℕ) : ℕ :=
  H*(walshGcdTime H V+exactQuotientTime bits+88)+20

theorem walshLCM_meets {lim : Limits} {P : Program}
    {entry pGcd pMod pQuot d H fr powers bits V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (8*V+16 : ℤ) ≤ lim.word)
    (hprod : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hfree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hpow : Seg μ powers (powList 2 bits)) (hpowers : powers+bits ≤ fr)
    (hH : H ≤ V) (hVal : Nat.lcmUpto H ≤ V) (hBits : Nat.lcmUpto H < 2^bits) :
    Meets lim P entry d [H,fr,powers,bits] μ (walshLCMTime H V bits)
      (fun ret out => ret = (Nat.lcmUpto H : ℤ) ∧ Kept μ out fr) := by
  apply Meets.of_body he
  have hBounds (j : ℕ) (hj : j ≤ H) : Nat.lcmUpto j ≤ Nat.lcmUpto H := by
    apply Nat.le_of_dvd (Nat.lcmUpto_pos H)
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro z hz
    exact Finset.dvd_lcm (show z ∈ Finset.Icc 1 H by
      simp only [Finset.mem_Icc] at hz ⊢
      exact ⟨hz.1,hz.2.trans hj⟩)
  have hHword : (H : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ mem g, σ = ⟨frame [H,fr,powers,bits,Nat.lcmUpto j,j,g],mem⟩ ∧ Kept μ mem fr
  unfold walshLCMBody walshLCMTime
  light_set (1 : ℤ)
  let stepTime := walshGcdTime H V+exactQuotientTime bits+80
  have hLoop : Ends lim P d (.for 5 (v 0) (walshLCMStepBody pGcd pQuot))
      ⟨frame [H,fr,powers,bits,1],μ⟩ (H*(stepTime+8)+6) (Inv H) := by
    refine Ends.for Inv H stepTime ?_ ?_ ?_ ?_ hHword (by simp [Expr.cost, show 1 + stepTime + 7 = stepTime + 8 by omega])
    · refine ⟨μ,0,?_,fun _ _ => rfl⟩
      simp only [update_frame_setLocal,walshRedistribution_lcm_zero,Nat.cast_one,Nat.cast_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [H,fr,powers,bits,1,0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨mem,g,rfl,hKeep⟩ := hInv
      let a := Nat.lcmUpto j
      let b := j+1
      let divisor := Nat.gcd a b
      let next := Nat.lcmUpto (j+1)
      have hb : b ≤ H := hj
      have ha : a ≤ V := (hBounds j hj.le).trans hVal
      have hNext : next < 2^bits := (hBounds (j+1) hj).trans_lt hBits
      have hGcd : Meets lim P pGcd (d+1) [a,b,fr] mem (walshGcdTime H V)
          (fun ret out => ret = (divisor : ℤ) ∧ Kept mem out fr) := by
        apply Meets.of_body hg
        refine (walshGcd_ends hm hdepth hspace hword hfree ha (hb.trans hH) rfl rfl rfl).mono ?_ ?_
        · unfold walshGcdTime
          gcongr
        · exact fun _ h => h
      obtain ⟨hdPos,hEq⟩ := walshRedistribution_lcmStep_exact j
      have hDivLe : (divisor : ℤ) ≤ (H+1 : ℤ) := by
        exact_mod_cast (Nat.gcd_le_right a (show 0 < b by omega)).trans
          (hb.trans (Nat.le_succ H))
      have hDivW := (mul_le_mul_of_nonneg_right hDivLe (by positivity : (0 : ℤ) ≤ 2^bits)).trans hprod
      have hEqZ : (a : ℤ)*b = (divisor : ℤ)*next := by exact_mod_cast hEq
      have hMulW : (a : ℤ)*b ≤ lim.word := by
        rw [hEqZ]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hNext.le) (by positivity)).trans hDivW
      have hbW : (b : ℤ) ≤ lim.word := (show (b : ℤ) ≤ H by exact_mod_cast hb).trans hHword
      have hMulAbs : |(Nat.lcmUpto j : ℤ)*((j : ℤ)+1)| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity)]
        simpa only [a,b,Nat.cast_add,Nat.cast_one] using hMulW
      unfold walshLCMStepBody
      light_call hGcd using a,b,hbW with val mem' hPost
      obtain ⟨rfl,hKeep'⟩ := hPost
      have hTab : Seg mem' powers (powList 2 bits) := hpow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact (hKeep.trans hKeep') _ (by omega))
      have hQuot := exactQuotient_meets (μ := mem') (d := d+1) hq hdPos hNext hTab
        (hpowers.trans (by omega : fr ≤ lim.space)) hspace hDivW
      have hEqCall : (Nat.lcmUpto j : ℤ)*((j : ℤ)+1) =
          (Nat.gcd (Nat.lcmUpto j) (j+1) : ℤ)*next := by
        simpa only [a,b,divisor,Nat.cast_add,Nat.cast_one] using hEqZ
      have hQuotAbs : |(Nat.gcd (Nat.lcmUpto j) (j+1) : ℤ)*next| ≤ lim.word :=
        hEqCall ▸ hMulAbs
      light_call hQuot using a,b,divisor,hEqCall,hQuotAbs,hbW with quot out hEqOut
      obtain ⟨rfl,hOut⟩ := hEqOut
      subst out
      refine ⟨rfl,mem',divisor,?_,hKeep.trans hKeep'⟩
      simp [update_frame_setLocal, Nat.cast_add, next]
    · exact fun _ _ h => h
    · rintro j σ hj _ ⟨mem,g,rfl,_⟩
      exact ⟨trivial,rfl⟩
  refine Ends.seq (H*(stepTime+8)+6) 2 (hLoop.mono le_rfl ?_) ?_
  swap
  · have h : stepTime+8 = walshGcdTime H V+exactQuotientTime bits+88 := by rfl
    rw [h]
    simp only [Expr.cost]
    omega
  rintro σ ⟨mem,g,rfl,hKeep⟩
  light_set (Nat.lcmUpto H : ℤ)
  exact ⟨rfl,hKeep⟩

end APSPResearch

end

/-! ### merged from `OracleWalshCappedRedistributionLCM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Classical in
/-- The intermediate descendants recover the high total at any common scale. -/
theorem alignedLabeledRedistribution_scaledSum {I : Type*} [Fintype I] [DecidableEq I]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ) :
    (∑ b : I → Option (Bool × Bool),
      ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card),
        if (ordinaryLeafSites b).card = a ∧ AlignedDescends b u then
          (( scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u
        else 0) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := alignedIntermediateDescendant_card u a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [hcard]
  have hweight := Nat.div_mul_cancel (hDiv _ (Finset.mem_filter.mp hu).2
    (Finset.card_le_univ (ordinaryLeafSites u)))
  have hcast : ((ordinaryLeafSites u).card.choose a : ℤ) *
      ((scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) =
        (scale : ℤ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans hweight
  rw [← mul_assoc, hcast]

/-- Seed only terminal orders at or above the cutoff and apply the exact
integer redistribution weight before the coordinate passes. -/
def alignedScaledRedistributionSeed {I : Type*} [Fintype I]
    (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card
  if t ≤ d then ((scale / d.choose a : ℕ) : ℤ) * value word else 0

open Classical in
theorem alignedCappedScaledRedistribution_entry
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let base := (ranking.symm j).val
    (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get j =
      ∑ u ∈ Finset.univ.filter (fun u => AlignedDescends base u ∧ t ≤ (ordinaryLeafSites u).card),
        ((scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u := by
  dsimp only
  rw [alignedCappedZetaTable_correct]
  unfold alignedScaledRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]

open Classical in
/-- Aggregating the concrete redistribution table at the target order
recovers the scaled high total. The cap hypothesis is needed
only for the bases that this query actually reads. -/
theorem alignedCappedScaledRedistribution_sum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)
    (∑ b : I → Option (Bool × Bool),
      if hb : (ordinaryLeafSites b).card = a then table.get (ranking ⟨b, hcaps b hb⟩) else 0) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedLabeledRedistribution_scaledSum scale a t hDiv value]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rename_i hb
    rw [alignedCappedScaledRedistribution_entry]
    simp only [Equiv.symm_apply_apply, hb, true_and]
    rw [← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  · rename_i hb
    simp [hb]

open Classical in
/-- The redistribution query needs exactly the target-order keys. Each key
supplies a resolved-site set and its labels to the concrete table lookup. -/
theorem alignedCappedScaledRedistribution_keySum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)
    (∑ key : AlignedHighBoxKey I a,
      let base := (alignedTargetOrderEquiv a).symm key
      table.get (ranking ⟨base.val, hcaps base.val base.property⟩)) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedTargetOrder_sum a (fun base =>
    (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        ⟨base.val, hcaps base.val base.property⟩))]
  have hs := alignedCappedScaledRedistribution_sum sites cap scale a t hDiv value hcaps
  dsimp only at hs
  rw [← hs]
  let f := fun b : I → Option (Bool × Bool) =>
    if hb : (ordinaryLeafSites b).card = a then
      (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          ⟨b, hcaps b hb⟩)
    else 0
  calc
    _ = ∑ b : {b : I → Option (Bool × Bool) // (ordinaryLeafSites b).card = a}, f b.val := by
      apply Finset.sum_congr rfl
      intro b _
      simp [f, b.property]
    _ = ∑ b ∈ Finset.univ.filter (fun b => (ordinaryLeafSites b).card = a), f b :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hn : (ordinaryLeafSites b).card ≠ a := by simpa using hb
      simp [f, hn]

/-- Queries with the same scale and baseline order share this
seed on full words. Its threshold is measured in newly resolved sites. -/
def alignedSharedScaledRedistributionSeed {I : Type*} [Fintype I]
    (scale baseline a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card - baseline
  if t ≤ d then ((scale / d.choose a : ℕ) : ℤ) * value word else 0

theorem alignedSharedScaledRedistributionSeed_restrict {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (u : {word // AlignedDescends query word}) :
    alignedSharedScaledRedistributionSeed scale
      (ordinaryLeafSites query).card a t value u.val =
    alignedScaledRedistributionSeed scale a t (fun localWord =>
      value ((alignedDescendantEquiv query).symm localWord).val) (alignedDescendantEquiv query u) := by
  unfold alignedSharedScaledRedistributionSeed alignedScaledRedistributionSeed
  simp only [alignedDescendantEquiv_order, Equiv.symm_apply_apply]

open Classical in
/-- An entry of the full-word transform agrees with the descendant sum on
the query's private coordinates. -/
theorem alignedSharedScaledRedistribution_descendant_sum {I : Type*}
    [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ)
    (value : (I → Option (Bool × Bool)) → ℤ) (base : {word // AlignedDescends query word}) :
    (∑ u ∈ Finset.univ.filter (AlignedDescends base.val),
      alignedSharedScaledRedistributionSeed scale
        (ordinaryLeafSites query).card a t value u) =
    ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
      alignedScaledRedistributionSeed scale a t
        (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  let seed := alignedSharedScaledRedistributionSeed scale
    (ordinaryLeafSites query).card a t value
  let restricted := alignedScaledRedistributionSeed scale a t
    (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val)
  have hsub : Finset.univ.filter (AlignedDescends base.val) ⊆
      Finset.univ.filter (AlignedDescends query) := by
    intro u hu
    have hb := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i label hi =>
      hb i label (base.property i label hi)⟩
  change (∑ u ∈ Finset.univ.filter (AlignedDescends base.val), seed u) = _
  calc
    _ = ∑ u ∈ Finset.univ.filter (AlignedDescends query),
        if AlignedDescends base.val u then seed u else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ⟨(Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu⟩))).2, hu⟩, And.right⟩
    _ = ∑ u : {u // AlignedDescends query u},
        if AlignedDescends base.val u.val then seed u.val else 0 :=
      Finset.sum_subtype _ (by simp) _
    _ = ∑ u, if AlignedDescends (alignedDescendantEquiv query base) u then restricted u else 0 := by
      apply Fintype.sum_equiv (alignedDescendantEquiv query)
      intro u
      rw [← alignedDescendantEquiv_rel query base u]
      simp only [alignedSharedScaledRedistributionSeed_restrict query scale a t value u, seed, restricted]
    _ = _ := by rw [Finset.sum_filter]

open Classical in
theorem alignedSharedScaledRedistribution_table_entry {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (base : {word // AlignedDescends query word}) (hc : AlignedBaseWithinCaps sites cap base.val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed scale
      (ordinaryLeafSites query).card a t value
    (alignedCappedZetaTable sites cap seed).get (ranking ⟨base.val, hc⟩) =
      ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
        alignedScaledRedistributionSeed scale a t
          (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  dsimp only
  rw [alignedCappedZetaTable_correct, Equiv.symm_apply_apply]
  exact alignedSharedScaledRedistribution_descendant_sum query scale a t value base

open Classical in
/-- A query reads the shared table at its compatible target-order bases.
The weights depend only on the common scale and baseline used to seed
the table. -/
theorem alignedSharedScaledRedistribution_keySum {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card (alignedBasePrivateSites query) → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed scale (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val := by
  let J := ↥(alignedBasePrivateSites query)
  let localSites := fun _ : Unit => (Finset.univ : Finset J)
  let localCap := fun _ : Unit => Fintype.card J - a
  let localValue := fun word : J → Option (Bool × Bool) =>
    value ((alignedDescendantEquiv query).symm word).val
  have hlocal := alignedCappedScaledRedistribution_keySum localSites localCap scale a t hDiv localValue
    (fun b hb => alignedTargetOrder_withinGlobalCap b a hb)
  dsimp only at hlocal ⊢
  refine Eq.trans ?_ hlocal
  apply Finset.sum_congr rfl
  intro key _
  rw [alignedSharedScaledRedistribution_table_entry, alignedCappedScaledRedistribution_entry]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  unfold alignedScaledRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]
  rfl

open Classical in
/-- A query reads the shared table at its compatible target-order bases.
The LCM scale depends only on the private count and has linear bit size. -/
theorem alignedSharedRedistribution_lcmKeySum {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val :=
  alignedSharedScaledRedistribution_keySum sites cap query
    (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query))) a t
    (fun _ htd hd => walshRedistribution_choose_dvd_lcm (hat.trans htd) hd) value hc

/-- The old factorial seeds are definitional specializations. -/
theorem alignedRedistributionSeed_factorial {I : Type*} [Fintype I]
    (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) :
    alignedScaledRedistributionSeed (Fintype.card I).factorial a t value =
      alignedRedistributionSeed a t value := rfl

theorem alignedSharedRedistributionSeed_factorial {I : Type*} [Fintype I]
    (H baseline a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) :
    alignedSharedScaledRedistributionSeed H.factorial baseline a t value =
      alignedSharedRedistributionSeed H baseline a t value := rfl

end APSPResearch

end

-- ported by pkg/scripts/port.py

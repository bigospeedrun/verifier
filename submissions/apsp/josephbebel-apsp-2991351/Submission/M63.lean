import Submission.M33
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M43
import Submission.M45
import Submission.M53
import Submission.M59
import Submission.M62
import Submission.M65
import Submission.M66

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FullFoldAPSP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter ThreeSumApsp Light

/-- Submission exponent for the full-fold witness. -/
def fullFoldAPSPExponent : ℚ := 14956759739477 / 5000000000000

/-- Lift the new all-edges solver through the pinned APSP reduction. The
quadratic padding supplies the reduction's lower bound on its time function. -/
theorem fullFoldAPSP_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ}
    (ha : 2 ≤ a) (ha' : a < (fullFoldAPSPExponent : ℝ))
    (hT : SolvedIn Light.Sec3.aeTask T)
    (hcost : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, T n (c * (n : ℝ) ^ (κ + 1)) ≤ C * (n : ℝ) ^ a) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  let padded (n : ℕ) (u : ℝ) := max ((n : ℝ) ^ 2) (T n u)
  have hPadded : SolvedIn Light.Sec3.aeTask padded := hT.mono fun n u _ _ => le_max_right _ _
  have hGrowth (c κ : ℝ) (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
      IsPowPolylog (fun n : ℕ => padded n (c * (n : ℝ) ^ (κ + 1))) a := by
    obtain ⟨C, hC⟩ := hcost c κ hc hκ
    apply Light.Filter2.isPowPolylog_of_eventually_le (C := max 1 C)
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hOne
    have hBase : (1 : ℝ) ≤ n := by exact_mod_cast hOne
    have hSq : (n : ℝ)^2 ≤ (n : ℝ)^a := by
      have h := Real.rpow_le_rpow_of_exponent_le hBase ha
      simpa only [Real.rpow_two] using h
    refine ⟨(sq_nonneg _).trans (le_max_left _ _), max_le ?_ ?_⟩
    · calc
        (n : ℝ)^2 ≤ (n : ℝ)^a := hSq
        _ ≤ max 1 C * (n : ℝ)^a := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
    · exact hn.trans <|
        mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
  have hAPSP := Light.Filter2.apsp_of_ae ha hPadded (fun _ _ _ => le_max_left _ _) hGrowth
  exact (hAPSP.solvedInTime ha').endStatement rfl (by norm_num [fullFoldAPSPExponent])


/-- The executable solver can use a natural-valued fuel function. It
suffices to bound it uniformly for positive input magnitudes along the
polynomial windows required by the upstream reduction. -/
theorem fullFoldAPSP_of_nativeAE {P : Program} {entry : ℕ}
    {fuel : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need} {a : ℝ}
    (ha : 2 ≤ a) (ha' : a < (fullFoldAPSPExponent : ℝ))
    (hSolve : Solves Light.Sec3.aeTask P entry fuel need) (hNeed : PolyNeed need)
    (hFuel : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, 1 ≤ U → (U : ℝ) ≤ c * (n : ℝ) ^ (κ + 1) →
        (fuel n U : ℝ) ≤ C * (n : ℝ) ^ a) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  let positiveFuel (n U : ℕ) := if U = 0 then 0 else fuel n U
  have hSolve' : SolvedIn Light.Sec3.aeTask (timeUpTo positiveFuel) := by
    refine ⟨P, entry, fuel, need, hNeed, hSolve, ?_⟩
    intro n U u _ hU hu
    simpa only [positiveFuel, if_neg (by omega : U ≠ 0)] using le_timeUpTo positiveFuel n hu
  apply fullFoldAPSP_of_ae ha ha' hSolve'
  intro c κ hc hκ
  obtain ⟨C, hC⟩ := hFuel c κ hc hκ
  refine ⟨max 0 C, ?_⟩
  filter_upwards [hC] with n hn
  have hPow : 0 ≤ (n : ℝ)^a := Real.rpow_nonneg (by positivity) _
  have hMag : 0 ≤ c * (n : ℝ) ^ (κ + 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  apply timeUpTo_le
  intro U hu
  rw [max_eq_left hMag] at hu
  by_cases hU : U = 0
  · simp only [positiveFuel, if_pos hU, Nat.cast_zero]
    exact mul_nonneg (le_max_left _ _) hPow
  · simp only [positiveFuel, if_neg hU]
    exact (hn U (by omega) hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPow)

/-- Natural polynomial windows are sufficient for the pinned reduction.
The remaining exponent reserve absorbs the reduction's polylogarithms. -/
theorem fullFoldAPSP_of_certifiedAE {P : Program} {entry : ℕ}
    {fuel : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hSolve : Solves Light.Sec3.aeTask P entry fuel need) (hNeed : PolyNeed need)
    (hFuel : ∀ degree : ℕ, ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        (fuel n U : ℝ) ≤ C*(n : ℝ)^(29913519478954/10^13-1/(4*10^12) : ℝ)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  refine fullFoldAPSP_of_nativeAE (a := 29913519478954/10^13-1/(4*10^12))
    (by norm_num) (by norm_num [fullFoldAPSPExponent])
    hSolve hNeed ?_
  intro c κ hc hκ
  obtain ⟨degree,hDegree⟩ := exists_nat_ge (κ+1)
  obtain ⟨C,hC⟩ := hFuel (degree+1)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (3*c))
  refine ⟨C,?_⟩
  filter_upwards [hC,hLarge,eventually_ge_atTop (1 : ℕ)] with n hn hlarge hn1
  intro U hU hu
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPow := Real.rpow_le_rpow_of_exponent_le hnR hDegree
  rw [Real.rpow_natCast] at hPow
  have hBound : 3*(U : ℝ) ≤ (n : ℝ)^(degree+1) := by
    calc
      _ ≤ (3*c)*(n : ℝ)^(κ+1) := by linarith only [hu]
      _ ≤ (n : ℝ)*(n : ℝ)^degree :=
        mul_le_mul hlarge hPow (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = _ := by rw [pow_succ']
  exact hn U hU (by exact_mod_cast hBound)

/-- A modular-count oracle with the certified phase costs suffices for
the leaderboard APSP statement, using the fixed native host and the
previously verified all-edges reduction. -/
theorem fullFoldAPSP_of_scheduledOracle {P : Program} {pOracle : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need}
    (hSolve : SolvesN Light.Filter2.oracleTask P pOracle To need) (hNeed : PolyNeedN need)
    (hFuel : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
          let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
          let phase := η*(factors.length : ℝ)
          (To [n,U,s,factors.prod] : ℝ) ≤
            ∑ term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length,
              C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get term-
                η+1/(2*10^12))) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  obtain ⟨threshold,inflation,hT,hI,strength,power,hHost⟩ := fullFoldHost_solves hSolve hNeed
  refine fullFoldAPSP_of_certifiedAE hHost (fullFoldHostNeed_poly threshold inflation strength power) ?_
  intro degree
  obtain ⟨C,hC,hOracle⟩ := hFuel threshold inflation degree hT hI
  obtain ⟨K,_,hHostTime⟩ :=
    fullFoldNativeCharge_certified_le threshold inflation degree hT (11*C) (by positivity)
  refine ⟨K,?_⟩
  filter_upwards [hOracle,hHostTime,eventually_ge_atTop (1 : ℕ)] with n horacle hhost hn
  intro U hu hU
  let s := fullFoldWitnessBlock n
  let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
  let floor : ℕ := 2^Nat.clog 2 guard
  let Q := (foldedPrimePoolList floor).length
  have hp : 0 < floor := by dsimp only [floor]; positivity
  have hQ : Q ≤ floor := foldedPrimePoolList_length_le hp
  let E : ℝ := 29913519478954/10^13-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds-1/(2*10^12)
  have hTime : (fullFoldHostOracleTime To n U s floor : ℝ) ≤ (11*C)*(n : ℝ)^E := by
    apply fullFoldHostOracleTime_upper To (by positivity)
    intro m hm
    have hR : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
    rw [← hR] at hm
    exact fullFoldScheduledOracleTime_le hn hC (fun m => To [n,U,s,m]) (horacle U hu hU) m hm
  exact hhost (3*U) hU (Nat.clog 2 guard) Q hQ _ hTime

end APSPResearch

end

/-! ### merged from `OracleLightPhaseCharge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter
open scoped Topology BigOperators

/-- The virtual word width is subpower uniformly in all polynomially
bounded input parameters. -/
theorem oracleLightWidth_subpower (power degree : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ U s p : ℕ,
      U ≤ n^degree → s ≤ n → p ≤ n →
      (Nat.clog 2 (oracleLightWidthGuard power n U s p) : ℝ) ≤ C*(n : ℝ)^δ := by
  let k := power*(max degree 1+8)
  obtain ⟨C,hC,hBits⟩ := fullFoldHostPolyBits_le k hδ
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hBits,eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro U s p hU hs hp
  let j := max degree 1
  have hj : n ≤ n^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (le_max_right degree 1)
  have hu' : U ≤ n^j := hU.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hGuard : n+U+s+p+128 ≤ n^(j+8) := by
    have h128 : 128 ≤ n^j*128 := by
      have : 1 ≤ n^j := by omega
      omega
    have h256 : 256 ≤ n^8 := by
      exact Nat.pow_le_pow_left hn2 8
    rw [pow_add]
    have hm := Nat.mul_le_mul_left (n^j) h256
    omega
  have hg : oracleLightWidthGuard power n U s p ≤ n^k := by
    unfold oracleLightWidthGuard
    dsimp only [k]
    rw [Nat.mul_comm power, pow_mul]
    exact Nat.pow_le_pow_left hGuard _
  have hclog : Nat.clog 2 (oracleLightWidthGuard power n U s p) ≤
      Nat.log 2 (oracleLightWidthGuard power n U s p)+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_succ_log_self (by decide) _).le
  exact (Nat.cast_le.2 hclog).trans ((hn _ hg).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- The copied payload and count of block divisions fit the
initialization term of the saved certificate. -/
theorem oracleLightBlockPayload_le {n : ℕ} (hn : 1 ≤ n) :
    let s := fullFoldWitnessBlock n
    let blocks := (n+s-1)/s
    (blocks : ℝ)*(n : ℝ)^2 ≤
      2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  intro s blocks
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hLower,_,hPos,hUpper⟩ := fullFoldWitnessBlock_bounds hn
  change 1 ≤ s at hPos
  change s ≤ n at hUpper
  have hlo : (n : ℝ)^fullFoldWitnessBlockExponent ≤ s := hLower
  have hMul : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
  have hMulR : (blocks : ℝ)*(s : ℝ) ≤ 2*n := by
    exact_mod_cast hMul.trans (by omega : n+s-1 ≤ 2*n)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ)^fullFoldWitnessBlockExponent)
  calc
    (blocks : ℝ)*(n : ℝ)^2*(n : ℝ)^fullFoldWitnessBlockExponent ≤
        ((blocks : ℝ)*(s : ℝ))*(n : ℝ)^2 := by
      rw [mul_right_comm]
      gcongr
    _ ≤ 2*n*(n : ℝ)^2 := by gcongr
    _ = _ := by
      rw [mul_assoc 2, mul_assoc 2, ← Real.rpow_add (by positivity), sub_add_cancel]
      simp only [Real.rpow_ofNat]
      ring

private theorem oracleLightPayloadRate_le (phase : ℝ) :
    3-fullFoldWitnessBlockExponent ≤
      3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get
        ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩ -
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
  norm_num [APSP.PriceCertificate.savedFullFoldPhaseSavings,fullFoldWitnessBlockExponent,
    fullFoldWitnessPrimeRounds]

noncomputable def oraclePhaseRate (phase : ℝ)
    (i : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length) : ℝ :=
  3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get i -
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)

/-- Charge the actual dispatched implementation to the saved eleven
terms, using the dense initialization term for all copies and headers. -/
theorem oracleLightWrappedPhase_le {n U p rawLength power : ℕ}
    {fuel : List ℕ → ℕ} {C phase δ : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hWidth : (Nat.clog 2 (oracleLightWidthGuard power n U (fullFoldWitnessBlock n) p) : ℝ) ≤
      C*(n : ℝ)^δ)
    (hFuel : (fuel [n,U,fullFoldWitnessBlock n,p] : ℝ) ≤
      ∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-δ)) :
    (foldedOracleTime (oracleLightKernelTime rawLength power fuel)
      [n,U,fullFoldWitnessBlock n,p] : ℝ) ≤
      ∑ i, (C*(43*C+229+4*rawLength)+(48+64+28+12+20*power+12*C+362)) *
        (n : ℝ)^oraclePhaseRate phase i := by
  let s := fullFoldWitnessBlock n
  let x : OracleInst := { n := n, U := U, s := s, p := p, ab := 0, bc := 0, ac := 0, AB := [], BC := [], AC := [], cnt := 0 }
  let c := Nat.clog 2 (oracleLightWidthGuard power n U s p)
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  let E := 3-fullFoldWitnessBlockExponent
  let D : ℝ := 48+64+28+12+20*power+12*C+362
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : E ≤ oraclePhaseRate phase i₀ := oracleLightPayloadRate_le phase
  have hE : (2 : ℝ) ≤ E := by norm_num [E,fullFoldWitnessBlockExponent]
  have hOne := Real.one_le_rpow hnR (by linarith : 0 ≤ E)
  have hN : (n : ℝ)^2 ≤ (n : ℝ)^E := by
    simpa using Real.rpow_le_rpow_of_exponent_le hnR hE
  have hLen : (x.len : ℝ) ≤ 2*(n : ℝ)^E := by
    simpa only [OracleInst.len,x,s,E,Nat.cast_mul,pow_two] using oracleLightBlockPayload_le hn
  have hDiv : ((n+s-1)/s : ℕ) ≤ x.len := by
    change _ ≤ (n+s-1)/s*(n*n)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hc' : (c : ℝ) ≤ C*(n : ℝ)^E :=
    hWidth.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)) hC)
  have hOver : (48*(n*n)+32*x.len+tDiv (n+s-1) s+20*power+12*c+362 : ℕ) ≤
      (D*(n : ℝ)^E : ℝ) := by
    simp only [tDiv,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hd : (((n+s-1)/s : ℕ) : ℝ) ≤ 2*(n : ℝ)^E := (Nat.cast_le.2 hDiv).trans hLen
    have hConst := mul_le_mul_of_nonneg_left hOne
      (show 0 ≤ (12+20*power+362 : ℝ) by positivity)
    dsimp only [D]
    rw [pow_two] at hN
    linarith
  have hPow := Real.one_le_rpow hnR hδ
  let A : ℝ := 43*C+229+4*rawLength
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCharge : (43*(c+2)+143+4*(rawLength : ℝ)) ≤ A*(n : ℝ)^δ := by
    have h := mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ (229 : ℝ)+4*rawLength)
    dsimp only [A]
    change (c : ℝ) ≤ C*(n : ℝ)^δ at hWidth
    linarith
  have hRaw : ((fuel [n,U,s,p]*(43*(c+2)+143+4*rawLength) : ℕ) : ℝ) ≤
      ∑ i, (C*A)*(n : ℝ)^oraclePhaseRate phase i := by
    push_cast
    calc
      _ ≤ (∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-δ))*(A*(n : ℝ)^δ) := by
        exact mul_le_mul hFuel hCharge (by positivity) (Finset.sum_nonneg (by intro i hi; positivity))
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), sub_add_cancel]
  have hExtra : D*(n : ℝ)^E ≤ ∑ i, D*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hr)
      (show 0 ≤ D by dsimp [D]; positivity)).trans
    exact Finset.single_le_sum (f := fun i => D*(n : ℝ)^oraclePhaseRate phase i) (fun i _ => by dsimp [D]; positivity) (Finset.mem_univ i₀)
  have heq := oracleLightKernel_wrappedTime rawLength power fuel x
  change foldedOracleTime (oracleLightKernelTime rawLength power fuel) [n,U,s,p] = _ at heq
  rw [heq]
  push_cast at *
  have hh := add_le_add hRaw (hOver.trans hExtra)
  rw [← Finset.sum_add_distrib] at hh
  simp only [← add_mul] at hh
  change ((fuel [n,U,s,p] : ℝ)*(43*((c : ℝ)+2)+143+4*rawLength)) +
    48*((n : ℝ)*n)+32*x.len+tDiv (n+s-1) s+20*power+12*c+362 ≤ _
  rw [show (∑ i, (C*(43*C+229+4*(rawLength : ℝ))+
        (48+64+28+12+20*power+12*C+362))*(n : ℝ)^oraclePhaseRate phase i) =
      ∑ i, (C*A+D)*(n : ℝ)^oraclePhaseRate phase i from rfl]
  linarith only [hh]

/-- The per-phase charge expected by the native prime schedule,
with `δ` power reserved for the implementation overhead. -/
def OracleLightScheduledCharge (time : List ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (time [n,U,s,factors.prod] : ℝ) ≤
          ∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-δ)

/-- The host schedule supplies polynomially bounded moduli, so a
uniform positive allowance in the raw phase charge pays for dispatch. -/
theorem oracleLightWrappedSchedule_le (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hRaw : OracleLightScheduledCharge fuel δ) :
    OracleLightScheduledCharge (foldedOracleTime (oracleLightKernelTime rawLength power fuel)) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨A,hA,hWidth⟩ := oracleLightWidth_subpower power degree hδ
  obtain ⟨B,hB,hFuel⟩ := hRaw threshold inflation degree hT hI
  have hMod := fullFoldNativeTrialPhase_le threshold inflation degree hT hI
    (ε := 1/2) (by norm_num)
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C*(43*C+229+4*rawLength)+(48+64+28+12+20*power+12*C+362), by positivity, ?_⟩
  filter_upwards [hWidth,hFuel,hMod,eventually_ge_atTop (1 : ℕ)] with n hw ht hm hn
  intro U hU hDeg s guard floor factors hLen hPool phase
  have hPhase : phase+1/2 ≤ 1 := by
    have hl : (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds := by exact_mod_cast hLen
    dsimp only [phase]
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds by
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
    calc
      _ ≤ (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds)*fullFoldWitnessPrimeRounds+1/2 :=
        add_le_add_left hh _
      _ ≤ _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hP : factors.prod ≤ n := by
    have ha := (hm (3*U) hDeg (by omega) factors hLen hPool).2
    have hb := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) hPhase
    rw [Real.rpow_one] at hb
    exact_mod_cast ha.trans hb
  have hs : s ≤ n := (fullFoldWitnessBlock_bounds hn).2.2.2
  simp only [sub_zero]
  apply oracleLightWrappedPhase_le hn hC hδ.le hδ₁
  · exact (hw U s factors.prod (by omega) hs hP).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply (ht U hU hDeg factors hLen hPool).trans
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The scratch implementation and its raw phase fuel suffice for
the leaderboard statement, including the reused all-edges reduction. -/
theorem fullFoldAPSP_of_oracleLight {P : Program} {entry rawLength power : ℕ}
    {fuel : List ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hSolve : SolvesN foldedScratchOracleTask P entry
      (oracleLightKernelTime rawLength power fuel) (oracleLightKernelNeed rawLength power))
    (hRaw : OracleLightScheduledCharge fuel δ) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle (appendFoldedOracle_solves hSolve)
    (foldedOracleNeed_poly (oracleLightKernelNeed_poly rawLength power))
  simpa only [OracleLightScheduledCharge, oraclePhaseRate, sub_zero] using
    oracleLightWrappedSchedule_le rawLength power fuel hδ hδ₁ hRaw

end APSPResearch

end

/-! ### merged from `OracleLightLinkedProgram` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

private def oracleKernelWordProcedures : OracleWordProcedures where
  one := 0
  arithmetic
    | .add => 1
    | .sub => 2
    | .mul => 3
  load := 4
  store := 5
  branch := 6
  wrap := 7
  mod := 8
  zero := 19

/-- Link the fixed raw code to the generated dispatcher and the native
heap adapter. The scratch evaluator is procedure sixteen. -/
def oracleLightKernelProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  [oracleLightWordOneBody,
   oracleLightWordArithmeticBody 7 .add,
   oracleLightWordArithmeticBody 7 .sub,
   oracleLightWordArithmeticBody 7 .mul,
   oracleLightWordLoadBody,
   oracleLightWordStoreBody,
   oracleLightWordBranchBody,
   oracleLightWordWrapBody 8,
   emodBody,
   copyBody,
   fullFoldPowerBody,
   dyadicCeilBody,
   divBody,
   oracleLightHeaderBody,
   oracleLightWordDispatchBody oracleKernelWordProcedures raw,
   oracleLightWordUntilBody 14,
   oracleLightOracleEntryBody 10 11 12 13 17 power raw.length,
   oracleLightScratchBridgeBody 18 15 9,
   oracleLightLoadMatricesBody 9,
   oracleLightWordZeroBody]

private theorem oracleKernelWordProcedures_linked (raw : List EndStatement.Instr) (power : ℕ) :
    oracleKernelWordProcedures.Linked (oracleLightKernelProgram raw power) :=
  ⟨rfl, (fun op => by cases op <;> rfl),rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Fixed code is admissible if every branch stays in the segment and
its literal addresses fit the chosen constant width exponent. -/
structure OracleLightRawCodeFits (raw : List EndStatement.Instr) (power : ℕ) : Prop where
  jump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length
  noAccept : EndStatement.Instr.accept ∉ raw
  literal : ∀ ins ∈ raw, ∀ a ∈ oracleWordLiteralAddresses ins, a.natAbs < 2^power

/-- The minimum width exponent requested by the fixed address list
and the input/output layout. -/
def oracleLightRequiredPower (raw : List EndStatement.Instr) : ℕ :=
  max 4 (Nat.clog 2 (((raw.flatMap oracleWordLiteralAddresses).map Int.natAbs).foldr max 0+1))

theorem oracleLightRawCodeFits_of_requiredPower {raw : List EndStatement.Instr} {power : ℕ}
    (hp : oracleLightRequiredPower raw ≤ power)
    (hj : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length)
    (ha : EndStatement.Instr.accept ∉ raw) : OracleLightRawCodeFits raw power := by
  have hFold (l : List ℕ) (v : ℕ) (hv : v ∈ l) : v ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at hv
    | cons x xs ih =>
      rcases List.mem_cons.mp hv with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  refine ⟨hj,ha,fun ins hi a hm => ?_⟩
  let words := (raw.flatMap oracleWordLiteralAddresses).map Int.natAbs
  have hMem : a.natAbs ∈ words := List.mem_map.mpr ⟨a,List.mem_flatMap.mpr ⟨ins,hi,hm⟩,rfl⟩
  have hLog : Nat.clog 2 (words.foldr max 0+1) ≤ power := (le_max_right _ _).trans hp
  exact (Nat.lt_succ_of_le (hFold words a.natAbs hMem)).trans_le
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hLog)

private theorem oracleLightKernel_layout {raw : List EndStatement.Instr} {power : ℕ}
    (hp : 4 ≤ power) (hCode : OracleLightRawCodeFits raw power) (x : OracleInst) :
    let half := 2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
    128+3*(x.n*x.n)+x.len ≤ half ∧
    ∀ ins ∈ raw, ∀ a ∈ oracleWordLiteralAddresses ins, -(half : ℤ) ≤ a ∧ a < (half : ℤ) := by
  intro half
  let base := x.n+x.U+x.s+x.p+128
  have hb : (2 : ℕ) ≤ base := by dsimp [base]; omega
  have hHalf : base^power ≤ half := Nat.le_pow_clog (by decide : 1 < 2) _
  have h4 : (x.n+128)^4 ≤ half := calc
    _ ≤ base^4 := Nat.pow_le_pow_left (by dsimp [base]; omega) _
    _ ≤ base^power := Nat.pow_le_pow_right (by omega) hp
    _ ≤ half := hHalf
  have hLen : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  constructor
  · apply le_trans _ h4
    nlinarith [Nat.zero_le x.n, Nat.zero_le (x.n^2), Nat.zero_le (x.n^3), Nat.zero_le (x.n^4)]
  · intro ins hi a ha
    have hAbs : a.natAbs < half :=
      (hCode.literal ins hi a ha).trans_le ((Nat.pow_le_pow_left hb power).trans hHalf)
    have hAbsZ : |a| < (half : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hAbs
    exact ⟨(abs_lt.mp hAbsZ).1.le,(abs_lt.mp hAbsZ).2⟩

/-- The raw execution theorem directly instantiates the linked scratch
solver, with no procedure equalities or external layout to supply. -/
theorem oracleLightKernelProgram_solves_when {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ} {guard : OracleInst → Prop} (hp : 4 ≤ power)
    (hCode : OracleLightRawCodeFits raw power)
    (hRun : ∀ (x : OracleInst), 1 ≤ x.n → 1 ≤ x.U →
      1 ≤ x.s → x.s ≤ x.n → 1 ≤ x.p → guard x → OracleLightMatrixData x →
      OracleLightRawExecution raw x (Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
        (fuel (oracleTask.pars x))) :
    SolvesN (foldedScratchOracleTaskWhen guard) (oracleLightKernelProgram raw power) 16
      (oracleLightKernelTime raw.length power fuel) (oracleLightKernelNeed raw.length power) := by
  apply oracleLightOracleEntry_solves_when oracleKernelWordProcedures
    (oracleKernelWordProcedures_linked raw power)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCode.jump hCode.noAccept fuel _
  · intro x
    exact (oracleLightKernelTime_eq raw.length power fuel x).ge
  · intro x μ fr lim hx hg hRes
    obtain ⟨hFit,hLiteral⟩ := oracleLightKernel_layout hp hCode x
    exact oracleLightKernelAt_of_rawExecution (by omega) hx hRes hFit hLiteral
      (hRun x hx.1.n_pos hx.1.U_pos hx.2.1 hx.2.2.1 hx.2.2.2 hg
        ⟨hx.1.lenAB,hx.1.lenBC,hx.1.lenAC,hx.1.leAB,hx.1.leBC,hx.1.leAC⟩)

theorem oracleLightKernelProgram_solves {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ} (hp : 4 ≤ power)
    (hCode : OracleLightRawCodeFits raw power)
    (hRun : ∀ (x : OracleInst), 1 ≤ x.n → 1 ≤ x.U →
      1 ≤ x.s → x.s ≤ x.n → 1 ≤ x.p →
      OracleLightRawExecution raw x (Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
        (fuel (oracleTask.pars x))) :
    SolvesN foldedScratchOracleTask (oracleLightKernelProgram raw power) 16
      (oracleLightKernelTime raw.length power fuel) (oracleLightKernelNeed raw.length power) := by
  obtain ⟨body,hb,hr⟩ := oracleLightKernelProgram_solves_when (guard := fun _ => True) hp hCode
    (fun x hn hu hs hsn hp _ _ => hRun x hn hu hs hsn hp)
  exact ⟨body,hb,fun R lim d x μ fr hx hNeed => hr R lim d x μ fr ⟨hx,trivial⟩ hNeed⟩

private theorem oracleRawExit_steps_unique {w : ℕ} {raw : List EndStatement.Instr}
    {n k : ℕ} {first last : Cfg w} (hExit : raw.length ≤ last.pc)
    (h₁ : Steps raw n first last) (h₂ : Steps raw k first last) : n = k := by
  induction n generalizing k first with
  | zero =>
    obtain rfl : first = last := h₁
    cases k with
    | zero => rfl
    | succ k => exact False.elim (lt_irrefl _ (OracleWordBeforeExit.of_steps hExit h₂).1)
  | succ n ih =>
    cases k with
    | zero =>
      obtain rfl : first = last := h₂
      exact False.elim (lt_irrefl _ (OracleWordBeforeExit.of_steps hExit h₁).1)
    | succ k =>
      obtain ⟨next₁,hs₁,hr₁⟩ := h₁
      obtain ⟨next₂,hs₂,hr₂⟩ := h₂
      have he := Sum.inl.inj (hs₁.symm.trans hs₂)
      subst next₂
      exact congrArg Nat.succ (ih hr₁ hr₂)

private theorem oracleRawExit_append {w : ℕ} {raw : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} (h : Steps raw n first last) :
    Steps (raw ++ [.accept]) n first last := by
  induction n generalizing first with
  | zero => exact h
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := h
    have hp : first.pc < raw.length := by
      by_contra! hb
      rw [step,List.getD_eq_getElem?_getD,List.getElem?_eq_none hb] at hs
      cases hs
    exact ⟨next,by simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left hp] using hs,
      ih ht⟩

/-- One exact run and its initialization invariant suffice for the raw
kernel certificate. The bound can be larger than the actual run. -/
theorem oracleLightRawExecution_of_trace {raw : List EndStatement.Instr} {x : OracleInst}
    {w fuel : ℕ}
    (h : ∀ before : ℤ → BitVec w, OracleLightRawInput x before →
      ∃ (n : ℕ) (after : ℤ → BitVec w) (final : Set ℤ), n ≤ fuel ∧
        Steps raw n (⟨0,before⟩ : Cfg w) ⟨raw.length,after⟩ ∧
        OracleWordInitializationTrace raw n ⟨0,before⟩ (oracleLightInputCells x) final ∧
        ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
          ((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ) ∈ final ∧
          (after (((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ))).toInt =
            (cntList x.n x.s x.p x.AB x.BC x.AC)[i]) :
    OracleLightRawExecution raw x w fuel := by
  intro before hInput
  obtain ⟨n,after,final,hn,hSteps,hInit,hCounts⟩ := h before hInput
  let last : Cfg w := ⟨raw.length,after⟩
  have hexit : step (raw ++ [.accept]) last = .inr true := by
    have hi := List.getElem?_append_right (l₁ := raw) (l₂ := [EndStatement.Instr.accept])
      (i := raw.length) le_rfl
    simp only [Nat.sub_self,List.getElem?_cons_zero] at hi
    simp only [step,last,List.getD_eq_getElem?_getD,hi,Option.getD_some]
  have hRun := exec_of_steps (oracleRawExit_append hSteps) hexit
  have hBudget := exec_mono hRun (Nat.succ_le_succ hn)
  refine ⟨after,final,hBudget.trans (exec_succ_of_verdict hexit 0).symm,?_,hCounts⟩
  intro k _ hk
  exact oracleRawExit_steps_unique le_rfl hSteps hk ▸ hInit

/-- The deployment theorem takes a finite raw program, its execution
certificate, and the phase charge. -/
theorem fullFoldAPSP_of_rawKernel {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ} {δ : ℝ} (hp : 4 ≤ power)
    (hCode : OracleLightRawCodeFits raw power) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hRun : ∀ (x : OracleInst), 1 ≤ x.n → 1 ≤ x.U →
      1 ≤ x.s → x.s ≤ x.n → 1 ≤ x.p →
      OracleLightRawExecution raw x (Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
        (fuel (oracleTask.pars x)))
    (hRaw : OracleLightScheduledCharge fuel δ) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_oracleLight hδ hδ₁ (oracleLightKernelProgram_solves hp hCode hRun) hRaw

end APSPResearch

end

/-! ### merged from `OracleLightModulusEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter
open scoped Topology BigOperators

/-- The prime schedule never selects two. Empty products initialize
the oracle at one, while all nonempty products admit Walsh inversion. -/
theorem oracleLightScheduledProduct_odd (cutoff inflation U s rounds : ℕ)
    (hI : 1 ≤ inflation) (hU : 1 ≤ U) (factors : List ℕ)
    (hPool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (2^Nat.clog 2 (scheduleCutoffGuard cutoff inflation (3*U) s rounds))) :
    Odd factors.prod := by
  let guard := scheduleCutoffGuard cutoff inflation (3*U) s rounds
  let floor : ℕ := 2^Nat.clog 2 guard
  have hBits : 1 ≤ scheduleGapBits inflation (3*U) :=
    Nat.mul_pos (by omega) (Nat.size_pos.2 (by omega))
  have hg : 8 ≤ guard := by
    unfold guard scheduleCutoffGuard
    exact (by omega : 8 ≤ 8*scheduleGapBits inflation (3*U)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hf : 8 ≤ floor := hg.trans (Nat.le_pow_clog (by decide) _)
  induction factors with
  | nil => simp
  | cons p ps ih =>
    have ⟨hp,hLo,_⟩ := (mem_foldedPrimePoolList (by omega : 0 < floor)).mp (hPool p (by simp))
    have ho := hp.odd_of_ne_two (by omega)
    simpa only [List.prod_cons] using ho.mul (ih fun q hq => hPool q (List.mem_cons_of_mem _ hq))

/-- Reuse the native modulus-one initialization at the host ABI. The
kernel is entered only on calls where the modulus exceeds one. -/
def oracleLightModulusProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  appendFoldedOracle (oracleLightKernelProgram raw power) 16 ++
    [walshRuntimeBlockCountBody,oracleOneFillBody,oracleOneBlockBody 23,
      oracleModulusOneBody 22 24,oracleModulusDispatchBody 25 21]

def oracleLightModulusTime (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  (if pars[3]?.getD 0 = 1 then oracleModulusOneTime (pars[0]?.getD 0) (pars[2]?.getD 0)
    else foldedOracleTime (oracleLightKernelTime rawLength power fuel) pars)+35

def oracleLightModulusNeed (rawLength power : ℕ) (pars : List ℕ) : Need :=
  let r := foldedOracleNeed (oracleLightKernelNeed rawLength power) pars
  { r with depth := r.depth+1 }

theorem oracleLightModulusNeed_poly (rawLength power : ℕ) :
    PolyNeedN (oracleLightModulusNeed rawLength power) := by
  obtain ⟨s,k,h⟩ := foldedOracleNeed_poly (oracleLightKernelNeed_poly rawLength power)
  refine ⟨1+s,k,fun ps => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h ps
  have up : polyBound s k ps ≤ polyBound (1+s) k ps := polyBound_mono (by omega) le_rfl _
  refine ⟨hw.trans up,hc.trans up,?_⟩
  unfold oracleLightModulusNeed
  dsimp only
  rw [← polyBound_mul s 1 k ps]
  have := one_le_polyBound s k ps
  omega

theorem oracleLightModulusProgram_solves_when {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ} {guard : OracleInst → Prop}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x => guard x ∧ 1 < x.p)) (oracleLightKernelProgram raw power) 16
      (oracleLightKernelTime raw.length power fuel) (oracleLightKernelNeed raw.length power)) :
    SolvesN (oracleTaskWhen guard) (oracleLightModulusProgram raw power) 26
      (oracleLightModulusTime raw.length power fuel) (oracleLightModulusNeed raw.length power) := by
  let P := oracleLightModulusProgram raw power
  have he : P[26]? = some (oracleModulusDispatchBody 25 21) := rfl
  have hCount : P[22]? = some walshRuntimeBlockCountBody := rfl
  have hFill : P[23]? = some oracleOneFillBody := rfl
  have hBlock : P[24]? = some (oracleOneBlockBody 23) := rfl
  have hOneBody : P[25]? = some (oracleModulusOneBody 22 24) := rfl
  have hMany : SolvesN (oracleTaskWhen (fun x => guard x ∧ 1 < x.p)) P 21 (foldedOracleTime (oracleLightKernelTime raw.length power fuel))
      (foldedOracleNeed (oracleLightKernelNeed raw.length power)) :=
    (appendFoldedOracle_solves_when hSolve).append _
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr ⟨hx,hGuard⟩ hNeed
  have hDepth : d+8 ≤ lim.depth := hNeed.depth
  have hWord : ((oracleLightKernelNeed raw.length power (oracleTask.pars x)).word : ℤ) ≤ lim.word := hNeed.word
  let base := raw.length + power + x.n+x.U+2*x.s+x.p+128
  have hBase : (base : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_right base _)).trans hWord
  have hGenNeed : (foldedOracleNeed (oracleLightKernelNeed raw.length power) (oracleTask.pars x)).Ok
      lim fr (d+1) := ⟨hNeed.word,hNeed.cells,hNeed.space,hDepth⟩
  have hFree : fr ≤ lim.space := hNeed.cells.trans' (Nat.le_add_right ..)
  have hFreeW : (fr : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hFree).trans hNeed.space
  have hOne : 1 ≤ lim.word := (Int.ofNat_le.mpr (by dsimp [base]; omega)).trans hBase
  have hArgs : ∀ a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ), |a| ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hab : x.ab ≤ fr := hx.belowAB.trans' (Nat.le_add_right ..)
    have hbc : x.bc ≤ fr := hx.belowBC.trans' (Nat.le_add_right ..)
    have hac : x.ac ≤ fr := hx.belowAC.trans' (Nat.le_add_right ..)
    have hcnt : x.cnt ≤ fr := hx.belowCnt.trans' (Nat.le_add_right ..)
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals first | exact hFreeW | exact (Int.ofNat_le.mpr (by dsimp [base]; omega)).trans hBase |
      exact (Int.ofNat_le.mpr (by omega)).trans hFreeW
  have hh := oracleModulusDispatch_meets (getElem?_append_of_eq_some he R)
    (getElem?_append_of_eq_some hOneBody R) (getElem?_append_of_eq_some hCount R)
    (getElem?_append_of_eq_some hBlock R) (getElem?_append_of_eq_some hFill R)
    (fun hp => hMany.meets R x ⟨hx,hGuard,hp⟩ hGenNeed) hx hNeed.space hFree hOne (by omega) hArgs
  obtain ⟨body,hb,hEnds⟩ := hh
  have hEq := Option.some.inj (hb.symm.trans (getElem?_append_of_eq_some he R))
  subst body
  exact hEnds

theorem oracleLightModulusProgram_solves {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ}
    (hSolve : SolvesN foldedScratchOracleTask (oracleLightKernelProgram raw power) 16
      (oracleLightKernelTime raw.length power fuel) (oracleLightKernelNeed raw.length power)) :
    SolvesN oracleTask (oracleLightModulusProgram raw power) 26
      (oracleLightModulusTime raw.length power fuel) (oracleLightModulusNeed raw.length power) := by
  have hNonunit : SolvesN (foldedScratchOracleTaskWhen (fun x => True ∧ 1 < x.p))
      (oracleLightKernelProgram raw power) 16 (oracleLightKernelTime raw.length power fuel)
      (oracleLightKernelNeed raw.length power) := by
    obtain ⟨body,hb,hr⟩ := hSolve
    exact ⟨body,hb,fun R lim d x μ fr hx hNeed => hr R lim d x μ fr hx.1 hNeed⟩
  obtain ⟨body,hb,hr⟩ := oracleLightModulusProgram_solves_when hNonunit
  exact ⟨body,hb,fun R lim d x μ fr hx hNeed => hr R lim d x μ fr ⟨hx,trivial⟩ hNeed⟩

/-- At modulus one the raw kernel is skipped entirely. -/
def oracleLightNonunitFuel (fuel : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  if pars[3]?.getD 0 = 1 then 0 else fuel pars

theorem oracleLightModulusOne_charge {n : ℕ} (hn : 1 ≤ n) :
    ((oracleModulusOneTime n (fullFoldWitnessBlock n)+35 : ℕ) : ℝ) ≤
      381*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let s := fullFoldWitnessBlock n
  let b := (n+s-1)/s
  let E := 3-fullFoldWitnessBlockExponent
  have hPayload := oracleLightBlockPayload_le hn
  change (b : ℝ)*(n : ℝ)^2 ≤ 2*(n : ℝ)^E at hPayload
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (b : ℝ) ≤ (b : ℝ)*(n : ℝ)^2 := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hnR) (by positivity : 0 ≤ (b : ℝ))
  have hOne : 1 ≤ (n : ℝ)^E :=
    Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
  change ((13*(b*(n*n))+110*b+100+35 : ℕ) : ℝ) ≤ _
  push_cast
  rw [← pow_two]
  linarith only [hPayload,hb,hOne]

theorem oracleLightModulusTime_schedule (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel fuel) δ) :
    OracleLightScheduledCharge (oracleLightModulusTime rawLength power fuel) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := oracleLightWrappedSchedule_le rawLength power
    (oracleLightNonunitFuel fuel) hδ hδ₁ hFuel threshold inflation degree hT hI
  refine ⟨C+381,by positivity,?_⟩
  filter_upwards [hCharge,eventually_ge_atTop (1 : ℕ)] with n hc hn
  intro U hu hDeg s guard floor factors hf hPool phase
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  let E := 3-fullFoldWitnessBlockExponent
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : E ≤ oraclePhaseRate phase i₀ := by
    norm_num [E,i₀,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPay : 381*(n : ℝ)^E ≤ ∑ i, 381*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by norm_num)).trans
    exact Finset.single_le_sum (f := fun i => 381*(n : ℝ)^oraclePhaseRate phase i)
      (fun _ _ => by positivity) (Finset.mem_univ i₀)
  simp only [sub_zero] at hc ⊢
  have hh : (oracleLightModulusTime rawLength power fuel [n,U,s,factors.prod] : ℝ) ≤
      (∑ i, C*(n : ℝ)^oraclePhaseRate phase i)+381*(n : ℝ)^E := by
    by_cases he : factors.prod = 1
    · have hOne := oracleLightModulusOne_charge hn
      have hNonneg : 0 ≤ ∑ i, C*(n : ℝ)^oraclePhaseRate phase i :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      change (((if factors.prod = 1 then oracleModulusOneTime n s
        else foldedOracleTime (oracleLightKernelTime rawLength power fuel) [n,U,s,factors.prod])+35 : ℕ) : ℝ) ≤ _
      rw [if_pos he]
      exact hOne.trans (le_add_of_nonneg_left hNonneg)
    · have hTime := hc U hu hDeg factors hf hPool
      have hFuelEq : oracleLightNonunitFuel fuel [n,U,s,factors.prod] = fuel [n,U,s,factors.prod] := by
        change (if factors.prod = 1 then 0 else fuel [n,U,s,factors.prod]) = _
        rw [if_neg he]
      have hEq : foldedOracleTime (oracleLightKernelTime rawLength power (oracleLightNonunitFuel fuel))
          [n,U,s,factors.prod] =
          foldedOracleTime (oracleLightKernelTime rawLength power fuel) [n,U,s,factors.prod] := by
        simp only [foldedOracleTime,oracleLightKernelTime,hFuelEq]
      rw [hEq] at hTime
      have hOne : 1 ≤ (n : ℝ)^E :=
        Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
      have h35 : (35 : ℝ) ≤ 381*(n : ℝ)^E := by linarith
      change (((if factors.prod = 1 then oracleModulusOneTime n s
        else foldedOracleTime (oracleLightKernelTime rawLength power fuel) [n,U,s,factors.prod])+35 : ℕ) : ℝ) ≤ _
      rw [if_neg he,Nat.cast_add]
      exact add_le_add hTime h35
  refine hh.trans ((add_le_add_right hPay _).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]

/-- Modulus-one initialization is entirely native. Only the nonunit
raw branch needs a certified phase charge. -/
theorem fullFoldAPSP_of_nativeModulusOne {raw : List EndStatement.Instr}
    {power : ℕ} {fuel : List ℕ → ℕ} {δ : ℝ}
    (hSolve : SolvesN foldedScratchOracleTask (oracleLightKernelProgram raw power) 16
      (oracleLightKernelTime raw.length power fuel) (oracleLightKernelNeed raw.length power))
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel fuel) δ) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle (oracleLightModulusProgram_solves hSolve)
    (oracleLightModulusNeed_poly raw.length power)
  simpa only [OracleLightScheduledCharge,oraclePhaseRate,sub_zero] using
    oracleLightModulusTime_schedule raw.length power fuel hδ hδ₁ hFuel

/-- Dispatch unsupported moduli to the exact direct implementation.
The parity check shares the caller's free pointer. -/
def oracleParityDispatchBody (pMod pOdd pEven : ℕ) : Stmt :=
  .ite (v 0 <' v 6)
    (.call pEven [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
    (.call pMod [v 6,k 2,v 8] 9 ;;
      .ite (v 9 =' k 0)
        (.call pEven [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
        (.call pOdd [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0))

def oracleParityDispatchTime (n p oddTime evenTime : ℕ) : ℕ :=
  (if n < p then evenTime else emodTime p 2+(if Even p then evenTime else oddTime))+90

theorem oracleParityDispatch_meets {lim : Limits} {P : Program}
    {d entry pMod pOdd pEven fr oddTime evenTime : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleParityDispatchBody pMod pOdd pEven))
    (hm : P[pMod]? = some emodBody) (hMod : Emod.Pre lim 2 x.p fr)
    (hDepth : d < lim.depth)
    (hArgs : ∀ a ∈ oracleTask.args x ++ [(fr : ℤ)], |a| ≤ lim.word)
    (hOdd : ∀ mem, Kept μ mem fr → x.p ≤ x.n ∧ ¬ Even x.p →
      Meets lim P pOdd (d+1) (oracleTask.args x ++ [(fr : ℤ)]) mem
        oddTime (oracleTask.Post x μ fr))
    (hEven : ∀ mem, Kept μ mem fr → x.n < x.p ∨ Even x.p →
      Meets lim P pEven (d+1) (oracleTask.args x ++ [(fr : ℤ)]) mem
        evenTime (oracleTask.Post x μ fr)) :
    Meets lim P entry d (oracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleParityDispatchTime x.n x.p oddTime evenTime) (oracleTask.Post x μ fr) := by
  have hModWord := hMod.word
  have hr := emod_meets (d := d+1) (μ := μ) (x := (x.p : ℤ)) hm hMod
    (by rw [abs_of_nonneg (by positivity)])
  simp only [Int.natAbs_natCast] at hr
  have hArg (a : ℤ) (ha : a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ)) :=
    abs_le.mp (hArgs a (by simpa [oracleTask] using ha))
  have hN := hArg x.n (by simp)
  have hU := hArg x.U (by simp)
  have hAB := hArg x.ab (by simp)
  have hBC := hArg x.bc (by simp)
  have hAC := hArg x.ac (by simp)
  have hS := hArg x.s (by simp)
  have hP := hArg x.p (by simp)
  have hCnt := hArg x.cnt (by simp)
  have hFr := hArg fr (by simp)
  apply Meets.of_body he
  unfold oracleParityDispatchBody oracleParityDispatchTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr],μ⟩ _ _
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hBig : x.n < x.p := by exact_mod_cast (show (x.n : ℤ) < x.p from h)
    rw [if_pos hBig]
    exact Ends.callTo (hEven μ (fun _ _ => rfl) (.inl hBig)) (fun _ _ h => h)
      (by light_side [oracleTask]) hDepth (by light_time)
  · intro h
    have hSmall : x.p ≤ x.n := by
      have hh : ¬ (x.n : ℤ) < x.p := h
      exact_mod_cast le_of_not_gt hh
    rw [if_neg (not_lt_of_ge hSmall)]
    light_call hr with ret mem ⟨hRet,hKeep⟩
    have hParity : ret = 0 ↔ Even x.p := by
      rw [hRet,even_iff_two_dvd,← Int.natCast_dvd_natCast]
      exact ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩
    have hRetlo : 0 ≤ ret := hRet ▸ Int.emod_nonneg _ (by decide)
    have hRethi : ret < 2 := hRet ▸ Int.emod_lt_of_pos _ (by decide)
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have h0 : ret = 0 := h
      have hE := hParity.mp h0
      rw [if_pos hE]
      exact Ends.callTo (hEven mem hKeep (.inr hE)) (fun _ _ h => h)
        (by light_side [oracleTask]) hDepth (by light_time)
    · intro h
      have h0 : ret ≠ 0 := h
      have hO : ¬ Even x.p := fun he => h0 (hParity.mpr he)
      rw [if_neg hO]
      exact Ends.callTo (hOdd mem hKeep ⟨hSmall,hO⟩) (fun _ _ h => h)
        (by light_side [oracleTask]) hDepth (by light_time)

/-- On actual trials the direct branch is unreachable. The dispatch
charge is bounded by a linear term even with arbitrary input weights. -/
theorem oracleParityDispatch_scheduled_le {n p oddTime evenTime : ℕ}
    (hn : 1 ≤ n) (hp : p ≤ n) (hOdd : Odd p) :
    oracleParityDispatchTime n p oddTime evenTime ≤ oddTime+253*n := by
  have hRounds := emodRounds_le (M := 2) (Nat.le_refl p)
  have hLog := Nat.log_le_self 2 (p+1)
  have hNotEven : ¬ Even p := by
    rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := hOdd
    omega
  simp only [oracleParityDispatchTime,if_neg (not_lt_of_ge hp),if_neg hNotEven,emodTime]
  omega

def oracleParityTime (oddTime evenTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  oracleParityDispatchTime (pars[0]?.getD 0) (pars[3]?.getD 0) (oddTime pars) (evenTime pars)

def oracleParityNeed (oddNeed evenNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let o := oddNeed pars
  let e := evenNeed pars
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  { word := o.word+e.word+(n+U+s+5*p+25)
    cells := o.cells+e.cells+(p+3)
    depth := o.depth+e.depth+1 }

theorem oracleParityNeed_poly {oddNeed evenNeed : List ℕ → Need}
    (ho : PolyNeedN oddNeed) (he : PolyNeedN evenNeed) :
    PolyNeedN (oracleParityNeed oddNeed evenNeed) := by
  obtain ⟨a,k,ho⟩ := ho
  obtain ⟨b,j,he⟩ := he
  refine ⟨1+((1+(a+b))+6),(k+j)+1,fun ps => ?_⟩
  let Q := (ps.map (· + 1)).prod
  have hn : ps[0]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 0
  have hU : ps[1]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 1
  have hs : ps[2]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 2
  have hp : ps[3]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 3
  have hOver : ps[0]?.getD 0+ps[1]?.getD 0+ps[2]?.getD 0+5*(ps[3]?.getD 0)+25 ≤
      polyBound 6 1 ps := by
    change _ ≤ 64*Q^1
    rw [pow_one]
    omega
  have hCell : ps[3]?.getD 0+3 ≤ polyBound 6 1 ps := by
    change _ ≤ 64*Q^1
    rw [pow_one]
    omega
  have hDepth : 1 ≤ polyBound 6 1 ps := one_le_polyBound ..
  obtain ⟨how,hoc,hod⟩ := ho ps
  obtain ⟨hew,hec,hed⟩ := he ps
  exact ⟨add_le_polyBound (add_le_polyBound how hew) hOver,
    add_le_polyBound (add_le_polyBound hoc hec) hCell,
    add_le_polyBound (add_le_polyBound hod hed) hDepth⟩

/-- Both branches have the same upstream ABI. Their restricted
correctness proofs combine into an oracle valid at every modulus. -/
theorem oracleParityDispatch_solves {P : Program} {entry pMod pOdd pEven : ℕ}
    {oddTime evenTime : List ℕ → ℕ} {oddNeed evenNeed : List ℕ → Need}
    (he : P[entry]? = some (oracleParityDispatchBody pMod pOdd pEven))
    (hm : P[pMod]? = some emodBody)
    (hOdd : SolvesN (oracleTaskWhen (fun x => x.p ≤ x.n ∧ ¬ Even x.p)) P pOdd oddTime oddNeed)
    (hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P pEven evenTime evenNeed) :
    SolvesN oracleTask P entry (oracleParityTime oddTime evenTime) (oracleParityNeed oddNeed evenNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr hx hNeed
  let o := oddNeed (oracleTask.pars x)
  let e := evenNeed (oracleTask.pars x)
  have hw := hNeed.word
  change ((o.word+e.word+(x.n+x.U+x.s+5*x.p+25) : ℕ) : ℤ) ≤ lim.word at hw
  have hc := hNeed.cells
  change fr+(o.cells+e.cells+(x.p+3)) ≤ lim.space at hc
  have hd := hNeed.depth
  change d+(o.depth+e.depth+1) ≤ lim.depth at hd
  have hFree : fr ≤ lim.space := by omega
  have ho : o.Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr (by omega)).trans hw,by omega,hNeed.space,by omega⟩
  have he' : e.Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr (by omega)).trans hw,by omega,hNeed.space,by omega⟩
  have hMod : Emod.Pre lim 2 x.p fr := by
    have hl := Nat.log_le_self 2 (x.p+1)
    refine ⟨by decide,hNeed.space,?_,by omega⟩
    push_cast at hw
    exact (show (4 : ℤ)*x.p+4*2+16 ≤
      o.word+e.word+(x.n+x.U+x.s+5*x.p+25) by omega).trans hw
  have hArgs : ∀ a ∈ oracleTask.args x ++ [(fr : ℤ)], |a| ≤ lim.word := by
    intro a ha
    change a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hcnt := hx.belowCnt
    have hf := hNeed.space
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals first | exact (Int.ofNat_le.mpr (by omega)).trans hw |
      exact (Int.ofNat_le.mpr (by omega)).trans hf
  have hPre (mem : ℕ → ℤ) (hKeep : Kept μ mem fr) : x.Pre mem fr :=
    {hx with toPre := hx.toPre.keep hKeep}
  have hPost (mem : ℕ → ℤ) (hKeep : Kept μ mem fr) (ret : ℤ) (out : ℕ → ℤ)
      (h : oracleTask.Post x mem fr ret out) : oracleTask.Post x μ fr ret out :=
    ⟨h.1,fun i hi => (h.2 i hi).trans (hKeep i hi.1)⟩
  have hr := oracleParityDispatch_meets (getElem?_append_of_eq_some he R)
    (getElem?_append_of_eq_some hm R) hMod (by omega : d < lim.depth) hArgs
    (fun mem hk h => (hOdd.meets R x ⟨hPre mem hk,h⟩ ho).mono le_rfl (hPost mem hk))
    (fun mem hk h => (hEven.meets R x ⟨hPre mem hk,h⟩ he').mono le_rfl (hPost mem hk))
  obtain ⟨body,hb,hEnd⟩ := hr
  have heq := Option.some.inj (hb.symm.trans (getElem?_append_of_eq_some he R))
  subst body
  exact hEnd

/-- The arbitrary even-branch time disappears from every scheduled
charge. Parity checking fits the initialization term. -/
theorem oracleParityTime_schedule {oddTime evenTime : List ℕ → ℕ}
    (hOdd : OracleLightScheduledCharge oddTime 0) :
    OracleLightScheduledCharge (oracleParityTime oddTime evenTime) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hOdd threshold inflation degree hT hI
  have hPhase := fullFoldNativeTrialPhase_le threshold inflation degree hT hI (ε := 1/2)
    (by norm_num)
  refine ⟨C+253,by positivity,?_⟩
  filter_upwards [hCharge,hPhase,eventually_ge_atTop (1 : ℕ)] with n hTime hMod hn
  intro U hu hU s guard floor factors hLen hPool phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds := by exact_mod_cast hLen
  have hPhase' : phase+1/2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds by
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
    calc
      _ ≤ (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds)*fullFoldWitnessPrimeRounds+1/2 :=
        add_le_add_left hh _
      _ ≤ _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hp : factors.prod ≤ n := by
    have ha := (hMod (3*U) hU (by omega) factors hLen hPool).2
    have hb := Real.rpow_le_rpow_of_exponent_le hnR hPhase'
    rw [Real.rpow_one] at hb
    exact_mod_cast ha.trans hb
  have hOdd' := oracleLightScheduledProduct_odd threshold inflation U s fullFoldWitnessPrimeRounds
    hI hu factors hPool
  have hDispatch := oracleParityDispatch_scheduled_le
    (oddTime := oddTime [n,U,s,factors.prod]) (evenTime := evenTime [n,U,s,factors.prod])
    hn hp hOdd'
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  have hRate : (1 : ℝ) ≤ oraclePhaseRate phase i₀ := by
    norm_num [i₀,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : (253 : ℝ)*n ≤ ∑ i, 253*(n : ℝ)^oraclePhaseRate phase i := by
    have hr := Real.rpow_le_rpow_of_exponent_le hnR hRate
    rw [Real.rpow_one] at hr
    exact (mul_le_mul_of_nonneg_left hr (by norm_num)).trans
      (Finset.single_le_sum (f := fun i => 253*(n : ℝ)^oraclePhaseRate phase i)
        (fun _ _ => by positivity) (Finset.mem_univ i₀))
  simp only [sub_zero] at hTime ⊢
  have hDispatchR : (oracleParityTime oddTime evenTime [n,U,s,factors.prod] : ℝ) ≤
      (oddTime [n,U,s,factors.prod] : ℝ)+253*n := by
    change ((oracleParityDispatchTime n factors.prod _ _ : ℕ) : ℝ) ≤ _
    exact_mod_cast hDispatch
  refine hDispatchR.trans ((add_le_add (hTime U hu hU factors hLen hPool) hExtra).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl

/-- An exact even fallback and the charged odd solver implement the
unrestricted host interface and give the certified APSP bound. -/
theorem fullFoldAPSP_of_parityOracle {P : Program} {entry pMod pOdd pEven : ℕ}
    {oddTime evenTime : List ℕ → ℕ} {oddNeed evenNeed : List ℕ → Need}
    (he : P[entry]? = some (oracleParityDispatchBody pMod pOdd pEven))
    (hm : P[pMod]? = some emodBody)
    (hOdd : SolvesN (oracleTaskWhen (fun x => x.p ≤ x.n ∧ ¬ Even x.p)) P pOdd oddTime oddNeed)
    (hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P pEven evenTime evenNeed)
    (hOddNeed : PolyNeedN oddNeed) (hEvenNeed : PolyNeedN evenNeed)
    (hCharge : OracleLightScheduledCharge oddTime 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle (oracleParityDispatch_solves he hm hOdd hEven)
    (oracleParityNeed_poly hOddNeed hEvenNeed)
  simpa only [OracleLightScheduledCharge,oraclePhaseRate,sub_zero] using
    oracleParityTime_schedule (evenTime := evenTime) hCharge

end APSPResearch

end

/-! ### merged from `OracleLightCompleteEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def oracleLightFallbackProcedures : Program :=
  [oracleDirectTriangleBody 8, oracleDirectBlockBody 27, oracleDirectTickBody 12 28,
    oracleDirectFallbackBody 12 29, foldedOracleBody 30 9, oracleParityDispatchBody 8 26 31]

/-- One linked oracle with native unit initialization, the raw fast
branch for odd nonunit moduli, and the direct fallback for unsupported moduli. -/
def oracleLightCompleteProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  oracleLightModulusProgram raw power ++ oracleLightFallbackProcedures

theorem oracleDirectFallbackNeed_poly : PolyNeedN oracleDirectFallbackNeed := by
  refine ⟨6,3,fun ps => ?_⟩
  let Q := (ps.map (· + 1)).prod
  let n := ps[0]?.getD 0
  let U := ps[1]?.getD 0
  let p := ps[3]?.getD 0
  have hn : n+1 ≤ Q := oracleParam_le_prod ps 0
  have hU : U+1 ≤ Q := oracleParam_le_prod ps 1
  have hp : p+1 ≤ Q := oracleParam_le_prod ps 3
  have hq : 0 < Q := by omega
  have hQ : Q ≤ Q^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hq (by decide : 1 ≤ 3)
  have hN3 : n^3 ≤ Q^3 := Nat.pow_le_pow_left (by omega) 3
  have hNN : n*n ≤ Q^3 := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (show n ≤ Q by omega) 2).trans
      (Nat.pow_le_pow_right hq (by decide))
  have h1 : 1 ≤ Q^3 := by omega
  have hLog := Nat.log_le_self 2 (3*U+1)
  refine ⟨?_,?_,?_⟩
  · change max (n^3+n*n+3*n+2) (12*U+4*p+16) ≤ 64*Q^3
    exact max_le (by omega) (by omega)
  · change n^3+(Nat.log 2 (3*U+1)+2) ≤ 64*Q^3
    omega
  · change 4 ≤ 64*Q^3
    omega

/-- The fast branch is checked only where it is called. All other
moduli use the native paths. -/
theorem fullFoldAPSP_of_oddRawKernel {raw : List EndStatement.Instr} {power : ℕ}
    {fuel : List ℕ → ℕ} {δ : ℝ}
    (hp : 4 ≤ power) (hCode : OracleLightRawCodeFits raw power)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hRun : ∀ (x : OracleInst), 1 ≤ x.n → 1 ≤ x.U →
      1 ≤ x.s → x.s ≤ x.n → 1 < x.p → x.p ≤ x.n → Odd x.p → OracleLightMatrixData x →
      OracleLightRawExecution raw x (Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
        (fuel (oracleTask.pars x)))
    (hCharge : OracleLightScheduledCharge (oracleLightNonunitFuel fuel) δ) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  let P := oracleLightCompleteProgram raw power
  have hRaw := oracleLightKernelProgram_solves_when
    (guard := fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) (fuel := fuel) hp hCode
    (fun x hn hu hs hsn _ h hx => hRun x hn hu hs hsn h.2 h.1.1 (Nat.not_even_iff_odd.mp h.1.2) hx)
  have hOdd := (oracleLightModulusProgram_solves_when hRaw).append oracleLightFallbackProcedures
  have hFallback : SolvesN oracleTask P 31 (foldedOracleTime oracleDirectFallbackTime)
      (foldedOracleNeed oracleDirectFallbackNeed) :=
    oracleDirectFallback_solves (pEval := 30) (pCopy := 9) (pDiv := 12) (pTick := 29)
      (pBlock := 28) (pTriangle := 27) (pMod := 8) rfl rfl rfl rfl rfl rfl rfl rfl
  have hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P 31 (foldedOracleTime oracleDirectFallbackTime)
      (foldedOracleNeed oracleDirectFallbackNeed) := by
    obtain ⟨body,hBody,hEnds⟩ := hFallback
    exact ⟨body,hBody,fun R lim d x μ fr h need => hEnds R lim d x μ fr h.1 need⟩
  have hParity : P[32]? = some (oracleParityDispatchBody 8 26 31) := rfl
  have hEmod : P[8]? = some emodBody := rfl
  exact fullFoldAPSP_of_parityOracle hParity hEmod hOdd hEven
    (oracleLightModulusNeed_poly raw.length power) (foldedOracleNeed_poly oracleDirectFallbackNeed_poly)
    (oracleLightModulusTime_schedule raw.length power fuel hδ hδ₁ hCharge)

end APSPResearch

end

/-! ### merged from `OracleNativeModulusEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter

def oracleNativeModulusTime (manyTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  (if pars[3]?.getD 0 = 1 then oracleModulusOneTime (pars[0]?.getD 0) (pars[2]?.getD 0)
    else manyTime pars)+35

def oracleNativeModulusNeed (manyNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let base := manyNeed pars
  { base with word := base.word+(pars.map (·+1)).prod, depth := base.depth+3 }

theorem oracleNativeModulusNeed_poly {manyNeed : List ℕ → Need} (h : PolyNeedN manyNeed) :
    PolyNeedN (oracleNativeModulusNeed manyNeed) := by
  obtain ⟨s,k,h⟩ := h
  let k' := max k 1
  refine ⟨s+2,k',fun ps => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h ps
  let bound := polyBound s k' ps
  have hLe : polyBound s k ps ≤ bound := polyBound_mono le_rfl (le_max_left ..) ps
  have hProd : (ps.map (·+1)).prod ≤ bound := by
    exact (show (ps.map (·+1)).prod = polyBound 0 1 ps by simp [polyBound]).le.trans
      (polyBound_mono (Nat.zero_le _) (le_max_right ..) ps)
  have hOne : 1 ≤ bound := one_le_polyBound s k' ps
  have hUp : polyBound (s+2) k' ps = 4*bound := by
    rw [Nat.add_comm s 2, ← polyBound_mul s 2 k' ps]
    unfold bound
    omega
  change (manyNeed ps).word+(ps.map (·+1)).prod ≤ _ ∧
    (manyNeed ps).cells ≤ _ ∧ (manyNeed ps).depth+3 ≤ _
  rw [hUp]
  have hw' := hw.trans hLe
  have hc' := hc.trans hLe
  have hd' := hd.trans hLe
  omega

/-- For a native odd-modulus oracle, delegate the unit trial to the
existing exact zero-count entry. The native evaluator keeps its own clock. -/
theorem oracleNativeModulusDispatch_solves_when {P : Program}
    {entry pOne pMany pCount pBlock pFill : ℕ}
    {manyTime : List ℕ → ℕ} {manyNeed : List ℕ → Need} {guard : OracleInst → Prop}
    (he : P[entry]? = some (oracleModulusDispatchBody pOne pMany))
    (hOneCode : P[pOne]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hMany : SolvesN (oracleTaskWhen (fun x => guard x ∧ 1 < x.p)) P pMany manyTime manyNeed) :
    SolvesN (oracleTaskWhen guard) P entry (oracleNativeModulusTime manyTime)
      (oracleNativeModulusNeed manyNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr ⟨hx,hGuard⟩ hNeed
  let pars := oracleTask.pars x
  let B := (pars.map (·+1)).prod
  have hn : x.n+1 ≤ B := oracleParam_le_prod pars 0
  have hU : x.U+1 ≤ B := oracleParam_le_prod pars 1
  have hs : x.s+1 ≤ B := oracleParam_le_prod pars 2
  have hp : x.p+1 ≤ B := oracleParam_le_prod pars 3
  have hw := hNeed.word
  change ((manyNeed pars).word+B : ℕ) ≤ lim.word at hw
  have hB : (B : ℤ) ≤ lim.word := by push_cast at hw; omega
  have hc : fr+(manyNeed pars).cells ≤ lim.space := hNeed.cells
  have hd : d+((manyNeed pars).depth+3) ≤ lim.depth := hNeed.depth
  have hGenNeed : (manyNeed pars).Ok lim fr (d+1) :=
    ⟨(by push_cast at hw; omega),hc,hNeed.space,by omega⟩
  have hFree : fr ≤ lim.space := by omega
  have hFreeW : (fr : ℤ) ≤ lim.word := (by exact_mod_cast hFree : (fr : ℤ) ≤ lim.space).trans hNeed.space
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hArgs : ∀ a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ), |a| ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hcnt := hx.belowCnt
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals omega
  have hh := oracleModulusDispatch_meets (getElem?_append_of_eq_some he R)
    (getElem?_append_of_eq_some hOneCode R) (getElem?_append_of_eq_some hCount R)
    (getElem?_append_of_eq_some hBlock R) (getElem?_append_of_eq_some hFill R)
    (fun hp => hMany.meets R x ⟨hx,hGuard,hp⟩ hGenNeed)
    hx hNeed.space hFree hOne (by omega) hArgs
  obtain ⟨body,hb,hEnds⟩ := hh
  have hEq := Option.some.inj (hb.symm.trans (getElem?_append_of_eq_some he R))
  subst body
  exact hEnds

/-- The native unit branch fits the same normalization charge as the
raw-code entry, with no interpreter overhead on the nonunit call. -/
theorem oracleNativeModulusTime_schedule {manyTime : List ℕ → ℕ}
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel manyTime) 0) :
    OracleLightScheduledCharge (oracleNativeModulusTime manyTime) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hFuel threshold inflation degree hT hI
  refine ⟨C+381,by positivity,?_⟩
  filter_upwards [hCharge,eventually_ge_atTop (1 : ℕ)] with n hc hn
  intro U hu hDeg s guard floor factors hf hPool phase
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  let E := 3-fullFoldWitnessBlockExponent
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : E ≤ oraclePhaseRate phase i₀ := by
    norm_num [E,i₀,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPay : 381*(n : ℝ)^E ≤ ∑ i, 381*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by norm_num)).trans
    exact Finset.single_le_sum (f := fun i => 381*(n : ℝ)^oraclePhaseRate phase i)
      (fun _ _ => by positivity) (Finset.mem_univ i₀)
  have hOne := oracleLightModulusOne_charge hn
  have hT : (oracleNativeModulusTime manyTime [n,U,s,factors.prod] : ℝ) ≤
      (oracleLightNonunitFuel manyTime [n,U,s,factors.prod] : ℝ)+381*(n : ℝ)^E := by
    by_cases hp : factors.prod = 1
    · simpa [oracleNativeModulusTime,oracleLightNonunitFuel,hp,s] using hOne
    · have h35 : (35 : ℝ) ≤ 381*(n : ℝ)^E := by
        have hbase : 1 ≤ (n : ℝ)^E :=
          Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
        nlinarith
      simpa [oracleNativeModulusTime,oracleLightNonunitFuel,hp,Nat.cast_add] using
        add_le_add (le_rfl : (manyTime [n,U,s,factors.prod] : ℝ) ≤ _) h35
  simp only [sub_zero] at hc ⊢
  refine hT.trans ((add_le_add (hc U hu hDeg factors hf hPool) hPay).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl

/-- Append the existing payload copy, modulus-one initializer, and
general direct fallback to a native scratch evaluator. -/
def oracleNativeCompleteProcedures (base pEval : ℕ) : Program :=
  [copyBody,foldedOracleBody pEval base,
    walshRuntimeBlockCountBody,oracleOneFillBody,oracleOneBlockBody (base+3),
    oracleModulusOneBody (base+2) (base+4),oracleModulusDispatchBody (base+5) (base+1),
    emodBody,divBody,oracleDirectTriangleBody (base+7),oracleDirectBlockBody (base+9),
    oracleDirectTickBody (base+8) (base+10),oracleDirectFallbackBody (base+8) (base+11),
    foldedOracleBody (base+12) base,oracleParityDispatchBody (base+7) (base+6) (base+13)]

def oracleNativeCompleteProgram (core : Program) (pEval : ℕ) : Program :=
  core ++ oracleNativeCompleteProcedures core.length pEval

private theorem oracleNativeCompleteProgram_get (core : Program) (pEval i : ℕ) :
    (oracleNativeCompleteProgram core pEval)[core.length+i]? =
      (oracleNativeCompleteProcedures core.length pEval)[i]? := by
  unfold oracleNativeCompleteProgram
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem oracleNativeCompleteProgram_solves {core : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (hEval : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      core pEval evalTime evalNeed) :
    SolvesN oracleTask (oracleNativeCompleteProgram core pEval) (core.length+14)
      (oracleParityTime (oracleNativeModulusTime (foldedOracleTime evalTime))
        (foldedOracleTime oracleDirectFallbackTime))
      (oracleParityNeed (oracleNativeModulusNeed (foldedOracleNeed evalNeed))
        (foldedOracleNeed oracleDirectFallbackNeed)) := by
  let base := core.length
  let P := oracleNativeCompleteProgram core pEval
  have hCopy : P[base]? = some copyBody := by
    simpa [P,base,oracleNativeCompleteProcedures] using oracleNativeCompleteProgram_get core pEval 0
  have hLift : P[base+1]? = some (foldedOracleBody pEval base) :=
    (oracleNativeCompleteProgram_get core pEval 1).trans rfl
  have hFast := foldedOracle_solves_when (hEval.append (oracleNativeCompleteProcedures base pEval)) hCopy hLift
  have hUnit := oracleNativeModulusDispatch_solves_when
    ((oracleNativeCompleteProgram_get core pEval 6).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 5).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 2).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 4).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 3).trans rfl) hFast
  have hEmod : P[base+7]? = some emodBody := (oracleNativeCompleteProgram_get core pEval 7).trans rfl
  have hFallback := oracleDirectFallback_solves (entry := base+13) (pEval := base+12)
    ((oracleNativeCompleteProgram_get core pEval 12).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 8).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 11).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 10).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 9).trans rfl)
    hEmod hCopy ((oracleNativeCompleteProgram_get core pEval 13).trans rfl)
  have hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P (base+13)
      (foldedOracleTime oracleDirectFallbackTime) (foldedOracleNeed oracleDirectFallbackNeed) := by
    obtain ⟨body,hBody,hEnds⟩ := hFallback
    exact ⟨body,hBody,fun R lim d x μ fr h need => hEnds R lim d x μ fr h.1 need⟩
  exact oracleParityDispatch_solves ((oracleNativeCompleteProgram_get core pEval 14).trans rfl)
    hEmod hUnit hEven

/-- The payload copy and call overhead fit term two without any power
loss for the already native scratch evaluator. -/
theorem oracleNativeFoldedTime_schedule {evalTime : List ℕ → ℕ}
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel evalTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (foldedOracleTime evalTime)) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hFuel threshold inflation degree hT hI
  refine ⟨C+53,by positivity,?_⟩
  filter_upwards [hCharge,eventually_ge_atTop (1 : ℕ)] with n hc hn
  intro U hu hDeg s guard floor factors hLen hPool phase
  let E := 3-fullFoldWitnessBlockExponent
  let term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : E ≤ oraclePhaseRate phase term := by
    norm_num [E,term,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : 53*(n : ℝ)^E ≤ ∑ i, 53*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by norm_num)).trans
    exact Finset.single_le_sum (f := fun i => 53*(n : ℝ)^oraclePhaseRate phase i)
      (fun _ _ => by positivity) (Finset.mem_univ term)
  have hPayload := oracleLightBlockPayload_le hn
  have hOne : 1 ≤ (n : ℝ)^E :=
    Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
  have hCopy : ((16*((n+s-1)/s*(n*n))+21 : ℕ) : ℝ) ≤ 53*(n : ℝ)^E := by
    change (((n+s-1)/s : ℕ) : ℝ)*(n : ℝ)^2 ≤ 2*(n : ℝ)^E at hPayload
    push_cast
    nlinarith only [hPayload,hOne]
  have hLift :
      (oracleLightNonunitFuel (foldedOracleTime evalTime) [n,U,s,factors.prod] : ℝ) ≤
        (oracleLightNonunitFuel evalTime [n,U,s,factors.prod] : ℝ)+53*(n : ℝ)^E := by
    by_cases hp : factors.prod = 1
    · simp [oracleLightNonunitFuel,hp]
      positivity
    · have hCount : foldedOracleTime evalTime [n,U,s,factors.prod] =
          evalTime [n,U,s,factors.prod]+(16*((n+s-1)/s*(n*n))+21) := by
        unfold foldedOracleTime copyTime
        change evalTime [n,U,s,factors.prod]+(16*((n+s-1)/s*(n*n))+6)+15 = _
        omega
      simp only [oracleLightNonunitFuel,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some,if_neg hp,hCount,Nat.cast_add]
      simpa only [Nat.cast_add] using add_le_add (le_rfl : (evalTime [n,U,s,factors.prod] : ℝ) ≤ _) hCopy
  simp only [sub_zero] at hc ⊢
  refine hLift.trans ((add_le_add (hc U hu hDeg factors hLen hPool) hExtra).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl

/-- A proved native evaluator for odd nonunit calls, with its charged
clock, is sufficient for all input moduli and the APSP endpoint. -/
theorem fullFoldAPSP_of_nativeOddScratch {core : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (hEval : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      core pEval evalTime evalNeed)
    (hNeed : PolyNeedN evalNeed)
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel evalTime) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle (oracleNativeCompleteProgram_solves hEval)
    (oracleParityNeed_poly (oracleNativeModulusNeed_poly (foldedOracleNeed_poly hNeed))
      (foldedOracleNeed_poly oracleDirectFallbackNeed_poly))
  simpa only [OracleLightScheduledCharge,oraclePhaseRate,sub_zero] using
    oracleParityTime_schedule (evenTime := foldedOracleTime oracleDirectFallbackTime)
      (oracleNativeModulusTime_schedule (oracleNativeFoldedTime_schedule hFuel))

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalGuardDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- This is the regime needed by the physical middle geometry. Calls
outside it can use the exact direct counter. -/
def oracleLightPhysicalTrialFits (cutoff n s p : ℕ) : Prop :=
  cutoff ≤ n ∧ (s*p)^4 ≤ n

instance (cutoff n s p : ℕ) : Decidable (oracleLightPhysicalTrialFits cutoff n s p) :=
  inferInstanceAs (Decidable (cutoff ≤ n ∧ (s*p)^4 ≤ n))

/-- The checked geometric precondition yields the precise packed middle
bound needed by the count finisher, even outside the prime schedule. -/
theorem oracleLightPhysicalTrialFits_middle {cutoff n s p : ℕ} (hCut : 4 ≤ cutoff)
    (hFit : oracleLightPhysicalTrialFits cutoff n s p) :
    3*Nat.clog 4 (s*p) ≤ Nat.log 2 n+1 := by
  let L := Nat.log 2 n+1
  have hL : 3 ≤ L := by
    have h := Nat.log_mono_right (b := 2) (hCut.trans hFit.1)
    change Nat.log 2 4 ≤ Nat.log 2 n at h
    have hC : Nat.log 2 4 = 2 := by decide
    unfold L
    omega
  have hDepth : s*p ≤ 4^(L/3) := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (calc
    _ ≤ n := hFit.2
    _ ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) n).le
    _ ≤ 2^(2*(L/3)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4^(L/3))^4 := by simp only [pow_mul]; rfl)
  have hM := (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr hDepth
  change 3*Nat.clog 4 (s*p) ≤ L
  omega

private def physicalDispatchArgs : List Expr := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7]

def oracleLightPhysicalGuardDispatchBody (cutoff pFast pFallback : ℕ) : Stmt :=
  .ite (v 0 <' k cutoff)
    (.call pFallback physicalDispatchArgs 0)
    (.set 8 (v 5 *' v 6) ;;
      .set 8 (v 8 *' v 8) ;;
      .set 8 (v 8 *' v 8) ;;
      .ite (v 0 <' v 8) (.call pFallback physicalDispatchArgs 0) (.call pFast physicalDispatchArgs 0))

def oracleLightPhysicalGuardDispatchTime (cutoff : ℕ) (fast fallback : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  (if oracleLightPhysicalTrialFits cutoff (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)
    then fast pars else fallback pars)+80

theorem oracleLightPhysicalGuardDispatchTime_of_fits
    {cutoff : ℕ} {fast fallback : List ℕ → ℕ} {x : OracleInst}
    (hFit : oracleLightPhysicalTrialFits cutoff x.n x.s x.p) :
    oracleLightPhysicalGuardDispatchTime cutoff fast fallback (foldedScratchOracleTask.pars x) =
      fast (foldedScratchOracleTask.pars x) + 80 := by
  unfold oracleLightPhysicalGuardDispatchTime
  change (if oracleLightPhysicalTrialFits cutoff x.n x.s x.p then _ else _) + 80 = _
  rw [if_pos hFit]

def oracleLightPhysicalGuardDispatchNeed (cutoff : ℕ) (fast fallback : List ℕ → Need)
    (pars : List ℕ) : Need :=
  let f := fast pars
  let g := fallback pars
  { word := max (max f.word g.word) (max cutoff ((pars.map (·+1)).prod^8))
    cells := max f.cells g.cells
    depth := max f.depth g.depth+1 }

theorem oracleLightPhysicalGuardDispatchNeed_poly (cutoff : ℕ) {fast fallback : List ℕ → Need}
    (hF : PolyNeedN fast) (hG : PolyNeedN fallback) :
    PolyNeedN (oracleLightPhysicalGuardDispatchNeed cutoff fast fallback) := by
  obtain ⟨a,b,ha⟩ := hF
  obtain ⟨c,e,hc⟩ := hG
  let s := max (max a c) cutoff
  let k := max (max b e) 8
  refine ⟨s+1,k,fun ps => ?_⟩
  let B := polyBound s k ps
  have hFast := polyBound_mono (show a ≤ s by unfold s; exact (le_max_left _ _).trans (le_max_left _ _))
    (show b ≤ k by unfold k; exact (le_max_left _ _).trans (le_max_left _ _)) ps
  have hFallback := polyBound_mono (show c ≤ s by unfold s; exact (le_max_right _ _).trans (le_max_left _ _))
    (show e ≤ k by unfold k; exact (le_max_right _ _).trans (le_max_left _ _)) ps
  have hCut : cutoff ≤ B := by
    refine (Nat.lt_two_pow_self (n := cutoff)).le.trans ?_
    have h := polyBound_mono (show cutoff ≤ s from le_max_right (max a c) cutoff)
      (Nat.zero_le k) ps
    simpa [B,polyBound] using h
  have hQ : (ps.map (·+1)).prod^8 ≤ B := by
    have h := polyBound_mono (Nat.zero_le s) (show 8 ≤ k from le_max_right (max b e) 8) ps
    simpa [B,polyBound] using h
  have hB : B ≤ polyBound (s+1) k ps := polyBound_mono (by omega) le_rfl ps
  have hD : B+1 ≤ polyBound (s+1) k ps := by
    rw [Nat.add_comm s 1,← polyBound_mul]
    have := one_le_polyBound s k ps
    change _ ≤ 2*B
    omega
  obtain ⟨hfW,hfC,hfD⟩ := ha ps
  obtain ⟨hgW,hgC,hgD⟩ := hc ps
  exact ⟨(max_le (max_le (hfW.trans hFast) (hgW.trans hFallback)) (max_le hCut hQ)).trans hB,
    (max_le (hfC.trans hFast) (hgC.trans hFallback)).trans hB,
    (Nat.add_le_add_right (max_le (hfD.trans hFast) (hgD.trans hFallback)) 1).trans hD⟩

set_option maxHeartbeats 1500000 in
theorem oracleLightPhysicalGuardDispatch_solves
    {P : Program} {entry pFast pFallback cutoff : ℕ} {guard : OracleInst → Prop}
    {fast fallback : List ℕ → ℕ} {fastNeed fallbackNeed : List ℕ → Need}
    (he : P[entry]? = some (oracleLightPhysicalGuardDispatchBody cutoff pFast pFallback))
    (hf : SolvesN (foldedScratchOracleTaskWhen
      (fun x => guard x ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p)) P pFast fast fastNeed)
    (hg : SolvesN foldedScratchOracleTask P pFallback fallback fallbackNeed) :
    SolvesN (foldedScratchOracleTaskWhen guard) P entry
      (oracleLightPhysicalGuardDispatchTime cutoff fast fallback)
      (oracleLightPhysicalGuardDispatchNeed cutoff fastNeed fallbackNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x mem fr hPre hNeed
  let ps := foldedScratchOracleTask.pars x
  let Q := (ps.map (·+1)).prod
  have hWd : ((max (max (fastNeed ps).word (fallbackNeed ps).word) (max cutoff (Q^8)) : ℕ) : ℤ) ≤ lim.word :=
    hNeed.word
  have hCells : fr+max (fastNeed ps).cells (fallbackNeed ps).cells ≤ lim.space := hNeed.cells
  have hDep : d+(max (fastNeed ps).depth (fallbackNeed ps).depth+1) ≤ lim.depth := hNeed.depth
  have hFD := le_max_left (fastNeed ps).depth (fallbackNeed ps).depth
  have hGD := le_max_right (fastNeed ps).depth (fallbackNeed ps).depth
  have hDepth : d < lim.depth := by omega
  have hF : (fastNeed ps).Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr ((le_max_left (fastNeed ps).word _).trans (le_max_left _ _))).trans hWd,
      (Nat.add_le_add_left (le_max_left (fastNeed ps).cells _) _).trans hCells,hNeed.space,by omega⟩
  have hG : (fallbackNeed ps).Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr ((le_max_right _ (fallbackNeed ps).word).trans (le_max_left _ _))).trans hWd,
      (Nat.add_le_add_left (le_max_right _ (fallbackNeed ps).cells) _).trans hCells,hNeed.space,by omega⟩
  have hSlow := hg.meets R x hPre.1 hG
  have hCut : (cutoff : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_left cutoff _).trans (le_max_right _ _))).trans hWd
  have hQ : ((Q^8 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_right _ (Q^8)).trans (le_max_right _ _))).trans hWd
  have hs : x.s ≤ Q := by
    have h := oracleParam_le_prod ps 2
    change x.s+1 ≤ Q at h
    omega
  have hp : x.p ≤ Q := by
    have h := oracleParam_le_prod ps 3
    change x.p+1 ≤ Q at h
    omega
  have hOne : 1 ≤ Q := hs.trans' hPre.1.2.1
  have hProd : x.s*x.p ≤ Q^2 := by rw [pow_two]; exact Nat.mul_le_mul hs hp
  have hSquare : (x.s*x.p)^2 ≤ Q^4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hProd 2
  have hFourth : (x.s*x.p)^4 ≤ Q^8 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hProd 4
  have h1 : (x.s : ℤ)*x.p ≤ lim.word :=
    (by exact_mod_cast hProd.trans (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 2 ≤ 8)) :
      (x.s : ℤ)*x.p ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  have h2 : ((x.s : ℤ)*x.p)^2 ≤ lim.word :=
    (by exact_mod_cast hSquare.trans (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 4 ≤ 8)) :
      ((x.s : ℤ)*x.p)^2 ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  have h4 : ((x.s : ℤ)*x.p)^4 ≤ lim.word := (by exact_mod_cast hFourth :
    ((x.s : ℤ)*x.p)^4 ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  let l : List ℤ := [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr]
  let t := (if oracleLightPhysicalTrialFits cutoff x.n x.s x.p then fast ps else fallback ps)+80
  change Ends lim (P++R) d (oracleLightPhysicalGuardDispatchBody cutoff pFast pFallback)
    ⟨frame l,mem⟩ t (fun out => foldedScratchOracleTask.Post x mem fr (out.loc 0) out.mem)
  unfold oracleLightPhysicalGuardDispatchBody
  refine Ends.iteLast ?_ ?_ (by light_side [l]) (by unfold t; light_time)
  · intro hBranch
    have hSmall : x.n < cutoff := by simpa [Cond.Holds,Expr.val,frame,l] using hBranch
    have hSkip : ¬ oracleLightPhysicalTrialFits cutoff x.n x.s x.p := fun h => (Nat.not_le_of_gt hSmall) h.1
    unfold t
    rw [if_neg hSkip]
    exact Ends.callTo hSlow (fun _ _ h => by simpa [l,setLocal] using h) (by light_side [l,physicalDispatchArgs,foldedScratchOracleTask])
      hDepth (by light_time [physicalDispatchArgs,ps])
  · intro hBranch
    have hLarge : cutoff ≤ x.n := by simpa [Cond.Holds,Expr.val,frame,l] using hBranch
    have h1lo : 0 ≤ (x.s : ℤ)*x.p := by positivity
    have h2lo : 0 ≤ ((x.s : ℤ)*x.p)^2 := by positivity
    have h4lo : 0 ≤ ((x.s : ℤ)*x.p)^4 := by positivity
    light_set ((x.s : ℤ)*x.p) using l
    have hMulSquare : (x.s : ℤ)*x.p*((x.s : ℤ)*x.p) = ((x.s : ℤ)*x.p)^2 := by ring
    light_set (((x.s : ℤ)*x.p)^2) using l,hMulSquare
    have hSquareSquare : ((x.s : ℤ)*x.p)^2*((x.s : ℤ)*x.p)^2 = ((x.s : ℤ)*x.p)^4 := by ring
    have hAbs := abs_of_nonneg h1lo
    light_set (((x.s : ℤ)*x.p)^4) using l,hSquareSquare,hAbs
    refine Ends.iteLast ?_ ?_ (by light_side [l]) (by unfold t; light_time)
    · intro hBranch
      have hLargeProduct : x.n < (x.s*x.p)^4 := by
        exact_mod_cast (by simpa [Cond.Holds,Expr.val,frame,setLocal,l] using hBranch :
          (x.n : ℤ) < ((x.s : ℤ)*x.p)^4)
      have hSkip : ¬ oracleLightPhysicalTrialFits cutoff x.n x.s x.p :=
        fun h => (Nat.not_le_of_gt hLargeProduct) h.2
      unfold t
      rw [if_neg hSkip]
      exact Ends.callTo hSlow (fun _ _ h => by simpa [l,setLocal] using h) (by light_side [l,physicalDispatchArgs,foldedScratchOracleTask])
        hDepth (by light_time [physicalDispatchArgs,ps])
    · intro hBranch
      have hFit : oracleLightPhysicalTrialFits cutoff x.n x.s x.p := ⟨hLarge,by
        exact_mod_cast (by simpa [Cond.Holds,Expr.val,frame,setLocal,l] using hBranch :
          ((x.s : ℤ)*x.p)^4 ≤ (x.n : ℤ))⟩
      have hRun : Meets lim (P++R) pFast (d+1) (foldedScratchOracleTask.args x ++ [(fr : ℤ)])
          mem (fast ps) (foldedScratchOracleTask.Post x mem fr) :=
        hf.meets R x ⟨hPre.1,hPre.2,hFit⟩ hF
      unfold t
      rw [if_pos hFit]
      exact Ends.callTo hRun (fun _ _ h => by simpa [l,setLocal] using h)
        (by light_side [l,physicalDispatchArgs,foldedScratchOracleTaskWhen,foldedScratchOracleTask])
        hDepth (by light_time [physicalDispatchArgs,ps])

open Filter in
/-- The schedule keeps the fourth power of the block size times the trial modulus within the input size. -/
theorem oracleLightHostPhysicalTrialFourth_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∀ᶠ n : ℕ in atTop, ∀ (U p : ℕ) (factors : List ℕ),
      1 ≤ U → 3*U ≤ n^degree → p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
        (scheduleCutoffGuard threshold inflation (3*U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds))) → (fullFoldWitnessBlock n*p)^4 ≤ n := by
  let ε : ℝ := 1/100
  filter_upwards [fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation
    (ε := ε) (by norm_num [ε]),eventually_ge_atTop (256 : ℕ)] with n hMod hn
  intro U p factors hU hDegree hProd hLen hPool
  let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hPhase : phase ≤ fullFoldWitnessBlockExponent := calc
    _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (by unfold fullFoldWitnessBlockExponent; positivity)
    _ = _ := by norm_num [fullFoldWitnessPrimeRounds,fullFoldWitnessBlockExponent]
  have hsR : (fullFoldWitnessBlock n : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
     (fullFoldWitnessBlock_bounds hn1).2.1
  have hpR : (p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    ((Nat.cast_le (α := ℝ)).mpr hProd).trans (hMod (3*U) hDegree (by omega) factors hLen hPool).2
  have hTwo : (2 : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) := calc
    _ = (2 : ℝ)^(8*(1/8) : ℝ) := by norm_num
    _ = (256 : ℝ)^(1/8 : ℝ) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),show (8 : ℝ) = (8 : ℕ) from rfl,Real.rpow_natCast]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have hMul : ((fullFoldWitnessBlock n*p : ℕ) : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := calc
    _ ≤ (2*(n : ℝ)^fullFoldWitnessBlockExponent)*((n : ℝ)^(phase+ε)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hsR hpR (by positivity) (by positivity)
    _ ≤ ((n : ℝ)^(1/8 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent)*((n : ℝ)^(phase+ε)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (by positivity)) (by positivity)
    _ = (n : ℝ)^(1/8+fullFoldWitnessBlockExponent+(phase+ε)) := by
      simp only [Real.rpow_add hnPos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by
      norm_num [ε,fullFoldWitnessBlockExponent] at hPhase ⊢
      linarith)
  have hFourth : (fullFoldWitnessBlock n*p)^4 ≤ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (fullFoldWitnessBlock n*p)) hMul 4
    have hPower : ((n : ℝ)^(1/4 : ℝ))^4 = n := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hnPos.le]
      norm_num
    rw [hPower] at h
    exact_mod_cast h
  exact hFourth

open Filter in
/-- The direct fallback is never charged on sufficiently large scheduled
instances. The guard's constant cost is absorbed by the existing phase charge. -/
theorem oracleLightPhysicalGuardDispatch_charge (cutoff : ℕ)
    {fast fallback : List ℕ → ℕ}
    (hFast : OracleLightScheduledCharge (oracleLightNonunitFuel fast) 0) :
    OracleLightScheduledCharge
      (oracleLightNonunitFuel (oracleLightPhysicalGuardDispatchTime cutoff fast fallback)) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hFast⟩ := hFast threshold inflation degree hThreshold hInflation
  refine ⟨C+80,by positivity,?_⟩
  filter_upwards [hFast, oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation, eventually_ge_atTop (max cutoff 1)] with n hFast hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  by_cases hUnit : factors.prod = 1
  · change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_pos hUnit, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have hFit : oracleLightPhysicalTrialFits cutoff n s factors.prod :=
      ⟨(le_max_left _ _).trans hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩
    have hBase := hFast U hU hDegree factors hLen hPool
    change ((if factors.prod = 1 then 0 else fast [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hBase
    rw [if_neg hUnit] at hBase
    change ((if factors.prod = 1 then 0 else
      (if oracleLightPhysicalTrialFits cutoff n s factors.prod then fast [n,U,s,factors.prod]
        else fallback [n,U,s,factors.prod])+80 : ℕ) : ℝ) ≤ _
    rw [if_neg hUnit,if_pos hFit]
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hRate : 0 ≤ oraclePhaseRate phase slot-0 := by
      dsimp [oraclePhaseRate,slot,savedFullFoldPhaseSavings]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hOne := Real.one_le_rpow
      (by exact_mod_cast (le_max_right cutoff 1 |>.trans hn) : (1 : ℝ) ≤ n) hRate
    have hOver : (80 : ℝ) ≤ ∑ i, 80*(n : ℝ)^(oraclePhaseRate phase i-0) :=
      (by linarith only [hOne] : (80 : ℝ) ≤ 80*(n : ℝ)^(oraclePhaseRate phase slot-0)).trans
        (Finset.single_le_sum (f := fun i => (80 : ℝ)*(n : ℝ)^(oraclePhaseRate phase i-0))
          (fun _ _ => by positivity) (Finset.mem_univ slot))
    push_cast
    simpa only [add_mul,Finset.sum_add_distrib] using add_le_add hBase hOver

/-- Link the geometric guard to the existing direct counter and its
arithmetic routines. The fast solver stays at its original entry. -/
def oracleLightPhysicalGuardProcedures (base cutoff pFast : ℕ) : Program :=
  [emodBody, divBody, oracleDirectTriangleBody base, oracleDirectBlockBody (base+2),
    oracleDirectTickBody (base+1) (base+3), oracleDirectFallbackBody (base+1) (base+4),
    oracleLightPhysicalGuardDispatchBody cutoff pFast (base+5)]

def oracleLightPhysicalGuardProgram (core : Program) (cutoff pFast : ℕ) : Program :=
  core ++ oracleLightPhysicalGuardProcedures core.length cutoff pFast

private theorem oracleLightPhysicalGuardProgram_get (core : Program) (cutoff pFast i : ℕ) :
    (oracleLightPhysicalGuardProgram core cutoff pFast)[core.length+i]? =
      (oracleLightPhysicalGuardProcedures core.length cutoff pFast)[i]? := by
  unfold oracleLightPhysicalGuardProgram
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem oracleLightPhysicalGuardProgram_solves
    {core : Program} {cutoff pFast : ℕ} {guard : OracleInst → Prop}
    {fast : List ℕ → ℕ} {need : List ℕ → Need}
    (hFast : SolvesN (foldedScratchOracleTaskWhen
      (fun x => guard x ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p)) core pFast fast need) :
    SolvesN (foldedScratchOracleTaskWhen guard)
      (oracleLightPhysicalGuardProgram core cutoff pFast) (core.length+6)
      (oracleLightPhysicalGuardDispatchTime cutoff fast oracleDirectFallbackTime)
      (oracleLightPhysicalGuardDispatchNeed cutoff need oracleDirectFallbackNeed) := by
  have hSlot := oracleLightPhysicalGuardProgram_get core cutoff pFast
  exact oracleLightPhysicalGuardDispatch_solves ((hSlot 6).trans rfl)
    (hFast.append (oracleLightPhysicalGuardProcedures core.length cutoff pFast))
    (oracleDirectFallback_scratch_solves ((hSlot 5).trans rfl) ((hSlot 1).trans rfl)
      ((hSlot 4).trans rfl) ((hSlot 3).trans rfl) ((hSlot 2).trans rfl) ((hSlot 0).trans rfl))

theorem fullFoldAPSP_of_physicalGuardProgram
    {core : Program} {cutoff pFast : ℕ} {fast : List ℕ → ℕ} {need : List ℕ → Need}
    (hFast : SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      core pFast fast need)
    (hNeed : PolyNeedN need)
    (hCharge : OracleLightScheduledCharge (oracleLightNonunitFuel fast) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_nativeOddScratch (oracleLightPhysicalGuardProgram_solves hFast)
    (oracleLightPhysicalGuardDispatchNeed_poly cutoff hNeed oracleDirectFallbackNeed_poly)
    (oracleLightPhysicalGuardDispatch_charge cutoff hCharge)

end APSPResearch

end

/-! ### merged from `OracleLightKernelBootstrap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- Read obligations of a straight-line raw fragment. -/
def OracleWordStraightReads {w : ℕ} :
    List Instr → (ℤ → BitVec w) → Set ℤ → Prop
  | [], _, _ => True
  | i::is, mem, ready =>
    OracleWordReadsInitialized mem ready i ∧
      OracleWordStraightReads is (effect i mem) (oracleWordInitializedAfter mem ready i)

def oracleWordStraightInitialized {w : ℕ} :
    List Instr → (ℤ → BitVec w) → Set ℤ → Set ℤ
  | [], _, ready => ready
  | i::is, mem, ready =>
    oracleWordStraightInitialized is (effect i mem) (oracleWordInitializedAfter mem ready i)

/-- Check a straight-line initialization fragment independently of its
address in the eventual kernel. -/
theorem oracleWordStraight_initialization {w : ℕ} {raw code : List Instr} {pc : ℕ}
    {mem : ℤ → BitVec w} {ready : Set ℤ}
    (hCode : CodeAt raw pc code) (hStraight : ∀ i ∈ code, Straight i)
    (hReads : OracleWordStraightReads code mem ready) :
    OracleWordInitializationTrace raw code.length ⟨pc,mem⟩ ready
      (oracleWordStraightInitialized code mem ready) := by
  induction code generalizing pc mem ready with
  | nil => rfl
  | cons i is ih =>
    have hStep : step raw (⟨pc,mem⟩ : Cfg w) = .inl ⟨pc+1,effect i mem⟩ := by
      have h := steps_straight (P := raw) [i] pc mem (hCode.left (l₂ := is))
        (by intro j hj; simpa using hStraight j (by simpa using Or.inl (List.mem_singleton.mp hj)))
      obtain ⟨next,hs,he⟩ := h
      obtain rfl : next = ⟨pc+[i].length,effects [i] mem⟩ := he
      exact hs
    refine ⟨hCode.head ▸ hReads.1,fun next hNext => ?_⟩
    have hEq : next = ⟨pc+1,effect i mem⟩ := Sum.inl.inj (hNext.symm.trans hStep)
    subst next
    simpa only [hCode.head,oracleWordStraightInitialized] using
      ih hCode.tail (fun j hj => hStraight j (List.mem_cons_of_mem _ hj)) hReads.2

/-- The device-independent oracle input prelude initializes the borrowed
compiler constants and derives the operand, output and scratch
addresses from the two loader length words. -/
def oracleLightKernelBootstrap : List Instr :=
  headStraight ++
  [.one 89, .add 89 89 89, .add 89 89 89, .add 89 89 89, .add 89 89 89,
   .add 89 89 89, .add 89 89 89, .add 89 89 89,
   .add 90 89 87, .add 91 90 87, .add 92 91 87, .add 93 92 88]

private theorem oracleLightKernelBootstrap_straight :
    ∀ i ∈ oracleLightKernelBootstrap, Straight i := by
  simp only [oracleLightKernelBootstrap,headStraight,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> trivial

private theorem oracleLightHeaderInputCell (x : OracleInst) {i : ℕ} (hi : i < 6) :
    83+(i : ℤ) ∈ oracleLightInputCells x :=
  Or.inl (Or.inl (Or.inl ⟨i,hi,rfl⟩))

theorem oracleLightKernelBootstrap_ready {w : ℕ} (x : OracleInst) (mem : ℤ → BitVec w) :
    OracleWordStraightReads oracleLightKernelBootstrap mem (oracleLightInputCells x) := by
  have h87 : (87 : ℤ) ∈ oracleLightInputCells x := oracleLightHeaderInputCell x (i := 4) (by decide)
  have h88 : (88 : ℤ) ∈ oracleLightInputCells x := oracleLightHeaderInputCell x (i := 5) (by decide)
  simp [oracleLightKernelBootstrap,headStraight,cONE,cZERO,cNEG,OracleWordStraightReads,
    OracleWordReadsInitialized,oracleWordInitializedAfter,h87,h88]

theorem oracleLightKernelBootstrap_steps {w : ℕ} {raw : List Instr}
    (x : OracleInst) (mem : ℤ → BitVec w) (hCode : CodeAt raw 0 oracleLightKernelBootstrap) :
    let after := effects oracleLightKernelBootstrap mem
    let initialized := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    Steps raw 15 ⟨0,mem⟩ ⟨15,after⟩ ∧
      OracleWordInitializationTrace raw 15 ⟨0,mem⟩ (oracleLightInputCells x) initialized :=
  ⟨steps_straight _ _ _ hCode oracleLightKernelBootstrap_straight,
    oracleWordStraight_initialization hCode oracleLightKernelBootstrap_straight
      (oracleLightKernelBootstrap_ready x mem)⟩

theorem oracleLightKernelBootstrap_values {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    (hInput : OracleLightRawInput x mem) :
    let N := x.n*x.n
    let after := effects oracleLightKernelBootstrap mem
    after cONE = BitVec.ofInt w 1 ∧ after cZERO = BitVec.ofInt w 0 ∧
    after cNEG = BitVec.ofInt w (-1) ∧ after 89 = BitVec.ofInt w 128 ∧
    after 90 = BitVec.ofInt w ((128+N : ℕ) : ℤ) ∧
    after 91 = BitVec.ofInt w ((128+2*N : ℕ) : ℤ) ∧
    after 92 = BitVec.ofInt w ((128+3*N : ℕ) : ℤ) ∧
    after 93 = BitVec.ofInt w ((128+3*N+x.len : ℕ) : ℤ) := by
  have hN : mem 87 = BitVec.ofInt w (x.n*x.n : ℕ) := by
    rw [← BitVec.ofInt_toInt (x := mem 87)]
    exact congrArg (BitVec.ofInt w) (hInput.1 4 (by change 4 < 6; decide))
  have hLen : mem 88 = BitVec.ofInt w x.len := by
    rw [← BitVec.ofInt_toInt (x := mem 88)]
    exact congrArg (BitVec.ofInt w) (hInput.1 5 (by change 5 < 6; decide))
  have hAdd (a b : ℤ) : wd w a + wd w b = wd w (a+b) := (BitVec.ofInt_add a b).symm
  have hSub (a b : ℤ) : wd w a - wd w b = wd w (a-b) := by
    rw [sub_eq_add_neg,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,hAdd]
  simp only [oracleLightKernelBootstrap,headStraight,cONE,cZERO,cNEG,List.cons_append,List.nil_append,
    effects_cons,effects_nil,effect,Function.update_self,Function.update_of_ne,
    ne_eq,Int.reduceNeg,Int.reduceEq,not_false_eq_true,hN,hLen,hAdd,hSub]
  push_cast
  norm_num
  ring_nf <;> trivial

theorem oracleLightKernelBootstrap_addresses {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hFree : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1)) :
    let after := effects oracleLightKernelBootstrap mem
    (after 89).toInt = 128 ∧
    (after 90).toInt = ((128+x.n*x.n : ℕ) : ℤ) ∧
    (after 91).toInt = ((128+2*(x.n*x.n) : ℕ) : ℤ) ∧
    (after 92).toInt = ((128+3*(x.n*x.n) : ℕ) : ℤ) ∧
    (after 93).toInt = ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) := by
  dsimp only
  obtain ⟨_,_,_,h89,h90,h91,h92,h93⟩ := oracleLightKernelBootstrap_values hInput
  rw [h89,h90,h91,h92,h93]
  have hLo : -(2 : ℤ)^(w-1) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hN : 0 ≤ ((x.n*x.n : ℕ) : ℤ) := by positivity
  have hLen : 0 ≤ (x.len : ℤ) := by positivity
  push_cast at hFree ⊢
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    apply BitVec.toInt_ofInt_eq_self hw <;> omega

/-- The prelude only writes its five address cells and the three
borrowed compiler constants. -/
theorem oracleLightKernelBootstrap_frame {w : ℕ} (mem : ℤ → BitVec w) :
    AgreeOutside ({cONE,cZERO,cNEG,89,90,91,92,93} : Set ℤ)
      mem (effects oracleLightKernelBootstrap mem) := by
  let writes : Set ℤ := {cONE,cZERO,cNEG,89,90,91,92,93}
  have hWrite : ∀ i ∈ oracleLightKernelBootstrap, WritesIn writes i := by
    simp only [oracleLightKernelBootstrap,headStraight,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [WritesIn,writes]
  exact agreeOutside_effects hWrite mem

/-- All loaded words survive the prelude. -/
theorem oracleLightKernelBootstrap_preserves {w : ℕ} (x : OracleInst) (mem : ℤ → BitVec w)
    (hInput : OracleLightRawInput x mem) :
    OracleLightRawInput x (effects oracleLightKernelBootstrap mem) := by
  have h := oracleLightKernelBootstrap_frame mem
  have hFrame {z : ℤ} (hz : 83 ≤ z ∧ z < 89 ∨ 128 ≤ z) :
      effects oracleLightKernelBootstrap mem z = mem z := by
    apply h.cell
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,cONE,cZERO,cNEG]
    omega
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have hi' : i < 6 := hi
    rw [hFrame (Or.inl (by omega))]
    exact hInput.1 i hi
  · rw [hFrame (Or.inr (by omega))]
    exact hInput.2.1 i hi
  · rw [hFrame (Or.inr (by omega))]
    exact hInput.2.2.1 i hi
  · rw [hFrame (Or.inr (by omega))]
    exact hInput.2.2.2 i hi

/-- A continuation starting immediately after the initialized prefix
can supply the execution certificate for the complete kernel. -/
theorem oracleLightRawExecution_of_bootstrap {raw : List Instr} {x : OracleInst} {w fuel : ℕ}
    (hCode : CodeAt raw 0 oracleLightKernelBootstrap)
    (hTail : ∀ mem : ℤ → BitVec w, OracleLightRawInput x mem →
      let ready := effects oracleLightKernelBootstrap mem
      let initialized := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
      ∃ (n : ℕ) (after : ℤ → BitVec w) (final : Set ℤ), 15+n ≤ fuel ∧
        Steps raw n (⟨15,ready⟩ : Cfg w) ⟨raw.length,after⟩ ∧
        OracleWordInitializationTrace raw n ⟨15,ready⟩ initialized final ∧
        ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
          ((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ) ∈ final ∧
          (after (((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ))).toInt =
            (cntList x.n x.s x.p x.AB x.BC x.AC)[i]) :
    OracleLightRawExecution raw x w fuel := by
  apply oracleLightRawExecution_of_trace
  intro mem hInput
  obtain ⟨hPrefix,hPrefixInit⟩ := oracleLightKernelBootstrap_steps x mem hCode
  obtain ⟨n,out,final,hFuel,hSteps,hInit,hOutput⟩ := hTail mem hInput
  exact ⟨15+n,out,final,hFuel,hPrefix.trans hSteps,hPrefixInit.trans hPrefix hInit,hOutput⟩

end APSPResearch

end

/-! ### merged from `OracleLightCompilerBootstrap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

theorem oracleWordStraightInitialized_mono {w : ℕ} (code : List Instr)
    (mem : ℤ → BitVec w) (ready : Set ℤ) :
    ready ⊆ oracleWordStraightInitialized code mem ready := by
  induction code generalizing mem ready with
  | nil => exact Set.Subset.rfl
  | cons i code ih =>
    refine Set.Subset.trans ?_ (ih (effect i mem) (oracleWordInitializedAfter mem ready i))
    intro a ha
    cases i <;> first | exact ha | exact Set.mem_insert_of_mem _ ha

theorem oracleWordStraightInitialized_append {w : ℕ} (l r : List Instr)
    (mem : ℤ → BitVec w) (ready : Set ℤ) :
    oracleWordStraightInitialized (l++r) mem ready =
      oracleWordStraightInitialized r (effects l mem) (oracleWordStraightInitialized l mem ready) := by
  induction l generalizing mem ready with
  | nil => rfl
  | cons i l ih => exact ih (effect i mem) (oracleWordInitializedAfter mem ready i)

theorem oracleWordStraightReads_append {w : ℕ} (l r : List Instr)
    (mem : ℤ → BitVec w) (ready : Set ℤ) :
    OracleWordStraightReads (l++r) mem ready ↔
      OracleWordStraightReads l mem ready ∧
      OracleWordStraightReads r (effects l mem) (oracleWordStraightInitialized l mem ready) := by
  induction l generalizing mem ready with
  | nil => simp [OracleWordStraightReads,oracleWordStraightInitialized]
  | cons i l ih =>
    simp only [List.cons_append,OracleWordStraightReads,oracleWordStraightInitialized,effects_cons,
      ih,and_assoc]

private theorem oracleCompilerPool_ready {w : ℕ} (N : ℕ)
    (mem : ℤ → BitVec w) (ready : Set ℤ) (hOne : cONE ∈ ready) :
    OracleWordStraightReads (poolCode N) mem ready ∧
    ∀ n ≤ N, cPool n ∈ oracleWordStraightInitialized (poolCode N) mem ready := by
  induction N with
  | zero =>
    simp only [poolCode,List.range_zero,List.map_nil,OracleWordStraightReads,
      OracleWordReadsInitialized,oracleWordStraightInitialized,oracleWordInitializedAfter]
    refine ⟨⟨Or.inl trivial,trivial⟩,fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    exact Set.mem_insert _ _
  | succ N ih =>
    have hCode : poolCode (N+1) = poolCode N ++ [.add (cPool (N+1)) (cPool N) cONE] := by
      simp [poolCode,List.range_succ]
    rw [hCode,oracleWordStraightReads_append,oracleWordStraightInitialized_append]
    have hMem := oracleWordStraightInitialized_mono (poolCode N) mem ready
    refine ⟨⟨ih.1,⟨⟨ih.2 N le_rfl,hMem hOne⟩,trivial⟩⟩,fun n hn => ?_⟩
    refine Set.mem_insert_iff.mpr ?_
    rcases Nat.eq_or_lt_of_le hn with h|h
    · exact Or.inl (congrArg cPool h)
    · exact Or.inr (ih.2 n (by omega))

private theorem oracleCompilerZero_ready {w : ℕ} (F : ℕ)
    (mem : ℤ → BitVec w) (ready : Set ℤ) :
    OracleWordStraightReads (zeroCode F) mem ready := by
  induction F generalizing mem ready with
  | zero => trivial
  | succ F ih =>
    have hCode : zeroCode (F+1) = zeroCode F ++ [.sub (cStack (mainFrame+F)) cONE cONE] := by
      simp [zeroCode,List.range_succ]
    rw [hCode,oracleWordStraightReads_append]
    exact ⟨ih mem ready,⟨Or.inl rfl,trivial⟩⟩

private theorem oracleCompilerStart_ready {w : ℕ} (F N : ℕ)
    (mem : ℤ → BitVec w) (ready : Set ℤ) (hPool : 2*mainFrame ≤ N)
    (hOne : cONE ∈ ready) (hZero : cZERO ∈ ready) (h₁ : cARG1 ∈ ready) (h₂ : cARG2 ∈ ready) :
    OracleWordStraightReads (startStraight F N) mem ready := by
  unfold startStraight
  rw [oracleWordStraightReads_append]
  obtain ⟨hReady,hP⟩ := oracleCompilerPool_ready N mem ready hOne
  refine ⟨hReady,?_⟩
  let r := oracleWordStraightInitialized (poolCode N) mem ready
  let m := effects (poolCode N) mem
  have hm := oracleWordStraightInitialized_mono (poolCode N) mem ready
  change OracleWordStraightReads (frameCode F) m r
  unfold frameCode
  change (_ ∨ _) ∧ _ 
  refine ⟨Or.inr ⟨hm hZero,hP _ hPool⟩,?_⟩
  rw [oracleWordStraightReads_append]
  refine ⟨oracleCompilerZero_ready _ _ _,?_⟩
  have hf : r ⊆ insert cFP r := Set.subset_insert ..
  have hz := oracleWordStraightInitialized_mono (zeroCode F)
    (effect (.sub cFP cZERO (cPool (2*mainFrame))) m) (insert cFP r)
  have hCarry := hm.trans (hf.trans hz)
  exact ⟨⟨hCarry h₁,hCarry hZero⟩,⟨⟨Set.mem_insert_of_mem _ (hCarry h₂),
    Set.mem_insert_of_mem _ (hCarry hZero)⟩,trivial⟩⟩

/-- Load the first frame's two arguments from the oracle header, then
run the compiler's existing constant, pool and frame initialization. -/
def oracleLightCompilerStart (F N : ℕ) : List Instr :=
  [.add cARG1 83 cZERO, .add cARG2 86 cZERO] ++ headStraight ++ startStraight F N

theorem oracleLightCompilerStart_length (F N : ℕ) :
    (oracleLightCompilerStart F N).length = N+F+9 := by
  simp [oracleLightCompilerStart,headStraight,startStraight,poolCode,frameCode,zeroCode]
  omega

theorem oracleLightCompilerStart_straight (F N : ℕ) :
    ∀ i ∈ oracleLightCompilerStart F N, Straight i := by
  simp [oracleLightCompilerStart,headStraight,startStraight,poolCode,frameCode,zeroCode,
    Straight,or_imp,forall_and]

theorem oracleLightCompilerStart_ready {w : ℕ} (x : OracleInst) (mem : ℤ → BitVec w)
    (F N : ℕ) (hPool : 2*mainFrame ≤ N) :
    OracleWordStraightReads (oracleLightCompilerStart F N)
      (effects oracleLightKernelBootstrap mem)
      (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)) := by
  let r := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
  have h83 : (83 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨0,by change 0 < 6; decide,by norm_num⟩))
  have h86 : (86 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨3,by change 3 < 6; decide,by norm_num⟩))
  have hr := oracleWordStraightInitialized_mono oracleLightKernelBootstrap mem (oracleLightInputCells x)
  have hz : cZERO ∈ r := by
    simp [r,oracleLightKernelBootstrap,headStraight,oracleWordStraightInitialized,oracleWordInitializedAfter]
  unfold oracleLightCompilerStart
  simp only [List.append_assoc]
  rw [oracleWordStraightReads_append]
  refine ⟨⟨⟨hr h83,hz⟩,⟨⟨Set.mem_insert_of_mem _ (hr h86),Set.mem_insert_of_mem _ hz⟩,trivial⟩⟩,?_⟩
  rw [oracleWordStraightReads_append]
  refine ⟨?_,oracleCompilerStart_ready _ _ _ _ hPool ?_ ?_ ?_ ?_⟩ <;>
    simp [headStraight,OracleWordStraightReads,OracleWordReadsInitialized,oracleWordStraightInitialized,
      oracleWordInitializedAfter,cONE,cZERO,cNEG,cARG1,cARG2]

/-- After the entry prelude the compiler sees the actual dimension
and modulus in the first frame. Its positive heap is represented by
the signed interpretation of the input words. -/
theorem oracleLightCompilerStart_rel {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    (Z : Sizes w) (hWidth : 3 ≤ Z.F) (hPool : 2*mainFrame ≤ Z.disp)
    (hInput : OracleLightRawInput x mem) :
    let m := effects oracleLightKernelBootstrap mem
    let μ : ℕ → ℤ := fun i => (m i).toInt
    Rel Z ⟨frame [0,x.n,x.p],μ⟩ mainFrame (effects (oracleLightCompilerStart Z.F Z.disp) m) := by
  intro m μ
  let staged := effects [.add cARG1 83 cZERO,.add cARG2 86 cZERO] m
  have hInput' : OracleLightRawInput x m := oracleLightKernelBootstrap_preserves x mem hInput
  have hN : m 83 = wd w x.n := by
    rw [← BitVec.ofInt_toInt (x := m 83)]
    exact congrArg (wd w) (hInput'.1 0 (by change 0 < 6; decide))
  have hP : m 86 = wd w x.p := by
    rw [← BitVec.ofInt_toInt (x := m 86)]
    exact congrArg (wd w) (hInput'.1 3 (by change 3 < 6; decide))
  have hz : m cZERO = wd w 0 := (oracleLightKernelBootstrap_values hInput).2.1
  simp only [cZERO] at hz
  have h₁ : staged cARG1 = wd w x.n := by
    simp [staged,effect,cARG1,cARG2,cZERO,hN,hz]
  have h₂ : staged cARG2 = wd w x.p := by
    simp [staged,effect,cARG1,cARG2,cZERO,hP,hz]
  have hMem : ∀ i < Z.lim.space, staged (i : ℤ) = wd w (μ i) := by
    intro i _
    simp only [staged,effects_cons,effects_nil,effect,cARG1,cARG2]
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact BitVec.ofInt_toInt.symm
  unfold oracleLightCompilerStart
  rw [List.append_assoc,effects_append]
  exact rel_startMem Z hWidth hPool hMem h₁ h₂

/-- The startup instructions use only initialized cells and establish
the frame relation expected by later compiled calls. -/
theorem oracleLightCompilerStart_steps {w : ℕ} {raw : List Instr} {pc : ℕ}
    {x : OracleInst} {mem : ℤ → BitVec w} (Z : Sizes w)
    (hWidth : 3 ≤ Z.F) (hPool : 2*mainFrame ≤ Z.disp)
    (hInput : OracleLightRawInput x mem)
    (hCode : CodeAt raw pc (oracleLightCompilerStart Z.F Z.disp)) :
    let code := oracleLightCompilerStart Z.F Z.disp
    let m := effects oracleLightKernelBootstrap mem
    let initialized := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let out := effects code m
    Steps raw (Z.disp+Z.F+9) ⟨pc,m⟩ ⟨pc+(Z.disp+Z.F+9),out⟩ ∧
      OracleWordInitializationTrace raw (Z.disp+Z.F+9) ⟨pc,m⟩ initialized
        (oracleWordStraightInitialized code m initialized) ∧
      Rel Z ⟨frame [0,x.n,x.p],fun i : ℕ => (m i).toInt⟩ mainFrame out := by
  dsimp only
  have hLen := oracleLightCompilerStart_length Z.F Z.disp
  have hs := steps_straight _ _ (effects oracleLightKernelBootstrap mem) hCode (oracleLightCompilerStart_straight Z.F Z.disp)
  have ht := oracleWordStraight_initialization hCode (oracleLightCompilerStart_straight Z.F Z.disp)
    (oracleLightCompilerStart_ready x mem _ _ hPool)
  rw [hLen] at hs ht
  exact ⟨hs,ht,oracleLightCompilerStart_rel Z hWidth hPool hInput⟩

/-- On the zero-scratch proof input the prelude yields a bounded
Light state as soon as its input words and computed addresses fit. -/
theorem oracleLightCompilerStart_bounded {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    (lim : Limits) (hw : 0 < w) (hData : OracleLightMatrixData x)
    (hInput : OracleLightRawInput x mem)
    (hClean : ∀ z ∉ oracleLightInputCells x, mem z = 0)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hWords : ((128+3*(x.n*x.n)+x.len+x.n+x.U+x.s+x.p : ℕ) : ℤ) ≤ lim.word) :
    let m := effects oracleLightKernelBootstrap mem
    (⟨frame [0,x.n,x.p],fun i : ℕ => (m i).toInt⟩ : State).Bounded lim := by
  intro m
  have h0 : 0 ≤ lim.word := by omega
  have hn : |(x.n : ℤ)| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have hp : |(x.p : ℤ)| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have hU : (x.U : ℤ) ≤ lim.word := by omega
  have hLoaded (z : ℤ) : |(mem z).toInt| ≤ lim.word := by
    by_cases h : z ∈ oracleLightInputCells x
    · rcases h with (((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
      · rw [hInput.1 i hi]
        have hHeader : ∀ a ∈ oracleLightHeaderWords x, |a| ≤ lim.word := by
          intro a ha
          simp only [oracleLightHeaderWords,List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
          all_goals
            rw [abs_of_nonneg (by positivity)]
            omega
        exact hHeader _ (List.getElem_mem hi)
      · rw [hInput.2.1 i hi]
        exact (hData.absAB _ (List.getElem_mem hi)).trans hU
      · rw [hInput.2.2.1 i hi]
        exact (hData.absBC _ (List.getElem_mem hi)).trans hU
      · rw [hInput.2.2.2 i hi]
        exact (hData.absAC _ (List.getElem_mem hi)).trans hU
    · simpa [hClean z h] using h0
  constructor
  · intro i
    cases i with
    | zero => simpa [frame] using h0
    | succ i =>
      cases i with
      | zero => simpa [frame] using hn
      | succ i =>
        cases i with
        | zero => simpa [frame] using hp
        | succ i => simpa [frame] using h0
  · intro i
    change |(effects oracleLightKernelBootstrap mem (i : ℤ)).toInt| ≤ lim.word
    have hFrame := oracleLightKernelBootstrap_frame mem
    by_cases hi : (i : ℤ) ∈ ({cONE,cZERO,cNEG,89,90,91,92,93} : Set ℤ)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,cONE,cZERO,cNEG] at hi
      obtain ⟨h89,h90,h91,h92,h93⟩ := oracleLightKernelBootstrap_addresses hw hInput hSigned
      rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
      · omega
      · omega
      · omega
      · rw [hi,h89]; norm_num; omega
      · rw [hi,h90,abs_of_nonneg (by positivity)]; omega
      · rw [hi,h91,abs_of_nonneg (by positivity)]; omega
      · rw [hi,h92,abs_of_nonneg (by positivity)]; omega
      · rw [hi,h93,abs_of_nonneg (by positivity)]; omega
    · rw [hFrame.cell hi]
      exact hLoaded i

private theorem oracleLightCompilerJump {w : ℕ} {raw : List Instr} {pc dest : ℕ}
    {mem : ℤ → BitVec w} {ready : Set ℤ}
    (hCode : CodeAt raw pc [.bltz cNEG dest])
    (hNeg : mem cNEG = wd w (-1)) (hFit : InRange w (-1)) (hReady : cNEG ∈ ready) :
    Steps raw 1 ⟨pc,mem⟩ ⟨dest,mem⟩ ∧
      OracleWordInitializationTrace raw 1 ⟨pc,mem⟩ ready ready := by
  have hSteps := steps_jump hCode hNeg hFit
  obtain ⟨next,hStep,hR⟩ := hSteps
  obtain rfl : next = ⟨dest,mem⟩ := hR
  refine ⟨⟨_,hStep,rfl⟩,?_⟩
  change OracleWordReadsInitialized mem ready (raw.getD pc .reject) ∧ _
  rw [hCode.head]
  refine ⟨hReady,fun c hc => ?_⟩
  exact rfl

/-- Start-up lives after the dispatcher, so its pool may hold every
return address without increasing the address that determines its own
length. The two jumps reuse the compiler's checked negative register. -/
theorem oracleLightCompilerBootstrap_main {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    (S : Setting w) (d startupPC : ℕ) (body : Stmt)
    (hInput : OracleLightRawInput x mem)
    (hWidth : 3 ≤ S.F) (hPool : 2*mainFrame ≤ S.disp) (hFit : InRange w (-1))
    (hBoot : CodeAt S.code 0 oracleLightKernelBootstrap)
    (hEnter : CodeAt S.code 15 [.bltz cNEG startupPC])
    (hStartup : CodeAt S.code startupPC (oracleLightCompilerStart S.F S.disp))
    (hReturn : CodeAt S.code (startupPC+(S.disp+S.F+9)) [.bltz cNEG 16])
    (hBody : CodeAt S.code 16 (compileStmt S.toCodeLayout body 16))
    (hBelow : 16+body.size S.F ≤ S.disp)
    (hBodyWidth : body.width ≤ S.F)
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded S.lim)
    (hRoom : mainFrame+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q) :
    let startup := oracleLightCompilerStart S.F S.disp
    let m := effects oracleLightKernelBootstrap mem
    let out := effects startup m
    let initialized := oracleWordStraightInitialized startup m
      (oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x))
    Steps S.code ((15+1)+(S.disp+S.F+9)+1) ⟨0,mem⟩ ⟨16,out⟩ ∧
      OracleWordInitializationTrace S.code ((15+1)+(S.disp+S.F+9)+1) ⟨0,mem⟩
        (oracleLightInputCells x) initialized ∧
      Start S d body ⟨frame [0,x.n,x.p],fun i : ℕ => (m i).toInt⟩ 16 mainFrame out := by
  let m := effects oracleLightKernelBootstrap mem
  let r := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
  have hNeg : cNEG ∈ r := by
    simp [r,oracleLightKernelBootstrap,headStraight,oracleWordStraightInitialized,oracleWordInitializedAfter]
  obtain ⟨hBootSteps,hBootInit⟩ := oracleLightKernelBootstrap_steps x mem hBoot
  obtain ⟨hEnterSteps,hEnterInit⟩ :=
    oracleLightCompilerJump hEnter (oracleLightKernelBootstrap_values hInput).2.2.1 hFit hNeg
  obtain ⟨hStartupSteps,hStartupInit,hRel⟩ :=
    oracleLightCompilerStart_steps S.toSizes hWidth hPool hInput hStartup
  have hNeg' := oracleWordStraightInitialized_mono (oracleLightCompilerStart S.F S.disp) m r hNeg
  obtain ⟨hReturnSteps,hReturnInit⟩ := oracleLightCompilerJump hReturn hRel.neg hFit hNeg'
  have hFirst := hBootSteps.trans hEnterSteps
  have hEarly := hBootInit.trans hBootSteps hEnterInit
  have hSecond := hFirst.trans hStartupSteps
  have hInit := hEarly.trans hFirst hStartupInit
  exact ⟨hSecond.trans hReturnSteps,hInit.trans hSecond hReturnInit,
    ⟨⟨hRel,by decide,by omega⟩,hBody,hBelow,hBodyWidth,hBounded,hRoom⟩⟩

/-- Zero scratch is sufficient as a proof premise. No clearing pass
is needed at runtime because the trace authenticates every read. -/
theorem oracleLightRawExecution_of_zeroScratch {raw : List Instr} {x : OracleInst} {w fuel : ℕ}
    (hRun : ∀ mem : ℤ → BitVec w, OracleLightRawInput x mem →
      (∀ z ∉ oracleLightInputCells x, mem z = 0) →
      ∃ (n : ℕ) (after : ℤ → BitVec w) (final : Set ℤ), n ≤ fuel ∧
        Steps raw n (⟨0,mem⟩ : Cfg w) ⟨raw.length,after⟩ ∧
        OracleWordInitializationTrace raw n ⟨0,mem⟩ (oracleLightInputCells x) final ∧
        ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
          ((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ) ∈ final ∧
          (after (((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ))).toInt =
            (cntList x.n x.s x.p x.AB x.BC x.AC)[i]) :
    OracleLightRawExecution raw x w fuel := by
  classical
  apply oracleLightRawExecution_of_trace
  intro mem hInput
  let clean : ℤ → BitVec w := fun z => if z ∈ oracleLightInputCells x then mem z else 0
  have hEq : Set.EqOn clean mem (oracleLightInputCells x) := by
    intro z hz
    exact if_pos hz
  have hClean : OracleLightRawInput x clean := by
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
    · rw [hEq (Or.inl (Or.inl (Or.inl ⟨i,hi,rfl⟩)))]
      exact hInput.1 i hi
    · rw [hEq (Or.inl (Or.inl (Or.inr ⟨i,hi,rfl⟩)))]
      exact hInput.2.1 i hi
    · rw [hEq (Or.inl (Or.inr ⟨i,hi,rfl⟩))]
      exact hInput.2.2.1 i hi
    · rw [hEq (Or.inr ⟨i,hi,rfl⟩)]
      exact hInput.2.2.2 i hi
  obtain ⟨n,out,final,hn,hSteps,hInit,hValues⟩ := hRun clean hClean (fun z hz => if_neg hz)
  obtain ⟨result,hSteps',hInit',hOut⟩ :=
    oracleWordInitializedSteps_eqOn (ν := mem) (first := ⟨0,clean⟩) (last := ⟨raw.length,out⟩)
      hEq hSteps hInit
  refine ⟨n,result,final,hn,hSteps',hInit',fun i hi => ?_⟩
  obtain ⟨hm,hv⟩ := hValues i hi
  exact ⟨hm,by rw [← hOut hm]; exact hv⟩

end APSPResearch

end

/-! ### merged from `OracleLightCompilerLayout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- Place the main statement at 16 and reserve one jump to the exit
before laying out the procedures. The dispatcher and startup follow. -/
def oracleCompilerBodiesPos (F : ℕ) (main : Stmt) : ℕ := 16+main.size F+1

def oracleCompilerLayout (P : Program) (F : ℕ) (main : Stmt) : CodeLayout :=
  let pos := oracleCompilerBodiesPos F main
  ⟨F,entries F P pos,endPos F P pos⟩

def oracleCompilerStartupPC (G : CodeLayout) : ℕ := G.disp+2*G.disp

def oracleCompilerExitPC (G : CodeLayout) : ℕ := oracleCompilerStartupPC G+(G.disp+G.F+9)+1

def oracleCompilerCode (P : Program) (F : ℕ) (main : Stmt) : List Instr :=
  let G := oracleCompilerLayout P F main
  oracleLightKernelBootstrap ++ [.bltz cNEG (oracleCompilerStartupPC G)] ++
    compileStmt G main 16 ++ [.bltz cNEG (oracleCompilerExitPC G)] ++
    bodiesCode G P (oracleCompilerBodiesPos F main) ++ dispatcher G.disp ++
    oracleLightCompilerStart F G.disp ++ [.bltz cNEG 16]

private theorem oracleCompilerBodies_end (G : CodeLayout) (P : Program) (pos : ℕ) :
    pos+(bodiesCode G P pos).length = endPos G.F P pos := by
  induction P generalizing pos with
  | nil => rfl
  | cons b bs ih =>
    have h := ih (pos+b.size G.F+epilogueSize)
    simp only [bodiesCode,endPos,List.length_append,length_compileStmt,length_epilogue]
    omega

private theorem oracleCompilerBodies_member {raw : List Instr} {G : CodeLayout}
    {P : Program} {pos p : ℕ} {b : Stmt}
    (hAt : CodeAt raw pos (bodiesCode G P pos)) (hGet : P[p]? = some b) :
    ∃ e, (entries G.F P pos)[p]? = some e ∧
      CodeAt raw e (compileStmt G b e ++ epilogue G) ∧
      e+b.size G.F+epilogueSize ≤ endPos G.F P pos := by
  induction P generalizing pos p with
  | nil => simp at hGet
  | cons c cs ih =>
    change CodeAt raw pos ((compileStmt G c pos ++ epilogue G) ++
      bodiesCode G cs (pos+c.size G.F+epilogueSize)) at hAt
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hGet
      subst c
      have hend := oracleCompilerBodies_end G cs (pos+b.size G.F+epilogueSize)
      exact ⟨pos,rfl,hAt.left,by change _ ≤ endPos G.F cs _; omega⟩
    | succ p =>
      have hTail : CodeAt raw (pos+c.size G.F+epilogueSize)
          (bodiesCode G cs (pos+c.size G.F+epilogueSize)) := hAt.right.cast_pos (by
        simp only [List.length_append,length_compileStmt,length_epilogue]
        omega)
      exact ih hTail hGet

structure OracleCompilerCodePositions (P : Program) (F : ℕ) (main : Stmt) : Prop where
  bootstrap : CodeAt (oracleCompilerCode P F main) 0 oracleLightKernelBootstrap
  enter : CodeAt (oracleCompilerCode P F main) 15
    [.bltz cNEG (oracleCompilerStartupPC (oracleCompilerLayout P F main))]
  mainAt : CodeAt (oracleCompilerCode P F main) 16 (compileStmt (oracleCompilerLayout P F main) main 16)
  leave : CodeAt (oracleCompilerCode P F main) (16+main.size F)
    [.bltz cNEG (oracleCompilerExitPC (oracleCompilerLayout P F main))]
  bodies : CodeAt (oracleCompilerCode P F main) (oracleCompilerBodiesPos F main)
    (bodiesCode (oracleCompilerLayout P F main) P (oracleCompilerBodiesPos F main))
  dispatch : CodeAt (oracleCompilerCode P F main) (oracleCompilerLayout P F main).disp
    (dispatcher (oracleCompilerLayout P F main).disp)
  startup : CodeAt (oracleCompilerCode P F main) (oracleCompilerStartupPC (oracleCompilerLayout P F main))
    (oracleLightCompilerStart F (oracleCompilerLayout P F main).disp)
  startReturn : CodeAt (oracleCompilerCode P F main)
    (oracleCompilerStartupPC (oracleCompilerLayout P F main)+((oracleCompilerLayout P F main).disp+F+9))
    [.bltz cNEG 16]
  exit : (oracleCompilerCode P F main).length = oracleCompilerExitPC (oracleCompilerLayout P F main)

theorem oracleCompilerCode_positions (P : Program) (F : ℕ) (main : Stmt) :
    OracleCompilerCodePositions P F main := by
  let G := oracleCompilerLayout P F main
  let start := oracleCompilerStartupPC G
  let exit := oracleCompilerExitPC G
  let mainCode := compileStmt G main 16
  let procCode := bodiesCode G P (oracleCompilerBodiesPos F main)
  let dispCode := dispatcher G.disp
  let startCode := oracleLightCompilerStart F G.disp
  let raw := oracleCompilerCode P F main
  have hMain : mainCode.length = main.size F := length_compileStmt ..
  have hBodies : oracleCompilerBodiesPos F main+procCode.length = G.disp := oracleCompilerBodies_end ..
  have hDisp : dispCode.length = 2*G.disp := length_dispatcher _
  have hStart : startCode.length = G.disp+F+9 := oracleLightCompilerStart_length ..
  have hRaw : raw = oracleLightKernelBootstrap ++
      ([.bltz cNEG start] ++ (mainCode ++ ([.bltz cNEG exit] ++ (procCode ++
        (dispCode ++ (startCode ++ [.bltz cNEG 16])))))) := by simp [raw,oracleCompilerCode,List.append_assoc,
          G,start,exit,mainCode,procCode,dispCode,startCode]
  have h0' := (codeAt_self raw : CodeAt raw 0 raw)
  conv at h0' => arg 3; rw [hRaw]
  have h1 := h0'.right.cast_pos (show 0+oracleLightKernelBootstrap.length = 15 from rfl)
  have h2 := h1.right.cast_pos (show 15+([Instr.bltz cNEG start]).length = 16 from rfl)
  have h3 := h2.right.cast_pos (congrArg (16+·) hMain)
  have h4 := h3.right.cast_pos (show 16+main.size F+([Instr.bltz cNEG exit]).length =
      oracleCompilerBodiesPos F main from rfl)
  have h5 := h4.right.cast_pos hBodies
  have h6 := h5.right.cast_pos (show G.disp+dispCode.length = start by rw [hDisp]; rfl)
  have h7 := h6.right.cast_pos (congrArg (start+·) hStart)
  refine ⟨h0'.left,h1.left,h2.left,h3.left,h4.left,h5.left,h6.left,h7,?_⟩
  change raw.length = exit
  rw [hRaw]
  simp only [List.length_append,List.length_singleton,hMain,hDisp,hStart]
  change 15+_ = _
  dsimp only [exit,oracleCompilerExitPC,oracleCompilerStartupPC]
  unfold oracleCompilerBodiesPos at hBodies
  have hF : G.F = F := rfl
  omega

/-- Reuse the upstream compiler simulation with the generated program
positions. The width and word/stack limits are explicit parameters. -/
def oracleCompilerSetting {w : ℕ} (P : Program) (F : ℕ) (main : Stmt)
    (lim : Limits) (Q : ℕ)
    (hFit : Fits w lim (oracleCompilerLayout P F main).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout P F main).disp)
    (hWidth : ∀ b ∈ P, b.width ≤ F) : Setting w where
  toSizes := ⟨oracleCompilerLayout P F main,lim,Q,hFit,hOffsets⟩
  P := P
  code := oracleCompilerCode P F main
  bodyAt := fun _ _ hGet =>
    oracleCompilerBodies_member (oracleCompilerCode_positions P F main).bodies hGet
  dispatcherAt := (oracleCompilerCode_positions P F main).dispatch
  width := hWidth

theorem oracleCompilerDisp_lower (P : Program) (F : ℕ) (main : Stmt) :
    oracleCompilerBodiesPos F main ≤ (oracleCompilerLayout P F main).disp := by
  have h := oracleCompilerBodies_end (oracleCompilerLayout P F main) P
    (oracleCompilerBodiesPos F main)
  change _ ≤ endPos _ _ _
  exact h ▸ Nat.le_add_right _ _

/-- Charge the fixed startup once and the compiled continuation by the
upstream simulation multiplier. The final jump consumes one step. -/
def oracleCompilerFuel (P : Program) (F : ℕ) (main : Stmt) (time : ℕ) : ℕ :=
  let G := oracleCompilerLayout P F main
  16+(G.disp+F+9)+1+stepsPerStep G.disp*time+1

/-- A native execution, started on the actual header and input words,
runs to the exit of the generated segment and retains the final heap
relation. Initialization of the main statement remains a separate
obligation, to be composed with the checked startup trace. -/
theorem oracleCompilerCode_run {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    {P : Program} {F d Q time : ℕ} {main : Stmt} {lim : Limits} {σ' : State}
    (hFit : Fits w lim (oracleCompilerLayout P F main).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout P F main).disp)
    (hWidth : ∀ b ∈ P, b.width ≤ F)
    (hF : 3 ≤ F) (hMainWidth : main.width ≤ F)
    (hRoom : mainFrame+F+(F+1)*(lim.depth-d) ≤ Q)
    (hNeg : InRange w (-1)) (hInput : OracleLightRawInput x mem)
    (hBounded : (⟨frame [0,x.n,x.p], fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim)
    (hExec : Exec lim P d main
      ⟨frame [0,x.n,x.p],fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt⟩ σ' time) :
    let raw := oracleCompilerCode P F main
    let S := oracleCompilerSetting P F main lim Q hFit hOffsets hWidth
    ∃ (n : ℕ) (out : ℤ → BitVec w), n ≤ oracleCompilerFuel P F main time ∧
      Steps raw n ⟨0,mem⟩ ⟨raw.length,out⟩ ∧ Rel S.toSizes σ' mainFrame out := by
  intro raw S
  let G := oracleCompilerLayout P F main
  have hPos := oracleCompilerCode_positions P F main
  change 2*(F+1) ≤ G.disp at hOffsets
  have hPool : 2*mainFrame ≤ G.disp := by unfold mainFrame; omega
  have hBelow : 16+main.size F ≤ G.disp := by
    have hh := oracleCompilerDisp_lower P F main
    change oracleCompilerBodiesPos F main ≤ G.disp at hh
    unfold oracleCompilerBodiesPos at hh
    omega
  obtain ⟨hStart,_,hReady⟩ := oracleLightCompilerBootstrap_main S d (oracleCompilerStartupPC G) main
    hInput hF hPool hNeg hPos.bootstrap hPos.enter hPos.startup hPos.startReturn hPos.mainAt
    hBelow hMainWidth hBounded hRoom
  obtain ⟨out,n,hRun⟩ := sim S hExec 16 mainFrame _ hReady
  have hLeave := steps_jump hPos.leave hRun.rel.neg hNeg
  refine ⟨16+(G.disp+F+9)+1+n+1,out,?_,?_,hRun.rel⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_left hRun.le _) _
  · rw [hPos.exit]
    exact (hStart.trans hRun.run).trans hLeave

/-- The finite static check needs only code addresses. No execution
or asymptotic argument is evaluated by the checker. -/
def oracleRawControlCheck (raw : List Instr) : Bool :=
  raw.all fun i => match i with
    | .accept => false
    | .bltz _ target => decide (target ≤ raw.length)
    | _ => true

theorem oracleLightRawCodeFits_of_controlCheck {raw : List Instr} {power : ℕ}
    (hPower : oracleLightRequiredPower raw ≤ power)
    (hCheck : oracleRawControlCheck raw = true) : OracleLightRawCodeFits raw power := by
  have hall := List.all_eq_true.mp hCheck
  apply oracleLightRawCodeFits_of_requiredPower hPower
  · intro i target hi
    exact of_decide_eq_true (hall (.bltz i target) hi)
  · intro hi
    exact Bool.false_ne_true (hall .accept hi)

end APSPResearch

end

/-! ### merged from `OracleLightPackingEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam

/-- Compute the packing record in scratch from the loaded block size
and the free address established by the raw prelude. -/
def oracleLightPackingStmt (pPacking : ℕ) : Stmt :=
  .call pPacking [v 1,M (k 85),v 2,M (k 93)] 0

def oracleLightPackingProcedures : Program :=
  [walshPackingLogBody,walshRuntimeShapeBody 0,walshRuntimeBlockCountBody,
    walshRuntimeTrialPackingBody 1 2]

def oracleLightPackingEntryTime (x : OracleInst) : ℕ :=
  walshRuntimeShapeTime x.n x.s x.p + walshRuntimeBlockCountTime (walshNativeBlockCount x.n x.s)+65

/-- The native packing record and its memory frame. -/
def OracleLightPackingResult (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ)
    (dst : ℕ) (out : State) : Prop :=
  let layout := oracleUnitPackedLayout x 0 hp
  out.loc 0 = (layout.side : ℤ) ∧ out.mem dst = (Nat.clog 4 x.p : ℤ) ∧
  out.mem (dst+2) = (layout.side : ℤ) ∧ out.mem (dst+3) = (layout.outerBits : ℤ) ∧
  out.mem (dst+4) = ((2^layout.outerBits : ℕ) : ℤ) ∧
  out.mem (dst+6) = (layout.middleBits : ℤ) ∧
  out.mem (dst+9) = (walshNativeBlockCount x.n x.s : ℤ) ∧ SameOutside μ out.mem dst 10 ∧
  out.loc = frame [layout.side,x.n,x.p]

/-- The first native stage consumes the precise ABI established by the
verified raw compiler startup. Its packing record is written at the
actual end of the output allocation. -/
theorem oracleLightPackingEntry_ends {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    {lim : Limits} {d : ℕ} {suffix : Program}
    (hp : 0 < x.p) (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : 128+3*(x.n*x.n)+x.len+10 ≤ lim.space)
    (hSPos : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word) :
    let P := oracleLightPackingProcedures ++ suffix
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    let dst := 128+3*(x.n*x.n)+x.len
    Ends lim P d (oracleLightPackingStmt 3) ⟨frame [0,x.n,x.p],μ⟩
      (oracleLightPackingEntryTime x) (OracleLightPackingResult x hp μ dst) := by
  intro P μ dst
  have hEntry : P[3]? = some (walshRuntimeTrialPackingBody 1 2) := rfl
  have hShape : P[1]? = some (walshRuntimeShapeBody 0) := rfl
  have hCount : P[2]? = some walshRuntimeBlockCountBody := rfl
  have hLog : P[0]? = some walshPackingLogBody := rfl
  have hBlock : μ 85 = (x.s : ℤ) := by
    have h := (oracleLightKernelBootstrap_preserves x mem hInput).1 2 (by change 2 < 6; decide)
    exact h
  have hFree : μ 93 = (dst : ℤ) :=
    (oracleLightKernelBootstrap_addresses hw hInput hSigned).2.2.2.2
  have hDestWord : (dst : ℤ) ≤ lim.word := by omega
  have h₈₅ : 85 < lim.space := by omega
  have h₉₃ : 93 < lim.space := by omega
  have hn : 0 < x.n := hSPos.trans_le hSN
  have hWordTrans (a : ℕ) (ha : a ≤ 4*(x.n*x.n)) : (a : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ha).trans hWord
  have hnSq : x.n ≤ x.n*x.n :=
    Nat.le_mul_of_pos_right _ hn
  have hN := hWordTrans x.n (by omega)
  have hS := hWordTrans x.s (by omega)
  obtain ⟨hOuterFit,hMiddleFit⟩ := oracleUnitPackedLayout_volume (index := 0) hn hSPos hp
  have hUnit := oracleUnitSide_bounds hp
  have hSideSquare : 4^Nat.clog 4 x.p = oracleUnitSide x.p*oracleUnitSide x.p := by
    simp [oracleUnitSide,← mul_pow]
  have hMiddleSquare : 4^(oracleUnitPackedLayout x 0 hp).middleBits =
      2^(oracleUnitPackedLayout x 0 hp).middleBits*2^(oracleUnitPackedLayout x 0 hp).middleBits := by
    rw [← mul_pow]
    rfl
  have hNside := Nat.mul_le_mul_left x.n (hUnit.2.1.trans hPN)
  have hSP := Nat.mul_le_mul hSN hPN
  have hOuter := hWordTrans (2^(oracleUnitPackedLayout x 0 hp).outerBits)
    (by
      change _ < 2*x.n*oracleUnitSide x.p at hOuterFit
      rw [Nat.mul_assoc] at hOuterFit
      omega)
  have hMiddle := hWordTrans (4^(oracleUnitPackedLayout x 0 hp).middleBits)
    (by rw [hMiddleSquare]; rw [Nat.mul_assoc] at hMiddleFit; omega)
  have hSide := hWordTrans (4^Nat.clog 4 x.p) (by
    rw [hSideSquare]
    have h := hUnit.2.2.2
    omega)
  have h := walshRuntimeTrialPacking_meets (index := 0) (d := d+1) (μ := μ)
    hp hEntry hShape hCount hLog hDepth hSpace hDst hSPos hN hS hSide hOuter hMiddle
  unfold oracleLightPackingStmt oracleLightPackingEntryTime
  refine Ends.callTo h ?_ ?_ (by omega) ?_
  · intro ret mem' hOut
    obtain ⟨rfl,hOut⟩ := hOut
    exact ⟨by simp [setLocal],hOut.1,hOut.2.1,hOut.2.2.1,hOut.2.2.2.1,hOut.2.2.2.2.1,
      hOut.2.2.2.2.2.1,hOut.2.2.2.2.2.2,by simp [setLocal]⟩
  · light_side [hBlock,hFree]
  · light_time

/-- The verified packing computation is linear for every input that
passes the fast-branch guard. -/
theorem oracleLightPackingEntryTime_le (x : OracleInst) (hn : 1 ≤ x.n)
    (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpn : x.p ≤ x.n) :
    oracleLightPackingEntryTime x ≤ 410*x.n+705 := by
  have hSquare : x.n ≤ x.n^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x.n) (by decide : 1 ≤ 2)
  have h := walshRuntimeTrialPackingTime_le (by omega) hs hsn hp (hpn.trans hSquare)
  unfold oracleLightPackingEntryTime
  omega

/-- Run the concrete packing entry as raw code and retain the native
packing record through the compiler's memory relation. -/
theorem oracleLightPackingEntry_raw {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    {lim : Limits} {d F Q : ℕ} {suffix : Program}
    (hp : 0 < x.p) (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : 128+3*(x.n*x.n)+x.len+10 ≤ lim.space)
    (hSPos : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hF : 3 ≤ F) (hMain : (oracleLightPackingStmt 3).width ≤ F)
    (hRoom : mainFrame+F+(F+1)*(lim.depth-d) ≤ Q)
    (hNeg : InRange w (-1))
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim)
    (hFit : Fits w lim (oracleCompilerLayout (oracleLightPackingProcedures ++ suffix) F
      (oracleLightPackingStmt 3)).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout (oracleLightPackingProcedures ++ suffix) F
      (oracleLightPackingStmt 3)).disp)
    (hWidths : ∀ b ∈ oracleLightPackingProcedures ++ suffix, b.width ≤ F) :
    let P := oracleLightPackingProcedures ++ suffix
    let main := oracleLightPackingStmt 3
    let raw := oracleCompilerCode P F main
    let S := oracleCompilerSetting P F main lim Q hFit hOffsets hWidths
    let dst := 128+3*(x.n*x.n)+x.len
    ∃ (n : ℕ) (out : ℤ → BitVec w) (σ' : State),
      n ≤ oracleCompilerFuel P F main (oracleLightPackingEntryTime x) ∧
      Steps raw n ⟨0,mem⟩ ⟨raw.length,out⟩ ∧ Rel S.toSizes σ' mainFrame out ∧
      OracleLightPackingResult x hp (fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt)
        dst σ' := by
  intro P main raw S dst
  obtain ⟨σ',c,hExec,hTime,hResult⟩ := oracleLightPackingEntry_ends (suffix := suffix)
    hp hw hInput hSigned hDepth hSpace hDst hSPos hSN hPN hWord
  obtain ⟨n,out,hn,hRun,hRel⟩ := oracleCompilerCode_run hFit hOffsets hWidths hF hMain
    hRoom hNeg hInput hBounded hExec
  have hLe : oracleCompilerFuel P F main c ≤ oracleCompilerFuel P F main (oracleLightPackingEntryTime x) := by
    unfold oracleCompilerFuel
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hTime) _) _
  exact ⟨n,out,σ',hn.trans hLe,hRun,hRel,hResult⟩

end APSPResearch

end

/-! ### merged from `OracleWalshNativeLeftBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The native block generator returns the job count directly into the
left batch's ABI. No descriptor entries or job count are passed by the caller. -/
def walshNativeLeftBatchBody (pPrepare pBatch : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 12 ;;
  .call pBatch [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 12,k 0,k 0,v 11,v 10] 0

set_option maxHeartbeats 1000000 in
theorem walshNativeLeftBatch_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch dst cache support output powers : ℕ}
    {μ : ℕ → ℤ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (hEntry : P[entry]? = some (walshNativeLeftBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hDepth : d+1 < lim.depth)
    (hN : 0 < x.n) (hLive : block*x.s ≤ x.n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hNW : (x.n : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hPW : (x.p : ℤ) ≤ lim.word) (hBW : (block : ℤ) ≤ lim.word)
    (_hCacheW : (cache : ℤ) ≤ lim.word) (_hSupportW : (support : ℤ) ≤ lim.word)
    (_hSideW : (layout.side : ℤ) ≤ lim.word) (_hOutputW : (output : ℤ) ≤ lim.word)
    (_hPowersW : (powers : ℤ) ≤ lim.word)
    (_hBitsW : (layout.outerBits : ℤ) ≤ lim.word)
    (_hStrideW : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word)
    (hFit : dst+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ lim.space)
    (hBatch :
      let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
      let jobs := vertices*x.p
      ∀ mem, SameOutside μ mem dst (2*jobs) →
        (∀ j : Fin jobs,
          let job := (OraclePackedLayout.middleRank (x := x) (index := block*(x.n*x.n))).symm j
          mem (dst+2*j.val) = (job.1.val : ℤ) ∧ mem (dst+2*j.val+1) = (job.2.val : ℤ) ∧
          layout.middleDecode (layout.middleEmbed job) = some job) →
        Meets lim P pBatch (d+1) [cache,x.n,x.p,dst,support,layout.side,output,layout.outerBits,
          jobs,0,0,((2^layout.outerBits : ℕ) : ℤ),powers] mem
          (walshLeftBatchTime jobs x.n layout.outerBits) Q) :
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    Meets lim P entry d [dst,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,
      powers,((2^layout.outerBits : ℕ) : ℤ)] μ
      (walshMiddleDescriptorsTime vertices x.p+45+
        walshLeftBatchTime (vertices*x.p) x.n layout.outerBits+40) Q := by
  dsimp only
  let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
  let jobs := vertices*x.p
  have hJobsW : (jobs : ℤ) ≤ lim.word := by
    change dst+2*jobs ≤ lim.space at hFit
    omega
  apply Meets.of_body hEntry
  unfold walshNativeLeftBatchBody
  refine Ends.callToThen
    (walshMiddleNativeBlock_meets layout hPrepare hDesc (by omega) hN hLive
      hSpace hTwo hNW hSW hPW hBW hFit) ?_ ?_ (by omega) ?_
  · rintro ret mem ⟨hrt,hRows,hFrame⟩
    change ret = (jobs : ℤ) at hrt
    subst ret
    exact Ends.callTo (hBatch mem hFrame hRows) (fun _ _ h => h)
      (by light_side [jobs,vertices]) (by omega) (by light_time)
  · light_side
  · light_time

set_option maxHeartbeats 1400000 in
/-- The native left path builds the exact descriptor table and evaluates
all authenticated left coefficients of that block. -/
theorem walshNativeLeftBatch_encoder_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {source μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers : ℕ}
    (hEntry : P[entry]? = some (walshNativeLeftBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshLeftBatchBody pEncode))
    (hEncode : P[pEncode]? = some (walshLeftEncoderBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseLeftRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseLeftSeedBody))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ lim.space) (hDst : output+(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits ≤ lim.space)
    (hPowers : powers+layout.outerBits ≤ lim.space)
    (hDescDst : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits))
    (hDescSupport : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) support x.n)
    (hDescPowers : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) powers layout.outerBits)
    (hDstSupport : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits) support x.n)
    (hDstPowers : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits) powers layout.outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits))
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers layout.outerBits)
    (hStride : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = source (x.bc+k) % (x.p : ℤ)) :
    let idx := block*(x.n*x.n)
    let vertices := walshMiddleBlockVertices x idx
    let jobs := vertices*x.p
    Meets lim P entry d [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,
      layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)] μ
      (walshMiddleDescriptorsTime vertices x.p+45+walshLeftBatchTime jobs x.n layout.outerBits+40)
      (fun _ mem =>
        (∀ j : Fin jobs, ∀ freq, mem (output+j.val*2^layout.outerBits+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.left source
            (layout.middleEmbed ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)) a) ∧
        (∀ i, Outside descriptor (2*jobs) i → Outside output (jobs*2^layout.outerBits) i →
          Outside support x.n i → Outside powers layout.outerBits i → mem i = μ i)) := by
  classical
  dsimp only
  let idx := block*(x.n*x.n)
  let vertices := walshMiddleBlockVertices x idx
  let jobs := vertices*x.p
  have hN : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x idx = block*x.s := by
    unfold walshMiddleBlockStart idx
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hJobsPos : 0 < jobs := by
    unfold jobs vertices walshMiddleBlockVertices
    rw [hStart]
    exact Nat.mul_pos (lt_min hS (by omega)) (NeZero.pos x.p)
  let job (j : ℕ) := (OraclePackedLayout.middleRank (x := x) (index := idx)).symm
    (if hj : j < jobs then ⟨j,hj⟩ else ⟨0,hJobsPos⟩)
  have hJob (j : Fin jobs) :
      job j.val = (OraclePackedLayout.middleRank (x := x) (index := idx)).symm j := by
    simp only [job,j.isLt,dif_pos]
    cases j; rfl
  have hNWord : (x.n : ℤ) ≤ lim.word := by
    have hn := Nat.le_mul_of_pos_right x.n layout.sidePos
    omega
  have hPWord : (x.p : ℤ) ≤ lim.word := by omega
  have hSideW : (layout.side : ℤ) ≤ lim.word := by omega
  have hBitsW : (layout.outerBits : ℤ) ≤ lim.word := by omega
  refine walshNativeLeftBatch_meets (pBatch := pBatch) layout _ hEntry hPrepare hDescEntry
    (by omega) hN hLive.le hSpace hTwo hNWord hSW hPWord hBW (by omega) (by omega)
    hSideW (by omega) (by omega) hBitsW hStride hDesc ?_
  dsimp only
  intro mem hFrame hLoaded
  have hRows' (j : ℕ) (hj : j < jobs) :
      mem (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      mem (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧
      layout.middleDecode (layout.middleEmbed (job j)) = some (job j) := by
    simpa only [hJob (⟨j,hj⟩ : Fin jobs)] using hLoaded ⟨j,hj⟩
  have hCacheRead (k : ℕ) (hk : k < x.n*x.n) :
      mem (cache+k) = source (x.bc+k) % (x.p : ℤ) := by
    rw [hFrame _ (by unfold Outside Apart at *; omega)]
    exact hCacheValues k hk
  refine (walshLeftBatch_packed_meets (fun _ => idx) (fun _ => layout)
    (fun j => layout.middleEmbed (job j)) job hBatchEntry hEncode hRows hRow hSeed hEmit hDense hFill
    hScatter hTransform hPow hLoop hStage hBlock (by omega) hTwo hSpace
    (fun _ _ => ⟨rfl,rfl⟩) (fun j hj => (hRows' j hj).2.2) hSide hCache hSupport hStride hDesc hDst
    hPowers hDescDst hDescSupport hDescPowers hDstSupport hDstPowers hCacheSupport hCacheDst
    hCachePowers hWord hCacheRead (fun j hj => ⟨(hRows' j hj).1,(hRows' j hj).2.1⟩)).mono le_rfl ?_
  rintro _ out ⟨hVal,hKeep⟩
  refine ⟨fun j freq => ?_,?_⟩
  · simpa only [hJob j,Equiv.symm_apply_apply] using
      hVal j.val j.isLt (walshWordIndex layout.outerBits freq)
  · intro i hDescOut hDstOut hSuppOut hPowOut
    exact (hKeep i ⟨hDstOut,hSuppOut,hPowOut⟩).trans (hFrame i hDescOut)

end APSPResearch

end

/-! ### merged from `OracleWalshAllRightBlocks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Walk live block ordinals using one reusable workspace. The coefficient
table is indexed globally by vertex, residue, then frequency. -/
def walshAllRightBlocksBody (pNative : ℕ) : Stmt :=
  .for 15 (v 14)
    (.call pNative [v 0,v 15,v 2,v 3,v 4,v 5,v 6,v 7,
      v 8 +' v 15 *' v 3 *' v 4 *' v 13,v 9,v 10,v 11,v 12,v 13] 16) ;;
  .set 0 (k 0)

def walshAllRightBlocksTime (blocks budget : ℕ) : ℕ :=
  blocks*(budget+80)+20

/-- Each local block output starts at its global vertex offset. A
truncated final block ends exactly at the bound of the global table. -/
theorem walshBlockExtent_eq {n s j : ℕ} (hj : j*s ≤ n) :
    j*s+min s (n-j*s) = min n ((j+1)*s) := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- The block-prefix sizes account for all vertex/residue/frequency triples
once, including when the final block is shorter. -/
theorem walshBlockOutputExtent_eq {n s p stride j : ℕ} (hj : j*s ≤ n) :
    j*s*p*stride + (min s (n-j*s)*p)*stride =
      min n ((j+1)*s)*p*stride := by
  rw [← walshBlockExtent_eq hj, Nat.add_mul, Nat.add_mul]

/-- A valid local coefficient address decodes to its block ordinal
and its address within that block's coefficient table. -/
theorem walshBlockOutput_decode {n s p stride j k : ℕ}
    (hk : k < min s (n-j*s)*p*stride) :
    (j*s*p*stride+k)/(s*p*stride) = j ∧
    (j*s*p*stride+k)%(s*p*stride) = k := by
  let volume := s*p*stride
  have hk' : k < volume := hk.trans_le
    (Nat.mul_le_mul_right stride (Nat.mul_le_mul_right p (min_le_left _ _)))
  rw [show j*s*p*stride+k = volume*j+k by dsimp [volume]; ac_rfl]
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hk'), Nat.mul_add_mod, Nat.div_eq_of_lt hk',
    Nat.mod_eq_of_lt hk',Nat.add_zero]
  exact ⟨rfl,rfl⟩

/-- Charging a full block size to each live block overshoots by at most
one block. This pays for a constant budget in the outer counted loop. -/
theorem walshLiveBlocks_fullCharge {n s blocks : ℕ}
    (hLive : ∀ j < blocks, j*s < n) : blocks*s ≤ n+s := by
  cases blocks with
  | zero => simp
  | succ b =>
    have h := hLive b (Nat.lt_succ_self b)
    rw [Nat.add_mul,Nat.one_mul]
    omega

set_option maxHeartbeats 1400000 in
theorem walshAllRightBlocks_meets
    {lim : Limits} {P : Program} {d entry pNative descriptor n s p cache support side
      output bits powers fr blocks budget : ℕ}
    {μ : ℕ → ℤ} (inverse : ℤ) (value : ℕ → ℤ)
    (hEntry : P[entry]? = some (walshAllRightBlocksBody pNative))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space)
    (hLive : ∀ j < blocks, j*s < n) (hCover : n ≤ blocks*s)
    (hOutput : output+n*p*2^bits ≤ fr)
    (hDescSep : Apart output (n*p*2^bits) descriptor (2*(s*p)))
    (hSupSep : Apart output (n*p*2^bits) support n)
    (hPowSep : Apart output (n*p*2^bits) powers bits)
    (hBlocksW : (blocks : ℤ) ≤ lim.word)
    (hArgsW : ∀ z ∈ ([descriptor,n,s,p,cache,support,side,output,bits,powers,fr,
      ((2^bits : ℕ) : ℤ)] : List ℤ), |z| ≤ lim.word)
    (_hInvW : |inverse| ≤ lim.word)
    (hJob : ∀ j < blocks, ∀ mem,
      (∀ i < fr, Outside output (min n (j*s)*p*2^bits) i →
        Outside descriptor (2*(s*p)) i → Outside support n i → Outside powers bits i →
        mem i = μ i) →
      Meets lim P pNative (d+1)
        [descriptor,j,n,s,p,cache,support,side,output+j*s*p*2^bits,bits,powers,inverse,fr,
          ((2^bits : ℕ) : ℤ)] mem budget (fun _ out =>
          (∀ k < min s (n-j*s)*p*2^bits,
            out (output+j*s*p*2^bits+k) = value (j*s*p*2^bits+k)) ∧
          (∀ i < fr, Outside (output+j*s*p*2^bits) (min s (n-j*s)*p*2^bits) i →
            Outside descriptor (2*(s*p)) i → Outside support n i → Outside powers bits i →
            out i = mem i))) :
    Meets lim P entry d [descriptor,0,n,s,p,cache,support,side,output,bits,powers,inverse,fr,
        ((2^bits : ℕ) : ℤ),blocks] μ (walshAllRightBlocksTime blocks budget) (fun _ out =>
      (∀ k < n*p*2^bits, out (output+k) = value k) ∧
      (∀ i < fr, Outside output (n*p*2^bits) i → Outside descriptor (2*(s*p)) i →
        Outside support n i → Outside powers bits i → out i = μ i)) := by
  apply Meets.of_body hEntry
  let stride : ℕ := 2^bits
  let endAt (j : ℕ) := min n (j*s)*p*stride
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < endAt j, mem (output+k) = value k) ∧
    (∀ i < fr, Outside output (endAt j) i → Outside descriptor (2*(s*p)) i →
      Outside support n i → Outside powers bits i → mem i = μ i)
  have hEndZero : endAt 0 = 0 := by simp [endAt]
  have hEndFull : endAt blocks = n*p*stride := by simp [endAt,min_eq_left hCover]
  have hSW : (s : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) s) ▸
    hArgsW s (by simp)
  have hPW : (p : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) p) ▸
    hArgsW p (by simp)
  have hPos : 1 ≤ stride := Nat.succ_le_of_lt (by dsimp [stride]; positivity)
  have hFitTwo (j : ℕ) (hj : j < blocks) :
      j*s*p ≤ n*p ∧ j*s*p*stride ≤ n*p*stride := by
    have h := Nat.mul_le_mul_right p (hLive j hj).le
    exact ⟨h,Nat.mul_le_mul_right stride h⟩
  change output+n*p*stride ≤ fr at hOutput
  change Apart output (n*p*stride) descriptor (2*(s*p)) at hDescSep
  change Apart output (n*p*stride) support n at hSupSep
  change Apart output (n*p*stride) powers bits at hPowSep
  unfold walshAllRightBlocksBody walshAllRightBlocksTime
  refine Ends.next (blocks*(budget+80)+10) (Ends.forScratch [16] Inv blocks (budget+70)
    ?_ ?_ ?_ (by intros; light_side) (by simp) (by simp) hBlocksW ?_) ?_
  · exact ⟨by simp [hEndZero],fun _ _ _ _ _ _ => rfl⟩
  · intro j loc mem hj hInv
    let base := j*s*p*stride
    let size := min s (n-j*s)*p*stride
    have hStart : endAt j = base := by simp [endAt,base,min_eq_right (hLive j hj).le]
    have hEnd : endAt (j+1) = base+size := (walshBlockOutputExtent_eq (p := p)
      (stride := stride) (hLive j hj).le).symm
    have hLen : n*p ≤ n*p*stride := by simpa using Nat.mul_le_mul_left (n*p) hPos
    obtain ⟨hPair,hWord⟩ := hFitTwo j hj
    have hVertW : ((j*s : ℕ) : ℤ) ≤ lim.word := by
      have hn : (n : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n) ▸
        hArgsW n (by simp)
      have := hLive j hj
      omega
    have hPairW : ((j*s*p : ℕ) : ℤ) ≤ lim.word := by omega
    have hPairWZ : (j : ℤ)*(s : ℤ)*(p : ℤ) ≤ lim.word := by exact_mod_cast hPairW
    change base ≤ n*p*stride at hWord
    have hBaseW : ((output+base : ℕ) : ℤ) ≤ lim.word := by omega
    have hEndBound : endAt (j+1) ≤ n*p*stride := Nat.mul_le_mul_right stride
      (Nat.mul_le_mul_right p (min_le_left n ((j+1)*s)))
    have he := hJob j hj mem hInv.2
    change Meets lim P pNative (d+1) [descriptor,j,n,s,p,cache,support,side,output+base,
      bits,powers,inverse,fr,stride] mem budget _ at he
    have hBaseCast : ((output+base : ℕ) : ℤ) =
        (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by simp [base]
    refine Ends.callTo he ?_ ?_ hDepth (by light_time)
    · rintro _ out ⟨hValues,hKeep⟩
      change (∀ k < size, out (output+base+k) = value (base+k)) at hValues
      change (∀ i < fr, Outside (output+base) size i → Outside descriptor (2*(s*p)) i →
        Outside support n i → Outside powers bits i → out i = mem i) at hKeep
      refine ⟨?_,?_⟩
      · intro k hk
        change out (output+k) = value k
        by_cases hPrior : k < base
        · have hkWord : output+k < fr := by omega
          have hDescOut : Outside descriptor (2*(s*p)) (output+k) := by
            unfold Outside Apart at *
            omega
          have hSupOut : Outside support n (output+k) := by
            unfold Outside Apart at *
            omega
          have hPowOut : Outside powers bits (output+k) := by
            unfold Outside Apart at *
            omega
          rw [hKeep _ hkWord (by unfold Outside; omega) hDescOut hSupOut hPowOut]
          exact hInv.1 k (by omega)
        · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : base ≤ k)
          simpa only [Nat.add_assoc] using hValues i (by omega)
      · intro i hi hOut hDesc hSup hPow
        exact (hKeep i hi (by unfold Outside at *; omega) hDesc hSup hPow).trans
          (hInv.2 i hi (by unfold Outside at *; omega) hDesc hSup hPow)
    · have hD := hArgsW descriptor (by simp)
      have hC := hArgsW cache (by simp)
      have hS := hArgsW support (by simp)
      have hSide := hArgsW side (by simp)
      have hO := hArgsW output (by simp)
      have hN := hArgsW n (by simp)
      have hB := hArgsW bits (by simp)
      have hP := hArgsW powers (by simp)
      have hF := hArgsW fr (by simp)
      have hStride := hArgsW (stride : ℤ) (by simp [stride])
      have hVertWZ : (j : ℤ)*(s : ℤ) ≤ lim.word := by exact_mod_cast hVertW
      have hBaseWZ : (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) ≤ lim.word :=
        hBaseCast ▸ hBaseW
      have hPartWZ : (j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) ≤ lim.word := by
        exact_mod_cast (show (base : ℤ) ≤ lim.word by omega)
      have hVert0 : 0 ≤ (j : ℤ)*(s : ℤ) := by positivity
      have hPair0 : 0 ≤ (j : ℤ)*(s : ℤ)*(p : ℤ) := by positivity
      have hPart0 : 0 ≤ (j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by positivity
      have hBase0 : 0 ≤ (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by positivity
      have hStrideCast : (stride : ℤ) = (2 : ℤ)^bits := by simp [stride]
      rw [hStrideCast] at hStride hBaseCast hBaseWZ hPartWZ hPart0 hBase0
      light_side [Nat.cast_add,Nat.cast_mul,hBaseCast]
  · intro loc mem hInv
    exact Ends.setTo 0 (by simpa only [Inv,hEndFull] using hInv) (by light_side) (by light_time)
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left blocks (show 1+(budget+70)+7 ≤ budget+80 by omega)
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshAllLeftBlocks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Walk live block ordinals using one reusable workspace. The coefficient
table is indexed globally by vertex, residue, then frequency. -/
def walshAllLeftBlocksBody (pNative : ℕ) : Stmt :=
  .for 13 (v 12)
    (.call pNative [v 0,v 13,v 2,v 3,v 4,v 5,v 6,v 7,
      v 8 +' v 13 *' v 3 *' v 4 *' v 11,v 9,v 10,v 11] 14) ;;
  .set 0 (k 0)

def walshAllLeftBlocksTime (blocks budget : ℕ) : ℕ :=
  blocks*(budget+80)+20

set_option maxHeartbeats 1400000 in
theorem walshAllLeftBlocks_meets
    {lim : Limits} {P : Program} {d entry pNative descriptor n s p cache support side
      output bits powers blocks budget : ℕ}
    {μ : ℕ → ℤ} (value : ℕ → ℤ)
    (hEntry : P[entry]? = some (walshAllLeftBlocksBody pNative))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLive : ∀ j < blocks, j*s < n) (hCover : n ≤ blocks*s)
    (hOutput : output+n*p*2^bits ≤ lim.space)
    (hDescSep : Apart output (n*p*2^bits) descriptor (2*(min s n*p)))
    (hSupSep : Apart output (n*p*2^bits) support n)
    (hPowSep : Apart output (n*p*2^bits) powers bits)
    (hBlocksW : (blocks : ℤ) ≤ lim.word)
    (hArgsW : ∀ z ∈ ([descriptor,n,s,p,cache,support,side,output,bits,powers,
      ((2^bits : ℕ) : ℤ)] : List ℤ), |z| ≤ lim.word)
    (hJob : ∀ j < blocks, ∀ mem,
      (∀ i, Outside output (min n (j*s)*p*2^bits) i →
        Outside descriptor (2*(min s n*p)) i → Outside support n i → Outside powers bits i →
        mem i = μ i) →
      Meets lim P pNative (d+1)
        [descriptor,j,n,s,p,cache,support,side,output+j*s*p*2^bits,bits,powers,
          ((2^bits : ℕ) : ℤ)] mem budget (fun _ out =>
          (∀ k < min s (n-j*s)*p*2^bits,
            out (output+j*s*p*2^bits+k) = value (j*s*p*2^bits+k)) ∧
          (∀ i, Outside (output+j*s*p*2^bits) (min s (n-j*s)*p*2^bits) i →
            Outside descriptor (2*(min s n*p)) i → Outside support n i → Outside powers bits i →
            out i = mem i))) :
    Meets lim P entry d [descriptor,0,n,s,p,cache,support,side,output,bits,powers,
        ((2^bits : ℕ) : ℤ),blocks] μ (walshAllLeftBlocksTime blocks budget) (fun _ out =>
      (∀ k < n*p*2^bits, out (output+k) = value k) ∧
      (∀ i, Outside output (n*p*2^bits) i → Outside descriptor (2*(min s n*p)) i →
        Outside support n i → Outside powers bits i → out i = μ i)) := by
  apply Meets.of_body hEntry
  let stride : ℕ := 2^bits
  let endAt (j : ℕ) := min n (j*s)*p*stride
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < endAt j, mem (output+k) = value k) ∧
    (∀ i, Outside output (endAt j) i → Outside descriptor (2*(min s n*p)) i →
      Outside support n i → Outside powers bits i → mem i = μ i)
  have hEndZero : endAt 0 = 0 := by simp [endAt]
  have hEndFull : endAt blocks = n*p*stride := by simp [endAt,min_eq_left hCover]
  have hSW : (s : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) s) ▸
    hArgsW s (by simp)
  have hPW : (p : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) p) ▸
    hArgsW p (by simp)
  have hPos : 1 ≤ stride := Nat.succ_le_of_lt (by dsimp [stride]; positivity)
  have hFitTwo (j : ℕ) (hj : j < blocks) :
      j*s*p ≤ n*p ∧ j*s*p*stride ≤ n*p*stride := by
    have h := Nat.mul_le_mul_right p (hLive j hj).le
    exact ⟨h,Nat.mul_le_mul_right stride h⟩
  change output+n*p*stride ≤ lim.space at hOutput
  change Apart output (n*p*stride) descriptor (2*(min s n*p)) at hDescSep
  change Apart output (n*p*stride) support n at hSupSep
  change Apart output (n*p*stride) powers bits at hPowSep
  unfold walshAllLeftBlocksBody walshAllLeftBlocksTime
  refine Ends.next (blocks*(budget+80)+10) (Ends.forScratch [14] Inv blocks (budget+70)
    ?_ ?_ ?_ (by intros; light_side) (by simp) (by simp) hBlocksW ?_) ?_
  · exact ⟨by simp [hEndZero],fun _ _ _ _ _ => rfl⟩
  · intro j loc mem hj hInv
    let base := j*s*p*stride
    let size := min s (n-j*s)*p*stride
    have hStart : endAt j = base := by simp [endAt,base,min_eq_right (hLive j hj).le]
    have hEnd : endAt (j+1) = base+size := (walshBlockOutputExtent_eq (p := p)
      (stride := stride) (hLive j hj).le).symm
    have hLen : n*p ≤ n*p*stride := by simpa using Nat.mul_le_mul_left (n*p) hPos
    obtain ⟨hPair,hWord⟩ := hFitTwo j hj
    have hVertW : ((j*s : ℕ) : ℤ) ≤ lim.word := by
      have hn : (n : ℤ) ≤ lim.word := abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n) ▸
        hArgsW n (by simp)
      have := hLive j hj
      omega
    have hPairW : ((j*s*p : ℕ) : ℤ) ≤ lim.word := by omega
    have hPairWZ : (j : ℤ)*(s : ℤ)*(p : ℤ) ≤ lim.word := by exact_mod_cast hPairW
    change base ≤ n*p*stride at hWord
    have hBaseW : ((output+base : ℕ) : ℤ) ≤ lim.word := by omega
    have hEndBound : endAt (j+1) ≤ n*p*stride := Nat.mul_le_mul_right stride
      (Nat.mul_le_mul_right p (min_le_left n ((j+1)*s)))
    have he := hJob j hj mem hInv.2
    change Meets lim P pNative (d+1) [descriptor,j,n,s,p,cache,support,side,output+base,
      bits,powers,stride] mem budget _ at he
    have hBaseCast : ((output+base : ℕ) : ℤ) =
        (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by simp [base]
    refine Ends.callTo he ?_ ?_ hDepth (by light_time)
    · rintro _ out ⟨hValues,hKeep⟩
      change (∀ k < size, out (output+base+k) = value (base+k)) at hValues
      change (∀ i, Outside (output+base) size i → Outside descriptor (2*(min s n*p)) i →
        Outside support n i → Outside powers bits i → out i = mem i) at hKeep
      refine ⟨?_,?_⟩
      · intro k hk
        change out (output+k) = value k
        by_cases hPrior : k < base
        · have hDescOut : Outside descriptor (2*(min s n*p)) (output+k) := by
            unfold Outside Apart at *
            omega
          have hSupOut : Outside support n (output+k) := by
            unfold Outside Apart at *
            omega
          have hPowOut : Outside powers bits (output+k) := by
            unfold Outside Apart at *
            omega
          rw [hKeep _ (by unfold Outside; omega) hDescOut hSupOut hPowOut]
          exact hInv.1 k (by omega)
        · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : base ≤ k)
          simpa only [Nat.add_assoc] using hValues i (by omega)
      · intro i hOut hDesc hSup hPow
        exact (hKeep i (by unfold Outside at *; omega) hDesc hSup hPow).trans
          (hInv.2 i (by unfold Outside at *; omega) hDesc hSup hPow)
    · have hD := hArgsW descriptor (by simp)
      have hC := hArgsW cache (by simp)
      have hS := hArgsW support (by simp)
      have hSide := hArgsW side (by simp)
      have hO := hArgsW output (by simp)
      have hN := hArgsW n (by simp)
      have hB := hArgsW bits (by simp)
      have hP := hArgsW powers (by simp)
      have hStride := hArgsW (stride : ℤ) (by simp [stride])
      have hVertWZ : (j : ℤ)*(s : ℤ) ≤ lim.word := by exact_mod_cast hVertW
      have hBaseWZ : (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) ≤ lim.word :=
        hBaseCast ▸ hBaseW
      have hPartWZ : (j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) ≤ lim.word := by
        exact_mod_cast (show (base : ℤ) ≤ lim.word by omega)
      have hVert0 : 0 ≤ (j : ℤ)*(s : ℤ) := by positivity
      have hPair0 : 0 ≤ (j : ℤ)*(s : ℤ)*(p : ℤ) := by positivity
      have hPart0 : 0 ≤ (j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by positivity
      have hBase0 : 0 ≤ (output : ℤ)+(j : ℤ)*(s : ℤ)*(p : ℤ)*(stride : ℤ) := by positivity
      have hStrideCast : (stride : ℤ) = (2 : ℤ)^bits := by simp [stride]
      rw [hStrideCast] at hStride hBaseCast hBaseWZ hPartWZ hPart0 hBase0
      light_side [Nat.cast_add,Nat.cast_mul,hBaseCast]
  · intro loc mem hInv
    exact Ends.setTo 0 (by simpa only [Inv,hEndFull] using hInv) (by light_side) (by light_time)
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left blocks (show 1+(budget+70)+7 ≤ budget+80 by omega)
    omega
  · light_time

set_option maxHeartbeats 1800000 in
/-- Execute every live left block from the cached BC matrix, reusing
descriptor and butterfly scratch and writing the global coefficient table. -/
theorem walshAllLeftBlocks_encoder_meets
    {x : OracleInst} [NeZero x.p] (hp : 0 < x.p)
    {source μ : ℕ → ℤ} {lim : Limits} {P : Program}
    {d entry pNative pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers : ℕ}
    (hEntry : P[entry]? = some (walshAllLeftBlocksBody pNative))
    (hNative : P[pNative]? = some (walshNativeLeftBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatch : P[pBatch]? = some (walshLeftBatchBody pEncode))
    (hEncode : P[pEncode]? = some (walshLeftEncoderBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseLeftRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+7 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hS : 0 < x.s) (hSW : (x.s : ℤ) ≤ lim.word)
    (hCache : cache+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hDesc : descriptor+2*(min x.s x.n*x.p) ≤ lim.space)
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(min x.s x.n*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hDescSupport : Apart descriptor (2*(min x.s x.n*x.p)) support x.n)
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = source (x.bc+k) % (x.p : ℤ))
    (hGeometry :
      let layout := oracleUnitPackedLayout x 0 hp
      let bits := layout.outerBits
      let stride : ℕ := 2^bits
      layout.side ≤ x.p ∧ ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word ∧
      (stride : ℤ) ≤ lim.word ∧ output+x.n*x.p*stride ≤ lim.space ∧
      powers+bits ≤ lim.space ∧
      Apart output (x.n*x.p*stride) descriptor (2*(min x.s x.n*x.p)) ∧
      Apart output (x.n*x.p*stride) support x.n ∧ Apart output (x.n*x.p*stride) powers bits ∧
      Apart cache (x.n*x.n) output (x.n*x.p*stride) ∧ Apart cache (x.n*x.n) powers bits ∧
      Apart descriptor (2*(min x.s x.n*x.p)) powers bits) :
    let layout := oracleUnitPackedLayout x 0 hp
    let bits := layout.outerBits
    let stride : ℕ := 2^bits
    let blocks := walshNativeBlockCount x.n x.s
    let budget := walshNativeBlockBudget (min x.s x.n) x.p (walshLeftEncoderTime x.n bits+70)
    Meets lim P entry d [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,bits,powers,
      (stride : ℤ),blocks] μ (walshAllLeftBlocksTime blocks budget) (fun _ out =>
        (∀ k < x.n*x.p*stride, out (output+k) = oracleWalshUnitFlatTable hS hp source false k) ∧
        (∀ i, Outside output (x.n*x.p*stride) i → Outside descriptor (2*(min x.s x.n*x.p)) i →
          Outside support x.n i → Outside powers bits i → out i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x 0 hp
  let bits := layout.outerBits
  let stride : ℕ := 2^bits
  let blocks := walshNativeBlockCount x.n x.s
  let budget := walshNativeBlockBudget (min x.s x.n) x.p (walshLeftEncoderTime x.n bits+70)
  change layout.side ≤ x.p ∧ ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word ∧
      (stride : ℤ) ≤ lim.word ∧ output+x.n*x.p*stride ≤ lim.space ∧
      powers+bits ≤ lim.space ∧
      Apart output (x.n*x.p*stride) descriptor (2*(min x.s x.n*x.p)) ∧
      Apart output (x.n*x.p*stride) support x.n ∧ Apart output (x.n*x.p*stride) powers bits ∧
      Apart cache (x.n*x.n) output (x.n*x.p*stride) ∧ Apart cache (x.n*x.n) powers bits ∧
      Apart descriptor (2*(min x.s x.n*x.p)) powers bits at hGeometry
  obtain ⟨hSide,hWord,hStride,hOut,hPowers,hDescSep,hSupSep,hPowSep,hCacheOut,hCachePow,hDescPow⟩ :=
    hGeometry
  have hCountMul : blocks*x.s ≤ x.n+x.s-1 := Nat.div_mul_le_self _ _
  have hLive (j : ℕ) (hj : j < blocks) : j*x.s < x.n := by
    have hh : (j+1)*x.s ≤ blocks*x.s := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have hCover : x.n ≤ blocks*x.s := by
    have hr := Nat.mod_lt (x.n+x.s-1) hS
    have hh := Nat.mod_add_div (x.n+x.s-1) x.s
    change (x.n+x.s-1)%x.s+x.s*blocks = _ at hh
    rw [Nat.mul_comm x.s blocks] at hh
    omega
  have hCount : blocks ≤ x.n := by
    apply Nat.le_of_lt_succ
    change (x.n+x.s-1)/x.s < x.n+1
    apply (Nat.div_lt_iff_lt_mul hS).mpr
    have hh : x.n ≤ x.n*x.s := Nat.le_mul_of_pos_right _ hS
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have hn := Nat.le_mul_of_pos_right x.n layout.sidePos
    omega
  have hPW : (x.p : ℤ) ≤ lim.word := by omega
  have hSideW : (layout.side : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  have hArgs (z : ℤ) (hz : z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,bits,powers,
      (stride : ℤ)] : List ℤ)) : |z| ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.abs_cast] <;> omega
  refine walshAllLeftBlocks_meets (budget := budget) (oracleWalshUnitFlatTable hS hp source false)
    hEntry (by omega) hSpace hLive hCover hOut hDescSep hSupSep hPowSep (by omega) hArgs ?_
  intro j hj mem hFrame
  let idx := j*(x.n*x.n)
  let localLayout := oracleUnitPackedLayout x idx hp
  let vertices := walshMiddleBlockVertices x idx
  let base := j*x.s*x.p*stride
  let size := vertices*x.p*stride
  have hjLive := hLive j hj
  have hN : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x idx = j*x.s := by
    unfold walshMiddleBlockStart idx
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hVertices : vertices = min x.s (x.n-j*x.s) := by
    unfold vertices walshMiddleBlockVertices
    rw [hStart]
  have hCap : vertices ≤ min x.s x.n := walshMiddleBlockVertices_le_cap x idx
  have hDescLen : 2*(vertices*x.p) ≤ 2*(min x.s x.n*x.p) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hCap)
  have hEnd : base+size ≤ x.n*x.p*stride := by
    simp only [base,size,hVertices,walshBlockOutputExtent_eq (p := x.p) (stride := stride) hjLive.le]
    exact Nat.mul_le_mul_right stride (Nat.mul_le_mul_right _ (min_le_left _ _))
  change (∀ i, Outside output (min x.n (j*x.s)*x.p*stride) i →
    Outside descriptor (2*(min x.s x.n*x.p)) i → Outside support x.n i →
    Outside powers bits i → mem i = μ i) at hFrame
  rw [min_eq_right hjLive.le] at hFrame
  change (∀ i, Outside output base i → Outside descriptor (2*(min x.s x.n*x.p)) i →
    Outside support x.n i → Outside powers bits i → mem i = μ i) at hFrame
  have hInCache (k : ℕ) (hk : k < x.n*x.n) :
      mem (cache+k) = source (x.bc+k) % (x.p : ℤ) := by
    rw [hFrame _ (by clear * - hCacheOut hk hEnd; unfold Outside; unfold Apart at hCacheOut; omega)
      (by clear * - hCacheDesc hk; unfold Outside; unfold Apart at hCacheDesc; omega)
      (by clear * - hCacheSupport hk; unfold Outside; unfold Apart at hCacheSupport; omega)
      (by clear * - hCachePow hk; unfold Outside; unfold Apart at hCachePow; omega)]
    exact hCacheValues k hk
  have hDescLocal : descriptor+2*(vertices*x.p) ≤ lim.space := by omega
  have hDstLocal : output+base+size ≤ lim.space := by omega
  have hDescDstLocal : Apart descriptor (2*(vertices*x.p)) (output+base) size := by
    clear * - hDescSep hDescLen hEnd
    unfold Apart at hDescSep hDescLen hEnd ⊢
    omega
  have hDescSupLocal : Apart descriptor (2*(vertices*x.p)) support x.n := by
    clear * - hDescSupport hDescLen
    unfold Apart at hDescSupport hDescLen ⊢
    omega
  have hDescPowLocal : Apart descriptor (2*(vertices*x.p)) powers bits := by
    clear * - hDescPow hDescLen
    unfold Apart at hDescPow hDescLen ⊢
    omega
  have hDstSupLocal : Apart (output+base) size support x.n := by
    clear * - hSupSep hEnd
    unfold Apart at hSupSep hEnd ⊢
    omega
  have hDstPowLocal : Apart (output+base) size powers bits := by
    clear * - hPowSep hEnd
    unfold Apart at hPowSep hEnd ⊢
    omega
  have hCacheDstLocal : Apart cache (x.n*x.n) (output+base) size := by
    clear * - hCacheOut hEnd
    unfold Apart at hCacheOut hEnd ⊢
    omega
  have hCacheDescLocal : Apart cache (x.n*x.n) descriptor (2*(vertices*x.p)) := by
    clear * - hCacheDesc hDescLen
    unfold Apart at hCacheDesc hDescLen ⊢
    omega
  have he := walshNativeLeftBatch_encoder_meets (d := d+1) localLayout hNative hPrepare hDescEntry
    hBatch hEncode hRows hRow hSeed hEmit hDense hFill hScatter hTransform hPow hLoop hStage hBlock
    hDepth hTwo hSpace hSide hCache hSupport hS hjLive (by omega) hSW hDescLocal hDstLocal
    hPowers hDescDstLocal hDescSupLocal hDescPowLocal hDstSupLocal hDstPowLocal hCacheDstLocal
    hCacheDescLocal hCacheSupport hCachePow hStride hWord hInCache
  refine he.mono (walshNativeBlockBudget_mono (jobFuel := walshLeftEncoderTime x.n bits+70) hCap) ?_
  rintro _ out ⟨hVal,hKeep⟩
  refine ⟨fun k hk => ?_,?_⟩
  · change k < min x.s (x.n-j*x.s)*x.p*stride at hk
    have hkLocal : k < size := by rwa [← hVertices] at hk
    have hs : 0 < stride := by dsimp [stride]; positivity
    have hkJob : k/stride < vertices*x.p := (Nat.div_lt_iff_lt_mul hs).mpr hkLocal
    let job : Fin (vertices*x.p) := ⟨k/stride,hkJob⟩
    let rank : Fin stride := ⟨k%stride,Nat.mod_lt _ hs⟩
    let freq := (walshWordIndex bits).symm rank
    have hAddr : job.val*stride+rank.val = k := by
      have hh := Nat.mod_add_div k stride
      dsimp [job,rank]
      rw [Nat.mul_comm,Nat.add_comm]
      exact hh
    have hRead := hVal job freq
    change out (output+base+job.val*stride+(walshWordIndex bits freq).val) = _ at hRead
    rw [show walshWordIndex bits freq = rank from Equiv.apply_symm_apply _ _,Nat.add_assoc,hAddr] at hRead
    change out (output+base+k) = oracleWalshUnitFlatTable hS hp source false (base+k)
    have hFlat := oracleWalshUnitFlatTable_blockOffset (index := idx) hS hp source false hkLocal
    change oracleWalshUnitFlatTable hS hp source false
      ((walshMiddleBlockStart x idx*x.p)*stride+k) = _ at hFlat
    rw [hStart] at hFlat
    exact hRead.trans hFlat.symm
  · intro i hDst hDescOut hSup hPowOut
    change (∀ i, Outside descriptor (2*(vertices*x.p)) i → Outside (output+base) size i →
      Outside support x.n i → Outside powers bits i → out i = mem i) at hKeep
    change Outside (output+base) (min x.s (x.n-j*x.s)*x.p*stride) i at hDst
    rw [← hVertices] at hDst
    apply hKeep i
    · unfold Outside at *
      omega
    · exact hDst
    · exact hSup
    · exact hPowOut

end APSPResearch

end

/-! ### merged from `OracleWalshTrialInverse` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- One inverse setup for the whole trial, using a dedicated powers table. -/
def walshTrialInversePrepareBody (pPow pInverse : ℕ) : Stmt :=
  .call pPow [v 3,v 4,k 2] 5 ;;
  .call pInverse [v 0,v 1,v 2,v 3,v 4] 0

def walshTrialInversePrepareTime (p exponent invBits : ℕ) : ℕ :=
  powTableTime invBits+oraclePowTwoInverseTime p exponent invBits+20

theorem walshTrialInversePrepare_meets
    {lim : Limits} {P : Program} {d entry pPow pInverse pHalf pMod pQuot p exponent fr powers invBits : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hpowEntry : P[pPow]? = some powTableBody)
    (hinvEntry : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hhalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hmodEntry : P[pMod]? = some emodBody) (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth) (hOdd : Odd p) (hp : 1 < p)
    (hmod : Emod.Pre lim 2 p fr) (hregion : powers+invBits ≤ fr)
    (hfit : p ≤ 2^invBits) (hword : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hexponent : (exponent : ℤ) ≤ lim.word) :
    Meets lim P entry d [p,exponent,fr,powers,invBits] μ
      (walshTrialInversePrepareTime p exponent invBits)
      (fun ret mem => 0 ≤ ret ∧ ret < (p : ℤ) ∧
        ((2 : ℤ)^exponent : ZMod p) * (ret : ZMod p) = 1 ∧
        KeptBut μ mem fr powers invBits) := by
  apply Meets.of_body he
  have hspace := hmod.space
  have hfree := hmod.free
  have hmodWord := hmod.word
  have hpowers (j : ℕ) (hj : j ≤ invBits) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hW : ((2^invBits : ℕ) : ℤ) ≤ lim.word := by
      push_cast
      have := show (0 : ℤ) ≤ (2 : ℤ)^invBits by positivity
      omega
    exact (by exact_mod_cast hp : ((2^j : ℕ) : ℤ) ≤ ((2^invBits : ℕ) : ℤ)).trans hW
  have hPow := powTable_meets (d := d+1) (μ := μ) (dst := powers) (L := invBits)
    hpowEntry hspace (by omega) hpowers
  unfold walshTrialInversePrepareBody walshTrialInversePrepareTime
  light_call hPow with ret mem hpost
  obtain ⟨hTable,hFrame⟩ := hpost
  have hInv := oraclePowTwoInverse_meets (d := d+1) (μ := mem)
    hinvEntry hhalf hmodEntry hquotEntry hdepth hmod hOdd hp hTable hregion hfit hword hexponent
  refine Ends.callTo hInv ?_ (by light_side) (by omega) (by light_time)
  rintro inverse out ⟨hNonneg,hReduced,hProduct,hKept⟩
  refine ⟨hNonneg,hReduced,hProduct,?_⟩
  rintro k ⟨hk,ho⟩
  exact (hKept k hk).trans (hFrame k ho)

/-- Call the all-block right encoder once with the computed inverse. Entry
arguments use its ordinary ABI with the side exponent in slot eleven,
followed by the dedicated inverse powers base and length. -/
def walshUnitAllRightBlocksBody (pPrepare pAll : ℕ) : Stmt :=
  .call pPrepare [v 4,v 11,v 12,v 15,v 16] 17 ;;
  .call pAll [v 0,k 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 17,v 12,v 13,v 14] 0

/-- The entire block scan receives one authenticated inverse and a
protected input frame. The output predicate belongs to the scan. -/
theorem walshUnitAllRightBlocks_meets
    {x : OracleInst} (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {lim : Limits} {P : Program}
    {d entry pPrepare pPow pInverse pHalf pMod pQuot pAll descriptor cache support output powers fr blocks
      invPowers invBits allTime : ℕ}
    {μ : ℕ → ℤ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshUnitAllRightBlocksBody pPrepare pAll))
    (hPrepare : P[pPrepare]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hpowEntry : P[pPow]? = some powTableBody)
    (hinvEntry : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hhalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hmodEntry : P[pMod]? = some emodBody) (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+3 < lim.depth)
    (hmod : Emod.Pre lim 2 x.p fr) (hregion : invPowers+invBits ≤ fr)
    (hfit : x.p ≤ 2^invBits) (hword : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hexponent : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hArgsW : let layout := oracleUnitPackedLayout x 0 hp
      ∀ z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,fr,
        ((2^layout.outerBits : ℕ) : ℤ),blocks] : List ℤ), |z| ≤ lim.word)
    (hAll :
      let layout := oracleUnitPackedLayout x 0 hp
      ∀ (inverse : ℤ) (mem : ℕ → ℤ) (unit : (ZMod x.p)ˣ),
        (unit : ZMod x.p) = layout.side →
        (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p) →
        (0 ≤ inverse ∧ inverse < (x.p : ℤ)) →
        KeptBut μ mem fr invPowers invBits →
        Meets lim P pAll (d+1)
          [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,
            powers,inverse,fr,((2^layout.outerBits : ℕ) : ℤ),blocks] mem allTime Q) :
    let layout := oracleUnitPackedLayout x 0 hp
    Meets lim P entry d [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,
        layout.outerBits,powers,Nat.clog 4 x.p,fr,((2^layout.outerBits : ℕ) : ℤ),blocks,invPowers,invBits] μ
      (walshUnitRightBatchTime x.p (Nat.clog 4 x.p) invBits allTime) Q := by
  dsimp only
  apply Meets.of_body he
  let layout := oracleUnitPackedLayout x 0 hp
  have hspace := hmod.space
  have hfree := hmod.free
  have hmodWord := hmod.word
  have hD := hArgsW descriptor (by simp)
  have hN := hArgsW x.n (by simp)
  have hS := hArgsW x.s (by simp)
  have hC := hArgsW cache (by simp)
  have hSup := hArgsW support (by simp)
  have hSide := hArgsW (layout.side : ℤ) (by simp [layout])
  have hOut := hArgsW output (by simp)
  have hBits := hArgsW (layout.outerBits : ℤ) (by simp [layout])
  have hPow := hArgsW powers (by simp)
  have hStride := hArgsW ((2^layout.outerBits : ℕ) : ℤ) (by simp [layout])
  have hBlocks := hArgsW blocks (by simp)
  have hPrep := walshTrialInversePrepare_meets (d := d+1) (μ := μ) hPrepare hpowEntry hinvEntry
    hhalf hmodEntry hquotEntry hdepth hOdd hpOne hmod hregion hfit hword hexponent
  unfold walshUnitAllRightBlocksBody walshUnitRightBatchTime
  light_call hPrep using layout,walshTrialInversePrepareTime with inverse mem hPost
  obtain ⟨hNonneg,hReduced,hProduct,hKeep⟩ := hPost
  obtain ⟨unit,hUnit,hInv⟩ := oracleUnitSide_runtime_unit hProduct
  have hRun := hAll inverse mem unit hUnit hInv ⟨hNonneg,hReduced⟩ hKeep
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side [layout]) (by omega)
    (by light_time [walshTrialInversePrepareTime])

/-- Run the verified all-block controller under the one-time inverse setup. -/
theorem walshUnitAllRightBlocks_controller_meets
    {x : OracleInst} (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {lim : Limits} {P : Program}
    {d entry pPrepare pPow pInverse pHalf pMod pQuot pAll pNative descriptor cache support output powers fr blocks
      invPowers invBits budget : ℕ}
    {μ : ℕ → ℤ} (value : ℕ → ℤ)
    (he : P[entry]? = some (walshUnitAllRightBlocksBody pPrepare pAll))
    (hAllEntry : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hPrepare : P[pPrepare]? = some (walshTrialInversePrepareBody pPow pInverse))
    (hpowEntry : P[pPow]? = some powTableBody)
    (hinvEntry : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hhalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hmodEntry : P[pMod]? = some emodBody) (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+3 < lim.depth)
    (hmod : Emod.Pre lim 2 x.p fr) (hregion : invPowers+invBits ≤ fr)
    (hfit : x.p ≤ 2^invBits) (hword : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hexponent : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hArgsW : let layout := oracleUnitPackedLayout x 0 hp
      ∀ z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,fr,
        ((2^layout.outerBits : ℕ) : ℤ),blocks] : List ℤ), |z| ≤ lim.word)
    (hLive : ∀ j < blocks, j*x.s < x.n) (hCover : x.n ≤ blocks*x.s)
    (hOutput : output+x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits ≤ fr)
    (hDescSep : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits) descriptor (2*(x.s*x.p)))
    (hSupSep : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits) support x.n)
    (hPowSep : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits)
      powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hJob :
      let layout := oracleUnitPackedLayout x 0 hp
      ∀ (inverse : ℤ) (prepared : ℕ → ℤ) (unit : (ZMod x.p)ˣ),
        (unit : ZMod x.p) = layout.side →
        (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p) →
        (0 ≤ inverse ∧ inverse < (x.p : ℤ)) →
        KeptBut μ prepared fr invPowers invBits →
        ∀ j < blocks, ∀ mem,
          (∀ i < fr, Outside output (min x.n (j*x.s)*x.p*2^layout.outerBits) i →
            Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
            Outside powers layout.outerBits i → mem i = prepared i) →
          Meets lim P pNative (d+2)
            [descriptor,j,x.n,x.s,x.p,cache,support,layout.side,output+j*x.s*x.p*2^layout.outerBits,
              layout.outerBits,powers,inverse,fr,((2^layout.outerBits : ℕ) : ℤ)] mem budget
            (fun _ out =>
              (∀ k < min x.s (x.n-j*x.s)*x.p*2^layout.outerBits,
                out (output+j*x.s*x.p*2^layout.outerBits+k) = value (j*x.s*x.p*2^layout.outerBits+k)) ∧
              (∀ i < fr, Outside (output+j*x.s*x.p*2^layout.outerBits)
                  (min x.s (x.n-j*x.s)*x.p*2^layout.outerBits) i →
                Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
                Outside powers layout.outerBits i → out i = mem i))) :
    let layout := oracleUnitPackedLayout x 0 hp
    Meets lim P entry d [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,
        layout.outerBits,powers,Nat.clog 4 x.p,fr,((2^layout.outerBits : ℕ) : ℤ),blocks,invPowers,invBits] μ
      (walshUnitRightBatchTime x.p (Nat.clog 4 x.p) invBits (walshAllRightBlocksTime blocks budget))
      (fun _ out =>
        (∀ k < x.n*x.p*2^layout.outerBits, out (output+k) = value k) ∧
        (∀ i < fr, Outside output (x.n*x.p*2^layout.outerBits) i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i → Outside powers layout.outerBits i →
          Outside invPowers invBits i → out i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x 0 hp
  have hSpace := hmod.space
  have hFree := hmod.free
  have hModWord := hmod.word
  have hFr : fr ≤ lim.space := by omega
  have hBW₁ := hArgsW blocks (by simp)
  have hBlocksW : (blocks : ℤ) ≤ lim.word := by simpa using hBW₁
  have hArgs' : ∀ z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,fr,
        ((2^layout.outerBits : ℕ) : ℤ)] : List ℤ), |z| ≤ lim.word := by
    intro z hz
    apply hArgsW z
    change z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,
      powers,fr,((2^layout.outerBits : ℕ) : ℤ)] : List ℤ) ++ [(blocks : ℤ)]
    exact List.mem_append.mpr (Or.inl hz)
  refine walshUnitAllRightBlocks_meets hp hOdd hpOne _ he hPrepare hpowEntry hinvEntry hhalf
    hmodEntry hquotEntry hdepth hmod hregion hfit hword hexponent hArgsW ?_
  dsimp only
  intro inverse prepared unit hUnit hInverse hReduced hFrame
  have hInverseW : |inverse| ≤ lim.word := by
    rw [abs_of_nonneg hReduced.1]
    omega
  refine (walshAllRightBlocks_meets inverse value hAllEntry (by omega) hSpace hFr hLive hCover
    hOutput hDescSep hSupSep hPowSep hBlocksW hArgs' hInverseW
    (hJob inverse prepared unit hUnit hInverse hReduced hFrame)).mono le_rfl ?_
  rintro _ out ⟨hValue,hKeep⟩
  refine ⟨hValue,?_⟩
  intro i hi hOut hDesc hSup hPow hInvPow
  exact (hKeep i hi hOut hDesc hSup hPow).trans (hFrame i ⟨hi,hInvPow⟩)

end APSPResearch

end

/-! ### merged from `OracleWalshTrialTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Materialize both tables using shared transform scratch. The right
controller owns the inverse preparation and runs after the left controller. -/
def walshTrialTablesBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft [v 0,k 0,v 1,v 2,v 3,v 4,v 6,v 7,v 8,v 10,v 11,v 12,v 13] 18 ;;
  .call pRight [v 0,k 0,v 1,v 2,v 3,v 5,v 6,v 7,v 9,v 10,v 11,v 14,v 15,v 12,v 13,v 16,v 17] 0

def walshTrialTablesTime (leftTime rightTime : ℕ) : ℕ := leftTime+rightTime+100

theorem walshTrialTables_meets
    {lim : Limits} {P : Program} {d entry pLeft pRight descriptor n s p leftCache rightCache
      support side left right bits powers stride blocks exponent fr invPowers invBits
      descCells leftTime rightTime : ℕ} {μ : ℕ → ℤ}
    (value : Bool → ℕ → ℤ)
    (he : P[entry]? = some (walshTrialTablesBody pLeft pRight)) (hdepth : d < lim.depth)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hleftEnd : left+n*p*stride ≤ fr)
    (hdisjoint : Apart left (n*p*stride) right (n*p*stride) ∧
      Apart left (n*p*stride) descriptor descCells ∧ Apart left (n*p*stride) support n ∧
      Apart left (n*p*stride) powers bits ∧ Apart left (n*p*stride) invPowers invBits)
    (hleft : Meets lim P pLeft (d+1)
      [descriptor,0,n,s,p,leftCache,support,side,left,bits,powers,stride,blocks] μ leftTime
      (fun _ out => (∀ i < n*p*stride, out (left+i) = value false i) ∧
        (∀ i, Outside left (n*p*stride) i → Outside descriptor descCells i →
          Outside support n i → Outside powers bits i → out i = μ i)))
    (hright : ∀ mem,
      (∀ i, Outside left (n*p*stride) i → Outside descriptor descCells i →
        Outside support n i → Outside powers bits i → mem i = μ i) →
      Meets lim P pRight (d+1)
        [descriptor,0,n,s,p,rightCache,support,side,right,bits,powers,exponent,fr,stride,blocks,
          invPowers,invBits] mem rightTime (fun _ out =>
          (∀ i < n*p*stride, out (right+i) = value true i) ∧
          (∀ i < fr, Outside right (n*p*stride) i → Outside descriptor descCells i →
            Outside support n i → Outside powers bits i → Outside invPowers invBits i → out i = mem i))) :
    Meets lim P entry d [descriptor,n,s,p,leftCache,rightCache,support,side,left,right,bits,powers,
      stride,blocks,exponent,fr,invPowers,invBits] μ (walshTrialTablesTime leftTime rightTime) (fun _ out =>
      (∀ i < n*p*stride, out (left+i) = value false i) ∧
      (∀ i < n*p*stride, out (right+i) = value true i) ∧
      (∀ i < fr, Outside left (n*p*stride) i → Outside right (n*p*stride) i →
        Outside descriptor descCells i → Outside support n i → Outside powers bits i →
        Outside invPowers invBits i → out i = μ i)) := by
  apply Meets.of_body he
  unfold walshTrialTablesBody walshTrialTablesTime
  refine Ends.callToThen hleft ?_ (by light_side) hdepth (by light_time)
  rintro _ mem ⟨hvals,hkeep⟩
  refine Ends.callTo (hright mem hkeep) ?_ (by light_side) hdepth (by light_time)
  rintro _ out ⟨hout,hframe⟩
  obtain ⟨hLR,hLD,hLS,hLP,hLI⟩ := hdisjoint
  refine ⟨?_,hout,?_⟩
  · intro i hi
    exact (hframe (left+i) (by omega) (by unfold Outside Apart at *; omega)
      (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
      (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)).trans (hvals i hi)
  · intro i hi hL hR hD hS hP hI
    exact (hframe i hi hR hD hS hP hI).trans (hkeep i hL hD hS hP)

open APSP.PriceCertificate in
/-- The two procedure calls add a constant to the proved native trial
budget. This pays for the combined table materialization entry itself. -/
theorem walshTrialTablesFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      ((walshNativeFixedTrialEncoderFuel x hp+100 : ℕ) : ℝ) ≤ K*(x.n : ℝ)^rate := by
  obtain ⟨K,N,hK,hfuel⟩ := walshNativeFixedTrialEncoderFuel_witness cutoff gapBits hcutoff hgap
  refine ⟨K+100,N,by positivity,?_⟩
  intro x hp factors hn hN hs hprod hlen hpool phase rate
  have hrate := savedHighEncoder_volumeExponent (phase := phase)
    (by unfold phase fullFoldWitnessBlockExponent; positivity)
  have hr : 0 ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hrate ⊢
    linarith only [hrate]
  have hpow : 1 ≤ (x.n : ℝ)^rate := Real.one_le_rpow (by exact_mod_cast hn) hr
  have hb := hfuel x hp factors hn hN hs hprod hlen hpool
  change (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤ K*(x.n : ℝ)^rate at hb
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
  exact add_le_add hb (by linarith)

end APSPResearch

end

/-! ### merged from `OracleWalshTrialRightNative` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1600000 in
/-- Native right block callback for the once-per-trial inverse controller. -/
theorem walshTrialRightNative_job_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (hp : 0 < x.p)
    {source initial prepared μ : ℕ → ℤ} (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = oracleUnitSide x.p)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers fr invPowers invBits budget : ℕ}
    (hEntry : P[entry]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hDst : output+x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits ≤ fr)
    (hPowers : powers+(oracleUnitPackedLayout x 0 hp).outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*(x.s*x.p)) output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits))
    (hDescSupport : Apart descriptor (2*(x.s*x.p)) support x.n)
    (hDescPowers : Apart descriptor (2*(x.s*x.p)) powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hDstSupport : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits) support x.n)
    (hDstPowers : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits)
      powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits))
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(x.s*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hCacheInv : Apart cache (x.n*x.n) invPowers invBits)
    (hStride : ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hCacheValues : ∀ k < x.n*x.n, initial (cache+k) = (-source (x.ac+k)) % (x.p : ℤ))
    (hPrepFrame : KeptBut initial prepared fr invPowers invBits)
    (hPriorFrame :
      ∀ i < fr,
        Outside output (min x.n (block*x.s)*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits) i →
        Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
        Outside powers (oracleUnitPackedLayout x 0 hp).outerBits i → μ i = prepared i)
    (hBudget : walshMiddleDescriptorsTime (min x.s (x.n-block*x.s)) x.p+45+
      walshRightBatchTime (min x.s (x.n-block*x.s)*x.p) x.n x.p (oracleUnitPackedLayout x 0 hp).outerBits+40 ≤ budget)
    (value : ℕ → ℤ)
    (hValue :
      let idx := block*(x.n*x.n)
      let layout := oracleUnitPackedLayout x idx hp
      let stride := 2^layout.outerBits
      ∀ j : Fin (walshMiddleBlockVertices x idx*x.p), ∀ freq,
        value (block*x.s*x.p*stride+j.val*stride+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source
            (layout.middleEmbed ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)) a) :
    let layout := oracleUnitPackedLayout x 0 hp
    let stride := 2^layout.outerBits
    let start := block*x.s*x.p*stride
    let size := min x.s (x.n-block*x.s)*x.p*stride
    Meets lim P entry d [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output+start,
      layout.outerBits,powers,inverse,fr,(stride : ℤ)] μ budget (fun _ out =>
        (∀ k < size, out (output+start+k) = value (start+k)) ∧
        (∀ i < fr, Outside (output+start) size i → Outside descriptor (2*(x.s*x.p)) i →
          Outside support x.n i → Outside powers layout.outerBits i → out i = μ i)) := by
  dsimp only
  let idx := block*(x.n*x.n)
  let layout := oracleUnitPackedLayout x idx hp
  let stride := 2^layout.outerBits
  let start := block*x.s*x.p*stride
  let vertices := min x.s (x.n-block*x.s)
  let size := vertices*x.p*stride
  have hn : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x idx = block*x.s := by
    unfold walshMiddleBlockStart idx
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hn hn)]
  have hVert : walshMiddleBlockVertices x idx = vertices := by
    simp [walshMiddleBlockVertices,hStart,vertices]
  have hDescLen : 2*(vertices*x.p) ≤ 2*(x.s*x.p) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_left _ _))
  have hOutputLen : start+size ≤ x.n*x.p*stride := by
    rw [show start+size = min x.n ((block+1)*x.s)*x.p*stride from
      walshBlockOutputExtent_eq hLive.le]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left _ _))
  have hInput (k : ℕ) (hk : k < x.n*x.n) : μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) := by
    have hPrevBound : min x.n (block*x.s)*x.p*stride ≤ x.n*x.p*stride :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left _ _))
    change Apart cache (x.n*x.n) output (x.n*x.p*stride) at hCacheDst
    change Apart cache (x.n*x.n) powers layout.outerBits at hCachePowers
    change (∀ i < fr, Outside output (min x.n (block*x.s)*x.p*stride) i → Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i → Outside powers layout.outerBits i → μ i = prepared i) at hPriorFrame
    rw [hPriorFrame _ (by omega) (by
      unfold Outside Apart at *
      omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
    rw [hPrepFrame _ ⟨by omega,by unfold Outside Apart at *; omega⟩]
    exact hCacheValues k hk
  change output+x.n*x.p*stride ≤ fr at hDst
  change Apart descriptor (2*(x.s*x.p)) output (x.n*x.p*stride) at hDescDst
  change Apart output (x.n*x.p*stride) support x.n at hDstSupport
  change Apart output (x.n*x.p*stride) powers layout.outerBits at hDstPowers
  change Apart cache (x.n*x.n) output (x.n*x.p*stride) at hCacheDst
  have hDescDst' : Apart descriptor (2*(vertices*x.p)) (output+start) size := by unfold Apart at *; omega
  have hDescSupport' : Apart descriptor (2*(vertices*x.p)) support x.n := by unfold Apart at *; omega
  change Apart descriptor (2*(x.s*x.p)) powers layout.outerBits at hDescPowers
  have hDescPowers' : Apart descriptor (2*(vertices*x.p)) powers layout.outerBits := by unfold Apart at *; omega
  have hDstSupport' : Apart (output+start) size support x.n := by unfold Apart at *; omega
  have hDstPowers' : Apart (output+start) size powers layout.outerBits := by unfold Apart at *; omega
  have hCacheDst' : Apart cache (x.n*x.n) (output+start) size := by unfold Apart at *; omega
  have hCacheDesc' : Apart cache (x.n*x.n) descriptor (2*(vertices*x.p)) := by unfold Apart at *; omega
  have he := walshNativeRightBatch_encoder_meets (output := output+start) (cache := cache) (descriptor := descriptor) layout inverse unit hunit hinverse hEntry hPrepare
    hDescEntry hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter hTransform hPow
    hLoop hStage hBlock hDepth hTwo hSpace hModPre (oracleUnitSide_bounds hp).2.1 hCache hSupport
    hFr hS hLive hBW hSW (by rw [hVert]; omega) (by rw [hVert]; change output+start+size ≤ fr; omega)
    hPowers (by rw [hVert]; exact hDescDst') (by rw [hVert]; exact hDescSupport')
    (by rw [hVert]; exact hDescPowers') (by rw [hVert]; exact hDstSupport')
    (by rw [hVert]; exact hDstPowers') (by rw [hVert]; exact hCacheDst')
    (by rw [hVert]; exact hCacheDesc') hCacheSupport hCachePowers hStride hWord hInverseFit hInput
  refine he.mono ?_ ?_
  · rw [hVert]
    exact hBudget
  · rintro _ out ⟨hc,hf⟩
    refine ⟨?_,?_⟩
    · intro k hk
      have hstride : 0 < stride := by dsimp [stride]; positivity
      have hq : k/stride < vertices*x.p := by
        change k < (vertices*x.p)*stride at hk
        rw [Nat.mul_comm (vertices*x.p) stride] at hk
        exact Nat.div_lt_of_lt_mul hk
      let j : Fin (walshMiddleBlockVertices x idx*x.p) := ⟨k/stride,by rwa [hVert]⟩
      let freq := (walshWordIndex layout.outerBits).symm ⟨k%stride,Nat.mod_lt _ hstride⟩
      have hRank : (walshWordIndex layout.outerBits freq).val = k%stride := by
        simp [freq]
      have hSplit : j.val*stride+(walshWordIndex layout.outerBits freq).val = k := by
        rw [hRank]
        simpa [j,Nat.mul_comm] using Nat.div_add_mod k stride
      have he := hc j freq
      have hv := hValue j freq
      change out (output+start+j.val*stride+(walshWordIndex layout.outerBits freq).val) = _ at he
      change value (start+j.val*stride+(walshWordIndex layout.outerBits freq).val) = _ at hv
      rw [Nat.add_assoc,hSplit] at he hv
      exact he.trans hv.symm
    · intro i hi hOut hDesc' hSup hPow'
      apply hf i hi
      · rw [hVert]
        unfold Outside at *
        omega
      · rw [hVert]
        exact hOut
      · exact hSup
      · exact hPow'

/-- Canonical flat-table coefficients satisfy the local native callback's
indexing premise, without any additional routing assumption. -/
theorem walshTrialRightNative_flatCoefficient
    {x : OracleInst} [NeZero x.p] {block : ℕ} (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) :
    let idx := block*(x.n*x.n)
    let layout := oracleUnitPackedLayout x idx hp
    let stride := 2^layout.outerBits
    ∀ j : Fin (walshMiddleBlockVertices x idx*x.p), ∀ freq,
      oracleWalshUnitFlatTable hs hp source true
        (block*x.s*x.p*stride+j.val*stride+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source
            (layout.middleEmbed ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)) a := by
  dsimp only
  intro j freq
  let idx := block*(x.n*x.n)
  have hStart : walshMiddleBlockStart x idx = block*x.s := by
    unfold walshMiddleBlockStart idx
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hn hn)]
  have h := oracleWalshUnitFlatTable_block hs hp source true
    ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j) freq
  dsimp only at h
  rw [hStart] at h
  have hRank : ((OraclePackedLayout.middleRank (x := x) (index := idx)) ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)).val = j.val :=
    congrArg Fin.val ((OraclePackedLayout.middleRank (x := x) (index := idx)).apply_symm_apply j)
  simp only [walshBatchCoefficientRank,hRank] at h
  simpa only [ite_true,Nat.add_assoc] using h

set_option maxHeartbeats 1000000 in
/-- Run one inverse setup followed by all genuine native right blocks. -/
theorem walshTrialRightNative_meets
    {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {source μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers fr invPowers invBits budget blocks
      pTrialPrepare pAll pNative pInitPow pInverse pHalf pQuot : ℕ}
    (hEntry : P[entry]? = some (walshUnitAllRightBlocksBody pTrialPrepare pAll))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hTrial : P[pTrialPrepare]? = some (walshTrialInversePrepareBody pInitPow pInverse))
    (hInitPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+invBits ≤ fr)
    (hInvFit : x.p ≤ 2^invBits) (hInvWord : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+8 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hS : 0 < x.s) (hLive : ∀ j < blocks, j*x.s < x.n) (hCover : x.n ≤ blocks*x.s)
    (hBlocksW : (blocks : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hDst : output+x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits ≤ fr)
    (hPowers : powers+(oracleUnitPackedLayout x 0 hp).outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*(x.s*x.p)) output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits))
    (hDescSupport : Apart descriptor (2*(x.s*x.p)) support x.n)
    (hDescPowers : Apart descriptor (2*(x.s*x.p)) powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hDstSupport : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits) support x.n)
    (hDstPowers : Apart output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits)
      powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output (x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits))
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(x.s*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers (oracleUnitPackedLayout x 0 hp).outerBits)
    (hCacheInv : Apart cache (x.n*x.n) invPowers invBits)
    (hStride : ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ))
    (hBudget : ∀ j < blocks, walshMiddleDescriptorsTime (min x.s (x.n-j*x.s)) x.p+45+
      walshRightBatchTime (min x.s (x.n-j*x.s)*x.p) x.n x.p (oracleUnitPackedLayout x 0 hp).outerBits+40 ≤ budget) :
    let layout := oracleUnitPackedLayout x 0 hp
    Meets lim P entry d [descriptor,0,x.n,x.s,x.p,cache,support,layout.side,output,
        layout.outerBits,powers,Nat.clog 4 x.p,fr,((2^layout.outerBits : ℕ) : ℤ),blocks,invPowers,invBits] μ
      (walshUnitRightBatchTime x.p (Nat.clog 4 x.p) invBits (walshAllRightBlocksTime blocks budget))
      (fun _ out =>
        (∀ k < x.n*x.p*2^layout.outerBits, out (output+k) = oracleWalshUnitFlatTable hS hp source true k) ∧
        (∀ i < fr, Outside output (x.n*x.p*2^layout.outerBits) i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i → Outside powers layout.outerBits i →
          Outside invPowers invBits i → out i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x 0 hp
  have hN : x.n ≤ x.n*x.n := by
    by_cases h : x.n=0
    · simp [h]
    · simpa using Nat.mul_le_mul_right x.n (show 1 ≤ x.n by omega)
  have hSide : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  change powers+layout.outerBits ≤ fr at hPowers
  change ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word at hStride
  have hArgsW : ∀ z ∈ ([descriptor,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,powers,fr,
      ((2^layout.outerBits : ℕ) : ℤ),blocks] : List ℤ), |z| ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro z hz
    rcases hz with h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h,abs_of_nonneg (by positivity)]
    all_goals omega
  refine walshUnitAllRightBlocks_controller_meets hp hOdd hpOne (oracleWalshUnitFlatTable hS hp source true)
    hEntry hAll hTrial hInitPow hInverse hHalf hMod hQuot (by omega) hHalfPre hInvRegion hInvFit hInvWord
    hExpWord hArgsW hLive hCover hDst (by unfold Apart at *; omega) hDstSupport hDstPowers ?_
  dsimp only
  intro inv prepared unit hu hi hfit hFrame j hj mem hPrior
  exact walshTrialRightNative_job_meets hp inv unit hu hi hNative hPrepare hDescEntry hBatchEntry
    hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter hTransform hPow hLoop hStage hBlock
    hDepth hTwo hSpace hModPre hCache hSupport hFr hS (hLive j hj) (by omega) hSW hDesc hDst
    hPowers hDescDst hDescSupport hDescPowers hDstSupport hDstPowers hCacheDst hCacheDesc
    hCacheSupport hCachePowers hCacheInv hStride hWord hfit hCacheValues hFrame hPrior
    (hBudget j hj) _ (walshTrialRightNative_flatCoefficient (by have := hLive j hj; omega) hS hp source)

end APSPResearch

end

/-! ### merged from `OracleWalshConcreteTrialTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private theorem apartShrinkRight {a n b m m' : ℕ} (h : Apart a n b m) (hm : m' ≤ m) :
    Apart a n b m' := by unfold Apart at *; omega

private theorem apartReverse {a n b m : ℕ} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  exact h.symm

private theorem apartShrinkLeft {a n b m n' : ℕ} (h : Apart a n b m) (hn : n' ≤ n) :
    Apart a n' b m := by unfold Apart at *; omega

set_option maxHeartbeats 1800000 in
/-- The concrete trial materializes both canonical Walsh coefficient tables
from cached matrix residues, with one authenticated inverse setup. -/
theorem walshConcreteTrialTables_meets
    {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {source μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock leftCache rightCache descriptor support left right powers fr invPowers
      pTrialPrepare pAll pNative pInitPow pInverse pHalf pQuot
      pLeft pRight pLNative pLBatch pLEncode pLRows pLRow pLSeed : ℕ}
    (hEntry : P[entry]? = some (walshTrialTablesBody pLeft pRight))
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hLNative : P[pLNative]? = some (walshNativeLeftBatchBody pPrepare pLBatch))
    (hLBatch : P[pLBatch]? = some (walshLeftBatchBody pLEncode))
    (hLEncode : P[pLEncode]? = some (walshLeftEncoderBody pLRows pDense))
    (hLRows : P[pLRows]? = some (oracleSparseLeftRowsBody pLRow))
    (hLRow : P[pLRow]? = some (oracleSparseLeftSupportBody pLSeed pEmit))
    (hLSeed : P[pLSeed]? = some oracleSparseLeftSeedBody)
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pTrialPrepare pAll))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hTrial : P[pTrialPrepare]? = some (walshTrialInversePrepareBody pInitPow pInverse))
    (hInitPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+Nat.size x.p ≤ fr)
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+9 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hS : 0 < x.s) (hSW : (x.s : ℤ) ≤ lim.word)
    (hLeftCache : leftCache+x.n*x.n ≤ fr) (hRightCache : rightCache+x.n*x.n ≤ fr)
    (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hBits : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      ((2^bits : ℕ) : ℤ) ≤ lim.word ∧ powers+bits ≤ fr)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hEnds : let volume := x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits
      left+volume ≤ fr ∧ right+volume ≤ fr)
    (hApart : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let volume := x.n*x.p*2^bits
      let descCells := 2*(x.s*x.p)
      Apart left volume right volume ∧
      Apart left volume descriptor descCells ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart left volume invPowers (Nat.size x.p) ∧
      Apart right volume descriptor descCells ∧ Apart right volume support x.n ∧
      Apart right volume powers bits ∧
      Apart descriptor descCells support x.n ∧ Apart descriptor descCells powers bits ∧
      Apart leftCache (x.n*x.n) left volume ∧ Apart leftCache (x.n*x.n) descriptor descCells ∧
      Apart leftCache (x.n*x.n) support x.n ∧ Apart leftCache (x.n*x.n) powers bits ∧
      Apart rightCache (x.n*x.n) left volume ∧ Apart rightCache (x.n*x.n) right volume ∧
      Apart rightCache (x.n*x.n) descriptor descCells ∧ Apart rightCache (x.n*x.n) support x.n ∧
      Apart rightCache (x.n*x.n) powers bits ∧ Apart rightCache (x.n*x.n) invPowers (Nat.size x.p))
    (hBC : ∀ i < x.n*x.n, μ (leftCache+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (rightCache+i) = (-source (x.ac+i)) % (x.p : ℤ)) :
    let layout := oracleUnitPackedLayout x 0 hp
    let bits := layout.outerBits
    let stride : ℕ := 2^bits
    let volume := x.n*x.p*stride
    Meets lim P entry d [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,layout.side,left,right,bits,
      powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,fr,invPowers,Nat.size x.p] μ
      (walshNativeFixedTrialEncoderFuel x hp+100) (fun _ out =>
        (∀ i < volume, out (left+i) = oracleWalshUnitFlatTable hS hp source false i) ∧
        (∀ i < volume, out (right+i) = oracleWalshUnitFlatTable hS hp source true i) ∧
        (∀ i < fr, Outside left volume i → Outside right volume i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
          Outside powers bits i → Outside invPowers (Nat.size x.p) i → out i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x 0 hp
  let bits := layout.outerBits
  let stride : ℕ := 2^bits
  let volume := x.n*x.p*stride
  let blocks := walshNativeBlockCount x.n x.s
  let dcap := 2*(min x.s x.n*x.p)
  let rightBudget := walshNativeBlockBudget (min x.s x.n) x.p (oracleWalshRightEncodeTime x.n x.p bits+70)
  let leftBudget := walshNativeBlockBudget (min x.s x.n) x.p (walshLeftEncoderTime x.n bits+70)
  let leftTime := walshAllLeftBlocksTime blocks leftBudget
  let rightTime := walshUnitRightBatchTime x.p (Nat.clog 4 x.p) (Nat.size x.p)
    (walshAllRightBlocksTime blocks rightBudget)
  change (stride : ℤ) ≤ lim.word ∧ powers+bits ≤ fr at hBits
  change left+volume ≤ fr ∧ right+volume ≤ fr at hEnds
  change Apart left volume right volume ∧
      Apart left volume descriptor (2*(x.s*x.p)) ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart left volume invPowers (Nat.size x.p) ∧
      Apart right volume descriptor (2*(x.s*x.p)) ∧ Apart right volume support x.n ∧
      Apart right volume powers bits ∧ Apart descriptor (2*(x.s*x.p)) support x.n ∧
      Apart descriptor (2*(x.s*x.p)) powers bits ∧
      Apart leftCache (x.n*x.n) left volume ∧ Apart leftCache (x.n*x.n) descriptor (2*(x.s*x.p)) ∧
      Apart leftCache (x.n*x.n) support x.n ∧ Apart leftCache (x.n*x.n) powers bits ∧
      Apart rightCache (x.n*x.n) left volume ∧ Apart rightCache (x.n*x.n) right volume ∧
      Apart rightCache (x.n*x.n) descriptor (2*(x.s*x.p)) ∧ Apart rightCache (x.n*x.n) support x.n ∧
      Apart rightCache (x.n*x.n) powers bits ∧ Apart rightCache (x.n*x.n) invPowers (Nat.size x.p) at hApart
  obtain ⟨hLR,hLD,hLS,hLP,hLI,hRD,hRS,hRP,hDS,hDP,hCL,hCD,hCS,hCP,hAL,hAR,hAD,hAS,hAP,hAI⟩ := hApart
  obtain ⟨hStride,hPowers⟩ := hBits
  obtain ⟨hLeftEnd,hRightEnd⟩ := hEnds
  have hDCap : dcap ≤ 2*(x.s*x.p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_left _ _))
  have hSide : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have hCacheDesc : Apart leftCache (x.n*x.n) descriptor dcap := apartShrinkRight hCD hDCap
  have hDescSupport : Apart descriptor dcap support x.n := apartShrinkLeft hDS hDCap
  have hLeftGeo : layout.side ≤ x.p ∧ ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word ∧
      (stride : ℤ) ≤ lim.word ∧ left+volume ≤ lim.space ∧ powers+bits ≤ lim.space ∧
      Apart left volume descriptor dcap ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart leftCache (x.n*x.n) left volume ∧
      Apart leftCache (x.n*x.n) powers bits ∧ Apart descriptor dcap powers bits := by
    exact ⟨hSide,hWord,hStride,hLeftEnd.trans hFr,hPowers.trans hFr,apartShrinkRight hLD hDCap,
      hLS,hLP,hCL,hCP,apartShrinkLeft hDP hDCap⟩
  have hl := walshAllLeftBlocks_encoder_meets (d := d+1) (cache := leftCache)
    (descriptor := descriptor) (support := support) (output := left) (powers := powers) (μ := μ) hp hLeft hLNative hPrepare hDescEntry
    hLBatch hLEncode hLRows hLRow hLSeed hEmit hDense hFill hScatter hTransform hPow hLoop hStage
    hBlock (by omega) hTwo hSpace hS hSW (by omega) (by omega) (by omega) hCacheDesc hCS
    hDescSupport hBC hLeftGeo
  have hLeft' : Meets lim P pLeft (d+1)
      [descriptor,0,x.n,x.s,x.p,leftCache,support,layout.side,left,bits,powers,stride,blocks] μ leftTime
      (fun _ out => (∀ i < volume, out (left+i) = oracleWalshUnitFlatTable hS hp source false i) ∧
        (∀ i, Outside left volume i → Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
          Outside powers bits i → out i = μ i)) := by
    refine hl.mono le_rfl ?_
    rintro _ out ⟨hValues,hKeep⟩
    refine ⟨hValues,?_⟩
    intro i ho hd hs hpw
    exact hKeep i ho (by unfold Outside at *; omega) hs hpw
  have hLiveCover := walshNativeBlockCount_live (n := x.n) hS
  have hBlocksW : (blocks : ℤ) ≤ lim.word := by
    have hN : blocks ≤ x.n := by
      apply Nat.le_of_lt_succ
      change (x.n+x.s-1)/x.s < x.n+1
      apply (Nat.div_lt_iff_lt_mul hS).2
      have hh : x.n ≤ x.n*x.s := Nat.le_mul_of_pos_right _ hS
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hn : x.n ≤ x.n*x.n := by
      by_cases hz : x.n=0
      · simp [hz]
      · simpa using Nat.mul_le_mul_right x.n (show 1 ≤ x.n by omega)
    omega
  have hBudget (j : ℕ) (hj : j < blocks) :
      walshMiddleDescriptorsTime (min x.s (x.n-j*x.s)) x.p+45+
        walshRightBatchTime (min x.s (x.n-j*x.s)*x.p) x.n x.p bits+40 ≤ rightBudget := by
    apply walshNativeBlockBudget_mono
    exact min_le_min_left _ (Nat.sub_le _ _)
  change Meets lim P entry d _ μ (walshTrialTablesTime leftTime rightTime) _
  refine walshTrialTables_meets (stride := stride) (blocks := blocks) (descCells := 2*(x.s*x.p))
    (leftTime := leftTime) (rightTime := rightTime) (fun right i => oracleWalshUnitFlatTable hS hp source right i)
    hEntry (by omega) hSpace hLeftEnd ⟨hLR,hLD,hLS,hLP,hLI⟩ hLeft' ?_
  intro mem hFrame
  change (∀ i, Outside left volume i → Outside descriptor (2*(x.s*x.p)) i →
    Outside support x.n i → Outside powers bits i → mem i = μ i) at hFrame
  have hAC' (i : ℕ) (hi : i < x.n*x.n) : mem (rightCache+i) = (-source (x.ac+i)) % (x.p : ℤ) := by
    rw [hFrame _ (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)
      (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)]
    exact hAC i hi
  exact walshTrialRightNative_meets (d := d+1) (cache := rightCache) (descriptor := descriptor)
    (support := support) (output := right) (powers := powers) (fr := fr)
    (invPowers := invPowers) (invBits := Nat.size x.p) (budget := rightBudget)
    (blocks := blocks) (μ := mem) hp hOdd hpOne hRight hNative hAll hTrial hInitPow
    hInverse hHalf hQuot hHalfPre hInvRegion (Nat.lt_size_self x.p).le hInvWord hExpWord
    hPrepare hDescEntry hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter
    hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace hModPre hRightCache hSupport hFr
    hS hLiveCover.1 hLiveCover.2 hBlocksW hSW hDesc hRightEnd hPowers (apartReverse hRD)
    hDS hDP hRS hRP hAR hAD hAS hAP hAI hStride hWord hAC' hBudget

end APSPResearch

end

/-! ### merged from `OracleWalshTrialCaches` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the two residue arrays at the caller's assigned bases. The
shared reduction scratch begins at the trial's free pointer. -/
def walshTrialCacheBody (pResidues : ℕ) : Stmt :=
  .set 7 (v 4 *' v 4) ;;
  .call pResidues [v 0,v 2,v 7,v 5,k 1,v 6] 8 ;;
  .call pResidues [v 1,v 3,v 7,v 5,k 0 -' k 1,v 6] 0

def walshTrialCacheTime (n U : ℕ) : ℕ :=
  2*oracleOperandResiduesTime (n*n) U+55

def WalshTrialCachesReady (μ mem : ℕ → ℤ) (bc ac left right n p fr : ℕ) : Prop :=
  (∀ k < n*n, mem (left+k) = μ (bc+k) % (p : ℤ)) ∧
  (∀ k < n*n, mem (right+k) = (-μ (ac+k)) % (p : ℤ)) ∧
  (∀ i < fr, Outside left (n*n) i → Outside right (n*n) i → mem i = μ i)

theorem walshTrialCache_meets
    {lim : Limits} {P : Program} {d entry pResidues pMod bc ac left right n p fr U : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshTrialCacheBody pResidues))
    (hr : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (hm : P[pMod]? = some emodBody) (hDepth : d+1 < lim.depth)
    (hModPre : Emod.Pre lim p U fr)
    (hBC : bc+n*n ≤ fr) (hAC : ac+n*n ≤ fr)
    (hLeft : left+n*n ≤ fr) (hRight : right+n*n ≤ fr)
    (hLSep : Apart bc (n*n) left (n*n))
    (hRSep : Apart ac (n*n) right (n*n))
    (hACLeft : Apart ac (n*n) left (n*n))
    (hCachesSep : Apart left (n*n) right (n*n))
    (hBCRaw : ∀ k < n*n, |μ (bc+k)| ≤ (U : ℤ))
    (hACRaw : ∀ k < n*n, |μ (ac+k)| ≤ (U : ℤ)) :
    Meets lim P entry d [bc,ac,left,right,n,p,fr] μ (walshTrialCacheTime n U)
      (fun _ mem => WalshTrialCachesReady μ mem bc ac left right n p fr) := by
  apply Meets.of_body he
  let NN := n*n
  have hSpace := hModPre.space
  have hFree := hModPre.free
  have hWord := hModPre.word
  have hNWord : (n : ℤ) ≤ lim.word := by
    have hNN : n ≤ n*n := by
      by_cases h : n=0
      · simp [h]
      · simpa using Nat.mul_le_mul_right n (show 1 ≤ n by omega)
    omega
  unfold walshTrialCacheBody walshTrialCacheTime
  light_set (NN : ℤ) using NN
  have hL := oracleOperandResidues_meets (d := d+1) (sign := 1) (dst := left)
    hr hm hDepth hModPre hBC hLeft hLSep (by norm_num) hBCRaw
  light_call hL using NN with ret mem hLeftPost
  obtain ⟨hLArr,hLKeep⟩ := hLeftPost
  have hread (k : ℕ) (hk : k < NN) : mem (ac+k) = μ (ac+k) :=
    hLKeep _ ⟨by dsimp [NN] at hk; omega,by unfold Outside Apart at *; dsimp [NN] at hk; omega⟩
  have hraw (k : ℕ) (hk : k < NN) : |mem (ac+k)| ≤ (U : ℤ) := by
    rw [hread k hk]
    exact hACRaw k hk
  have hR := oracleOperandResidues_meets (d := d+1) (sign := -1) (dst := right)
    hr hm hDepth hModPre hAC hRight hRSep (by norm_num) hraw
  refine Ends.callTo hR ?_ (by light_side) (by omega) (by light_time [NN])
  rintro result out ⟨hRArr,hRKeep⟩
  refine ⟨?_,?_,?_⟩
  · intro k hk
    dsimp only
    rw [hRKeep _ ⟨by omega,by unfold Outside Apart at *; omega⟩]
    simpa only [one_mul] using hLArr k hk
  · intro k hk
    simpa only [neg_one_mul,hread k hk] using hRArr k hk
  · intro i hi hLo hRo
    exact (hRKeep i ⟨hi,hRo⟩).trans (hLKeep i ⟨hi,hLo⟩)

theorem walshTrialCache_native_meets
    {lim : Limits} {P : Program} {d entry pResidues pMod left right fr : ℕ}
    {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshTrialCacheBody pResidues))
    (hr : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (hm : P[pMod]? = some emodBody) (hDepth : d+1 < lim.depth)
    (hPre : x.toTriInst.Pre μ fr) (hModPre : Emod.Pre lim x.p x.U fr)
    (hLeft : left+x.n*x.n ≤ fr) (hRight : right+x.n*x.n ≤ fr)
    (hLSep : Apart x.bc (x.n*x.n) left (x.n*x.n))
    (hRSep : Apart x.ac (x.n*x.n) right (x.n*x.n))
    (hACLeft : Apart x.ac (x.n*x.n) left (x.n*x.n))
    (hCachesSep : Apart left (x.n*x.n) right (x.n*x.n)) :
    Meets lim P entry d [x.bc,x.ac,left,right,x.n,x.p,fr] μ (walshTrialCacheTime x.n x.U)
      (fun _ mem => WalshTrialCachesReady μ mem x.bc x.ac left right x.n x.p fr) := by
  have hBCRaw (k : ℕ) (hk : k < x.n*x.n) : |μ (x.bc+k)| ≤ (x.U : ℤ) := by
    have hi : k < x.BC.length := by rw [hPre.lenBC]; exact hk
    rw [hPre.segBC.get hi]
    exact hPre.leBC _ (List.getElem_mem _)
  have hACRaw (k : ℕ) (hk : k < x.n*x.n) : |μ (x.ac+k)| ≤ (x.U : ℤ) := by
    have hi : k < x.AC.length := by rw [hPre.lenAC]; exact hk
    rw [hPre.segAC.get hi]
    exact hPre.leAC _ (List.getElem_mem _)
  exact walshTrialCache_meets he hr hm hDepth hModPre hPre.belowBC hPre.belowAC
    hLeft hRight hLSep hRSep hACLeft hCachesSep hBCRaw hACRaw

/-- The cache setup and dual table encoder share the trial scratch pointer.
The raw matrix source addresses are appended to the existing table ABI. -/
def walshCachedTrialTablesBody (pCache pTables : ℕ) : Stmt :=
  .call pCache [v 18,v 19,v 4,v 5,v 1,v 3,v 15] 20 ;;
  .call pTables [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] 0

def walshCachedTrialTablesTime (n U tableTime : ℕ) : ℕ :=
  walshTrialCacheTime n U+tableTime+40

theorem walshCachedTrialTables_meets
    {lim : Limits} {P : Program} {d entry pCache pTables descriptor n s p leftCache rightCache
      support side left right bits powers stride blocks exponent fr invPowers invBits bc ac U tableTime : ℕ}
    {μ : ℕ → ℤ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshCachedTrialTablesBody pCache pTables))
    (hDepth : d < lim.depth)
    (hArgs : ∀ z ∈ ([descriptor,n,s,p,leftCache,rightCache,support,side,left,right,bits,powers,
      stride,blocks,exponent,fr,invPowers,invBits,bc,ac] : List ℤ), |z| ≤ lim.word)
    (hPrepare : Meets lim P pCache (d+1) [bc,ac,leftCache,rightCache,n,p,fr] μ
      (walshTrialCacheTime n U) (fun _ mem => WalshTrialCachesReady μ mem bc ac leftCache rightCache n p fr))
    (hTables : ∀ mem, WalshTrialCachesReady μ mem bc ac leftCache rightCache n p fr →
      Meets lim P pTables (d+1) [descriptor,n,s,p,leftCache,rightCache,support,side,left,right,bits,powers,
        stride,blocks,exponent,fr,invPowers,invBits] mem tableTime Q) :
    Meets lim P entry d [descriptor,n,s,p,leftCache,rightCache,support,side,left,right,bits,powers,
      stride,blocks,exponent,fr,invPowers,invBits,bc,ac] μ (walshCachedTrialTablesTime n U tableTime) Q := by
  apply Meets.of_body he
  unfold walshCachedTrialTablesBody walshCachedTrialTablesTime
  have hD := hArgs descriptor (by simp)
  have hn := hArgs n (by simp)
  have hs := hArgs s (by simp)
  have hp := hArgs p (by simp)
  have hLC := hArgs leftCache (by simp)
  have hRC := hArgs rightCache (by simp)
  have hSup := hArgs support (by simp)
  have hSide := hArgs side (by simp)
  have hL := hArgs left (by simp)
  have hR := hArgs right (by simp)
  have hBits := hArgs bits (by simp)
  have hPow := hArgs powers (by simp)
  have hStride := hArgs stride (by simp)
  have hBlocks := hArgs blocks (by simp)
  have hExp := hArgs exponent (by simp)
  have hFr := hArgs fr (by simp)
  have hInvPow := hArgs invPowers (by simp)
  have hInvBits := hArgs invBits (by simp)
  have hBC := hArgs bc (by simp)
  have hAC := hArgs ac (by simp)
  refine Ends.callToThen hPrepare ?_ (by light_side) hDepth (by light_time)
  intro ret mem hready
  exact Ends.callTo (hTables mem hready) (fun _ _ h => h) (by light_side) hDepth (by light_time)

set_option maxHeartbeats 1500000 in
/-- Materialize both canonical trial tables starting from the raw native matrices. -/
theorem walshCachedConcreteTrialTables_meets
    {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock leftCache rightCache descriptor support left right powers fr invPowers
      pTrialPrepare pAll pNative pInitPow pInverse pHalf pQuot
      pCache pCachesResidues pTables pLeft pRight pLNative pLBatch pLEncode pLRows pLRow pLSeed : ℕ}
    (hEntry : P[entry]? = some (walshCachedTrialTablesBody pCache pTables))
    (hTables : P[pTables]? = some (walshTrialTablesBody pLeft pRight))
    (hCache : P[pCache]? = some (walshTrialCacheBody pCachesResidues))
    (hCacheResidues : P[pCachesResidues]? = some (oracleOperandResiduesBody pMod))
    (hInput : x.toTriInst.Pre μ fr) (hCacheMod : Emod.Pre lim x.p x.U fr)
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hLNative : P[pLNative]? = some (walshNativeLeftBatchBody pPrepare pLBatch))
    (hLBatch : P[pLBatch]? = some (walshLeftBatchBody pLEncode))
    (hLEncode : P[pLEncode]? = some (walshLeftEncoderBody pLRows pDense))
    (hLRows : P[pLRows]? = some (oracleSparseLeftRowsBody pLRow))
    (hLRow : P[pLRow]? = some (oracleSparseLeftSupportBody pLSeed pEmit))
    (hLSeed : P[pLSeed]? = some oracleSparseLeftSeedBody)
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pTrialPrepare pAll))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hTrial : P[pTrialPrepare]? = some (walshTrialInversePrepareBody pInitPow pInverse))
    (hInitPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+Nat.size x.p ≤ fr)
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+10 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hS : 0 < x.s) (hSW : (x.s : ℤ) ≤ lim.word)
    (hLeftCache : leftCache+x.n*x.n ≤ fr) (hRightCache : rightCache+x.n*x.n ≤ fr)
    (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hBits : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      ((2^bits : ℕ) : ℤ) ≤ lim.word ∧ powers+bits ≤ fr)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hEnds : let volume := x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits
      left+volume ≤ fr ∧ right+volume ≤ fr)
    (hApart : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let volume := x.n*x.p*2^bits
      let descCells := 2*(x.s*x.p)
      Apart left volume right volume ∧
      Apart left volume descriptor descCells ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart left volume invPowers (Nat.size x.p) ∧
      Apart right volume descriptor descCells ∧ Apart right volume support x.n ∧
      Apart right volume powers bits ∧
      Apart descriptor descCells support x.n ∧ Apart descriptor descCells powers bits ∧
      Apart leftCache (x.n*x.n) left volume ∧ Apart leftCache (x.n*x.n) descriptor descCells ∧
      Apart leftCache (x.n*x.n) support x.n ∧ Apart leftCache (x.n*x.n) powers bits ∧
      Apart rightCache (x.n*x.n) left volume ∧ Apart rightCache (x.n*x.n) right volume ∧
      Apart rightCache (x.n*x.n) descriptor descCells ∧ Apart rightCache (x.n*x.n) support x.n ∧
      Apart rightCache (x.n*x.n) powers bits ∧ Apart rightCache (x.n*x.n) invPowers (Nat.size x.p))
    (hBCSep : Apart x.bc (x.n*x.n) leftCache (x.n*x.n))
    (hACSep : Apart x.ac (x.n*x.n) rightCache (x.n*x.n))
    (hACLeft : Apart x.ac (x.n*x.n) leftCache (x.n*x.n))
    (hCachesSep : Apart leftCache (x.n*x.n) rightCache (x.n*x.n))
    (hArgs :
      let layout := oracleUnitPackedLayout x 0 hp
      ∀ z ∈ ([descriptor,x.n,x.s,x.p,leftCache,rightCache,support,layout.side,left,right,
        layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ),walshNativeBlockCount x.n x.s,
        Nat.clog 4 x.p,fr,invPowers,Nat.size x.p,x.bc,x.ac] : List ℤ), |z| ≤ lim.word) :
    let layout := oracleUnitPackedLayout x 0 hp
    let bits := layout.outerBits
    let stride : ℕ := 2^bits
    let volume := x.n*x.p*stride
    Meets lim P entry d [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,layout.side,left,right,bits,
      powers,(stride : ℤ),walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,fr,invPowers,Nat.size x.p,x.bc,x.ac] μ
      (walshCachedTrialTablesTime x.n x.U (walshNativeFixedTrialEncoderFuel x hp+100)) (fun _ out =>
        (∀ i < volume, out (left+i) = oracleWalshUnitFlatTable hS hp μ false i) ∧
        (∀ i < volume, out (right+i) = oracleWalshUnitFlatTable hS hp μ true i) ∧
        (∀ i < fr, Outside left volume i → Outside right volume i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
          Outside powers bits i → Outside invPowers (Nat.size x.p) i →
          Outside leftCache (x.n*x.n) i → Outside rightCache (x.n*x.n) i → out i = μ i)) := by
  dsimp only
  have hSetup := walshTrialCache_native_meets (d := d+1) hCache hCacheResidues hMod
    (by omega) hInput hCacheMod hLeftCache hRightCache hBCSep hACSep hACLeft hCachesSep
  refine walshCachedTrialTables_meets _ hEntry (by omega) hArgs hSetup ?_
  intro mem hReady
  obtain ⟨hBC,hAC,hCacheFrame⟩ := hReady
  refine (walshConcreteTrialTables_meets (d := d+1) (source := μ) (μ := mem)
    (leftCache := leftCache) (rightCache := rightCache) (descriptor := descriptor)
    (support := support) (left := left) (right := right) (powers := powers) (fr := fr)
    (invPowers := invPowers) hp hOdd hpOne hTables hLeft hLNative hLBatch hLEncode hLRows hLRow
    hLSeed hRight hNative hAll hTrial hInitPow hInverse hHalf hQuot hHalfPre hInvRegion
    hInvWord hExpWord hPrepare hDescEntry hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense
    hFill hScatter hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace hModPre hS hSW
    hLeftCache hRightCache hSupport hFr hDesc hBits hWord hEnds hApart hBC hAC).mono le_rfl ?_
  rintro _ out ⟨hl,hr,hOutFrame⟩
  refine ⟨hl,hr,?_⟩
  intro i hi hlo hro hd hs hpw hInvPow hLC hRC
  exact (hOutFrame i hi hlo hro hd hs hpw hInvPow).trans (hCacheFrame i hi hLC hRC)

end APSPResearch

end

/-! ### merged from `OracleWalshPackedTrialTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the trial packing record, then load its numeric fields into the
dual encoder's existing ABI. Inverse scratch capacity is supplied separately. -/
def walshPackedTrialTablesBody (pPacking pTables : ℕ) : Stmt :=
  .call pPacking [v 1,v 2,v 3,v 13] 14 ;;
  .call pTables [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 13 +' k 2),v 7,v 8,
    M (v 13 +' k 3),v 9,M (v 13 +' k 4),M (v 13 +' k 9),M (v 13),v 10,v 11,v 12] 0

def walshPackedTrialTablesTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  walshRuntimeShapeTime x.n x.s x.p + walshRuntimeBlockCountTime (walshNativeBlockCount x.n x.s)
    + 50 + (walshNativeFixedTrialEncoderFuel x hp+100) + 80

set_option maxHeartbeats 1700000 in
theorem walshPackedTrialTables_call_meets
    {x : OracleInst} [NeZero x.p] (hp : 0 < x.p)
    {lim : Limits} {P : Program} {d entry pPacking pShape pCount pLog pTables descriptor
      leftCache rightCache support left right powers fr invPowers packing : ℕ} {μ : ℕ → ℤ}
    (Q : ℤ → (ℕ → ℤ) → Prop)
    (hEntry : P[entry]? = some (walshPackedTrialTablesBody pPacking pTables))
    (hPacking : P[pPacking]? = some (walshRuntimeTrialPackingBody pShape pCount))
    (hShape : P[pShape]? = some (walshRuntimeShapeBody pLog))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : packing+10 ≤ lim.space) (hPositive : 0 < x.s)
    (hN : (x.n : ℤ) ≤ lim.word) (hS : (x.s : ℤ) ≤ lim.word)
    (hSide : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hOuter : ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hMiddle : ((4^(oracleUnitPackedLayout x 0 hp).middleBits : ℕ) : ℤ) ≤ lim.word)
    (hArgs : ∀ z ∈ ([descriptor,leftCache,rightCache,support,left,right,powers,fr,invPowers,
        Nat.size x.p] : List ℤ), |z| ≤ lim.word)
    (hTables :
      let layout := oracleUnitPackedLayout x 0 hp
      ∀ mem, SameOutside μ mem packing 10 →
      Meets lim P pTables (d+1) [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,layout.side,
        left,right,layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ),walshNativeBlockCount x.n x.s,
        Nat.clog 4 x.p,fr,invPowers,Nat.size x.p] mem (walshNativeFixedTrialEncoderFuel x hp+100) Q) :
    Meets lim P entry d [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,left,right,powers,
      fr,invPowers,Nat.size x.p,packing] μ (walshPackedTrialTablesTime x hp) Q := by
  let layout := oracleUnitPackedLayout x 0 hp
  have hPW : (x.p : ℤ) ≤ lim.word := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) x.p
    omega
  have hSideW : (layout.side : ℤ) ≤ lim.word := by
    have hh : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
    omega
  have hExpW : (Nat.clog 4 x.p : ℤ) ≤ lim.word := by
    have hh : Nat.clog 4 x.p ≤ 4^Nat.clog 4 x.p :=
      Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < (4 : ℕ)))
    omega
  have hBitsW : (layout.outerBits : ℤ) ≤ lim.word := by
    have hh : layout.outerBits ≤ 2^layout.outerBits :=
      Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))
    change ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word at hOuter
    omega
  have hCountW : (walshNativeBlockCount x.n x.s : ℤ) ≤ lim.word := by
    have hh : walshNativeBlockCount x.n x.s ≤ x.n := by
      apply Nat.le_of_lt_succ
      change (x.n+x.s-1)/x.s < x.n+1
      apply (Nat.div_lt_iff_lt_mul hPositive).2
      have h := Nat.le_mul_of_pos_right x.n hPositive
      rw [Nat.add_mul,Nat.one_mul]
      omega
    omega
  have hFour : (4 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold walshPackedTrialTablesBody walshPackedTrialTablesTime
  refine Ends.callToThen
    (walshRuntimeTrialPacking_meets (index := 0) hp hPacking hShape hCount hLog (by omega)
      hSpace hFit hPositive hN hS hSide hOuter hMiddle) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨_,hExp,hSideValue,hBits,hStride,_,hBlocks,hFrame⟩
    have hAddress (k : ℕ) : ((packing : ℤ)+(k : ℤ)).toNat = packing+k := by
      rw [← Nat.cast_add,Int.toNat_natCast]
    have hDesc := hArgs descriptor (by simp)
    have hL := hArgs leftCache (by simp)
    have hR := hArgs rightCache (by simp)
    have hSup := hArgs support (by simp)
    have hLeft := hArgs left (by simp)
    have hRight := hArgs right (by simp)
    have hPow := hArgs powers (by simp)
    have hFr := hArgs fr (by simp)
    have hInv := hArgs invPowers (by simp)
    have hInvBits := hArgs (Nat.size x.p) (by simp)
    refine Ends.callTo (hTables mem hFrame) (fun _ _ h => h) ?_ (by omega) (by light_time)
    have hSideRead : mem ((packing : ℤ)+2).toNat = (layout.side : ℤ) :=
      (congrArg mem (hAddress 2)).trans hSideValue
    have hBitsRead : mem ((packing : ℤ)+3).toNat = (layout.outerBits : ℤ) :=
      (congrArg mem (hAddress 3)).trans hBits
    have hStrideRead : mem ((packing : ℤ)+4).toNat = ((2^layout.outerBits : ℕ) : ℤ) :=
      (congrArg mem (hAddress 4)).trans hStride
    have hBlocksRead : mem ((packing : ℤ)+9).toNat = (walshNativeBlockCount x.n x.s : ℤ) :=
      (congrArg mem (hAddress 9)).trans hBlocks
    have hExpRead : mem (packing : ℤ).toNat = (Nat.clog 4 x.p : ℤ) := by simpa using hExp
    simp [Limits.Addr,abs_le,-abs_mul,layout, *]
    omega
  · light_side
  · light_time

set_option maxHeartbeats 1700000 in
/-- Run both concrete encoders using the runtime-derived packing record. -/
theorem walshPackedTrialTables_meets
    {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {source μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock leftCache rightCache descriptor support left right powers fr invPowers
      pTrialPrepare pAll pNative pInitPow pInverse pHalf pQuot
      pLeft pRight pLNative pLBatch pLEncode pLRows pLRow pLSeed
      pTables pPacking pShape pCount pLog packing : ℕ}
    (hEntry : P[entry]? = some (walshPackedTrialTablesBody pPacking pTables))
    (hTables : P[pTables]? = some (walshTrialTablesBody pLeft pRight))
    (hPacking : P[pPacking]? = some (walshRuntimeTrialPackingBody pShape pCount))
    (hShape : P[pShape]? = some (walshRuntimeShapeBody pLog))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hLNative : P[pLNative]? = some (walshNativeLeftBatchBody pPrepare pLBatch))
    (hLBatch : P[pLBatch]? = some (walshLeftBatchBody pLEncode))
    (hLEncode : P[pLEncode]? = some (walshLeftEncoderBody pLRows pDense))
    (hLRows : P[pLRows]? = some (oracleSparseLeftRowsBody pLRow))
    (hLRow : P[pLRow]? = some (oracleSparseLeftSupportBody pLSeed pEmit))
    (hLSeed : P[pLSeed]? = some oracleSparseLeftSeedBody)
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pTrialPrepare pAll))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hTrial : P[pTrialPrepare]? = some (walshTrialInversePrepareBody pInitPow pInverse))
    (hInitPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+Nat.size x.p ≤ fr)
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+10 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hS : 0 < x.s) (hSW : (x.s : ℤ) ≤ lim.word)
    (hLeftCache : leftCache+x.n*x.n ≤ fr) (hRightCache : rightCache+x.n*x.n ≤ fr)
    (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hBits : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      ((2^bits : ℕ) : ℤ) ≤ lim.word ∧ powers+bits ≤ fr)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hEnds : let volume := x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits
      left+volume ≤ fr ∧ right+volume ≤ fr)
    (hApart : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let volume := x.n*x.p*2^bits
      let descCells := 2*(x.s*x.p)
      Apart left volume right volume ∧
      Apart left volume descriptor descCells ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart left volume invPowers (Nat.size x.p) ∧
      Apart right volume descriptor descCells ∧ Apart right volume support x.n ∧
      Apart right volume powers bits ∧
      Apart descriptor descCells support x.n ∧ Apart descriptor descCells powers bits ∧
      Apart leftCache (x.n*x.n) left volume ∧ Apart leftCache (x.n*x.n) descriptor descCells ∧
      Apart leftCache (x.n*x.n) support x.n ∧ Apart leftCache (x.n*x.n) powers bits ∧
      Apart rightCache (x.n*x.n) left volume ∧ Apart rightCache (x.n*x.n) right volume ∧
      Apart rightCache (x.n*x.n) descriptor descCells ∧ Apart rightCache (x.n*x.n) support x.n ∧
      Apart rightCache (x.n*x.n) powers bits ∧ Apart rightCache (x.n*x.n) invPowers (Nat.size x.p))
    (hPackFit : packing+10 ≤ lim.space)
    (hPackBC : Apart leftCache (x.n*x.n) packing 10)
    (hPackAC : Apart rightCache (x.n*x.n) packing 10)
    (hSquare : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hMiddle : ((4^(oracleUnitPackedLayout x 0 hp).middleBits : ℕ) : ℤ) ≤ lim.word)
    (hBC : ∀ i < x.n*x.n, μ (leftCache+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (rightCache+i) = (-source (x.ac+i)) % (x.p : ℤ)) :
    let layout := oracleUnitPackedLayout x 0 hp
    let bits := layout.outerBits
    let stride : ℕ := 2^bits
    let volume := x.n*x.p*stride
    Meets lim P entry d [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,left,right,powers,
      fr,invPowers,Nat.size x.p,packing] μ (walshPackedTrialTablesTime x hp) (fun _ out =>
        (∀ i < volume, out (left+i) = oracleWalshUnitFlatTable hS hp source false i) ∧
        (∀ i < volume, out (right+i) = oracleWalshUnitFlatTable hS hp source true i) ∧
        (∀ i < fr, Outside left volume i → Outside right volume i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
          Outside powers bits i → Outside invPowers (Nat.size x.p) i →
          Outside packing 10 i → out i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x 0 hp
  let bits := layout.outerBits
  let volume := x.n*x.p*2^bits
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have hh := Nat.le_mul_of_pos_right x.n (oracleUnitSide_bounds hp).1
    omega
  have hArgs (z : ℤ) (hz : z ∈ ([descriptor,leftCache,rightCache,support,left,right,powers,fr,
      invPowers,Nat.size x.p] : List ℤ)) : |z| ≤ lim.word := by
    obtain ⟨hL,hR⟩ := hEnds
    obtain ⟨_,hPowFit⟩ := hBits
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.abs_cast] <;> omega
  refine walshPackedTrialTables_call_meets hp _ hEntry hPacking hShape hCount hLog (by omega)
    hSpace hPackFit hS hNW hSW hSquare hBits.1 hMiddle hArgs ?_
  dsimp only
  intro mem hPackFrame
  have hBC' (i : ℕ) (hi : i < x.n*x.n) : mem (leftCache+i) = source (x.bc+i) % (x.p : ℤ) :=
    (hPackFrame _ (by unfold Outside Apart at *; omega)).trans (hBC i hi)
  have hAC' (i : ℕ) (hi : i < x.n*x.n) : mem (rightCache+i) = (-source (x.ac+i)) % (x.p : ℤ) :=
    (hPackFrame _ (by unfold Outside Apart at *; omega)).trans (hAC i hi)
  refine (walshConcreteTrialTables_meets hp hOdd hpOne hTables hLeft hLNative hLBatch hLEncode hLRows
    hLRow hLSeed hRight hNative hAll hTrial hInitPow hInverse hHalf hQuot hHalfPre hInvRegion hInvWord
    hExpWord hPrepare hDescEntry hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter
    hTransform hPow hLoop hStage hBlock (by omega) hTwo hSpace hModPre hS hSW hLeftCache hRightCache
    hSupport hFr hDesc hBits hWord hEnds hApart hBC' hAC').mono le_rfl ?_
  rintro _ out ⟨hLeftValues,hRightValues,hFrame⟩
  exact ⟨hLeftValues,hRightValues,fun i hi hl hr hd hs hpw hiw hpack =>
    (hFrame i hi hl hr hd hs hpw hiw).trans (hPackFrame i hpack)⟩

end APSPResearch

end

/-! ### merged from `OracleWalshRawPackedTrialTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Fill the signed residue caches from the raw matrices, then compute
the packing parameters and materialize both canonical coefficient tables. -/
def walshRawPackedTrialTablesBody (pCache pPacked : ℕ) : Stmt :=
  .call pCache [v 14,v 15,v 4,v 5,v 1,v 3,v 10] 16 ;;
  .call pPacked [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0

def walshRawPackedTrialTablesTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  walshTrialCacheTime x.n x.U+walshPackedTrialTablesTime x hp+60

set_option maxHeartbeats 1800000 in
theorem walshRawPackedTrialTables_meets
    {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock leftCache rightCache descriptor support left right powers fr invPowers
      pTrialPrepare pAll pNative pInitPow pInverse pHalf pQuot
      pLeft pRight pLNative pLBatch pLEncode pLRows pLRow pLSeed
      pTables pPacking pShape pCount pLog packing pPacked pCache pResidues : ℕ}
    (hEntry : P[entry]? = some (walshRawPackedTrialTablesBody pCache pPacked))
    (hPacked : P[pPacked]? = some (walshPackedTrialTablesBody pPacking pTables))
    (hCacheEntry : P[pCache]? = some (walshTrialCacheBody pResidues))
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (hTables : P[pTables]? = some (walshTrialTablesBody pLeft pRight))
    (hPacking : P[pPacking]? = some (walshRuntimeTrialPackingBody pShape pCount))
    (hShape : P[pShape]? = some (walshRuntimeShapeBody pLog))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hLeft : P[pLeft]? = some (walshAllLeftBlocksBody pLNative))
    (hLNative : P[pLNative]? = some (walshNativeLeftBatchBody pPrepare pLBatch))
    (hLBatch : P[pLBatch]? = some (walshLeftBatchBody pLEncode))
    (hLEncode : P[pLEncode]? = some (walshLeftEncoderBody pLRows pDense))
    (hLRows : P[pLRows]? = some (oracleSparseLeftRowsBody pLRow))
    (hLRow : P[pLRow]? = some (oracleSparseLeftSupportBody pLSeed pEmit))
    (hLSeed : P[pLSeed]? = some oracleSparseLeftSeedBody)
    (hRight : P[pRight]? = some (walshUnitAllRightBlocksBody pTrialPrepare pAll))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hAll : P[pAll]? = some (walshAllRightBlocksBody pNative))
    (hTrial : P[pTrialPrepare]? = some (walshTrialInversePrepareBody pInitPow pInverse))
    (hInitPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+Nat.size x.p ≤ fr)
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+11 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hS : 0 < x.s) (hSW : (x.s : ℤ) ≤ lim.word)
    (hLeftCache : leftCache+x.n*x.n ≤ fr) (hRightCache : rightCache+x.n*x.n ≤ fr)
    (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*(x.s*x.p) ≤ fr)
    (hBits : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      ((2^bits : ℕ) : ℤ) ≤ lim.word ∧ powers+bits ≤ fr)
    (hWord : ((x.n*oracleUnitSide x.p+x.p : ℕ) : ℤ) ≤ lim.word)
    (hEnds : let volume := x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits
      left+volume ≤ fr ∧ right+volume ≤ fr)
    (hApart : let bits := (oracleUnitPackedLayout x 0 hp).outerBits
      let volume := x.n*x.p*2^bits
      let descCells := 2*(x.s*x.p)
      Apart left volume right volume ∧
      Apart left volume descriptor descCells ∧ Apart left volume support x.n ∧
      Apart left volume powers bits ∧ Apart left volume invPowers (Nat.size x.p) ∧
      Apart right volume descriptor descCells ∧ Apart right volume support x.n ∧
      Apart right volume powers bits ∧
      Apart descriptor descCells support x.n ∧ Apart descriptor descCells powers bits ∧
      Apart leftCache (x.n*x.n) left volume ∧ Apart leftCache (x.n*x.n) descriptor descCells ∧
      Apart leftCache (x.n*x.n) support x.n ∧ Apart leftCache (x.n*x.n) powers bits ∧
      Apart rightCache (x.n*x.n) left volume ∧ Apart rightCache (x.n*x.n) right volume ∧
      Apart rightCache (x.n*x.n) descriptor descCells ∧ Apart rightCache (x.n*x.n) support x.n ∧
      Apart rightCache (x.n*x.n) powers bits ∧ Apart rightCache (x.n*x.n) invPowers (Nat.size x.p))
    (hPackFit : packing+10 ≤ lim.space)
    (hPackBC : Apart leftCache (x.n*x.n) packing 10)
    (hPackAC : Apart rightCache (x.n*x.n) packing 10)
    (hSquare : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hMiddle : ((4^(oracleUnitPackedLayout x 0 hp).middleBits : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ fr) (hRawModPre : Emod.Pre lim x.p x.U fr)
    (hRawBC : Apart x.bc (x.n*x.n) leftCache (x.n*x.n))
    (hRawAC : Apart x.ac (x.n*x.n) rightCache (x.n*x.n))
    (hRawACLeft : Apart x.ac (x.n*x.n) leftCache (x.n*x.n))
    (hCachesSep : Apart leftCache (x.n*x.n) rightCache (x.n*x.n)) :
    let layout := oracleUnitPackedLayout x 0 hp
    let bits := layout.outerBits
    let stride : ℕ := 2^bits
    let volume := x.n*x.p*stride
    Meets lim P entry d [descriptor,x.n,x.s,x.p,leftCache,rightCache,support,left,right,powers,
      fr,invPowers,Nat.size x.p,packing,x.bc,x.ac] μ (walshRawPackedTrialTablesTime x hp) (fun _ out =>
        (∀ i < volume, out (left+i) = oracleWalshUnitFlatTable hS hp μ false i) ∧
        (∀ i < volume, out (right+i) = oracleWalshUnitFlatTable hS hp μ true i) ∧
        (∀ i < fr, Outside left volume i → Outside right volume i →
          Outside descriptor (2*(x.s*x.p)) i → Outside support x.n i →
          Outside powers bits i → Outside invPowers (Nat.size x.p) i →
          Outside packing 10 i → Outside leftCache (x.n*x.n) i →
          Outside rightCache (x.n*x.n) i → out i = μ i)) := by
  dsimp only
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have hh := Nat.le_mul_of_pos_right x.n (oracleUnitSide_bounds hp).1
    omega
  have hPW : (x.p : ℤ) ≤ lim.word := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) x.p
    omega
  have hBCFit := hPre.belowBC
  have hACFit := hPre.belowAC
  obtain ⟨hLeftFit,hRightFit⟩ := hEnds
  obtain ⟨hStrideFit,hPowersFit⟩ := hBits
  apply Meets.of_body hEntry
  unfold walshRawPackedTrialTablesBody walshRawPackedTrialTablesTime
  refine Ends.callToThen
    (walshTrialCache_native_meets hCacheEntry hResidues hMod (by omega) hPre hRawModPre
      hLeftCache hRightCache hRawBC hRawAC hRawACLeft hCachesSep) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hBC,hAC,hKeep⟩
    have he := walshPackedTrialTables_meets (d := d+1) (source := μ)
      hp hOdd hpOne hPacked hTables hPacking hShape hCount hLog hLeft hLNative hLBatch hLEncode
      hLRows hLRow hLSeed hRight hNative hAll hTrial hInitPow hInverse hHalf hQuot hHalfPre
      hInvRegion hInvWord hExpWord hPrepare hDescEntry hBatchEntry hEncode hRows hRow hSeed
      hEmit hMod hDense hFill hScatter hTransform hPow hLoop hStage hBlock hDepth
      hTwo hSpace hModPre hS hSW hLeftCache hRightCache hSupport hFr hDesc
      ⟨hStrideFit,hPowersFit⟩ hWord ⟨hLeftFit,hRightFit⟩ hApart hPackFit hPackBC hPackAC
      hSquare hMiddle hBC hAC
    refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
    rintro _ out ⟨hLv,hRv,hFrame⟩
    exact ⟨hLv,hRv,fun i hi hl hr hd hs hpw hiw hpack hcL hcR =>
      (hFrame i hi hl hr hd hs hpw hiw hpack).trans (hKeep i hi hcL hcR)⟩
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshTrialCacheBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The two native residue scans, including the call sequence that attaches
them to table construction. The word model is unchanged. -/
theorem walshTrialCacheTime_exact (n U : ℕ) :
    walshTrialCacheTime n U+40 = 86*(n*n)*Nat.log 2 (U+1)+286*(n*n)+135 := by
  unfold walshTrialCacheTime oracleOperandResiduesTime
  ring

private theorem natLogTwo_cast_le (U : ℕ) :
    (Nat.log 2 (U+1) : ℝ) ≤ Real.log ((U+1 : ℕ) : ℝ)/Real.log 2 := by
  have h := Nat.pow_log_le_self 2 (show U+1 ≠ 0 by omega)
  have hR : (2 : ℝ)^Nat.log 2 (U+1) ≤ ((U+1 : ℕ) : ℝ) := by exact_mod_cast h
  have hLog := Real.log_le_log (show 0 < (2 : ℝ)^Nat.log 2 (U+1) by positivity) hR
  rw [Real.log_pow] at hLog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hLog

/-- For fixed weight-growth constants (C,A), cache setup is
(O(n^{2.1})). This includes the entry overhead. The required word/space
bounds of the actual RAM calls remain separate from fuel. -/
theorem walshTrialCacheTime_polynomial_weights
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n U : ℕ, 1 ≤ n →
      ((U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A →
      ((walshTrialCacheTime n U+40 : ℕ) : ℝ) ≤ K*(n : ℝ)^(21/10 : ℝ) := by
  let L := (Real.log C+10*A)/Real.log 2
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨86*L+421,by positivity,?_⟩
  intro n U hn hU
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  let X := (n : ℝ)^(1/10 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hnR (by norm_num)
  have hCX : 0 < C*(n : ℝ)^A := by positivity
  have hLogU := Real.log_le_log (by positivity : 0 < ((U+1 : ℕ) : ℝ)) hU
  rw [Real.log_mul (by positivity : C ≠ 0) (by positivity : (n : ℝ)^A ≠ 0),
    Real.log_rpow hnp] at hLogU
  have hLogN : Real.log n ≤ 10*X := by
    have hh := Real.log_le_rpow_div (x := (n : ℝ)) (ε := (1/10 : ℝ)) (by positivity) (by norm_num)
    change _ ≤ X/(1/10 : ℝ) at hh
    linarith only [hh]
  have hLogBound : (Nat.log 2 (U+1) : ℝ) ≤ L*X := by
    refine (natLogTwo_cast_le U).trans ?_
    apply (div_le_iff₀ hlog2).2
    have hFirst : Real.log C ≤ Real.log C*X := le_mul_of_one_le_right hlogC hX
    have hSecond := mul_le_mul_of_nonneg_left hLogN hA
    unfold L
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog2.ne']
    nlinarith only [hLogU,hFirst,hSecond]
  have hn2 : (1 : ℝ) ≤ (n : ℝ)^2 := one_le_pow₀ hnR
  have hnX : (1 : ℝ) ≤ (n : ℝ)^2*X := by
    exact one_le_mul_of_one_le_of_one_le hn2 hX
  have hNXPow : (n : ℝ)^2*X = (n : ℝ)^(21/10 : ℝ) := by
    unfold X
    rw [← Real.rpow_natCast (n : ℝ) 2,← Real.rpow_add hnp]
    norm_num
  rw [walshTrialCacheTime_exact]
  push_cast
  rw [← hNXPow]
  have hTerm := mul_le_mul_of_nonneg_left hLogBound (show (0 : ℝ) ≤ 86*((n : ℝ)*(n : ℝ)) by positivity)
  have h2X : (n : ℝ)^2 ≤ (n : ℝ)^2*X := le_mul_of_one_le_right (by positivity) hX
  nlinarith only [hTerm,h2X,hnX]

open APSP.PriceCertificate in
/-- Include raw-cache preparation in the same saved high-encoder trial
ledger as the genuine dual table call. Weight growth is explicit and
uniform over all admitted trial moduli. -/
theorem walshCachedConcreteTrialTablesFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s →
      ((x.U+1 : ℕ) : ℝ) ≤ C*(x.n : ℝ)^A →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshCachedTrialTablesTime x.n x.U (walshNativeFixedTrialEncoderFuel x hp+100) : ℝ) ≤
        K*(x.n : ℝ)^rate := by
  obtain ⟨Kt,N,hKt,hTables⟩ := walshTrialTablesFuel_witness cutoff gapBits hcutoff hgap
  obtain ⟨Kc,hKc,hCache⟩ := walshTrialCacheTime_polynomial_weights C A hC hA
  refine ⟨Kt+Kc,N,by positivity,?_⟩
  intro x hp factors hn hN hs hU hprod hlen hpool phase rate
  have ht := hTables x hp factors hn hN hs hprod hlen hpool
  have hr := savedHighEncoder_volumeExponent (phase := phase)
    (by unfold phase fullFoldWitnessBlockExponent; positivity)
  have hr' : (21/10 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hc := (hCache x.n x.U hn hU).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hr') hKc)
  change ((walshNativeFixedTrialEncoderFuel x hp+100 : ℕ) : ℝ) ≤
    Kt*(x.n : ℝ)^rate at ht
  unfold walshCachedTrialTablesTime
  push_cast at ht hc ⊢
  nlinarith only [ht,hc]

/-- For a polynomially bounded trial modulus, computing packing metadata,
counting the blocks and calling the packed wrapper adds only linear fuel. -/
theorem walshRawPackedTrialTablesTime_le (x : OracleInst) (hp : 0 < x.p)
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2) :
    walshRawPackedTrialTablesTime x hp ≤
      walshCachedTrialTablesTime x.n x.U (walshNativeFixedTrialEncoderFuel x hp+100)+1200*x.n := by
  have h := walshRuntimeTrialPackingTime_le hn hs hsn hp hpn
  unfold walshRawPackedTrialTablesTime walshPackedTrialTablesTime walshCachedTrialTablesTime
  omega

open APSP.PriceCertificate in
/-- The actual entry that prepares residues, computes trial packing and
block count, and produces both Walsh tables fits the original high-encoder
rate. The weight restriction is explicit, and the polynomial modulus guard
is derived from the same witness pool rather than assumed separately. -/
theorem walshRawPackedTrialTablesFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s → x.s ≤ x.n →
      ((x.U+1 : ℕ) : ℝ) ≤ C*(x.n : ℝ)^A →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshRawPackedTrialTablesTime x hp : ℝ) ≤ K*(x.n : ℝ)^rate := by
  obtain ⟨K,N,hK,hcache⟩ := walshCachedConcreteTrialTablesFuel_witness cutoff gapBits
    hcutoff hgap C A hC hA
  let M := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  refine ⟨K+1200,max N M,by positivity,?_⟩
  intro x hp factors hn hN hs hsn hU hprod hlen hpool phase rate
  have hmod : x.p ≤ x.n^2 :=
    walshWitnessTrialModulus_le_sq hn hcutoff hgap ((le_max_right N M).trans hN) factors hprod hlen hpool
  have hbound := walshRawPackedTrialTablesTime_le x hp (by omega) hs hsn hmod
  have hRaw : (walshRawPackedTrialTablesTime x hp : ℝ) ≤
      (walshCachedTrialTablesTime x.n x.U (walshNativeFixedTrialEncoderFuel x hp+100) : ℝ) +
        1200*(x.n : ℝ) := by exact_mod_cast hbound
  have hCached := hcache x hp factors hn ((le_max_left N M).trans hN) hs hU hprod hlen hpool
  change _ ≤ K*(x.n : ℝ)^rate at hCached
  have hr := savedHighEncoder_volumeExponent (phase := phase)
    (by unfold phase fullFoldWitnessBlockExponent; positivity)
  have hr' : (1 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hnPow : (x.n : ℝ) ≤ (x.n : ℝ)^rate := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hr'
  refine hRaw.trans ((add_le_add hCached (mul_le_mul_of_nonneg_left hnPow (by positivity))).trans_eq ?_)
  ring

end APSPResearch

end

/-! ### merged from `OracleLightCacheEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

/-- Cache intervals follow the ten-word packing record. The modular
remainder routine uses the immediately following temporary interval. -/
def oracleLightCacheStmt (pCache : ℕ) : Stmt :=
  .set 4 (M (k 87)) ;;
  .set 5 (M (k 93) +' k 10) ;;
  .set 6 (v 5 +' v 4) ;;
  .set 7 (v 6 +' v 4) ;;
  .call pCache [M (k 90),M (k 91),v 5,v 6,M (k 83),M (k 86),v 7] 8

def oracleLightCacheProcedures : Program :=
  oracleLightPackingProcedures ++ [emodBody,oracleOperandResiduesBody 4,walshTrialCacheBody 5]

def oracleLightCacheEntryTime (x : OracleInst) : ℕ :=
  oracleLightPackingEntryTime x+walshTrialCacheTime x.n x.U+100

def OracleLightCacheResult (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (out : State) : Prop :=
  let N := x.n*x.n
  let dst := 128+3*N+x.len
  let left := dst+10
  let right := left+N
  let fr := right+N
  ∃ packed : State, OracleLightPackingResult x hp μ dst packed ∧
    WalshTrialCachesReady packed.mem out.mem (128+N) (128+2*N) left right x.n x.p fr

/-- The loaded matrices and packing record survive the cache writes.
The new arrays are the signed residues with respect to the loaded
matrix words, in the canonical contiguous order. -/
theorem oracleLightCacheEntry_ends {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    {lim : Limits} {d : ℕ} {suffix : Program} (hp : 0 < x.p) (hw : 0 < w)
    (hInput : OracleLightRawInput x mem) (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hDepth : d+2 < lim.depth) (hSPos : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hMod : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n))) :
    let P := oracleLightCacheProcedures ++ suffix
    let μ : ℕ → ℤ := fun i => (effects oracleLightKernelBootstrap mem i).toInt
    Ends lim P d (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6)
      ⟨frame [0,x.n,x.p],μ⟩ (oracleLightCacheEntryTime x) (OracleLightCacheResult x hp μ) := by
  intro P μ
  let N := x.n*x.n
  let dst := 128+3*N+x.len
  let left := dst+10
  let right := left+N
  let fr := right+N
  unfold oracleLightCacheEntryTime
  have hSpace := hMod.space
  have hFrEq : fr = 128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n) := by
    dsimp [N,dst,left,right,fr]
    omega
  have hMod' : Emod.Pre lim x.p x.U fr := hFrEq.symm ▸ hMod
  have hFree := hMod'.free
  have hFr : fr ≤ lim.space := by omega
  have hDst : dst+10 ≤ lim.space := by dsimp [fr,right,left] at hFr; omega
  have hPacking := oracleLightPackingEntry_ends (suffix :=
    [emodBody,oracleOperandResiduesBody 4,walshTrialCacheBody 5] ++ suffix)
    hp hw hInput hSigned hDepth hSpace hDst hSPos hSN hPN hWord
  have hPacking' : Ends lim P d (oracleLightPackingStmt 3) ⟨frame [0,x.n,x.p],μ⟩
      (oracleLightPackingEntryTime x) (OracleLightPackingResult x hp μ dst) := by
    simpa only [P,oracleLightCacheProcedures,List.append_assoc] using hPacking
  have hCache : P[6]? = some (walshTrialCacheBody 5) := rfl
  have hResidues : P[5]? = some (oracleOperandResiduesBody 4) := rfl
  have hModCode : P[4]? = some emodBody := rfl
  have hInput' := oracleLightKernelBootstrap_preserves x mem hInput
  have hAddr := oracleLightKernelBootstrap_addresses hw hInput hSigned
  have h83 : μ 83 = (x.n : ℤ) := hInput'.1 0 (by change 0 < 6; decide)
  have h86 : μ 86 = (x.p : ℤ) := hInput'.1 3 (by change 3 < 6; decide)
  have h87 : μ 87 = (N : ℤ) := hInput'.1 4 (by change 4 < 6; decide)
  have h90 : μ 90 = ((128+N : ℕ) : ℤ) := hAddr.2.1
  have h91 : μ 91 = ((128+2*N : ℕ) : ℤ) := hAddr.2.2.1
  have h93 : μ 93 = (dst : ℤ) := hAddr.2.2.2.2
  have hBC (k : ℕ) (hk : k < N) : μ (128+N+k) = x.BC[k]'(hData.lenBC ▸ hk) := by
    have h := hInput'.2.2.1 k (hData.lenBC ▸ hk)
    simpa only [μ,N,Nat.cast_add,Nat.cast_ofNat] using h
  have hAC (k : ℕ) (hk : k < N) : μ (128+2*N+k) = x.AC[k]'(hData.lenAC ▸ hk) := by
    have h := hInput'.2.2.2 k (hData.lenAC ▸ hk)
    simpa only [μ,N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
  refine Ends.next (oracleLightPackingEntryTime x) (hPacking'.mono le_rfl ?_) (by omega)
  intro packed hPack
  have hKeep : SameOutside μ packed.mem dst 10 := hPack.2.2.2.2.2.2.2.1
  have hLower (i : ℕ) (hi : i < dst) : packed.mem i = μ i :=
    hKeep _ (by unfold Outside; omega)
  have hbc (k : ℕ) (hk : k < N) : |packed.mem (128+N+k)| ≤ (x.U : ℤ) := by
    rw [hLower _ (by dsimp [dst]; omega),hBC k hk]
    exact hData.absBC _ (List.getElem_mem _)
  have hac (k : ℕ) (hk : k < N) : |packed.mem (128+2*N+k)| ≤ (x.U : ℤ) := by
    rw [hLower _ (by dsimp [dst]; omega),hAC k hk]
    exact hData.absAC _ (List.getElem_mem _)
  have hCall := walshTrialCache_meets (d := d+1) (μ := packed.mem)
    (bc := 128+N) (ac := 128+2*N) (left := left) (right := right)
    hCache hResidues hModCode hDepth hMod'
    (by dsimp [fr,right,left,dst,N]; omega) (by dsimp [fr,right,left,dst,N]; omega)
    (by dsimp [fr,right,N]; omega) (by dsimp [fr,N]; omega)
    (by unfold Apart; dsimp [left,dst,N]; omega)
    (by unfold Apart; dsimp [right,left,dst,N]; omega)
    (by unfold Apart; dsimp [left,dst,N]; omega)
    (by unfold Apart; dsimp [right,N]; omega) hbc hac
  have h83' := (hLower 83 (by dsimp [dst]; omega)).trans h83
  have h86' := (hLower 86 (by dsimp [dst]; omega)).trans h86
  have h87' := (hLower 87 (by dsimp [dst]; omega)).trans h87
  have h90' := (hLower 90 (by dsimp [dst]; omega)).trans h90
  have h91' := (hLower 91 (by dsimp [dst]; omega)).trans h91
  have h93' := (hLower 93 (by dsimp [dst]; omega)).trans h93
  have hNWord : (N : ℤ) ≤ lim.word := by dsimp [N]; omega
  have hSmall : 128 ≤ lim.space := by dsimp [dst] at hDst; omega
  have hPWord : (x.p : ℤ) ≤ lim.word := by have := hMod.word; omega
  have hN : (x.n : ℤ) ≤ lim.word := by
    have hn := Nat.le_mul_of_pos_right x.n (hSPos.trans_le hSN)
    dsimp [N] at hNWord
    omega
  have hFrW : (fr : ℤ) ≤ lim.word := by omega
  have hBWord : ((128+N : ℕ) : ℤ) ≤ lim.word := by dsimp [dst] at hDst; omega
  have hAWord : ((128+2*N : ℕ) : ℤ) ≤ lim.word := by dsimp [dst] at hDst; omega
  change Meets lim P 6 (d+1)
    [((128+N : ℕ) : ℤ),((128+2*N : ℕ) : ℤ),left,right,x.n,x.p,fr]
    packed.mem (walshTrialCacheTime x.n x.U) _ at hCall
  have hLoc := hPack.2.2.2.2.2.2.2.2
  rcases packed with ⟨loc,mem'⟩
  dsimp only at hLoc
  subst loc
  dsimp only at h83' h86' h87' h90' h91' h93'
  unfold oracleLightCacheStmt
  light_set (N : ℤ) using h87'
  light_set (left : ℤ) using h93',left,Nat.cast_add
  light_set (right : ℤ) using right,Nat.cast_add
  light_set (fr : ℤ) using fr,Nat.cast_add
  refine Ends.callTo hCall (fun _ _ hOut => ⟨_,hPack,hOut⟩) ?_ (by omega) ?_
  · light_side [h90',h91',h83',h86']
  · light_time

/-- Run the concrete packing and residue-cache prefix as a generated
raw program and recover its output in the shared native ABI. -/
theorem oracleLightCacheEntry_raw {w : ℕ} {x : OracleInst} {mem : ℤ → BitVec w}
    {lim : Limits} {d F Q : ℕ} {suffix : Program}
    (hp : 0 < x.p) (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hDepth : d+2 < lim.depth) (hSPos : 0 < x.s) (hSN : x.s ≤ x.n) (hPN : x.p ≤ x.n)
    (hWord : ((4*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word)
    (hMod : Emod.Pre lim x.p x.U (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n)))
    (hF : 3 ≤ F)
    (hMain : (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6).width ≤ F)
    (hRoom : Light.Compiler.mainFrame+F+(F+1)*(lim.depth-d) ≤ Q)
    (hNeg : InRange w (-1))
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim)
    (hFit : Light.Compiler.Fits w lim (oracleCompilerLayout (oracleLightCacheProcedures ++ suffix) F
      (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6)).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout (oracleLightCacheProcedures ++ suffix) F
      (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6)).disp)
    (hWidths : ∀ b ∈ oracleLightCacheProcedures ++ suffix, b.width ≤ F) :
    let P := oracleLightCacheProcedures ++ suffix
    let main := oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6
    let raw := oracleCompilerCode P F main
    let S := oracleCompilerSetting P F main lim Q hFit hOffsets hWidths
    ∃ (n : ℕ) (out : ℤ → BitVec w) (σ' : State),
      n ≤ oracleCompilerFuel P F main (oracleLightCacheEntryTime x) ∧
      Steps raw n ⟨0,mem⟩ ⟨raw.length,out⟩ ∧ Light.Compiler.Rel S.toSizes σ' Light.Compiler.mainFrame out ∧
      OracleLightCacheResult x hp (fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt) σ' := by
  intro P main raw S
  obtain ⟨σ',c,hExec,hTime,hResult⟩ := oracleLightCacheEntry_ends (suffix := suffix)
    hp hw hInput hData hSigned hDepth hSPos hSN hPN hWord hMod
  obtain ⟨n,out,hn,hRun,hRel⟩ := oracleCompilerCode_run hFit hOffsets hWidths hF hMain
    hRoom hNeg hInput hBounded hExec
  have hLe : oracleCompilerFuel P F main c ≤ oracleCompilerFuel P F main (oracleLightCacheEntryTime x) := by
    unfold oracleCompilerFuel
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hTime) _) _
  exact ⟨n,out,σ',hn.trans hLe,hRun,hRel,hResult⟩

/-- Packing and both cache scans fit (n^{2.1}) uniformly for
polynomially bounded weights. -/
theorem oracleLightCacheEntryTime_le (degree : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : OracleInst, 1 ≤ x.n →
      0 < x.s → x.s ≤ x.n → 0 < x.p → x.p ≤ x.n → x.U ≤ x.n^degree →
      (oracleLightCacheEntryTime x : ℝ) ≤ C*(x.n : ℝ)^(21/10 : ℝ) := by
  obtain ⟨K,hK,hCache⟩ := walshTrialCacheTime_polynomial_weights 2 (degree : ℝ)
    (by norm_num) (by positivity)
  refine ⟨K+1215,by positivity,?_⟩
  intro x hn hs hsn hp hpn hu
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hpw : 1 ≤ x.n^degree := Nat.one_le_pow _ _ (by omega)
  have hU : x.U+1 ≤ 2*x.n^degree := by omega
  have hUR : ((x.U+1 : ℕ) : ℝ) ≤ 2*(x.n : ℝ)^(degree : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hU
  have hCacheBound := hCache x.n x.U hn hUR
  have hPacking := oracleLightPackingEntryTime_le x hn hs hsn hp hpn
  have hLinear : oracleLightPackingEntryTime x+100 ≤ 1215*x.n := by omega
  have hPow : (x.n : ℝ) ≤ (x.n : ℝ)^(21/10 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR
      (show (1 : ℝ) ≤ 21/10 by norm_num)
  have hPack : ((oracleLightPackingEntryTime x+100 : ℕ) : ℝ) ≤
      1215*(x.n : ℝ)^(21/10 : ℝ) :=
    (by exact_mod_cast hLinear : ((oracleLightPackingEntryTime x+100 : ℕ) : ℝ) ≤ 1215*x.n).trans
      (mul_le_mul_of_nonneg_left hPow (by norm_num))
  push_cast at hCacheBound hPack
  unfold oracleLightCacheEntryTime
  push_cast
  rw [add_mul]
  linarith only [hCacheBound,hPack]

end APSPResearch

end

/-! ### merged from `OracleLightCoefficientArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Workspace following the live caches. The buffers are laid out in
the order descriptor, support, powers, inverse powers, left, right. -/
structure OracleLightCoefficientArena where
  descriptor : ℕ
  support : ℕ
  powers : ℕ
  inverse : ℕ
  left : ℕ
  right : ℕ
  free : ℕ

def oracleLightCoefficientArena (base n s p bits stride : ℕ) : OracleLightCoefficientArena :=
  let support := base+2*(s*p)
  let powers := support+n
  let inverse := powers+bits
  let left := inverse+Nat.size p
  let volume := n*p*stride
  let right := left+volume
  ⟨base,support,powers,inverse,left,right,right+volume⟩

def oracleLightCoefficientArenaWords (a : OracleLightCoefficientArena) (p : ℕ) : List ℤ :=
  [a.descriptor,a.support,a.powers,a.inverse,a.left,a.right,a.free,Nat.size p]

/-- Compute and serialize the layout in the reserved header slots.
The input is `[n,s,p,packing,base]`. -/
def oracleLightCoefficientArenaBody (pBits : ℕ) : Stmt :=
  .call pBits [v 2] 5 ;;
  .set 6 (v 4 +' (k 2 *' (v 1 *' v 2))) ;;
  .set 7 (v 6 +' v 0) ;;
  .set 8 (v 7 +' M (v 3 +' k 3)) ;;
  .set 9 (v 8 +' v 5) ;;
  .set 10 ((v 0 *' v 2) *' M (v 3 +' k 4)) ;;
  .set 11 (v 9 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;;
  .store (k 94) (v 4) ;;
  .store (k 95) (v 6) ;;
  .store (k 96) (v 7) ;;
  .store (k 97) (v 8) ;;
  .store (k 98) (v 9) ;;
  .store (k 99) (v 11) ;;
  .store (k 100) (v 12) ;;
  .store (k 101) (v 5)

def oracleLightCoefficientArenaTime (p : ℕ) : ℕ := blockBitsTime p+100

theorem oracleLightCoefficientArena_meets {lim : Limits} {P : Program} {d entry pBits : ℕ}
    {n s p packing base bits stride : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightCoefficientArenaBody pBits))
    (hb : P[pBits]? = some blockBitsBody) (hd : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hHead : 102 ≤ lim.space)
    (hPack : packing+5 ≤ lim.space) (hBits : μ (packing+3) = bits)
    (hStride : μ (packing+4) = stride) (hStridePos : 1 ≤ stride)
    (hNPos : 1 ≤ n) (hP : 1 ≤ p) (hBitsWord : (2 : ℤ)^Nat.size p ≤ lim.word)
    (hFit : (oracleLightCoefficientArena base n s p bits stride).free ≤ lim.space) :
    let a := oracleLightCoefficientArena base n s p bits stride
    Meets lim P entry d [n,s,p,packing,base] μ (oracleLightCoefficientArenaTime p)
      (fun _ out => Seg out 94 (oracleLightCoefficientArenaWords a p) ∧ SameOutside μ out 94 8) := by
  intro a
  let volume := n*p*stride
  have ha : a = oracleLightCoefficientArena base n s p bits stride := rfl
  have hFree : ((a.free : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hFit).trans hSpace
  have hSize : (Nat.size p : ℤ) ≤ lim.word := by
    apply le_trans _ hBitsWord
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hVol : n*p ≤ volume := Nat.le_mul_of_pos_right _ (by omega)
  have hSP : s ≤ s*p := Nat.le_mul_of_pos_right _ (by omega)
  have hN : n ≤ n*p := Nat.le_mul_of_pos_right _ (by omega)
  have hAddrs : base+2*(s*p)+n+bits+Nat.size p+volume+volume ≤ lim.space := hFit
  have hWord (i : ℕ) (hi : i ≤ lim.space) : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hi).trans hSpace
  have hDesc := hWord base (by omega)
  have hSup := hWord a.support (by rw [ha]; dsimp [oracleLightCoefficientArena]; omega)
  have hPow := hWord a.powers (by rw [ha]; dsimp [oracleLightCoefficientArena]; omega)
  have hInv := hWord a.inverse (by rw [ha]; dsimp [oracleLightCoefficientArena]; omega)
  have hL := hWord a.left (by rw [ha]; dsimp [oracleLightCoefficientArena]; omega)
  have hR := hWord a.right (by rw [ha]; dsimp [oracleLightCoefficientArena]; omega)
  have hVolume := hWord volume (by omega)
  have hNP := hWord (n*p) (by omega)
  have hSPW := hWord (s*p) (by omega)
  have hNWord := hWord n (by omega)
  have hBitsW := hWord bits (by omega)
  have hTwoSP := hWord (2*(s*p)) (by omega)
  have hB : μ ((packing : ℤ)+3).toNat = bits := by
    change μ (((packing+3 : ℕ) : ℤ).toNat) = _
    simpa only [Int.toNat_natCast] using hBits
  have hS : μ ((packing : ℤ)+4).toNat = stride := by
    change μ (((packing+4 : ℕ) : ℤ).toNat) = _
    simpa only [Int.toNat_natCast] using hStride
  have hStrideW : (stride : ℤ) ≤ lim.word := by
    have hh : 1 ≤ n*p := Nat.mul_pos hNPos hP
    have hh' : stride ≤ volume := by
      simpa only [volume,Nat.one_mul] using Nat.mul_le_mul_right stride hh
    exact (Int.ofNat_le.mpr hh').trans hVolume
  apply Meets.of_body he
  unfold oracleLightCoefficientArenaBody oracleLightCoefficientArenaTime
  have hCall := blockBits_meets (d := d+1) (μ := μ) hb hBitsWord hSize
  light_call hCall with ret m ⟨hRet,rfl⟩
  light_set (a.support : ℤ) using ha,oracleLightCoefficientArena,Nat.cast_add,Nat.cast_mul,hSPW,hTwoSP
  light_set (a.powers : ℤ) using ha,oracleLightCoefficientArena,Nat.cast_add
  light_set (a.inverse : ℤ) using ha,oracleLightCoefficientArena,Nat.cast_add,hB
  light_set (a.left : ℤ) using ha,oracleLightCoefficientArena,Nat.cast_add,hRet
  have hVolZ : (n : ℤ)*p*stride ≤ lim.word := by
    dsimp only [volume] at hVolume
    push_cast at hVolume
    exact hVolume
  have hVolNonneg : 0 ≤ (n : ℤ)*p*stride := by positivity
  light_set (volume : ℤ) using volume,Nat.cast_mul,hS,hNP,hStrideW,hVolZ
  have hRightZ : (a.right : ℤ) = (a.left : ℤ)+volume := by
    exact Nat.cast_add ..
  have hFreeZ : (a.free : ℤ) = (a.right : ℤ)+volume := by
    exact Nat.cast_add ..
  light_set (a.right : ℤ) using hRightZ
  light_set (a.free : ℤ) using hFreeZ
  light_store 94 (base : ℤ)
  light_store 95 (a.support : ℤ)
  light_store 96 (a.powers : ℤ)
  light_store 97 (a.inverse : ℤ)
  light_store 98 (a.left : ℤ)
  light_store 99 (a.right : ℤ)
  light_store 100 (a.free : ℤ)
  light_store 101 (Nat.size p : ℤ) using hRet
  constructor
  · intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [oracleLightCoefficientArenaWords,ha,oracleLightCoefficientArena]
  · intro i hi
    unfold Outside at hi
    simp only [Function.update_apply]
    split_ifs <;> omega

end APSPResearch

end

/-! ### merged from `OracleLightCoefficientTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read the existing packing and arena records when invoking the
two-sided encoder. The packing computation is shared. -/
def oracleLightCoefficientCall (pTables : ℕ) : Stmt :=
  .call pTables [M (k 94),v 0,v 1,v 2,v 4,v 5,M (k 95),M (v 3 +' k 2),
    M (k 98),M (k 99),M (v 3 +' k 3),M (k 96),M (v 3 +' k 4),
    M (v 3 +' k 9),M (v 3),M (k 100),M (k 97),M (k 101)] 0

def oracleLightCoefficientStageBody : Stmt :=
  .call 8 [v 0,v 1,v 2,v 3,v 6] 7 ;;
  oracleLightCoefficientCall 39

/-- Link the two verified table builders, sharing their existing
remainder, power-table, and transform routines. -/
def oracleLightCoefficientProcedures : Program :=
  oracleLightCacheProcedures ++
    [blockBitsBody, oracleLightCoefficientArenaBody 7,
     powTableBody, walshButterflyBlockBody, walshButterflyStageBody 10,
     walshButterflyLoopBody 11, walshButterflyInitBody 9 12,
     fillBody, walshSupportScatterBody, walshEncodeSupportBody 14 15 13,
     oracleSparseDigitEmitBody, oracleSparseLeftSeedBody,
     oracleSparseLeftSupportBody 18 17, oracleSparseLeftRowsBody 19,
     walshLeftEncoderBody 20 16, walshLeftBatchBody 21,
     walshMiddleDescriptorsBody, walshMiddleNativeBlockBody 23,
     walshNativeLeftBatchBody 24 22, walshAllLeftBlocksBody 25,
     oracleSparseRightSeedBody 4, oracleSparseRightSupportBody 27 17,
     oracleSparseRightRowsBody 28, oracleWalshRightEncodeBody 29 16,
     walshRightBatchBody 30, walshNativeRightBatchBody 24 31, walshAllRightBlocksBody 32,
     exactQuotientBody, oracleOddHalfBody 4 34, oraclePowTwoInverseBody 35,
     walshTrialInversePrepareBody 9 36, walshUnitAllRightBlocksBody 37 33,
     walshTrialTablesBody 26 38,oracleLightCoefficientStageBody]

/-- Apply the concrete encoders with all separation and pointer bounds
derived from the contiguous arena. Existing residue arrays precede it. -/
theorem oracleLightCoefficientTables_meets
    {x : OracleInst} [NeZero x.p] {lim : Limits} {d cacheL cacheR base : ℕ}
    {μ source : ℕ → ℤ} {suffix : Program}
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p) (hn : 0 < x.n) (hs : 0 < x.s)
    (hDepth : d+9 < lim.depth)
    (hBeforeL : cacheL+x.n*x.n ≤ base) (hBeforeR : cacheR+x.n*x.n ≤ base)
    (hBC : ∀ i < x.n*x.n, μ (cacheL+i) = source (x.bc+i) % (x.p : ℤ))
    (hAC : ∀ i < x.n*x.n, μ (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ))
    (hInvWord : (2 : ℤ)*(2 : ℤ)^Nat.size x.p ≤ lim.word)
    (hHalfPre : let q := oracleUnitPackedLayout x 0 hp
      Emod.Pre lim 2 x.p (oracleLightCoefficientArena base x.n x.s x.p q.outerBits (2^q.outerBits)).free)
    (hModPre : let q := oracleUnitPackedLayout x 0 hp
      Emod.Pre lim x.p (x.p*x.p) (oracleLightCoefficientArena base x.n x.s x.p q.outerBits (2^q.outerBits)).free) :
    let q := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^q.outerBits
    let volume := x.n*x.p*stride
    let a := oracleLightCoefficientArena base x.n x.s x.p q.outerBits stride
    Meets lim (oracleLightCoefficientProcedures ++ suffix) 39 d
      [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,q.outerBits,a.powers,
        stride,walshNativeBlockCount x.n x.s,Nat.clog 4 x.p,a.free,a.inverse,Nat.size x.p]
      μ (walshNativeFixedTrialEncoderFuel x hp+100)
      (fun _ out =>
        (∀ i < volume, out (a.left+i) = oracleWalshUnitFlatTable hs hp source false i) ∧
        (∀ i < volume, out (a.right+i) = oracleWalshUnitFlatTable hs hp source true i) ∧
        (∀ i < a.free, Outside a.left volume i → Outside a.right volume i →
          Outside a.descriptor (2*(x.s*x.p)) i → Outside a.support x.n i →
          Outside a.powers q.outerBits i → Outside a.inverse (Nat.size x.p) i → out i = μ i)) := by
  intro q stride volume a
  change Emod.Pre lim 2 x.p a.free at hHalfPre
  change Emod.Pre lim x.p (x.p*x.p) a.free at hModPre
  have hSpace := hModPre.space
  have hFr : a.free ≤ lim.space := hModPre.free.trans' (Nat.le_add_right ..)
  have hTwo : (2 : ℤ) ≤ lim.word := by have := hHalfPre.word; omega
  have hw (i : ℕ) (hi : i ≤ a.free) : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hi.trans hFr)).trans hSpace
  have hStridePos : 1 ≤ stride := by dsimp [stride]; exact Nat.one_le_pow _ _ (by decide)
  have hNP : 1 ≤ x.n*x.p := Nat.mul_pos hn hp
  have hStride : stride ≤ volume := by
    simpa only [volume,Nat.one_mul] using Nat.mul_le_mul_right stride hNP
  have hProd : x.n*x.p ≤ volume := Nat.le_mul_of_pos_right _ (by omega)
  have hPvol : x.p ≤ volume := (Nat.le_mul_of_pos_left _ hn).trans hProd
  have hSide : x.n*q.side ≤ volume :=
    (Nat.mul_le_mul_left x.n (oracleUnitSide_bounds hp).2.1).trans hProd
  have hSProd : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have hExp : Nat.clog 4 x.p ≤ x.p := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).2 (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hFitSum : base+2*(x.s*x.p)+x.n+q.outerBits+Nat.size x.p+volume+volume = a.free := rfl
  refine walshConcreteTrialTables_meets (pPrepare := 24) (pDesc := 23) (pBatch := 31)
    (pEncode := 30) (pRows := 29) (pRow := 28) (pSeed := 27) (pEmit := 17)
    (pMod := 4) (pDense := 16) (pFill := 14) (pScatter := 15) (pTransform := 13) (pPow := 9)
    (pLoop := 12) (pStage := 11) (pBlock := 10) (pTrialPrepare := 37) (pAll := 33)
    (pNative := 32) (pInitPow := 9) (pInverse := 36) (pHalf := 35) (pQuot := 34)
    (pLeft := 26) (pRight := 38) (pLNative := 25) (pLBatch := 22)
    (pLEncode := 21) (pLRows := 20) (pLRow := 19) (pLSeed := 18)
    hp hOdd hpOne rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hHalfPre ?_ hInvWord (hw _ (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hDepth hTwo hSpace hModPre hs (hw _ (by omega)) ?_ ?_ ?_ hFr ?_ ?_ (hw (x.n*q.side+x.p) (by omega)) ?_ ?_ hBC hAC
  · dsimp [a,oracleLightCoefficientArena]; omega
  · omega
  · omega
  · dsimp [a,oracleLightCoefficientArena]; omega
  · dsimp [a,oracleLightCoefficientArena]; omega
  · change (stride : ℤ) ≤ lim.word ∧ a.powers+q.outerBits ≤ a.free
    exact ⟨hw stride (by omega),by dsimp [a,oracleLightCoefficientArena]; omega⟩
  · change a.left+volume ≤ a.free ∧ a.right+volume ≤ a.free
    dsimp [a,oracleLightCoefficientArena,volume]
    omega
  · unfold Apart
    dsimp only [a,oracleLightCoefficientArena,volume,stride,q] at *
    omega

theorem oracleLightCoefficientCall_ends
    {lim : Limits} {P : Program} {d pTables packing cacheL cacheR : ℕ} {μ : ℕ → ℤ} {extra : List ℤ}
    (x : OracleInst) (hp : 0 < x.p) (a : OracleLightCoefficientArena)
    {Q : ℤ → (ℕ → ℤ) → Prop} {fuel : ℕ}
    (hd : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hHeaderSpace : 102 ≤ lim.space) (hPackSpace : packing+10 ≤ lim.space)
    (hArena : Seg μ 94 (oracleLightCoefficientArenaWords a x.p))
    (hExp : μ packing = Nat.clog 4 x.p)
    (hSide : μ (packing+2) = (oracleUnitPackedLayout x 0 hp).side)
    (hBits : μ (packing+3) = (oracleUnitPackedLayout x 0 hp).outerBits)
    (hStride : μ (packing+4) = ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ))
    (hBlocks : μ (packing+9) = walshNativeBlockCount x.n x.s)
    (hFit : ∀ i ∈ [x.n,x.s,x.p,cacheL,cacheR,a.descriptor,a.support,a.powers,a.inverse,
      a.left,a.right,a.free,Nat.size x.p,Nat.clog 4 x.p,(oracleUnitPackedLayout x 0 hp).side,
      (oracleUnitPackedLayout x 0 hp).outerBits,2^(oracleUnitPackedLayout x 0 hp).outerBits,
      walshNativeBlockCount x.n x.s], (i : ℤ) ≤ lim.word)
    (hCall : let q := oracleUnitPackedLayout x 0 hp
      Meets lim P pTables (d+1) [a.descriptor,x.n,x.s,x.p,cacheL,cacheR,a.support,q.side,a.left,a.right,
        q.outerBits,a.powers,((2^q.outerBits : ℕ) : ℤ),walshNativeBlockCount x.n x.s,
        Nat.clog 4 x.p,a.free,a.inverse,Nat.size x.p] μ fuel Q) :
    Ends lim P d (oracleLightCoefficientCall pTables)
      ⟨frame (([x.n,x.s,x.p,packing,cacheL,cacheR] : List ℤ) ++ extra),μ⟩ (fuel+50)
      (fun out => Q (out.loc 0) out.mem) := by
  have h94 : μ 94 = (a.descriptor : ℤ) := hArena 0 (by change 0 < 8; decide)
  have h95 : μ 95 = (a.support : ℤ) := hArena 1 (by change 1 < 8; decide)
  have h96 : μ 96 = (a.powers : ℤ) := hArena 2 (by change 2 < 8; decide)
  have h97 : μ 97 = (a.inverse : ℤ) := hArena 3 (by change 3 < 8; decide)
  have h98 : μ 98 = (a.left : ℤ) := hArena 4 (by change 4 < 8; decide)
  have h99 : μ 99 = (a.right : ℤ) := hArena 5 (by change 5 < 8; decide)
  have h100 : μ 100 = (a.free : ℤ) := hArena 6 (by change 6 < 8; decide)
  have h101 : μ 101 = (Nat.size x.p : ℤ) := hArena 7 (by change 7 < 8; decide)
  have hAddresses (i : ℕ) : ((packing : ℤ)+(i : ℤ)).toNat = packing+i := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hPack : (packing : ℤ) ≤ lim.word := by omega
  have hN := hFit x.n (by simp)
  have hS := hFit x.s (by simp)
  have hP := hFit x.p (by simp)
  have hCL := hFit cacheL (by simp)
  have hCR := hFit cacheR (by simp)
  have hD := hFit a.descriptor (by simp)
  have hSu := hFit a.support (by simp)
  have hPowers := hFit a.powers (by simp)
  have hI := hFit a.inverse (by simp)
  have hL := hFit a.left (by simp)
  have hR := hFit a.right (by simp)
  have hF := hFit a.free (by simp)
  have hSize := hFit (Nat.size x.p) (by simp)
  have hE := hFit (Nat.clog 4 x.p) (by simp)
  have hSideFit := hFit (oracleUnitPackedLayout x 0 hp).side (by simp)
  have hBitsFit := hFit (oracleUnitPackedLayout x 0 hp).outerBits (by simp)
  have hStrideFit := hFit (2^(oracleUnitPackedLayout x 0 hp).outerBits) (by simp)
  have hBlockFit := hFit (walshNativeBlockCount x.n x.s) (by simp)
  have hr2 : μ ((packing : ℤ)+2).toNat = (oracleUnitPackedLayout x 0 hp).side :=
    (congrArg μ (hAddresses 2)).trans hSide
  have hr3 : μ ((packing : ℤ)+3).toNat = (oracleUnitPackedLayout x 0 hp).outerBits :=
    (congrArg μ (hAddresses 3)).trans hBits
  have hr4 : μ ((packing : ℤ)+4).toNat = ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ) :=
    (congrArg μ (hAddresses 4)).trans hStride
  have hr9 : μ ((packing : ℤ)+9).toNat = walshNativeBlockCount x.n x.s :=
    (congrArg μ (hAddresses 9)).trans hBlocks
  unfold oracleLightCoefficientCall
  refine Ends.callTo hCall (fun _ _ h => by simpa [setLocal] using h) ?_ hd ?_
  · light_side [h94,h95,h96,h97,h98,h99,h100,h101,hExp,hr2,hr3,hr4,hr9]
  · light_time

/-- Compose allocation with a certified table execution on the
serialized layout, in the same linked program. -/
theorem oracleLightCoefficientStage_meets
    {lim : Limits} {d n s p packing cacheL cacheR base bits stride : ℕ}
    {μ : ℕ → ℤ} {suffix : Program} {fuel : ℕ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (hd : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hHead : 102 ≤ lim.space)
    (hPack : packing+5 ≤ lim.space) (hBits : μ (packing+3) = bits)
    (hStride : μ (packing+4) = stride) (hStridePos : 1 ≤ stride)
    (hNPos : 1 ≤ n) (hP : 1 ≤ p) (hBitsWord : (2 : ℤ)^Nat.size p ≤ lim.word)
    (hFit : (oracleLightCoefficientArena base n s p bits stride).free ≤ lim.space)
    (hArgs : ∀ i ∈ [n,s,p,packing,base], (i : ℤ) ≤ lim.word)
    (hTables : ∀ ret out, Seg out 94 (oracleLightCoefficientArenaWords
        (oracleLightCoefficientArena base n s p bits stride) p) →
      SameOutside μ out 94 8 →
      Ends lim (oracleLightCoefficientProcedures ++ suffix) d (oracleLightCoefficientCall 39)
        ⟨frame [n,s,p,packing,cacheL,cacheR,base,ret],out⟩ fuel (fun σ => Q (σ.loc 0) σ.mem)) :
    Meets lim (oracleLightCoefficientProcedures ++ suffix) 40 d
      [n,s,p,packing,cacheL,cacheR,base] μ (oracleLightCoefficientArenaTime p+fuel+10) Q := by
  let P := oracleLightCoefficientProcedures ++ suffix
  have he : P[40]? = some oracleLightCoefficientStageBody := rfl
  have ha : P[8]? = some (oracleLightCoefficientArenaBody 7) := rfl
  have hb : P[7]? = some blockBitsBody := rfl
  have hArena := oracleLightCoefficientArena_meets (d := d+1)
    ha hb (by omega) hSpace hHead hPack hBits hStride hStridePos hNPos hP hBitsWord hFit
  have hN := hArgs n (by simp)
  have hS := hArgs s (by simp)
  have hP' := hArgs p (by simp)
  have hPacking := hArgs packing (by simp)
  have hBase := hArgs base (by simp)
  apply Meets.of_body he
  unfold oracleLightCoefficientStageBody
  refine Ends.callToThen hArena ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hSeg,hKeep⟩
  have h := hTables ret out hSeg hKeep
  have hTime : fuel ≤ oracleLightCoefficientArenaTime p+fuel+10 -
      (5+2+oracleLightCoefficientArenaTime p) := by omega
  simpa [setLocal,Expr.cost] using h.mono hTime (fun _ hQ => hQ)

/-- Consume a packing record and the live signed residue caches,
allocate the coefficient arena, and emit both packed tables. -/
theorem oracleLightCoefficientStage_encode
    {x : OracleInst} [NeZero x.p] {lim : Limits} {d cacheL cacheR packing base : ℕ}
    {μ source : ℕ → ℤ} {suffix : Program}
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p) (hn : 0 < x.n) (hs : 0 < x.s)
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
    (hHalfPre : let q := oracleUnitPackedLayout x 0 hp
      Emod.Pre lim 2 x.p (oracleLightCoefficientArena base x.n x.s x.p q.outerBits (2^q.outerBits)).free)
    (hModPre : let q := oracleUnitPackedLayout x 0 hp
      Emod.Pre lim x.p (x.p*x.p) (oracleLightCoefficientArena base x.n x.s x.p q.outerBits (2^q.outerBits)).free) :
    let q := oracleUnitPackedLayout x 0 hp
    let stride : ℕ := 2^q.outerBits
    let volume := x.n*x.p*stride
    let a := oracleLightCoefficientArena base x.n x.s x.p q.outerBits stride
    Meets lim (oracleLightCoefficientProcedures ++ suffix) 40 d [x.n,x.s,x.p,packing,cacheL,cacheR,base]
      μ (oracleLightCoefficientArenaTime x.p+(walshNativeFixedTrialEncoderFuel x hp+150)+10)
      (fun _ out =>
        (∀ i < volume, out (a.left+i) = oracleWalshUnitFlatTable hs hp source false i) ∧
        (∀ i < volume, out (a.right+i) = oracleWalshUnitFlatTable hs hp source true i) ∧
        Seg out 94 (oracleLightCoefficientArenaWords a x.p) ∧
        (∀ i < base, Outside 94 8 i → out i = μ i)) := by
  intro q stride volume a
  change Emod.Pre lim x.p (x.p*x.p) a.free at hModPre
  have hSpace := hModPre.space
  have hFr : a.free ≤ lim.space := hModPre.free.trans' (Nat.le_add_right ..)
  have hFitSum : base+2*(x.s*x.p)+x.n+q.outerBits+Nat.size x.p+volume+volume = a.free := rfl
  have hStridePos : 1 ≤ stride := Nat.one_le_pow _ _ (by decide)
  have hVol : x.n*x.p ≤ volume := Nat.le_mul_of_pos_right _ hStridePos
  have hStrideW : stride ≤ volume := by
    simpa only [volume,Nat.one_mul] using Nat.mul_le_mul_right stride (Nat.mul_pos hn hp)
  have hpVol : x.p ≤ volume := (Nat.le_mul_of_pos_left _ hn).trans hVol
  have hNVol : x.n ≤ volume := (Nat.le_mul_of_pos_right _ hp).trans hVol
  have hSVol : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have hSideVol : q.side ≤ volume := (oracleUnitSide_bounds hp).2.1.trans hpVol
  have hExpVol : Nat.clog 4 x.p ≤ volume :=
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 4)).2 (Nat.lt_pow_self (by decide : 1 < 4)).le).trans hpVol
  have hCount : walshNativeBlockCount x.n x.s ≤ x.n := by
    apply Nat.le_of_lt_succ
    change (x.n+x.s-1)/x.s < x.n+1
    apply (Nat.div_lt_iff_lt_mul hs).2
    have h := Nat.le_mul_of_pos_right x.n hs
    rw [Nat.succ_mul]
    omega
  have hBlockVol := hCount.trans hNVol
  have hw (i : ℕ) (hi : i ≤ a.free) : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hi.trans hFr)).trans hSpace
  have hArgs : ∀ i ∈ [x.n,x.s,x.p,packing,base], (i : ℤ) ≤ lim.word := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact hw _ (by omega)
    · exact hw _ (by omega)
    · exact hw _ (by omega)
    · omega
    · exact hw _ (by omega)
  have hBitsWord : (2 : ℤ)^Nat.size x.p ≤ lim.word := by
    have hPos : 0 ≤ (2 : ℤ)^Nat.size x.p := by positivity
    omega
  refine oracleLightCoefficientStage_meets _ (by omega) hSpace (by omega) (by omega)
    hBits hStride hStridePos hn hp hBitsWord hFr hArgs ?_
  intro ret m hSeg hKeep
  have hAfter (i : ℕ) (hi : 102 ≤ i) : m i = μ i :=
    hKeep _ (by unfold Outside; omega)
  have hBC' (i : ℕ) (hi : i < x.n*x.n) : m (cacheL+i) = source (x.bc+i) % (x.p : ℤ) :=
    (hAfter _ (by omega)).trans (hBC i hi)
  have hAC' (i : ℕ) (hi : i < x.n*x.n) : m (cacheR+i) = (-source (x.ac+i)) % (x.p : ℤ) :=
    (hAfter _ (by omega)).trans (hAC i hi)
  have hTables := oracleLightCoefficientTables_meets (d := d+1) (suffix := suffix)
    hp hOdd hpOne hn hs (by omega) hBeforeL hBeforeR hBC' hAC' hInvWord hHalfPre hModPre
  have hFits : ∀ i ∈ [x.n,x.s,x.p,cacheL,cacheR,a.descriptor,a.support,a.powers,a.inverse,
      a.left,a.right,a.free,Nat.size x.p,Nat.clog 4 x.p,q.side,q.outerBits,stride,
      walshNativeBlockCount x.n x.s], (i : ℤ) ≤ lim.word := by
    intro i hi
    apply hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only [a,oracleLightCoefficientArena] at *
    all_goals omega
  have hCall := oracleLightCoefficientCall_ends (extra := [(base : ℤ),ret]) x hp a
    (by omega) hSpace (by omega) hPacking hSeg
    ((hAfter _ hPackingBase).trans hExp) ((hAfter _ (by omega)).trans hSide)
    ((hAfter _ (by omega)).trans hBits) ((hAfter _ (by omega)).trans hStride)
    ((hAfter _ (by omega)).trans hBlocks) hFits hTables
  refine hCall.mono (by omega) ?_
  intro σ h
  have hBelow (i : ℕ) (hi : i < base) : σ.mem i = m i := by
    apply h.2.2
    all_goals try unfold Outside
    all_goals dsimp only [a,oracleLightCoefficientArena]
    all_goals omega
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i hi
    exact (hBelow (94+i) (by
      have := hBeforeL
      have : i < 8 := by simpa [oracleLightCoefficientArenaWords] using hi
      omega)).trans (hSeg i hi)
  · intro i hi hout
    exact (hBelow i hi).trans (hKeep i hout)

end APSPResearch

end

/-! ### merged from `OracleLightCoefficientEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

def oracleLightCoefficientEntry : Stmt :=
  (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6) ;;
  .call 40 [M (k 83), M (k 85), M (k 86), M (k 93), M (k 93) +' k 10,
    (M (k 93) +' k 10) +' M (k 87), ((M (k 93) +' k 10) +' M (k 87)) +' M (k 87)] 0

def oracleLightCoefficientEntryTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  oracleLightCacheEntryTime x + oracleLightCoefficientArenaTime x.p +
    walshNativeFixedTrialEncoderFuel x hp + 250

def OracleLightCoefficientEntryResult (x : OracleInst) [NeZero x.p] (hs : 0 < x.s)
    (hp : 0 < x.p) (μ : ℕ → ℤ) (out : State) : Prop :=
  let dst := 128+3*(x.n*x.n)+x.len
  let cacheL := dst+10
  let cacheR := cacheL+x.n*x.n
  let base := dst+10+2*(x.n*x.n)
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  let stride := 2^bits
  let a := oracleLightCoefficientArena base x.n x.s x.p bits stride
  (∀ i < x.n*x.p*stride, out.mem (a.left+i) = oracleWalshUnitFlatTable hs hp μ false i) ∧
  (∀ i < x.n*x.p*stride, out.mem (a.right+i) = oracleWalshUnitFlatTable hs hp μ true i) ∧
  Seg out.mem 94 (oracleLightCoefficientArenaWords a x.p) ∧
  (∀ i < dst, Outside 94 8 i → out.mem i = μ i) ∧
  (∃ packed, OracleLightPackingResult x hp μ dst packed ∧
    ∀ j < 10, out.mem (dst+j) = packed.mem (dst+j)) ∧
  (∀ i < x.n*x.n, out.mem (cacheL+i) = μ (x.bc+i) % (x.p : ℤ)) ∧
  (∀ i < x.n*x.n, out.mem (cacheR+i) = (-μ (x.ac+i)) % (x.p : ℤ))

/-- The same native program packs the input, builds the signed caches, and
uses those caches to produce the two coefficient tables. -/
theorem oracleLightCoefficientEntry_ends {w : ℕ} {x : OracleInst} [NeZero x.p]
    {mem : ℤ → BitVec w} {lim : Limits} {d : ℕ} {suffix : Program}
    (hp : 0 < x.p) (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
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
    Ends lim (oracleLightCoefficientProcedures ++ suffix) d oracleLightCoefficientEntry
      ⟨frame [0,x.n,x.p],μ⟩ (oracleLightCoefficientEntryTime x hp)
      (OracleLightCoefficientEntryResult x hs hp μ) := by
  intro μ
  let N := x.n*x.n
  let dst := 128+3*N+x.len
  let left := dst+10
  let right := left+N
  let base := 128+3*N+x.len+10+2*N
  have hBase : right+N = base := by dsimp [base,right,left,dst]; omega
  have hPrefix := oracleLightCacheEntry_ends (lim := lim) (d := d)
    (suffix := oracleLightCoefficientProcedures.drop oracleLightCacheProcedures.length ++ suffix)
    hp hw hInput hData hSigned (by omega) hs hSN hPN hWord hCache
  have hCode : oracleLightCacheProcedures ++
      (oracleLightCoefficientProcedures.drop oracleLightCacheProcedures.length ++ suffix) =
      oracleLightCoefficientProcedures ++ suffix := by
    rw [← List.append_assoc]
    rfl
  rw [hCode] at hPrefix
  unfold oracleLightCoefficientEntry
  refine Ends.next (oracleLightCacheEntryTime x) (hPrefix.mono le_rfl ?_)
    (by unfold oracleLightCoefficientEntryTime; omega)
  intro cached hCached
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
  have hFr : base ≤ lim.space := by have := hCache.free; dsimp [base,N]; omega
  have hStage := oracleLightCoefficientStage_encode (d := d+1) (suffix := suffix)
    hp hOdd hpOne (hs.trans_le hSN) hs (by omega)
    (by dsimp [dst]; omega : 102 ≤ dst) (by dsimp [left,dst]; omega : 102 ≤ left)
    (by dsimp [right,left,dst]; omega : 102 ≤ right)
    (by dsimp [base,dst] at *; omega : dst+10 ≤ lim.space)
    (by dsimp [left,dst,base,N]; omega : left+x.n*x.n ≤ base)
    hBase.le hBC hAC
    ((hCacheLower dst (by dsimp [left]; omega)).trans hPack.2.1)
    ((hCacheLower (dst+2) (by dsimp [left]; omega)).trans hPack.2.2.1)
    ((hCacheLower (dst+3) (by dsimp [left]; omega)).trans hPack.2.2.2.1)
    ((hCacheLower (dst+4) (by dsimp [left]; omega)).trans hPack.2.2.2.2.1)
    ((hCacheLower (dst+9) (by dsimp [left]; omega)).trans hPack.2.2.2.2.2.2.1)
    hInvWord hPre.1 hPre.2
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
  have h93 := (hHeader 93 (by dsimp [dst]; omega)).trans hAddr.2.2.2.2
  have hbW : (base : ℤ) ≤ lim.word := by have := hCache.space; omega
  have hnW : (x.n : ℤ) ≤ lim.word := by
    have := Nat.le_mul_of_pos_right x.n (hs.trans_le hSN)
    omega
  have h128 : 128 ≤ lim.space := by simp only [base,N] at *; omega
  have hdstW : (dst : ℤ) ≤ lim.word := by dsimp [dst,base] at *; omega
  have hlW : (left : ℤ) ≤ lim.word := by dsimp [left,dst,base] at *; omega
  have hrW : (right : ℤ) ≤ lim.word := by omega
  have hNW : (N : ℤ) ≤ lim.word := by dsimp [N]; omega
  have h93' : cached.mem 93 = (dst : ℤ) := h93
  have hLeft : (dst : ℤ)+10 = (left : ℤ) := by simp [left]
  have hRight : (left : ℤ)+(N : ℤ) = (right : ℤ) := by simp [right]
  have hEnd : (right : ℤ)+(N : ℤ) = (base : ℤ) := by exact_mod_cast hBase
  refine Ends.callLast hStage ?_ ?_ (by omega) ?_
  · intro ret out h
    have hBelow (i : ℕ) (hi : i < base) (haddr : 102 ≤ i) : out i = cached.mem i :=
      h.2.2.2 i hi (by unfold Outside; omega)
    refine ⟨h.1,h.2.1,h.2.2.1,?_,⟨packed,hPack,?_⟩,?_,?_⟩
    · intro i hi hout
      exact (h.2.2.2 i (by dsimp [base,dst,N] at *; omega) hout).trans (hHeader i hi)
    · intro j hj
      exact (hBelow _ (by simp only [dst,base] at *; omega) (by simp only [dst] at *; omega)).trans
        (hCacheLower _ (by simp only [left] at *; omega))
    · intro i hi
      exact (hBelow _ (by simp only [left,dst,base,N] at *; omega)
        (by simp only [left,dst] at *; omega)).trans (hBC i hi)
    · intro i hi
      exact (hBelow _ (by omega) (by simp only [right,left,dst] at *; omega)).trans (hAC i hi)
  · light_side [h83,h85,h86,h87,h93',hLeft,hRight,hEnd]
  · unfold oracleLightCoefficientEntryTime
    light_time

/-- Append the existing coefficient lookup at the first free procedure slot.
Its input descriptor uses the same vertex, residue and frequency order as the tables. -/
def oracleLightCoefficientLookupProcedures : Program :=
  oracleLightCoefficientProcedures ++ [walshNativeLookupBody]

theorem OracleLightCoefficientEntryResult.lookup_meets
    {x : OracleInst} [NeZero x.p] {hs : 0 < x.s} {hp : 0 < x.p}
    {μ : ℕ → ℤ} {out : State} {lim : Limits} {d index : ℕ} {suffix : Program}
    (hReady : OracleLightCoefficientEntryResult x hs hp μ out)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) :
    let layout := oracleUnitPackedLayout x index hp
    let width : ℕ := 2^layout.outerBits
    let a := oracleLightCoefficientArena (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n))
      x.n x.s x.p layout.outerBits width
    a.free ≤ lim.space → 0 < x.n →
    let base := if right then a.right else a.left
    let vertex := (layout.middleDecode h).elim x.n (fun t => t.1.val)
    let residue := (layout.middleDecode h).elim 0 (fun t => t.2.val)
    Meets lim (oracleLightCoefficientLookupProcedures ++ suffix) 41 d
      [base,x.n,x.p,width,vertex,residue,(walshWordIndex layout.outerBits f).val]
      out.mem walshNativeLookupTime (fun ret mem =>
        ret = ∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a) ∧
        mem = out.mem) := by
  intro layout width a hFree hn base vertex residue
  have hWidth : 0 < width := by dsimp [width]; positivity
  have hVol : x.n*x.p*width ≤ a.free := by
    dsimp only [a,oracleLightCoefficientArena]
    omega
  have hw (j : ℕ) (hj : j ≤ x.n*x.p*width) : (j : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hj.trans (hVol.trans hFree))).trans hSpace
  have hWords : (x.n : ℤ) ≤ lim.word ∧ (x.p : ℤ) ≤ lim.word ∧ (width : ℤ) ≤ lim.word :=
    ⟨hw _ ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_right _ hWidth)),
      hw _ ((Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_right _ hWidth)),
      hw _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hp))⟩
  have he : (oracleLightCoefficientLookupProcedures ++ suffix)[41]? =
      some walshNativeLookupBody := rfl
  have hRegion : base+x.n*x.p*width ≤ lim.space := by
    apply le_trans _ hFree
    cases right
    · change a.left+x.n*x.p*width ≤ a.free
      simp only [a,oracleLightCoefficientArena]
      omega
    · exact le_rfl
  have hTable : ∀ i < x.n*x.p*width,
      out.mem (base+i) = oracleWalshUnitFlatTable hs hp μ right i := by
    cases right
    · exact hReady.1
    · exact hReady.2.1
  exact walshUnitLookup_fromFlatTable_meets hs hp μ right h f he hSpace hRegion hWords hTable

/-- Start a lookup from a decoded vertex, residue, and frequency. The
coefficient table pointer and stride come from the live trial records. -/
def oracleLightCoefficientLookupStmt (right : Bool) : Stmt :=
  .call 41 [M (k (if right then 99 else 98)), M (k 83), M (k 86),
    M (M (k 93) +' k 4), v 0, v 1, v 2] 0

theorem OracleLightCoefficientEntryResult.lookup_ends
    {x : OracleInst} [NeZero x.p] {hs : 0 < x.s} {hp : 0 < x.p}
    {μ : ℕ → ℤ} {out : State} {lim : Limits} {d index : ℕ} {suffix : Program}
    (hReady : OracleLightCoefficientEntryResult x hs hp μ out)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDepth : d+1 < lim.depth)
    (h83 : μ 83 = (x.n : ℤ)) (h86 : μ 86 = (x.p : ℤ))
    (h93 : μ 93 = ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ))
    (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) :
    let layout := oracleUnitPackedLayout x index hp
    let width : ℕ := 2^layout.outerBits
    let a := oracleLightCoefficientArena (128+3*(x.n*x.n)+x.len+10+2*(x.n*x.n))
      x.n x.s x.p layout.outerBits width
    a.free ≤ lim.space → 0 < x.n →
    let vertex := (layout.middleDecode h).elim x.n (fun t => t.1.val)
    let residue := (layout.middleDecode h).elim 0 (fun t => t.2.val)
    Ends lim (oracleLightCoefficientLookupProcedures ++ suffix) d
      (oracleLightCoefficientLookupStmt right)
      ⟨frame [vertex,residue,(walshWordIndex layout.outerBits f).val],out.mem⟩
      (walshNativeLookupTime+30) (fun σ =>
        σ.loc 0 = ∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a) ∧
        σ.mem = out.mem) := by
  intro layout width a hFree hn vertex residue
  let dst := 128+3*(x.n*x.n)+x.len
  have hDst : dst+10 ≤ lim.space := by dsimp only [a,oracleLightCoefficientArena,dst] at hFree; omega
  have hLow (j : ℕ) (hj : j < 94) : out.mem j = μ j :=
    hReady.2.2.2.1 _ (by change j < dst; dsimp [dst]; omega) (by unfold Outside; omega)
  have h83' := (hLow 83 (by decide)).trans h83
  have h86' := (hLow 86 (by decide)).trans h86
  have h93' : out.mem 93 = (dst : ℤ) := (hLow 93 (by decide)).trans h93
  obtain ⟨packed,hPack,hKeep⟩ := hReady.2.2.2.2.1
  have hStride : out.mem (dst+4) = (width : ℤ) :=
    (hKeep 4 (by decide)).trans hPack.2.2.2.2.1
  have hStride' : out.mem ((dst : ℤ)+4).toNat = (width : ℤ) := by
    have he : ((dst : ℤ)+4).toNat = dst+4 := by omega
    rwa [he]
  have h98 : out.mem 98 = (a.left : ℤ) :=
    hReady.2.2.1 4 (by change 4 < 8; decide)
  have h99 : out.mem 99 = (a.right : ℤ) :=
    hReady.2.2.1 5 (by change 5 < 8; decide)
  have hRun : Meets lim (oracleLightCoefficientLookupProcedures ++ suffix) 41 (d+1)
      [(if right then a.right else a.left : ℕ),x.n,x.p,width,vertex,residue,
        (walshWordIndex layout.outerBits f).val]
      out.mem walshNativeLookupTime (fun ret mem =>
        ret = ∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a) ∧
        mem = out.mem) :=
    hReady.lookup_meets hSpace right h f hFree hn
  have hLeft : a.left ≤ lim.space := by
    dsimp only [a,oracleLightCoefficientArena] at hFree ⊢
    omega
  have hRight : a.right ≤ lim.space := by
    dsimp only [a,oracleLightCoefficientArena] at hFree ⊢
    omega
  have hWidth : width ≤ lim.space := by
    apply le_trans _ hFree
    have hw := Nat.le_mul_of_pos_left width (Nat.mul_pos hn hp)
    dsimp only [a,oracleLightCoefficientArena]
    omega
  have hN : x.n ≤ lim.space := by
    dsimp only [a,oracleLightCoefficientArena] at hFree
    omega
  have hP : x.p ≤ lim.space := by
    have hw := Nat.le_mul_of_pos_left x.p hn
    have hv := Nat.le_mul_of_pos_right (x.n*x.p) (show 0 < width by dsimp [width]; positivity)
    dsimp only [a,oracleLightCoefficientArena] at hFree
    omega
  have hv : vertex ≤ x.n := by
    dsimp only [vertex]
    cases layout.middleDecode h with
    | none => exact le_rfl
    | some t => exact (Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1).le
  have hr : residue < x.p := by
    dsimp only [residue]
    cases layout.middleDecode h with
    | none => exact hp
    | some t => exact ZMod.val_lt t.2
  have hf : (walshWordIndex layout.outerBits f).val < width :=
    (walshWordIndex layout.outerBits f).isLt
  cases right <;> unfold oracleLightCoefficientLookupStmt
  all_goals
    refine Ends.callTo hRun (fun _ _ hPost => by simpa [setLocal] using hPost) ?_ (by omega) ?_
    · light_side [h83',h86',h93',hStride',h98,h99]
    · light_time

/-- Compile and run the coefficient table entry from the raw input ABI. -/
theorem oracleLightCoefficientEntry_raw {w : ℕ} {x : OracleInst} [NeZero x.p]
    {mem : ℤ → BitVec w} {lim : Limits} {d F Q : ℕ} {suffix : Program}
    (hp : 0 < x.p) (hw : 0 < w) (hInput : OracleLightRawInput x mem)
    (hData : OracleLightMatrixData x)
    (hSigned : ((128+3*(x.n*x.n)+x.len : ℕ) : ℤ) < (2 : ℤ)^(w-1))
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
    (hF : 3 ≤ F)
    (hMain : oracleLightCoefficientEntry.width ≤ F)
    (hRoom : Light.Compiler.mainFrame+F+(F+1)*(lim.depth-d) ≤ Q)
    (hNeg : InRange w (-1))
    (hBounded : (⟨frame [0,x.n,x.p],fun i : ℕ =>
      (effects oracleLightKernelBootstrap mem i).toInt⟩ : State).Bounded lim)
    (hFit : Light.Compiler.Fits w lim (oracleCompilerLayout (oracleLightCoefficientProcedures ++ suffix) F
      oracleLightCoefficientEntry).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout (oracleLightCoefficientProcedures ++ suffix) F
      oracleLightCoefficientEntry).disp)
    (hWidths : ∀ b ∈ oracleLightCoefficientProcedures ++ suffix, b.width ≤ F) :
    let P := oracleLightCoefficientProcedures ++ suffix
    let main := oracleLightCoefficientEntry
    let raw := oracleCompilerCode P F main
    let S := oracleCompilerSetting P F main lim Q hFit hOffsets hWidths
    ∃ (n : ℕ) (out : ℤ → BitVec w) (σ' : State),
      n ≤ oracleCompilerFuel P F main (oracleLightCoefficientEntryTime x hp) ∧
      Steps raw n ⟨0,mem⟩ ⟨raw.length,out⟩ ∧ Light.Compiler.Rel S.toSizes σ' Light.Compiler.mainFrame out ∧
      OracleLightCoefficientEntryResult x hs hp (fun i : ℕ => (effects oracleLightKernelBootstrap mem i).toInt) σ' := by
  intro P main raw S
  obtain ⟨σ',c,hExec,hTime,hResult⟩ := oracleLightCoefficientEntry_ends (suffix := suffix)
    hp hw hInput hData hSigned hDepth hs hSN hPN hWord hBCAddr hACAddr hOdd hpOne hCache hInvWord hPre
  obtain ⟨n,out,hn,hRun,hRel⟩ := oracleCompilerCode_run hFit hOffsets hWidths hF hMain
    hRoom hNeg hInput hBounded hExec
  have hLe : oracleCompilerFuel P F main c ≤ oracleCompilerFuel P F main (oracleLightCoefficientEntryTime x hp) := by
    unfold oracleCompilerFuel
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hTime) _) _
  exact ⟨n,out,σ',hn.trans hLe,hRun,hRel,hResult⟩

/-- A fixed compilation of the standalone prefix. -/
def oracleLightCoefficientRaw :=
  oracleCompilerCode oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry

theorem oracleLightCoefficientFrameWidths :
    oracleLightCoefficientEntry.width ≤ 19 ∧
    ∀ b ∈ oracleLightCoefficientProcedures, b.width ≤ 19 := by
  refine ⟨by decide, ?_⟩
  have h : (oracleLightCoefficientProcedures.all fun b => decide (b.width ≤ 19)) = true := by
    decide
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

theorem oracleLightCoefficientDispatcherRoom :
    2*(19+1) ≤ (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp := by decide

/-- The overhead outside the two encoders is covered by a fixed subcubic charge. -/
theorem oracleLightCoefficientEntryTime_le (degree : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OracleInst) (hp : 0 < x.p), 1 ≤ x.n →
      0 < x.s → x.s ≤ x.n → x.p ≤ x.n → x.U ≤ x.n^degree →
      (oracleLightCoefficientEntryTime x hp : ℝ) ≤
        (walshNativeFixedTrialEncoderFuel x hp : ℝ)+C*(x.n : ℝ)^(21/10 : ℝ) := by
  obtain ⟨C,hC,hCache⟩ := oracleLightCacheEntryTime_le degree
  refine ⟨C+384,by positivity,?_⟩
  intro x hp hn hs hsn hpn hu
  have hSize : Nat.size x.p ≤ x.n :=
    Nat.size_le.mpr ((Nat.lt_pow_self (by decide : 1 < 2)).trans_le
      (Nat.pow_le_pow_right (by decide) hpn))
  have hExtra : oracleLightCoefficientArenaTime x.p+250 ≤ 384*x.n := by
    unfold oracleLightCoefficientArenaTime blockBitsTime
    omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hPow : (x.n : ℝ) ≤ (x.n : ℝ)^(21/10 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR
      (show (1 : ℝ) ≤ 21/10 by norm_num)
  have hExtraR : ((oracleLightCoefficientArenaTime x.p+250 : ℕ) : ℝ) ≤
      384*(x.n : ℝ)^(21/10 : ℝ) :=
    (by exact_mod_cast hExtra : ((oracleLightCoefficientArenaTime x.p+250 : ℕ) : ℝ) ≤
      384*(x.n : ℝ)).trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
  have h := hCache x hn hs hsn hp hpn hu
  push_cast at hExtraR
  unfold oracleLightCoefficientEntryTime
  push_cast
  rw [add_mul]
  linarith only [h,hExtraR]

/-- Charge the linked prefix to the same phase term as the coefficient encoders. -/
theorem oracleLightCoefficientEntryTime_witness (cutoff gapBits degree : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s → x.s ≤ x.n → x.p ≤ x.n → x.U ≤ x.n^degree →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n)
          fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩ -
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightCoefficientEntryTime x hp : ℝ) ≤ K*(x.n : ℝ)^rate := by
  obtain ⟨K,N,hK,hEncoder⟩ := walshNativeFixedTrialEncoderFuel_witness cutoff gapBits hcutoff hgap
  obtain ⟨C,hC,hExtra⟩ := oracleLightCoefficientEntryTime_le degree
  refine ⟨K+C,N,by positivity,?_⟩
  intro x hp factors hn hN hs hsn hpn hu hprod hlen hpool phase rate
  have hEnc : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤ K*(x.n : ℝ)^rate :=
    hEncoder x hp factors hn hN hs hprod hlen hpool
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hr := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hRate : (21/10 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  calc
    _ ≤ (walshNativeFixedTrialEncoderFuel x hp : ℝ)+C*(x.n : ℝ)^(21/10 : ℝ) :=
      hExtra x hp hn hs hsn hpn hu
    _ ≤ K*(x.n : ℝ)^rate+C*(x.n : ℝ)^rate :=
      add_le_add hEnc (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) hC)
    _ = _ := by rw [add_mul]

end APSPResearch

end

/-! ### merged from `OracleLightCompilerInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- The heap reads of a native expression at the current state.
Locals are already initialized by the compiler's frame prologue. -/
def OracleNativeExpressionReads (σ : State) (ready : Set ℤ) : Expr → Prop
  | .const _ | .var _ => True
  | .op _ a b => OracleNativeExpressionReads σ ready a ∧ OracleNativeExpressionReads σ ready b
  | .load a => OracleNativeExpressionReads σ ready a ∧ a.val σ ∈ ready

theorem OracleNativeExpressionReads.mono {σ : State} {r s : Set ℤ} {e : Expr}
    (h : OracleNativeExpressionReads σ r e) (hrs : r ⊆ s) :
    OracleNativeExpressionReads σ s e := by
  induction e with
  | const | var => trivial
  | op o a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | load a ha => exact ⟨ha h.1,hrs h.2⟩

/-- Initialized cells guaranteed by the compiler at an expression boundary. -/
structure OracleCompilerFrameInitialized {W : ℕ} (Z : Sizes W) (q : ℕ) (r : Set ℤ) : Prop where
  one : cONE ∈ r
  fp : cFP ∈ r
  pool : ∀ n ≤ Z.disp, cPool n ∈ r
  loc : ∀ j < Z.F, cStack (q+j) ∈ r

theorem OracleCompilerFrameInitialized.mono {W : ℕ} {Z : Sizes W} {q : ℕ}
    {r s : Set ℤ} (h : OracleCompilerFrameInitialized Z q r) (hrs : r ⊆ s) :
    OracleCompilerFrameInitialized Z q s :=
  ⟨hrs h.one,hrs h.fp,fun n hn => hrs (h.pool n hn),fun j hj => hrs (h.loc j hj)⟩

private theorem oracleDigitsCode_initialized {W : ℕ} (c : ℤ) (L : List ℕ)
    (m : ℤ → BitVec W) (r : Set ℤ) (hOne : cONE ∈ r) :
    OracleWordStraightReads (digitsCode c L) m r ∧
      c ∈ oracleWordStraightInitialized (digitsCode c L) m r := by
  induction L with
  | nil =>
    exact ⟨⟨Or.inl rfl,trivial⟩,Set.mem_insert _ _⟩
  | cons digit L ih =>
    simp only [digitsCode,List.append_assoc]
    rw [oracleWordStraightReads_append,oracleWordStraightInitialized_append]
    have hOld := oracleWordStraightInitialized_mono (digitsCode c L) m r
    refine ⟨⟨ih.1,⟨⟨ih.2,ih.2⟩,?_⟩⟩,?_⟩
    · by_cases h : digit = 0
      · simp [h,OracleWordStraightReads]
      · simp only [if_neg h,OracleWordStraightReads,OracleWordReadsInitialized,
          oracleWordInitializedAfter]
        exact ⟨⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (hOld hOne)⟩,trivial⟩
    · exact oracleWordStraightInitialized_mono (if digit = 0 then [] else [.add c c cONE])
        _ _ (Set.mem_insert _ _)

private theorem oracleExpr_height_pos (e : Expr) : 0 < e.height := by
  induction e with
  | const | var => simp [Expr.height]
  | op _ a b ha _ => exact ha.trans_le (le_max_left ..)
  | load a ha => exact ha

/-- Expression compilation reads only the incoming frame, initialized heap
cells in the native expression, and temporaries written by the expression. -/
theorem oracleCompilerExpr_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (e : Expr) (k : ℕ) (hw : e.width ≤ Z.F) (hs : e.Safe Z.lim σ)
    (hk : k+e.height ≤ Z.F+2) (hRead : OracleNativeExpressionReads σ r e) :
    OracleWordStraightReads (compileExpr e k) m r ∧
      cT k ∈ oracleWordStraightInitialized (compileExpr e k) m r := by
  induction e generalizing k m r with
  | const n =>
    exact oracleDigitsCode_initialized _ _ _ _ hFrame.one
  | var x =>
    have hx : x < Z.F := (Expr.width_le_iff.mp hw).1
    have hN := Z.offsets_le
    have hQ := I.high
    have hv := effect_sub cADDR I.rel.fp (I.rel.pool (2*x) (by omega))
    rw [cStack_sub] at hv
    have ha : (effect (.sub cADDR cFP (cPool (2*x))) m cADDR).toInt = cStack (q+x) := by
      rw [hv,Function.update_self]
      exact toInt_wd (Z.inRange_stack (by omega))
    simp only [compileExpr,OracleWordStraightReads,OracleWordReadsInitialized,
      oracleWordStraightInitialized,oracleWordInitializedAfter]
    exact ⟨⟨Or.inr ⟨hFrame.fp,hFrame.pool _ (by omega)⟩,
      ⟨⟨Set.mem_insert _ _,ha ▸ Set.mem_insert_of_mem _ (hFrame.loc _ hx)⟩,trivial⟩⟩,
      Set.mem_insert _ _⟩
  | op o a b iha ihb =>
    obtain ⟨hvars,hheight⟩ := Expr.width_le_iff.mp hw
    obtain ⟨hva,hvb⟩ := Expr.vars_op_le_iff.mp hvars
    have ha : a.height ≤ (Expr.op o a b).height := le_max_left ..
    have hb : b.height+1 ≤ (Expr.op o a b).height := le_max_right ..
    have hwa : a.width ≤ Z.F := Expr.width_le_iff.mpr ⟨hva,ha.trans hheight⟩
    have hwb : b.width ≤ Z.F := Expr.width_le_iff.mpr ⟨hvb,by omega⟩
    have hk' : k ≤ Z.F+1 := by have := oracleExpr_height_pos a; omega
    obtain ⟨hra,hta⟩ := iha I hFrame k hwa hs.1 (by omega) hRead.1
    have hKeep := oracleWordStraightInitialized_mono (compileExpr a k) m r
    let m' := effects (compileExpr a k) m
    let r' := oracleWordStraightInitialized (compileExpr a k) m r
    have I' : Framed Z σ q m' :=
      I.same ((effects_compileExpr_of_width I a k hwa hs.1 hk').2.mono temps_subset_scratch)
    obtain ⟨hrb,htb⟩ := ihb I' (hFrame.mono hKeep) (k+1) hwb hs.2.1
      (by omega) (hRead.2.mono hKeep)
    have hta' := oracleWordStraightInitialized_mono (compileExpr b (k+1)) m' r' hta
    rw [compileExpr,oracleWordStraightReads_append,oracleWordStraightReads_append,
      oracleWordStraightInitialized_append,oracleWordStraightInitialized_append]
    cases o
    all_goals
      first
      | exact ⟨⟨⟨hra,hrb⟩,⟨⟨hta',htb⟩,trivial⟩⟩,Set.mem_insert _ _⟩
      | exact ⟨⟨⟨hra,hrb⟩,⟨Or.inr ⟨hta',htb⟩,trivial⟩⟩,Set.mem_insert _ _⟩
  | load a ih =>
    have hwa : a.width ≤ Z.F := hw
    have hk' : k ≤ Z.F+1 := by
      have := oracleExpr_height_pos a
      change k+a.height ≤ Z.F+2 at hk
      omega
    obtain ⟨hra,hta⟩ := ih I hFrame k hwa hs.1 hk hRead.1
    have hv := (effects_compileExpr_of_width I a k hwa hs.1 hk').1
    have hAddr : ((effects (compileExpr a k) m) (cT k)).toInt = a.val σ :=
      hv ▸ toInt_wd (Z.inRange_addr hs.2)
    have hReady := oracleWordStraightInitialized_mono (compileExpr a k) m r hRead.2
    rw [compileExpr,oracleWordStraightReads_append,oracleWordStraightInitialized_append]
    exact ⟨⟨hra,⟨⟨hta,hAddr ▸ hReady⟩,trivial⟩⟩,Set.mem_insert _ _⟩

private def oracleDirectDestination : Instr → Option ℤ
  | .one i | .add i _ _ | .sub i _ _ | .mul i _ _ | .load i _ => some i
  | _ => none

/-- A known direct destination remains initialized throughout the remaining code. -/
private theorem oracleStraight_directDestination {W : ℕ} {code : List Instr} {op : Instr}
    {a : ℤ} (hOp : op ∈ code) (hDest : oracleDirectDestination op = some a)
    (m : ℤ → BitVec W) (r : Set ℤ) :
    a ∈ oracleWordStraightInitialized code m r := by
  induction code generalizing m r with
  | nil => simp at hOp
  | cons i code ih =>
    rcases List.mem_cons.mp hOp with rfl | hTail
    · exact oracleWordStraightInitialized_mono code (effect op m)
        (oracleWordInitializedAfter m r op) (by
          cases op <;> simp_all [oracleDirectDestination,oracleWordInitializedAfter])
    · exact ih hTail (effect i m) (oracleWordInitializedAfter m r i)

/-- The real startup establishes the initialized-frame invariant independently
of the prior contents of compiler scratch space. -/
theorem oracleLightCompilerStart_frameInitialized {W : ℕ} (Z : Sizes W)
    (m : ℤ → BitVec W) (r : Set ℤ) :
    OracleCompilerFrameInitialized Z mainFrame
      (oracleWordStraightInitialized (oracleLightCompilerStart Z.F Z.disp) m r) := by
  have hWrite (op : Instr) (a : ℤ)
      (hOp : op ∈ oracleLightCompilerStart Z.F Z.disp)
      (hDest : oracleDirectDestination op = some a) :
      a ∈ oracleWordStraightInitialized (oracleLightCompilerStart Z.F Z.disp) m r :=
    oracleStraight_directDestination hOp hDest m r
  refine ⟨hWrite (.one cONE) _ ?_ rfl,hWrite (.sub cFP cZERO (cPool (2*mainFrame))) _ ?_ rfl,?_,?_⟩
  · simp [oracleLightCompilerStart,headStraight]
  · simp [oracleLightCompilerStart,startStraight,frameCode]
  · intro n hn
    cases n with
    | zero =>
      apply hWrite (.sub (cPool 0) cONE cONE) _ _ rfl
      simp [oracleLightCompilerStart,startStraight,poolCode]
    | succ n =>
      apply hWrite (.add (cPool (n+1)) (cPool n) cONE) _ _ rfl
      have hMem : Instr.add (cPool (n+1)) (cPool n) cONE ∈ poolCode Z.disp :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)
      simp [oracleLightCompilerStart,startStraight,hMem]
  · intro j hj
    apply hWrite (.sub (cStack (mainFrame+j)) cONE cONE) _ _ rfl
    have hMem : Instr.sub (cStack (mainFrame+j)) cONE cONE ∈ zeroCode Z.F :=
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
    simp [oracleLightCompilerStart,startStraight,frameCode,hMem]

/-- Evaluating the call arguments initializes every argument temporary.
The following frame construction reads precisely these temporaries. -/
theorem oracleCompilerArgs_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (args : List Expr) (k : ℕ)
    (hw : ∀ e ∈ args, e.width ≤ Z.F)
    (hs : ∀ e ∈ args, e.Safe Z.lim σ)
    (hRead : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hHeight : ∀ i (hi : i < args.length), k+i+(args[i]).height ≤ Z.F+2) :
    OracleWordStraightReads (argsCode args k) m r ∧
      ∀ i < args.length, cT (k+i) ∈ oracleWordStraightInitialized (argsCode args k) m r := by
  induction args generalizing k m r with
  | nil => exact ⟨trivial, by simp⟩
  | cons e es ih =>
    obtain ⟨hwe,hws⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hse,hss⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hre,hrs⟩ := List.forall_mem_cons.mp hRead
    have hh : k+e.height ≤ Z.F+2 := by
      have h := hHeight 0 (by simp)
      change k+0+e.height ≤ Z.F+2 at h
      omega
    have hk : k ≤ Z.F+1 := by have := oracleExpr_height_pos e; omega
    obtain ⟨hE,hT⟩ := oracleCompilerExpr_initialized I hFrame e k hwe hse hh hre
    have hKeep := oracleWordStraightInitialized_mono (compileExpr e k) m r
    have I' := I.same ((effects_compileExpr_of_width I e k hwe hse hk).2.mono temps_subset_scratch)
    have hTail : ∀ i (hi : i < es.length), k+1+i+(es[i]).height ≤ Z.F+2 := by
      intro i hi
      have h := hHeight (i+1) (by simp; omega)
      change k+(i+1)+(es[i]).height ≤ Z.F+2 at h
      omega
    obtain ⟨hEs,hTs⟩ := ih I' (hFrame.mono hKeep) (k+1) hws hss
      (fun a ha => (hrs a ha).mono hKeep) hTail
    rw [argsCode,oracleWordStraightReads_append,oracleWordStraightInitialized_append]
    refine ⟨⟨hE,hEs⟩,?_⟩
    intro i hi
    cases i with
    | zero =>
      exact oracleWordStraightInitialized_mono (argsCode es (k+1)) _ _ hT
    | succ i =>
      rw [show k+(i+1) = k+1+i by omega]
      exact hTs i (by simpa using hi)

/-- A compiled heap assignment initializes its exact native destination.
The former contents at that address are immaterial to the trace. -/
theorem oracleCompilerStore_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (a e : Expr) (hwa : a.width ≤ Z.F) (hwe : e.width ≤ Z.F)
    (hsa : a.Safe Z.lim σ) (hse : e.Safe Z.lim σ) (ha : Z.lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e) :
    let code := compileExpr a 0 ++ compileExpr e 1 ++ [.store (cT 0) (cT 1)]
    OracleWordStraightReads code m r ∧
      oracleWordStraightInitialized code m r =
        insert (a.val σ) (oracleWordStraightInitialized (compileExpr a 0 ++ compileExpr e 1) m r) := by
  intro code
  have hha := (Expr.width_le_iff.mp hwa).2
  have hhe := (Expr.width_le_iff.mp hwe).2
  obtain ⟨hA,hAT⟩ := oracleCompilerExpr_initialized I hFrame a 0 hwa hsa (by omega) hra
  have hAgr := effects_compileExpr_of_width I a 0 hwa hsa (by omega)
  have hKeep := oracleWordStraightInitialized_mono (compileExpr a 0) m r
  let m' := effects (compileExpr a 0) m
  let r' := oracleWordStraightInitialized (compileExpr a 0) m r
  have I' : Framed Z σ q m' := I.same (hAgr.2.mono temps_subset_scratch)
  obtain ⟨hE,hET⟩ := oracleCompilerExpr_initialized I' (hFrame.mono hKeep) e 1 hwe hse
    (by omega) (hre.mono hKeep)
  have hEAgr := (effects_compileExpr_of_width I' e 1 hwe hse (by omega)).2
  have hAddr : ((effects (compileExpr e 1) m') (cT 0)).toInt = a.val σ :=
    (hEAgr.read (by cells) hAgr.1) ▸ toInt_wd (Z.inRange_addr ha)
  have hAT' := oracleWordStraightInitialized_mono (compileExpr e 1) m' r' hAT
  simp only [code,oracleWordStraightReads_append,oracleWordStraightInitialized_append,effects_append]
  exact ⟨⟨⟨hA,hE⟩,⟨⟨hAT',hET⟩,trivial⟩⟩,by
    change insert ((effects (compileExpr e 1) m' (cT 0)).toInt) _ = insert (a.val σ) _
    rw [hAddr]⟩

/-- The first packing call reads the two live header cells and local
arguments left by startup, with no scratch-memory read. -/
theorem oracleLightPackingArguments_initialization
    {W : ℕ} {raw : List Instr} {pc : ℕ} {x : Light.Filter2.OracleInst}
    {mem : ℤ → BitVec W}
    (Z : Sizes W) (hInput : OracleLightRawInput x mem)
    (hWidth : 4 ≤ Z.F) (hPool : 2*mainFrame ≤ Z.disp)
    (hStack : mainFrame+Z.F ≤ Z.Q)
    (hAddr : 93 < Z.lim.space) (hWord : (93 : ℤ) ≤ Z.lim.word)
    (hCode : CodeAt raw pc (argsCode [v 1,M (k 85),v 2,M (k 93)] 0)) :
    let bootMem := effects oracleLightKernelBootstrap mem
    let bootReady := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let mainMem := effects (oracleLightCompilerStart Z.F Z.disp) bootMem
    let ready := oracleWordStraightInitialized (oracleLightCompilerStart Z.F Z.disp) bootMem bootReady
    let args := argsCode [v 1,M (k 85),v 2,M (k 93)] 0
    OracleWordInitializationTrace raw args.length ⟨pc,mainMem⟩ ready
      (oracleWordStraightInitialized args mainMem ready) := by
  intro bootMem bootReady mainMem ready args
  let σ : State := ⟨frame [0,x.n,x.p],fun i : ℕ => (bootMem i).toInt⟩
  have I : Framed Z σ mainFrame mainMem :=
    ⟨oracleLightCompilerStart_rel Z (by omega) hPool hInput,by decide,hStack⟩
  have hInit : OracleCompilerFrameInitialized Z mainFrame ready :=
    oracleLightCompilerStart_frameInitialized Z bootMem bootReady
  have h85 : (85 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨2,by change 2 < 6; decide,by norm_num⟩))
  have h93 : (93 : ℤ) ∈ bootReady :=
    oracleStraight_directDestination (op := .add 93 92 88)
      (by simp [oracleLightKernelBootstrap]) rfl mem (oracleLightInputCells x)
  have hKeep := oracleWordStraightInitialized_mono (oracleLightCompilerStart Z.F Z.disp) bootMem bootReady
  have h85' : (85 : ℤ) ∈ ready := hKeep (oracleWordStraightInitialized_mono oracleLightKernelBootstrap mem _ h85)
  have h93' : (93 : ℤ) ∈ ready := hKeep h93
  apply oracleWordStraight_initialization hCode (straight_argsCode _ _)
  apply (oracleCompilerArgs_initialized I hInit [v 1,M (k 85),v 2,M (k 93)] 0 ?_ ?_ ?_ ?_).1
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [Expr.width,Expr.vars,Expr.height] <;> omega
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [Expr.Safe,Expr.val,Limits.Addr] <;> omega
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [OracleNativeExpressionReads,Expr.val,h85',h93']
  · intro i hi
    change i < 4 at hi
    interval_cases i <;> simp [Expr.height] <;> omega

/-- The checked argument fragment is at the actual main entry of the fixed
coefficient program. -/
theorem oracleLightCoefficientRaw_packingArgsTrace
    {W : ℕ} {x : Light.Filter2.OracleInst} {mem : ℤ → BitVec W}
    {lim : Limits} {Q : ℕ} (hInput : OracleLightRawInput x mem)
    (hFit : Fits W lim (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp Q)
    (hStack : mainFrame+19 ≤ Q) (hAddr : 93 < lim.space) (hWord : (93 : ℤ) ≤ lim.word) :
    let S := oracleCompilerSetting oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
      lim Q hFit oracleLightCoefficientDispatcherRoom oracleLightCoefficientFrameWidths.2
    let bootMem := effects oracleLightKernelBootstrap mem
    let bootReady := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let mainMem := effects (oracleLightCompilerStart S.F S.disp) bootMem
    let ready := oracleWordStraightInitialized (oracleLightCompilerStart S.F S.disp) bootMem bootReady
    let args := argsCode [v 1,M (k 85),v 2,M (k 93)] 0
    OracleWordInitializationTrace oracleLightCoefficientRaw args.length ⟨16,mainMem⟩ ready
      (oracleWordStraightInitialized args mainMem ready) := by
  intro S bootMem bootReady mainMem ready args
  have hRoom : 2*mainFrame ≤ S.disp := by
    change 2*mainFrame ≤ (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp
    have := oracleLightCoefficientDispatcherRoom
    unfold mainFrame
    omega
  have hMain := (oracleCompilerCode_positions oracleLightCoefficientProcedures 19
    oracleLightCoefficientEntry).mainAt
  simp only [oracleLightCoefficientEntry,compileStmt,oracleLightPackingStmt,callCode] at hMain
  exact oracleLightPackingArguments_initialization S.toSizes hInput (by change 4 ≤ 19; decide) hRoom hStack
    hAddr hWord hMain.left.left.left.left.left

end APSPResearch

end

/-! ### merged from `OracleLightCompilerCallInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

private theorem oracleCompilerFrameInit_initialized
    {W : ℕ} (Z : Sizes W) (n q len : ℕ) (m : ℤ → BitVec W) (r : Set ℤ)
    (hNFP : m cNFP = wd W (cStack q))
    (hPool : ∀ i < len, m (cPool (2*i)) = wd W ((2*i : ℕ) : ℤ))
    (hQ : q+len ≤ Z.Q)
    (hNFPReady : cNFP ∈ r)
    (hPoolReady : ∀ i < len, cPool (2*i) ∈ r)
    (hArgReady : ∀ i < n, cT i ∈ r) (hZero : cZERO ∈ r) :
    let code := frameInit len n
    OracleWordStraightReads code m r ∧
    (∀ i < len, cStack (q+i) ∈ oracleWordStraightInitialized code m r) ∧
    AgreeOutside (insert cADDR (Stack q Z.Q)) m (effects code m) := by
  induction len with
  | zero =>
    exact ⟨trivial,fun i hi => (Nat.not_lt_zero i hi).elim,AgreeOutside.refl _ _⟩
  | succ len ih =>
    have hc : frameInit (len+1) n = frameInit len n ++
        [.sub cADDR cNFP (cPool (2*len)),
          .store cADDR (if len < n then cT len else cZERO)] := by
      simp [frameInit,List.range_succ,List.flatMap_append]
    obtain ⟨hRead,hCells,A⟩ := ih (fun i hi => hPool i (by omega)) (by omega)
      (fun i hi => hPoolReady i (by omega))
    let code := frameInit len n
    let m' := effects code m
    let r' := oracleWordStraightInitialized code m r
    have hKeep := oracleWordStraightInitialized_mono code m r
    have hQ' : q+len < Z.Q := by omega
    have hSub := effect_sub cADDR (A.read (by cells) hNFP)
      (A.read (by cells) (hPool len (by omega)))
    rw [cStack_sub] at hSub
    have hAddr : (effect (.sub cADDR cNFP (cPool (2*len))) m' cADDR).toInt =
        cStack (q+len) := by
      rw [hSub,Function.update_self]
      exact toInt_wd (Z.inRange_stack hQ'.le)
    have hArg : (if len < n then cT len else cZERO) ∈ r := by
      split_ifs with h
      · exact hArgReady len h
      · exact hZero
    simp only [hc,oracleWordStraightReads_append,oracleWordStraightInitialized_append,effects_append]
    refine ⟨⟨hRead,⟨Or.inr ⟨hKeep hNFPReady,hKeep (hPoolReady len (by omega))⟩,
      ⟨⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (hKeep hArg)⟩,trivial⟩⟩⟩,?_,?_⟩
    · intro i hi
      change cStack (q+i) ∈ insert
        (effect (.sub cADDR cNFP (cPool (2*len))) m' cADDR).toInt (insert cADDR r')
      rw [hAddr]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hCells i hlt))
    · simp only [effects_cons,effects_nil]
      rw [hSub,effect_store _ (Function.update_self _ _ _) (Z.inRange_stack hQ'.le)]
      exact (A.update (by cells) _).update (by cells) _

/-- The compiler's real call prologue fills every callee local and writes its
return address. Its only reads are the caller frame, pool, and evaluated arguments. -/
theorem oracleCompilerNewFrame_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hZero : cZERO ∈ r) {n ret : ℕ} (hRet : ret ≤ Z.disp)
    (hQ : q+Z.F+1+Z.F ≤ Z.Q) (hArg : ∀ i < n, cT i ∈ r) :
    let code := newFrame Z.F n ret
    let ready := oracleWordStraightInitialized code m r
    OracleWordStraightReads code m r ∧
    OracleCompilerFrameInitialized Z (q+Z.F+1) ready ∧
    cStack (q+Z.F) ∈ ready := by
  let q' := q+Z.F+1
  let head : Instr := .sub cNFP cFP (cPool (2*(Z.F+1)))
  let m₁ := effect head m
  let r₁ := insert cNFP r
  have hOffset := Z.offsets_le
  have hHead : m₁ = Function.update m cNFP (wd W (cStack q')) := by
    dsimp [m₁,head,q']
    rw [effect_sub _ I.rel.fp (I.rel.pool _ hOffset),cStack_sub,Nat.add_assoc]
  have hNFP : m₁ cNFP = wd W (cStack q') := by rw [hHead,Function.update_self]
  have hPool (i : ℕ) (hi : i < Z.F) : m₁ (cPool (2*i)) = wd W ((2*i : ℕ) : ℤ) := by
    rw [hHead,Function.update_of_ne (by cells)]
    exact I.rel.pool _ (by omega)
  obtain ⟨hInit,hCells,A⟩ := oracleCompilerFrameInit_initialized Z n q' Z.F m₁ r₁ hNFP hPool
    hQ (Set.mem_insert _ _) (fun i hi => Set.mem_insert_of_mem _ (hFrame.pool _ (by omega)))
    (fun i hi => Set.mem_insert_of_mem _ (hArg i hi)) (Set.mem_insert_of_mem _ hZero)
  let m₂ := effects (frameInit Z.F n) m₁
  let r₂ := oracleWordStraightInitialized (frameInit Z.F n) m₁ r₁
  have hKeep := oracleWordStraightInitialized_mono (frameInit Z.F n) m₁ r₁
  have hNFP₂ := A.read (by cells) hNFP
  have hPool₂ : m₂ (cPool 2) = wd W 2 := by
    have hEq : m₂ (cPool 2) = m₁ (cPool 2) := A.cell (by cells)
    rw [hEq,hHead,Function.update_of_ne (by cells)]
    exact I.rel.pool 2 (by omega)
  have hAdd := effect_add cADDR hNFP₂ hPool₂
  change effect (.add cADDR cNFP (cPool 2)) m₂ =
    Function.update m₂ cADDR (wd W (cStack (q+Z.F+1)+2)) at hAdd
  have hReturnAddr : cStack (q+Z.F+1)+(2 : ℤ) = cStack (q+Z.F) :=
    cStack_succ_add (q+Z.F)
  rw [hReturnAddr] at hAdd
  have hAddr : (effect (.add cADDR cNFP (cPool 2)) m₂ cADDR).toInt =
      cStack (q+Z.F) := by
    rw [hAdd,Function.update_self]
    exact toInt_wd (Z.inRange_stack (by omega))
  have hKeep' : r ⊆ r₂ := (Set.subset_insert ..).trans hKeep
  have hNFP' : cNFP ∈ r₂ := hKeep (Set.mem_insert _ _)
  simp only [newFrame,List.append_assoc,oracleWordStraightReads_append,
    oracleWordStraightInitialized_append,OracleWordStraightReads,OracleWordReadsInitialized,
    oracleWordInitializedAfter,effects_cons,effects_nil,and_true]
  change (_ ∧ _ ∧ _) ∧ OracleCompilerFrameInitialized Z q'
    (insert cFP (insert (effect (.add cADDR cNFP (cPool 2)) m₂ cADDR).toInt (insert cADDR r₂))) ∧
    cStack (q+Z.F) ∈
      insert cFP (insert (effect (.add cADDR cNFP (cPool 2)) m₂ cADDR).toInt (insert cADDR r₂))
  rw [hAddr]
  have hFinal : r₂ ⊆ insert cFP (insert (cStack (q+Z.F)) (insert cADDR r₂)) :=
    fun _ hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hi))
  refine ⟨⟨Or.inr ⟨hFrame.fp,hFrame.pool _ hOffset⟩,hInit,?_,?_⟩,
    ⟨hFinal (hKeep' hFrame.one),Set.mem_insert _ _,
      fun i hi => hFinal (hKeep' (hFrame.pool i hi)),fun i hi => hFinal (hCells i hi)⟩,
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  · exact ⟨hNFP',hKeep' (hFrame.pool 2 (by omega))⟩
  · refine ⟨⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (hKeep' (hFrame.pool ret hRet))⟩,?_⟩
    exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hNFP'),
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hKeep' hZero))⟩

/-- The argument and frame fragments form one initialized call prefix.
The resulting initialized set is ready for the callee's first instruction. -/
theorem oracleCompilerCallPrefix_initialization
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {pc ret : ℕ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hZero : cZERO ∈ r) (args : List Expr)
    (hw : ∀ e ∈ args, e.width ≤ Z.F) (hs : ∀ e ∈ args, e.Safe Z.lim σ)
    (hRead : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hHeight : ∀ i (hi : i < args.length), i+(args[i]).height ≤ Z.F+2)
    (hCount : args.length ≤ Z.F) (hRet : ret ≤ Z.disp) (hQ : q+Z.F+1+Z.F ≤ Z.Q)
    (hCode : CodeAt raw pc (argsCode args 0 ++ newFrame Z.F args.length ret)) :
    let code := argsCode args 0 ++ newFrame Z.F args.length ret
    let ready := oracleWordStraightInitialized code m r
    OracleWordInitializationTrace raw code.length ⟨pc,m⟩ r ready ∧
    OracleCompilerFrameInitialized Z (q+Z.F+1) ready ∧
    cStack (q+Z.F) ∈ ready := by
  intro code ready
  obtain ⟨hArgs,hTemps⟩ := oracleCompilerArgs_initialized I hFrame args 0 hw hs hRead
    (by simpa using hHeight)
  have hKeep := oracleWordStraightInitialized_mono (argsCode args 0) m r
  have hEffects := effects_argsCode I args 0 hw hs (by omega)
  have I' := I.same (hEffects.2.mono temps_subset_scratch)
  obtain ⟨hInit,hCallee,hReturn⟩ := oracleCompilerNewFrame_initialized I' (hFrame.mono hKeep)
    (hKeep hZero) hRet hQ (fun i hi => by simpa using hTemps i hi)
  have hStraight : ∀ i ∈ code, Straight i :=
    List.forall_mem_append.mpr ⟨straight_argsCode _ _,straight_newFrame _ _ _⟩
  have hReads : OracleWordStraightReads code m r :=
    (oracleWordStraightReads_append _ _ _ _).mpr ⟨hArgs,hInit⟩
  refine ⟨oracleWordStraight_initialization hCode hStraight hReads,?_,?_⟩
  · simpa only [ready,code,oracleWordStraightInitialized_append] using hCallee
  · simpa only [ready,code,oracleWordStraightInitialized_append] using hReturn

/-- The return prologue reads the callee result and saved return address.
Both reads are justified by the initialized callee frame. -/
theorem oracleCompilerReturnPrefix_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ (q+1) m)
    (hFrame : OracleCompilerFrameInitialized Z (q+1) r)
    (hRet : cStack q ∈ r) (hF : 0 < Z.F) :
    let code := [.load cRET cFP,.add cADDR cFP (cPool 2),.load cRR cADDR,
      .add cFP cFP (cPool (2*(Z.F+1)))]
    OracleWordStraightReads code m r ∧
    cRET ∈ oracleWordStraightInitialized code m r ∧
    cRR ∈ oracleWordStraightInitialized code m r := by
  have hOffset := Z.offsets_le
  have hQ := I.high
  have hfp : (m cFP).toInt = cStack (q+1) := by
    rw [I.rel.fp]
    exact toInt_wd (Z.inRange_stack (by omega))
  let m₁ := effect (.load cRET cFP) m
  have hLoad := effect_load cRET I.rel.fp (Z.inRange_stack (by omega : q+1 ≤ Z.Q))
  have hfp₁ : m₁ cFP = wd W (cStack (q+1)) := by
    change effect (.load cRET cFP) m cFP = _
    rw [hLoad,Function.update_of_ne (by cells)]
    exact I.rel.fp
  have hp₂ : m₁ (cPool 2) = wd W 2 := by
    change effect (.load cRET cFP) m (cPool 2) = _
    rw [hLoad,Function.update_of_ne (by cells)]
    exact I.rel.pool 2 (by omega)
  have hAdd := effect_add cADDR hfp₁ hp₂
  have he : cStack (q+1)+(2 : ℤ) = cStack q := cStack_succ_add q
  rw [he] at hAdd
  have hAddr : (effect (.add cADDR cFP (cPool 2)) m₁ cADDR).toInt = cStack q := by
    rw [hAdd,Function.update_self]
    exact toInt_wd (Z.inRange_stack (by omega))
  dsimp only [OracleWordStraightReads,OracleWordReadsInitialized,oracleWordStraightInitialized,
    oracleWordInitializedAfter]
  change ((cFP ∈ r ∧ (m cFP).toInt ∈ r) ∧
    ((cFP ∈ insert cRET r ∧ cPool 2 ∈ insert cRET r) ∧
    ((cADDR ∈ insert cADDR (insert cRET r) ∧
      (effect (.add cADDR cFP (cPool 2)) m₁ cADDR).toInt ∈ insert cADDR (insert cRET r)) ∧ _))) ∧ _
  rw [hfp,hAddr]
  exact ⟨⟨⟨hFrame.fp,by simpa using hFrame.loc 0 hF⟩,
    ⟨⟨Set.mem_insert_of_mem _ hFrame.fp,Set.mem_insert_of_mem _ (hFrame.pool 2 (by omega))⟩,
    ⟨⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hRet)⟩,
    ⟨⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hFrame.fp)),
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hFrame.pool _ hOffset)))⟩,
      trivial⟩⟩⟩⟩,
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩

private theorem oracleCompilerJump_initialization
    {W : ℕ} {raw : List Instr} {pc dest : ℕ} {reg : ℤ} {m : ℤ → BitVec W} {r : Set ℤ}
    (hCode : CodeAt raw pc [.bltz reg dest]) (hReg : reg ∈ r) :
    OracleWordInitializationTrace raw 1 ⟨pc,m⟩ r r := by
  change OracleWordReadsInitialized m r (raw.getD pc .reject) ∧ _
  rw [hCode.head]
  exact ⟨hReg,fun _ _ => rfl⟩

/-- The complete compiled call, through its entry jump, leaves an
initialized callee frame and an initialized return slot. -/
theorem oracleCompilerCall_initialization
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {pc p ret : ℕ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hZero : cZERO ∈ r) (hNeg : cNEG ∈ r) (args : List Expr)
    (hw : ∀ e ∈ args, e.width ≤ Z.F) (hs : ∀ e ∈ args, e.Safe Z.lim σ)
    (hRead : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hHeight : ∀ i (hi : i < args.length), i+(args[i]).height ≤ Z.F+2)
    (hCount : args.length ≤ Z.F) (hRet : ret ≤ Z.disp) (hQ : q+Z.F+1+Z.F ≤ Z.Q)
    (hCode : CodeAt raw pc (callCode Z.toCodeLayout p args ret)) :
    let head := argsCode args 0 ++ newFrame Z.F args.length ret
    let ready := oracleWordStraightInitialized head m r
    OracleWordInitializationTrace raw (callCode Z.toCodeLayout p args ret).length ⟨pc,m⟩ r ready ∧
    OracleCompilerFrameInitialized Z (q+Z.F+1) ready ∧ cStack (q+Z.F) ∈ ready := by
  intro head ready
  have hSplit : callCode Z.toCodeLayout p args ret = head ++ [.bltz cNEG (Z.entry.getD p 0)] := rfl
  rw [hSplit] at hCode ⊢
  obtain ⟨hInit,hCallee,hReturn⟩ := oracleCompilerCallPrefix_initialization I hFrame hZero
    args hw hs hRead hHeight hCount hRet hQ hCode.left
  have hStraight : ∀ i ∈ head, Straight i :=
    List.forall_mem_append.mpr ⟨straight_argsCode _ _,straight_newFrame _ _ _⟩
  have hRun := steps_straight head pc m hCode.left hStraight
  have hJump := oracleCompilerJump_initialization (m := effects head m) hCode.right
    (oracleWordStraightInitialized_mono head m r hNeg)
  exact ⟨by simpa only [List.length_append,List.length_singleton] using hInit.trans hRun hJump,
    hCallee,hReturn⟩

/-- A callee with a live return slot can execute the compiler's complete
epilogue, including its jump to the dispatcher, without new heap reads. -/
theorem oracleCompilerEpilogue_initialization
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {pc : ℕ}
    (I : Framed Z σ (q+1) m)
    (hFrame : OracleCompilerFrameInitialized Z (q+1) r)
    (hRet : cStack q ∈ r) (hF : 0 < Z.F) (hNeg : cNEG ∈ r)
    (hCode : CodeAt raw pc (epilogue Z.toCodeLayout)) :
    let head := [.load cRET cFP,.add cADDR cFP (cPool 2),.load cRR cADDR,
      .add cFP cFP (cPool (2*(Z.F+1)))]
    let ready := oracleWordStraightInitialized head m r
    OracleWordInitializationTrace raw (epilogue Z.toCodeLayout).length ⟨pc,m⟩ r ready ∧
      cRET ∈ ready ∧ cRR ∈ ready := by
  intro head ready
  have hSplit : epilogue Z.toCodeLayout = head ++ [.bltz cNEG Z.disp] := rfl
  rw [hSplit] at hCode ⊢
  obtain ⟨hRead,hResult,hAddress⟩ := oracleCompilerReturnPrefix_initialized I hFrame hRet hF
  have hStraight : ∀ i ∈ head, Straight i := by simp [head,Straight]
  have hRun := steps_straight head pc m hCode.left hStraight
  have hInit := oracleWordStraight_initialization hCode.left hStraight hRead
  have hJump := oracleCompilerJump_initialization (m := effects head m) hCode.right
    (oracleWordStraightInitialized_mono head m r hNeg)
  exact ⟨by simpa only [List.length_append,List.length_singleton] using hInit.trans hRun hJump,
    hResult,hAddress⟩

/-- The compiler's result store writes the designated caller local.
This is also the store used by a native local assignment. -/
theorem oracleCompilerSaveLocal_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    {slot : ℕ} {src : ℤ} (hSlot : slot < Z.F) (hSrc : src ∈ r) :
    let code := [.sub cADDR cFP (cPool (2*slot)),.store cADDR src]
    OracleWordStraightReads code m r ∧
    oracleWordStraightInitialized code m r = insert cADDR r := by
  intro code
  have hDisp := Z.offsets_le
  have hQ := I.high
  have he := effect_sub cADDR I.rel.fp (I.rel.pool _ (by omega : 2*slot ≤ Z.disp))
  rw [cStack_sub] at he
  have hAddr : (effect (.sub cADDR cFP (cPool (2*slot))) m cADDR).toInt = cStack (q+slot) := by
    rw [he,Function.update_self]
    exact toInt_wd (Z.inRange_stack (by omega))
  refine ⟨⟨Or.inr ⟨hFrame.fp,hFrame.pool _ (by omega)⟩,
    ⟨⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ hSrc⟩,trivial⟩⟩,?_⟩
  change insert (effect (.sub cADDR cFP (cPool (2*slot))) m cADDR).toInt (insert cADDR r) =
    insert cADDR r
  rw [hAddr]
  exact Set.insert_eq_of_mem (Set.mem_insert_of_mem _ (hFrame.loc _ hSlot))

private theorem oracleDispatcher_pairCode {raw : List Instr} {disp n j : ℕ}
    (hCode : CodeAt raw disp (dispatcher n)) (hj : j < n) :
    CodeAt raw (disp+2*j) [.sub cRR cRR cONE,.bltz cRR j] := by
  have hSucc (i : ℕ) : dispatcher (i+1) =
      dispatcher i ++ [.sub cRR cRR cONE,.bltz cRR i] := by
    simp [dispatcher,List.range_succ,List.flatMap_append]
  have hPrefix : dispatcher (j+1) <+: dispatcher n := by
    have hj' : j+1 ≤ n := hj
    clear hCode hj
    induction n,hj' using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ i _ ih => exact ih.trans (hSucc i ▸ List.prefix_append _ _)
  have hh : CodeAt raw disp (dispatcher j ++ [.sub cRR cRR cONE,.bltz cRR j]) :=
    hSucc j ▸ hPrefix.trans hCode
  exact hh.right.cast_pos (by rw [length_dispatcher])

/-- Initialization follows the same sequence of instruction pairs as the
upstream dispatcher's correctness proof. Every pair reads and rewrites RR. -/
private theorem oracleDispatcherFrom_initialization {W : ℕ} {raw : List Instr} {disp n : ℕ}
    (hCode : CodeAt raw disp (dispatcher n)) (hn : (2 : ℤ)*n < (2 : ℤ)^W)
    (m : ℤ → BitVec W) (r : Set ℤ) (hone : m cONE = wd W 1)
    (hOne : cONE ∈ r) (hRR : cRR ∈ r) (j k : ℕ) (hjk : j+k < n) :
    OracleWordInitializationTrace raw (2*(k+1))
      ⟨disp+2*j,Function.update m cRR (wd W k)⟩ r r := by
  induction k generalizing j with
  | zero =>
    have hPair := oracleDispatcher_pairCode hCode (show j < n by omega)
    have hSub := steps_sub hPair (Function.update_self cRR (wd W (0 : ℤ)) m)
      (by cell_read using hone)
    rw [Function.update_idem] at hSub
    have hTrace : OracleWordInitializationTrace raw 1
        ⟨disp+2*j,Function.update m cRR (wd W (0 : ℤ))⟩ r r := by
      change OracleWordReadsInitialized _ _ (raw.getD (disp+2*j) .reject) ∧ _
      rw [hPair.head]
      exact ⟨Or.inr ⟨hRR,hOne⟩,fun _ _ => Set.insert_eq_of_mem hRR⟩
    have hJump := oracleCompilerJump_initialization
      (m := Function.update m cRR (wd W ((0 : ℤ)-1))) hPair.tail hRR
    have h := hTrace.trans hSub hJump
    simpa using h
  | succ k ih =>
    have hPair := oracleDispatcher_pairCode hCode (show j < n by omega)
    have hSub := steps_sub hPair (Function.update_self cRR (wd W ((k+1 : ℕ) : ℤ)) m)
      (by cell_read using hone)
    rw [Function.update_idem] at hSub
    have hk : ((k+1 : ℕ) : ℤ)-1 = (k : ℤ) := by omega
    rw [hk] at hSub
    have hTrace : OracleWordInitializationTrace raw 1
        ⟨disp+2*j,Function.update m cRR (wd W ((k+1 : ℕ) : ℤ))⟩ r r := by
      change OracleWordReadsInitialized _ _ (raw.getD (disp+2*j) .reject) ∧ _
      rw [hPair.head]
      exact ⟨Or.inr ⟨hRR,hOne⟩,fun _ _ => Set.insert_eq_of_mem hRR⟩
    have hm : InRange W (k : ℤ) := by constructor <;> omega
    have hStep := steps_bltz hPair.tail (Function.update_self cRR (wd W k) m) hm
    have hRun := hSub.trans hStep
    have hNext : disp+2*j+1+1 = disp+2*(j+1) := by omega
    rw [if_neg (by omega : ¬ (k : ℤ) < 0),hNext] at hRun
    have ht := hTrace.trans hSub (oracleCompilerJump_initialization
      (m := Function.update m cRR (wd W k)) hPair.tail hRR)
    have hTail := ih (j+1) (by omega)
    simpa only [show 1+1+2*(k+1) = 2*(k+1+1) by omega] using ht.trans hRun hTail

/-- Once the epilogue has initialized RR, dispatch to the saved position
reads only already initialized cells. -/
theorem oracleCompilerDispatcher_initialization
    {W : ℕ} {raw : List Instr} {disp n target : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    (hCode : CodeAt raw disp (dispatcher n)) (hTarget : target < n)
    (hn : (2 : ℤ)*n < (2 : ℤ)^W)
    (hone : m cONE = wd W 1) (hValue : m cRR = wd W target)
    (hOne : cONE ∈ r) (hRR : cRR ∈ r) :
    OracleWordInitializationTrace raw (2*(target+1)) ⟨disp,m⟩ r r := by
  simpa only [Nat.mul_zero,Nat.add_zero,← hValue,Function.update_eq_self] using
    oracleDispatcherFrom_initialization hCode hn m r hone hOne hRR 0 target (by omega)

private theorem oracleLightPackingCall_initialization
    {W : ℕ} {x : Light.Filter2.OracleInst} {mem : ℤ → BitVec W}
    {raw : List Instr} {pc ret : ℕ} (Z : Sizes W)
    (hInput : OracleLightRawInput x mem) (hWidth : 4 ≤ Z.F) (hPool : 2*mainFrame ≤ Z.disp)
    (hStack : mainFrame+Z.F+1+Z.F ≤ Z.Q) (hAddr : 93 < Z.lim.space) (hWord : (93 : ℤ) ≤ Z.lim.word)
    (hRet : ret ≤ Z.disp)
    (hCode : CodeAt raw pc (callCode Z.toCodeLayout 3 [v 1,M (k 85),v 2,M (k 93)] ret)) :
    let bootMem := effects oracleLightKernelBootstrap mem
    let bootReady := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let mainMem := effects (oracleLightCompilerStart Z.F Z.disp) bootMem
    let ready := oracleWordStraightInitialized (oracleLightCompilerStart Z.F Z.disp) bootMem bootReady
    let args := [v 1,M (k 85),v 2,M (k 93)]
    let head := argsCode args 0 ++ newFrame Z.F args.length ret
    let next := oracleWordStraightInitialized head mainMem ready
    OracleWordInitializationTrace raw (callCode Z.toCodeLayout 3 args ret).length
      ⟨pc,mainMem⟩ ready next ∧
    OracleCompilerFrameInitialized Z (mainFrame+Z.F+1) next ∧ cStack (mainFrame+Z.F) ∈ next := by
  intro bootMem bootReady mainMem ready args head next
  let σ : State := ⟨frame [0,x.n,x.p],fun i : ℕ => (bootMem i).toInt⟩
  have I : Framed Z σ mainFrame mainMem :=
    ⟨oracleLightCompilerStart_rel Z (by omega) hPool hInput,
      by decide,by omega⟩
  have hFrame : OracleCompilerFrameInitialized Z mainFrame ready :=
    oracleLightCompilerStart_frameInitialized Z bootMem bootReady
  have h85 : (85 : ℤ) ∈ oracleLightInputCells x :=
    Or.inl (Or.inl (Or.inl ⟨2,by change 2 < 6; decide,by norm_num⟩))
  have hKeep : bootReady ⊆ ready := by
    dsimp only [ready]
    exact oracleWordStraightInitialized_mono _ _ _
  have hBootKeep : oracleLightInputCells x ⊆ bootReady := by
    dsimp only [bootReady]
    exact oracleWordStraightInitialized_mono _ _ _
  have h85' : (85 : ℤ) ∈ ready := @hKeep (85 : ℤ) (@hBootKeep (85 : ℤ) h85)
  have hHeader (i : ℤ) (hi : i ∈ ({cNEG,cZERO,93} : Set ℤ)) : i ∈ ready := by
    have hBoot : i ∈ bootReady := by
      simp [bootReady,oracleLightKernelBootstrap,headStraight,oracleWordStraightInitialized,
        oracleWordInitializedAfter] at ⊢
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      rcases hi with rfl|rfl|rfl <;> simp
    exact @hKeep i hBoot
  have h93 : (93 : ℤ) ∈ ready := hHeader _ (by simp)
  apply oracleCompilerCall_initialization I hFrame (hHeader _ (by simp)) (hHeader _ (by simp))
    args _ _ _ _ (by change 4 ≤ Z.F; omega) hRet hStack hCode
  · intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [Expr.width,Expr.vars,Expr.height] <;> omega
  · intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals change (93 : ℤ) ≤ Z.lim.word at hWord
    all_goals change 93 < Z.lim.space at hAddr
    all_goals simp [Expr.Safe,Expr.val,Limits.Addr] <;> omega
  · intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [OracleNativeExpressionReads,Expr.val,h85',h93]
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · change 1 ≤ Z.F+2; omega
    · change 2 ≤ Z.F+2; omega
    · change 3 ≤ Z.F+2; omega
    · change 4 ≤ Z.F+2; omega

/-- At the actual first compiled call, the entire call prologue is traced
and the packing procedure receives an initialized frame. -/
theorem oracleLightCoefficientRaw_packingCallTrace
    {W : ℕ} {x : Light.Filter2.OracleInst} {mem : ℤ → BitVec W}
    {lim : Limits} {Q : ℕ} (hInput : OracleLightRawInput x mem)
    (hFit : Fits W lim (oracleCompilerLayout oracleLightCoefficientProcedures 19
      oracleLightCoefficientEntry).disp Q)
    (hStack : mainFrame+19+1+19 ≤ Q) (hAddr : 93 < lim.space) (hWord : (93 : ℤ) ≤ lim.word) :
    let S := oracleCompilerSetting oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
      lim Q hFit oracleLightCoefficientDispatcherRoom oracleLightCoefficientFrameWidths.2
    let bootMem := effects oracleLightKernelBootstrap mem
    let bootReady := oracleWordStraightInitialized oracleLightKernelBootstrap mem (oracleLightInputCells x)
    let mainMem := effects (oracleLightCompilerStart 19 S.disp) bootMem
    let ready := oracleWordStraightInitialized (oracleLightCompilerStart 19 S.disp) bootMem bootReady
    let args := [v 1,M (k 85),v 2,M (k 93)]
    let ret := 16+callSize 19 args
    let head := argsCode args 0 ++ newFrame 19 args.length ret
    let next := oracleWordStraightInitialized head mainMem ready
    OracleWordInitializationTrace oracleLightCoefficientRaw
      (callCode S.toCodeLayout 3 args ret).length ⟨16,mainMem⟩ ready next ∧
    OracleCompilerFrameInitialized S.toSizes (mainFrame+19+1) next ∧
    cStack (mainFrame+19) ∈ next := by
  intro S bootMem bootReady mainMem ready args ret head next
  have hDisp : 40 ≤ S.disp := oracleLightCoefficientDispatcherRoom
  have hRoom : 2*mainFrame ≤ S.disp := by unfold mainFrame; omega
  have hMain := (oracleCompilerCode_positions oracleLightCoefficientProcedures 19
    oracleLightCoefficientEntry).mainAt
  simp only [oracleLightCoefficientEntry,compileStmt,oracleLightPackingStmt] at hMain
  have hCode : CodeAt oracleLightCoefficientRaw 16 (callCode S.toCodeLayout 3 args ret) :=
    hMain.left.left.left
  have hRet : ret ≤ S.disp := by
    have h := oracleCompilerDisp_lower oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry
    change oracleCompilerBodiesPos 19 oracleLightCoefficientEntry ≤ S.disp at h
    have hSize : ret ≤ oracleCompilerBodiesPos 19 oracleLightCoefficientEntry := by
      simp only [ret,args,oracleCompilerBodiesPos,oracleLightCoefficientEntry,Stmt.size,oracleLightPackingStmt]
      omega
    exact hSize.trans h
  exact oracleLightPackingCall_initialization S.toSizes hInput (by change 4 ≤ 19; decide)
    hRoom hStack hAddr hWord hRet hCode

end APSPResearch

end

/-! ### merged from `OracleLightCompilerConditionInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

private theorem oracleCompilerSubTrace
    {W : ℕ} {raw rest : List Instr} {pc : ℕ} {i j k : ℤ}
    {m : ℤ → BitVec W} {r : Set ℤ}
    (hCode : CodeAt raw pc (.sub i j k :: rest)) (hj : j ∈ r) (hk : k ∈ r) :
    OracleWordInitializationTrace raw 1 ⟨pc,m⟩ r (insert i r) := by
  change OracleWordReadsInitialized m r (raw.getD pc .reject) ∧ _
  rw [hCode.head]
  exact ⟨Or.inr ⟨hj,hk⟩,fun _ _ => rfl⟩

private theorem oracleCompilerBranchTrace
    {W : ℕ} {raw rest : List Instr} {pc target : ℕ} {j : ℤ}
    {m : ℤ → BitVec W} {r : Set ℤ}
    (hCode : CodeAt raw pc (.bltz j target :: rest)) (hj : j ∈ r) :
    OracleWordInitializationTrace raw 1 ⟨pc,m⟩ r r := by
  change OracleWordReadsInitialized m r (raw.getD pc .reject) ∧ _
  rw [hCode.head]
  exact ⟨hj,fun _ _ => rfl⟩

theorem oracleCompilerPair_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw rest : List Instr} {a b : Expr}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hCode : CodeAt raw pc (compileExpr a 0 ++ compileExpr b 1 ++ rest))
    (hwa : a.width ≤ Z.F) (hwb : b.width ≤ Z.F) (hsa : a.Safe Z.lim σ) (hsb : b.Safe Z.lim σ)
    (hra : OracleNativeExpressionReads σ r a) (hrb : OracleNativeExpressionReads σ r b) :
    ∃ (m' : ℤ → BitVec W) (r' : Set ℤ),
      Steps raw (a.size+b.size) ⟨pc,m⟩ ⟨pc+(a.size+b.size),m'⟩ ∧
      OracleWordInitializationTrace raw (a.size+b.size) ⟨pc,m⟩ r r' ∧
      m' (cT 0) = wd W (a.val σ) ∧ m' (cT 1) = wd W (b.val σ) ∧
      AgreeOutside (Scratch Z.F) m m' ∧ r ⊆ r' ∧ cT 0 ∈ r' ∧ cT 1 ∈ r' := by
  let head := compileExpr a 0 ++ compileExpr b 1
  have hha := (Expr.width_le_iff.mp hwa).2
  have hhb := (Expr.width_le_iff.mp hwb).2
  obtain ⟨ha,hTa⟩ := oracleCompilerExpr_initialized I hFrame a 0 hwa hsa (by omega) hra
  have hKeep := oracleWordStraightInitialized_mono (compileExpr a 0) m r
  have Ae := effects_compileExpr_of_width I a 0 hwa hsa (by omega)
  have A := Ae.2.mono temps_subset_scratch
  have I' := I.same A
  obtain ⟨hb,hTb⟩ := oracleCompilerExpr_initialized I' (hFrame.mono hKeep) b 1 hwb hsb
    (by omega) (hrb.mono hKeep)
  have Be := effects_compileExpr_of_width I' b 1 hwb hsb (by omega)
  have hRead := (oracleWordStraightReads_append _ _ _ _).mpr ⟨ha,hb⟩
  have hStraight : ∀ i ∈ head, Straight i :=
    List.forall_mem_append.mpr ⟨straight_compileExpr _ _,straight_compileExpr _ _⟩
  have hRun := steps_straight head pc m hCode.left hStraight
  have hInit := oracleWordStraight_initialization hCode.left hStraight hRead
  have hLen : head.length = a.size+b.size := by
    simp [head,length_compileExpr]
  rw [hLen] at hRun hInit
  refine ⟨effects head m,oracleWordStraightInitialized head m r,hRun,hInit,?_,?_,?_,
    oracleWordStraightInitialized_mono _ _ _,?_,?_⟩
  · simp only [head,effects_append]
    exact Be.2.read (by cells) Ae.1
  · simpa only [head,effects_append] using Be.1
  · simpa only [head,effects_append] using A.trans (Be.2.mono temps_subset_scratch)
  · simp only [head,oracleWordStraightInitialized_append]
    exact oracleWordStraightInitialized_mono _ _ _ hTa
  · simpa only [head,oracleWordStraightInitialized_append] using hTb

/-- The compiled branch consumes a native heap-read obligation and returns
an initialized trace for the branch it actually takes. -/
def OracleCompilerConditionRun {W : ℕ} (raw : List Instr) (F pc span target : ℕ)
    (m : ℤ → BitVec W) (r : Set ℤ) (p : Prop) : Prop :=
  ∃ (m' : ℤ → BitVec W) (r' : Set ℤ) (n : ℕ), n ≤ span ∧ r ⊆ r' ∧
    AgreeOutside (Scratch F) m m' ∧ OracleWordInitializationTrace raw n ⟨pc,m⟩ r r' ∧
    (p → Steps raw n ⟨pc,m⟩ ⟨pc+span,m'⟩) ∧
    (¬p → Steps raw n ⟨pc,m⟩ ⟨target,m'⟩)

private theorem oracleCompilerDifferenceRange {W : ℕ} (Z : Sizes W) {x y : ℤ}
    (hx : |x| ≤ Z.lim.word) (hy : |y| ≤ Z.lim.word) :
    InRange W (x-y) ∧ InRange W (x-y-1) := by
  obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := And.intro (abs_le.mp hx) (abs_le.mp hy)
  exact ⟨⟨by linarith [Z.fits.word],by linarith [Z.fits.word]⟩,
    ⟨by linarith [Z.fits.word],by linarith [Z.fits.word]⟩⟩

theorem oracleCompilerLt_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc target : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {a b : Expr}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hBounded : σ.Bounded Z.lim)
    (hCode : CodeAt raw pc (compileCond (.lt a b) target))
    (hw : (Cond.lt a b).width ≤ Z.F) (hs : (Cond.lt a b).Safe Z.lim σ)
    (hra : OracleNativeExpressionReads σ r a) (hrb : OracleNativeExpressionReads σ r b) :
    OracleCompilerConditionRun raw Z.F pc (Cond.lt a b).size target m r (a.val σ < b.val σ) := by
  obtain ⟨hwa,hwb⟩ := Cond.width_lt_le_iff.mp hw
  obtain ⟨hsa,hsb⟩ := hs
  obtain ⟨m₁,r₁,run₁,trace₁,va,vb,A₁,hKeep,hTa,hTb⟩ :=
    oracleCompilerPair_initialized I hFrame hCode hwa hwb hsa hsb hra hrb
  have hRest := codeAt_after_pair hCode
  have run₂ := steps_sub hRest vb va
  have trace₂ := oracleCompilerSubTrace (m := m₁) hRest hTb hTa
  have hD : cD ∈ insert cD r₁ := Set.mem_insert _ _
  have hOne : (Function.update m₁ cD (wd W (b.val σ-a.val σ))) cONE = wd W 1 :=
    (Function.update_of_ne (by cells) _ _).trans (I.rel.same A₁).one
  have run₃ := steps_sub hRest.tail (Function.update_self _ _ _) hOne
  have run₄ := steps_bltz hRest.tail.tail (Function.update_self cD _ (Function.update m₁ cD (wd W (b.val σ-a.val σ))))
    (oracleCompilerDifferenceRange Z (Expr.abs_val_le hBounded b hsb)
      (Expr.abs_val_le hBounded a hsa)).2
  have hRun := ((run₁.trans run₂).trans run₃).trans run₄
  have hTrace₃ := (trace₁.trans run₁ trace₂).trans (run₁.trans run₂)
    (oracleCompilerSubTrace hRest.tail hD (Set.mem_insert_of_mem _ (hKeep hFrame.one)))
  have hTrace := hTrace₃.trans ((run₁.trans run₂).trans run₃)
    (oracleCompilerBranchTrace hRest.tail.tail (Set.mem_insert _ _ :
      cD ∈ insert cD (insert cD r₁)))
  refine ⟨_,_,_,by rw [Cond.size],?_,(A₁.update (a := cD) (by cells) (wd W (b.val σ-a.val σ))).update (a := cD) (by cells) (wd W (b.val σ-a.val σ-1)),hTrace,?_⟩
  · exact fun _ h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hKeep h))
  · exact hRun.branch (by omega) (by rw [Cond.size]; omega)

theorem oracleCompilerEq_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc target : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {a b : Expr}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hBounded : σ.Bounded Z.lim) (hZero : cZERO ∈ r)
    (hCode : CodeAt raw pc (compileCond (.eq a b) target))
    (hw : (Cond.eq a b).width ≤ Z.F) (hs : (Cond.eq a b).Safe Z.lim σ)
    (hra : OracleNativeExpressionReads σ r a) (hrb : OracleNativeExpressionReads σ r b) :
    OracleCompilerConditionRun raw Z.F pc (Cond.eq a b).size target m r (a.val σ = b.val σ) := by
  obtain ⟨hwa,hwb⟩ := Cond.width_eq_le_iff.mp hw
  obtain ⟨hsa,hsb⟩ := hs
  obtain ⟨m₁,r₁,run₁,trace₁,va,vb,A₁,hKeep,hTa,hTb⟩ :=
    oracleCompilerPair_initialized I hFrame hCode hwa hwb hsa hsb hra hrb
  have hRest := codeAt_after_pair hCode
  have ha := Expr.abs_val_le hBounded a hsa
  have hb := Expr.abs_val_le hBounded b hsb
  have run₂ := steps_sub hRest va vb
  have trace₂ := oracleCompilerSubTrace (m := m₁) hRest hTa hTb
  have A₂ := A₁.update (a := cD) (by cells) (wd W (a.val σ-b.val σ))
  have hD : cD ∈ insert cD r₁ := Set.mem_insert _ _
  have run₃ := (run₁.trans run₂).trans
    (steps_bltz hRest.tail (Function.update_self _ _ _) (oracleCompilerDifferenceRange Z ha hb).1)
  have trace₃ := (trace₁.trans run₁ trace₂).trans (run₁.trans run₂)
    (oracleCompilerBranchTrace hRest.tail hD)
  by_cases hlt : a.val σ-b.val σ < 0
  · rw [if_pos hlt] at run₃
    exact ⟨_,_,_,by rw [Cond.size]; omega,fun _ h => Set.mem_insert_of_mem _ (hKeep h),
      A₂,trace₃,fun h => (show False by omega).elim,fun _ => run₃⟩
  rw [if_neg hlt] at run₃
  have hZeroVal : (Function.update m₁ cD (wd W (a.val σ-b.val σ))) cZERO = wd W 0 :=
    (Function.update_of_ne (by cells) _ _).trans (I.rel.same A₁).zero
  have runNext := steps_sub hRest.tail.tail hZeroVal (Function.update_self _ _ _)
  rw [zero_sub,neg_sub] at runNext
  have run₄ := run₃.trans runNext
  have trace₄ := trace₃.trans run₃
    (oracleCompilerSubTrace hRest.tail.tail (Set.mem_insert_of_mem _ (hKeep hZero)) hD)
  have run₅ := run₄.trans (steps_bltz hRest.tail.tail.tail
    (Function.update_self _ _ _) (oracleCompilerDifferenceRange Z hb ha).1)
  have trace₅ := trace₄.trans run₄ (oracleCompilerBranchTrace hRest.tail.tail.tail
    (Set.mem_insert _ _ : cD ∈ insert cD (insert cD r₁)))
  exact ⟨_,_,_,by rw [Cond.size],fun _ h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hKeep h)),
    A₂.update (a := cD) (by cells) (wd W (b.val σ-a.val σ)),trace₅,run₅.branch (by omega) (by rw [Cond.size]; omega)⟩

def OracleNativeConditionReads (σ : State) (r : Set ℤ) : Cond → Prop
  | .lt a b | .eq a b => OracleNativeExpressionReads σ r a ∧ OracleNativeExpressionReads σ r b

theorem oracleCompilerCondition_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc target : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} (c : Cond)
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hBounded : σ.Bounded Z.lim) (hZero : cZERO ∈ r)
    (hCode : CodeAt raw pc (compileCond c target))
    (hw : c.width ≤ Z.F) (hs : c.Safe Z.lim σ) (hRead : OracleNativeConditionReads σ r c) :
    OracleCompilerConditionRun raw Z.F pc c.size target m r (c.Holds σ) := by
  cases c with
  | lt a b => exact oracleCompilerLt_initialized I hFrame hBounded hCode hw hs hRead.1 hRead.2
  | eq a b => exact oracleCompilerEq_initialized I hFrame hBounded hZero hCode hw hs hRead.1 hRead.2

/-- A false while test reaches the position after the compiled loop
and returns the exact initialization trace of the test. -/
theorem oracleCompilerWhileFalse_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {c : Cond} {body : Stmt}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hBounded : σ.Bounded Z.lim) (hZero : cZERO ∈ r)
    (hCode : CodeAt raw pc (compileStmt Z.toCodeLayout (.while c body) pc))
    (hw : c.width ≤ Z.F) (hs : c.Safe Z.lim σ)
    (hRead : OracleNativeConditionReads σ r c) (hFalse : ¬ c.Holds σ) :
    ∃ (m' : ℤ → BitVec W) (r' : Set ℤ) (n : ℕ), n ≤ c.size ∧ r ⊆ r' ∧
      Framed Z σ q m' ∧ OracleWordInitializationTrace raw n ⟨pc,m⟩ r r' ∧
      Steps raw n ⟨pc,m⟩ ⟨pc+(.while c body : Stmt).size Z.F,m'⟩ := by
  simp only [compileStmt] at hCode
  obtain ⟨m',r',n,hTime,hKeep,hAgree,hTrace,_,hRun⟩ :=
    oracleCompilerCondition_initialized c I hFrame hBounded hZero hCode.left.left hw hs hRead
  exact ⟨m',r',n,hTime,hKeep,I.same hAgree,hTrace,by
    simpa only [Stmt.size,Nat.add_assoc] using hRun hFalse⟩

/-- The true while test exposes the exact body code position and passes
the updated initialized set to the body. -/
theorem oracleCompilerWhileTrue_initialized
    {W : ℕ} {Z : Sizes W} {σ : State} {q pc : ℕ} {m : ℤ → BitVec W} {r : Set ℤ}
    {raw : List Instr} {c : Cond} {body : Stmt}
    (I : Framed Z σ q m) (hFrame : OracleCompilerFrameInitialized Z q r)
    (hBounded : σ.Bounded Z.lim) (hZero : cZERO ∈ r)
    (hCode : CodeAt raw pc (compileStmt Z.toCodeLayout (.while c body) pc))
    (hw : c.width ≤ Z.F) (hs : c.Safe Z.lim σ)
    (hRead : OracleNativeConditionReads σ r c) (hTrue : c.Holds σ) :
    ∃ (m' : ℤ → BitVec W) (r' : Set ℤ) (n : ℕ), n ≤ c.size ∧ r ⊆ r' ∧
      Framed Z σ q m' ∧ OracleWordInitializationTrace raw n ⟨pc,m⟩ r r' ∧
      Steps raw n ⟨pc,m⟩ ⟨pc+c.size,m'⟩ ∧
      CodeAt raw (pc+c.size) (compileStmt Z.toCodeLayout body (pc+c.size)) ∧
      CodeAt raw (pc+c.size+body.size Z.F) [.bltz cNEG pc] := by
  simp only [compileStmt] at hCode
  obtain ⟨m',r',n,hTime,hKeep,hAgree,hTrace,hRun,_⟩ :=
    oracleCompilerCondition_initialized c I hFrame hBounded hZero hCode.left.left hw hs hRead
  have hBody := hCode.left.right.cast_pos (by rw [length_compileCond])
  have hJump : CodeAt raw (pc+c.size+body.size Z.F) [.bltz cNEG pc] :=
    hCode.right.cast_pos (by rw [List.length_append,length_compileCond,length_compileStmt]; omega)
  exact ⟨m',r',n,hTime,hKeep,I.same hAgree,hTrace,hRun hTrue,hBody,hJump⟩

end APSPResearch

end

/-! ### merged from `OracleLightNativeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem oracleNativeExec_unique
    {lim : Limits} {P : Program} {d t₁ t₂ : ℕ} {s : Stmt} {σ out₁ out₂ : State}
    (h₁ : Exec lim P d s σ out₁ t₁) (h₂ : Exec lim P d s σ out₂ t₂) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing out₂ t₂ with
  | skip => cases h₂; exact ⟨rfl,rfl⟩
  | set => cases h₂; exact ⟨rfl,rfl⟩
  | store => cases h₂; exact ⟨rfl,rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq hA hB =>
      obtain ⟨rfl,rfl⟩ := ih₁ hA
      obtain ⟨rfl,rfl⟩ := ih₂ hB
      exact ⟨rfl,rfl⟩
  | iteTrue _ hc _ ih =>
    cases h₂ with
    | iteFalse _ hFalse _ => exact (hFalse hc).elim
    | iteTrue _ _ h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩
  | iteFalse _ hc _ ih =>
    cases h₂ with
    | iteTrue _ hTrue _ => exact (hc hTrue).elim
    | iteFalse _ _ h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩
  | whileFalse _ hc =>
    cases h₂ with
    | whileFalse => exact ⟨rfl,rfl⟩
    | whileTrue _ hTrue _ _ => exact (hc hTrue).elim
  | whileTrue _ hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | whileFalse _ hFalse => exact (hFalse hc).elim
    | whileTrue _ _ hA hB =>
      obtain ⟨rfl,rfl⟩ := ih₁ hA
      obtain ⟨rfl,rfl⟩ := ih₂ hB
      exact ⟨rfl,rfl⟩
  | call _ hp _ _ ih =>
    cases h₂ with
    | call _ hq _ h =>
      rw [hp,Option.some.injEq] at hq
      cases hq
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

/-- A native execution in which each heap read is covered by the incoming
initialized set or by a prior store, including stores inside callees.
The sets are proof data and add no instructions. -/
inductive OracleNativeInitializedExec (lim : Limits) (P : Program) :
    ℕ → Stmt → State → State → ℕ → Set ℤ → Set ℤ → Prop
  | skip {d σ r} : OracleNativeInitializedExec lim P d .skip σ σ 0 r r
  | set {d σ x e r} : e.Safe lim σ → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.set x e) σ
        { σ with loc := Function.update σ.loc x (e.val σ) } (e.cost+1) r r
  | store {d σ a e r} : a.Safe lim σ → e.Safe lim σ → lim.Addr (a.val σ) →
      OracleNativeExpressionReads σ r a → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.store a e) σ
        { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
        (a.cost+e.cost+1) r (insert (a.val σ) r)
  | seq {d σ σ' σ'' s₁ s₂ t₁ t₂ r r' r''} :
      OracleNativeInitializedExec lim P d s₁ σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d s₂ σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.seq s₁ s₂) σ σ'' (t₁+t₂) r r''
  | iteTrue {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₁ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | iteFalse {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₂ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | whileFalse {d σ c s r} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d (.while c s) σ σ (c.cost+1) r r
  | whileTrue {d σ σ' σ'' c s t₁ t₂ r r' r''} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d (.while c s) σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.while c s) σ σ'' (c.cost+1+t₁+t₂) r r''
  | call {d σ σ' p args x body t r r'} :
      (∀ e ∈ args, e.Safe lim σ) → (∀ e ∈ args, OracleNativeExpressionReads σ r e) →
      P[p]? = some body → d < lim.depth →
      OracleNativeInitializedExec lim P (d+1) body ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t r r' →
      OracleNativeInitializedExec lim P d (.call p args x) σ
        ⟨Function.update σ.loc x (σ'.loc 0),σ'.mem⟩ ((args.map Expr.cost).sum+2+t) r r'

theorem OracleNativeInitializedExec.exec
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') :
    Exec lim P d s σ σ' t := by
  induction h with
  | skip => exact .skip
  | set hs _ => exact .set hs
  | store ha he haddr _ _ => exact .store ha he haddr
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | iteTrue hs hc _ _ ih => exact .iteTrue hs hc ih
  | iteFalse hs hc _ _ ih => exact .iteFalse hs hc ih
  | whileFalse hs hc _ => exact .whileFalse hs hc
  | whileTrue hs hc _ _ _ h₁ h₂ => exact .whileTrue hs hc h₁ h₂
  | call hs _ hp hd _ ih => exact .call hs hp hd ih

theorem OracleNativeInitializedExec.keeps
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') : r ⊆ r' := by
  induction h with
  | skip | set | whileFalse => exact Set.Subset.rfl
  | store => exact Set.subset_insert ..
  | seq _ _ h₁ h₂ | whileTrue _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | iteTrue _ _ _ _ ih | iteFalse _ _ _ _ ih | call _ _ _ _ _ ih => exact ih

/-- A finite syntactic check for expressions that read registers only. -/
def oracleNativeRegisterExpr : Expr → Bool
  | .const _ | .var _ => true
  | .load _ => false
  | .op _ a b => oracleNativeRegisterExpr a && oracleNativeRegisterExpr b

theorem oracleNativeRegisterExpr_reads {e : Expr} (h : oracleNativeRegisterExpr e = true)
    (σ : State) (r : Set ℤ) : OracleNativeExpressionReads σ r e := by
  induction e with
  | const | var => trivial
  | load _ => exact Bool.noConfusion h
  | op o a b hA hB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨hA ha,hB hb⟩

def oracleNativeRegisterCond : Cond → Bool
  | .lt a b | .eq a b => oracleNativeRegisterExpr a && oracleNativeRegisterExpr b

private theorem oracleNativeRegisterCond_reads {c : Cond} (h : oracleNativeRegisterCond c = true)
    (σ : State) (r : Set ℤ) : OracleNativeConditionReads σ r c := by
  cases c <;> exact ⟨oracleNativeRegisterExpr_reads (Bool.and_eq_true_iff.mp h).1 σ r,
    oracleNativeRegisterExpr_reads (Bool.and_eq_true_iff.mp h).2 σ r⟩

/-- Check a routine that may write the heap and call a selected set of
routines. The linked callee checks are supplied separately. -/
def oracleNativeNoHeapReads (allowed : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .set _ e => oracleNativeRegisterExpr e
  | .store a e => oracleNativeRegisterExpr a && oracleNativeRegisterExpr e
  | .seq s t => oracleNativeNoHeapReads allowed s && oracleNativeNoHeapReads allowed t
  | .ite c s t => oracleNativeRegisterCond c &&
      (oracleNativeNoHeapReads allowed s && oracleNativeNoHeapReads allowed t)
  | .while c s => oracleNativeRegisterCond c && oracleNativeNoHeapReads allowed s
  | .call p args _ => allowed p && args.all oracleNativeRegisterExpr

theorem oracleNativeInitializedExec_of_noHeapReads
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State}
    {allowed : ℕ → Bool} (h : Exec lim P d s σ σ' t)
    (hProc : ∀ p body, allowed p = true → P[p]? = some body →
      oracleNativeNoHeapReads allowed body = true)
    (hCode : oracleNativeNoHeapReads allowed s = true) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' := by
  induction h generalizing r with
  | skip => exact ⟨r,.skip⟩
  | set hs => exact ⟨r,.set hs (oracleNativeRegisterExpr_reads hCode _ _)⟩
  | store ha he haddr =>
    obtain ⟨hra,hre⟩ := Bool.and_eq_true_iff.mp hCode
    exact ⟨_,.store ha he haddr (oracleNativeRegisterExpr_reads hra _ _)
      (oracleNativeRegisterExpr_reads hre _ _)⟩
  | seq _ _ h₁ h₂ =>
    obtain ⟨hc₁,hc₂⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r₁,hr₁⟩ := h₁ hc₁ r
    obtain ⟨r₂,hr₂⟩ := h₂ hc₂ r₁
    exact ⟨r₂,.seq hr₁ hr₂⟩
  | iteTrue hs hc _ ih =>
    obtain ⟨hCond,hBranch⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (Bool.and_eq_true_iff.mp hBranch).1 r
    exact ⟨r',.iteTrue hs hc (oracleNativeRegisterCond_reads hCond _ _) hr'⟩
  | iteFalse hs hc _ ih =>
    obtain ⟨hCond,hBranch⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (Bool.and_eq_true_iff.mp hBranch).2 r
    exact ⟨r',.iteFalse hs hc (oracleNativeRegisterCond_reads hCond _ _) hr'⟩
  | whileFalse hs hc =>
    exact ⟨r,.whileFalse hs hc (oracleNativeRegisterCond_reads (Bool.and_eq_true_iff.mp hCode).1 _ _)⟩
  | whileTrue hs hc _ _ h₁ h₂ =>
    obtain ⟨hCond,hBody⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r₁,hr₁⟩ := h₁ hBody r
    obtain ⟨r₂,hr₂⟩ := h₂ hCode r₁
    exact ⟨r₂,.whileTrue hs hc (oracleNativeRegisterCond_reads hCond _ _) hr₁ hr₂⟩
  | call hs hp hd _ ih =>
    obtain ⟨hAllowed,hArgs⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (hProc _ _ hAllowed hp) r
    exact ⟨r',.call hs (fun e he => oracleNativeRegisterExpr_reads
      (List.all_eq_true.mp hArgs e he) _ _) hp hd hr'⟩

/-- The first native packing procedure starts with no initialized heap
premises. All four procedures use register inputs and heap stores. -/
theorem oracleLightPackingBody_initialized {lim : Limits} {d t : ℕ} {σ σ' : State}
    {suffix : Program} {r : Set ℤ}
    (h : Exec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshRuntimeTrialPackingBody 1 2) σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim (oracleLightCoefficientProcedures ++ suffix) d
      (walshRuntimeTrialPackingBody 1 2) σ σ' t r r' := by
  let allowed : ℕ → Bool := fun p => decide (p < 4)
  refine oracleNativeInitializedExec_of_noHeapReads (allowed := allowed) h ?_ (by decide) r
  intro p body hp hBody
  have hp' : p < 4 := of_decide_eq_true hp
  interval_cases p
  · have hEntry : (oracleLightCoefficientProcedures ++ suffix)[0]? = some walshPackingLogBody := rfl
    rw [hEntry,Option.some.injEq] at hBody
    subst body
    decide
  · have hEntry : (oracleLightCoefficientProcedures ++ suffix)[1]? =
        some (walshRuntimeShapeBody 0) := rfl
    rw [hEntry,Option.some.injEq] at hBody
    subst body
    decide
  · have hEntry : (oracleLightCoefficientProcedures ++ suffix)[2]? =
        some walshRuntimeBlockCountBody := rfl
    rw [hEntry,Option.some.injEq] at hBody
    subst body
    decide
  · have hEntry : (oracleLightCoefficientProcedures ++ suffix)[3]? =
        some (walshRuntimeTrialPackingBody 1 2) := rfl
    rw [hEntry,Option.some.injEq] at hBody
    subst body
    decide

end APSPResearch

end

/-! ### merged from `OracleLightPackingInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem oracleRegisterExpr_val_eq {σ τ : State} {e : Expr}
    (h : oracleNativeRegisterExpr e = true) (hl : σ.loc = τ.loc) :
    e.val σ = e.val τ := by
  induction e with
  | const => rfl
  | var => simp only [Expr.val,hl]
  | load => exact Bool.noConfusion h
  | op o a b ha hb =>
    obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
    simp only [Expr.val,ha hA,hb hB]

/-- A sequence of register-addressed stores writes all listed addresses
before proceeding to its tail. -/
def oracleNativeStorePrefix : List (Expr × Expr) → Stmt → Stmt
  | [], tail => tail
  | (address,value)::rest, tail => .store address value ;; oracleNativeStorePrefix rest tail

theorem oracleNativeStorePrefix_written
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    {writes : List (Expr × Expr)} {tail : Stmt}
    (h : OracleNativeInitializedExec lim P d (oracleNativeStorePrefix writes tail) σ σ' t r r')
    (hAddr : ∀ w ∈ writes, oracleNativeRegisterExpr w.1 = true) :
    ∀ w ∈ writes, w.1.val σ ∈ r' := by
  induction writes generalizing σ t r with
  | nil => simp
  | cons w ws ih =>
    rcases w with ⟨a,e⟩
    simp only [oracleNativeStorePrefix] at h
    cases h with
    | seq hStore hTail =>
      cases hStore
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hMem
      · exact hTail.keeps (Set.mem_insert _ _)
      · have hEval := oracleRegisterExpr_val_eq (hAddr w (List.mem_cons_of_mem _ hMem))
          (by rfl : σ.loc = ({σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ)}).loc)
        rw [hEval]
        exact ih hTail (fun u hu => hAddr u (List.mem_cons_of_mem _ hu)) w hMem

theorem oraclePackingLog_written
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d walshPackingLogBody σ σ' t r r') :
    ∀ i : ℕ, i < 3 → σ.loc 3+i ∈ r' := by
  unfold walshPackingLogBody at h
  cases h with
  | seq h₁ h =>
    cases h with
    | seq h₂ h =>
      cases h with
      | seq h₃ h =>
        cases h with
        | seq hLoop hStores =>
          have ha := h₁.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hb := h₂.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hc := h₃.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hd := hLoop.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hLoc := hd.trans (hc.trans (hb.trans ha))
          have hW := oracleNativeStorePrefix_written
            (writes := [(v 3,v 4),(v 3 +' k 1,v 5),(v 3 +' k 2,v 6)])
            (tail := .set 0 (v 6)) hStores (by
              intro w hw
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
              rcases hw with rfl|rfl|rfl <;> decide)
          intro i hi
          interval_cases i
          · simpa [Expr.val,hLoc] using hW (v 3,v 4) (by simp)
          · simpa [Expr.val,Op.eval,hLoc] using hW (v 3 +' k 1,v 5) (by simp)
          · simpa [Expr.val,Op.eval,hLoc] using hW (v 3 +' k 2,v 6) (by simp)

private theorem oraclePackingLogCall_written
    {lim : Limits} {P : Program} {d t pLog target : ℕ} {σ σ' : State} {r r' : Set ℤ}
    {args : List Expr} (hLog : P[pLog]? = some walshPackingLogBody)
    (h : OracleNativeInitializedExec lim P d (.call pLog args target) σ σ' t r r') :
    ∀ i : ℕ, i < 3 → frame (args.map (·.val σ)) 3+i ∈ r' := by
  cases h with
  | call _ _ hp _ hBody =>
    rw [hLog,Option.some.injEq] at hp
    cases hp
    exact oraclePackingLog_written hBody

private theorem oraclePackingShape_written
    {lim : Limits} {P : Program} {d t pLog : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (h : OracleNativeInitializedExec lim P d (walshRuntimeShapeBody pLog) σ σ' t r r') :
    ∀ i : ℕ, i < 9 → σ.loc 3+i ∈ r' := by
  unfold walshRuntimeShapeBody at h
  cases h with
  | seq hA h =>
    cases h with
    | seq hB h =>
      cases h with
      | seq hC hLast =>
        have hABase := hA.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
        have hBBase := hB.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
        have hAW := oraclePackingLogCall_written hLog hA
        have hBW := oraclePackingLogCall_written hLog hB
        have hCW := oraclePackingLogCall_written hLog hC
        intro i hi
        by_cases hSmall : i < 3
        · apply hLast.keeps
          apply hC.keeps
          apply hB.keeps
          simpa [frame,Expr.val] using hAW i hSmall
        · by_cases hMid : i < 6
          · apply hLast.keeps
            apply hC.keeps
            have h := hBW (i-3) (by omega)
            simp only [frame,Expr.val,Op.eval,List.map_cons,List.map_nil,List.getD_cons_succ,
              List.getD_cons_zero,hABase] at h
            have he : (3 : ℤ) + ((i-3 : ℕ) : ℤ) = i := by omega
            simpa only [Nat.cast_ofNat,add_assoc,he] using h
          · apply hLast.keeps
            have h := hCW (i-6) (by omega)
            simp only [frame,Expr.val,Op.eval,List.map_cons,List.map_nil,List.getD_cons_succ,
              List.getD_cons_zero,hBBase,hABase] at h
            have he : (6 : ℤ) + ((i-6 : ℕ) : ℤ) = i := by omega
            simpa only [Nat.cast_ofNat,add_assoc,he] using h

/-- All ten packing words have actually been written, including the
block count appended by the trial packing procedure. -/
theorem oraclePackingBody_written
    {lim : Limits} {P : Program} {d t pShape pCount pLog : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (hShape : P[pShape]? = some (walshRuntimeShapeBody pLog))
    (hLog : P[pLog]? = some walshPackingLogBody)
    (h : OracleNativeInitializedExec lim P d (walshRuntimeTrialPackingBody pShape pCount) σ σ' t r r') :
    ∀ i : ℕ, i < 10 → σ.loc 3+i ∈ r' := by
  unfold walshRuntimeTrialPackingBody at h
  cases h with
  | seq hShapeCall h =>
    cases h with
    | seq hCount h =>
      cases h with
      | seq hStore hLast =>
        have hBase₁ := hShapeCall.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
        have hBase₂ := hCount.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
        have hFinal : σ.loc 3+9 ∈ r' := by
          cases hStore
          apply hLast.keeps
          simpa only [Expr.val,Op.eval,Nat.cast_ofNat,hBase₂,hBase₁] using
            (Set.mem_insert _ _)
        have hFirst (i : ℕ) (hi : i < 9) : σ.loc 3+i ∈ r' := by
          apply hLast.keeps
          apply hStore.keeps
          apply hCount.keeps
          cases hShapeCall with
          | call _ _ hp _ hBody =>
            rw [hShape,Option.some.injEq] at hp
            cases hp
            simpa [frame,Expr.val] using oraclePackingShape_written hLog hBody i hi
        intro i hi
        by_cases h : i < 9
        · exact hFirst i h
        · obtain rfl : i = 9 := by omega
          exact hFinal

private def oracleCoefficientArenaStores : List (Expr × Expr) :=
  [(k 94,v 4),(k 95,v 6),(k 96,v 7),(k 97,v 8),(k 98,v 9),(k 99,v 11),(k 100,v 12)]

private theorem oracleCoefficientArenaStoreTail_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d (oracleNativeStorePrefix oracleCoefficientArenaStores (.store (k 101) (v 5)))
      σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d
      (oracleNativeStorePrefix oracleCoefficientArenaStores (.store (k 101) (v 5))) σ σ' t r r' ∧
      ∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ r' := by
  obtain ⟨r',hInit⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    h (fun _ _ ha _ => Bool.noConfusion ha) (by decide) r
  have hStores := oracleNativeStorePrefix_written hInit (by
    intro w hw
    simp only [oracleCoefficientArenaStores,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  refine ⟨r',hInit,?_⟩
  intro i hi
  interval_cases i
  · exact hStores (k 94,v 4) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 95,v 6) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 96,v 7) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 97,v 8) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 98,v 9) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 99,v 11) (by simp [oracleCoefficientArenaStores])
  · exact hStores (k 100,v 12) (by simp [oracleCoefficientArenaStores])
  · simp only [oracleCoefficientArenaStores,oracleNativeStorePrefix] at hInit
    cases hInit with
    | seq _ hInit =>
      cases hInit with
      | seq _ hInit =>
        cases hInit with
        | seq _ hInit =>
          cases hInit with
          | seq _ hInit =>
            cases hInit with
            | seq _ hInit =>
              cases hInit with
              | seq _ hInit =>
                cases hInit with
                | seq _ hInit =>
                  cases hInit
                  exact Set.mem_insert _ _

/-- The arena allocation reads the initialized packing bits and stride,
then initializes all eight descriptor words consumed by the encoders. -/
theorem oracleLightCoefficientArena_initialized
    {lim : Limits} {P : Program} {d t pBits : ℕ} {σ σ' : State} {r : Set ℤ}
    (hBits : P[pBits]? = some blockBitsBody)
    (h : Exec lim P d (oracleLightCoefficientArenaBody pBits) σ σ' t)
    (h3 : σ.loc 3+3 ∈ r) (h4 : σ.loc 3+4 ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleLightCoefficientArenaBody pBits)
      σ σ' t r r' ∧ ∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ r' := by
  unfold oracleLightCoefficientArenaBody at h ⊢
  cases h with
  | seq hCall hTail =>
    have hBase := hCall.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
    cases hCall with
    | call hs hb hd hbRun =>
      rw [hBits,Option.some.injEq] at hb
      cases hb
      obtain ⟨r₁,hbRun'⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
        hbRun (fun _ _ ha _ => Bool.noConfusion ha) (by decide) r
      have h3' := hbRun'.keeps h3
      have h4' := hbRun'.keeps h4
      cases hTail with
      | seq h6 hTail =>
        have hBase₆ := h6.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
        cases hTail with
        | seq h7 hTail =>
          have hBase₇ := h7.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          cases hTail with
          | seq h8 hTail =>
            have hBase₈ := h8.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
            cases hTail with
            | seq h9 hTail =>
              have hBase₉ := h9.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
              cases hTail with
              | seq h10 hTail =>
                cases hTail with
                | seq h11 hTail =>
                  cases hTail with
                  | seq h12 hStores =>
                    obtain ⟨r',hStores',hLive⟩ :=
                      oracleCoefficientArenaStoreTail_initialized hStores (r := r₁)
                    cases h6 with
                    | set h6 =>
                      cases h7 with
                      | set h7 =>
                        cases h8 with
                        | set h8 =>
                          cases h9 with
                          | set h9 =>
                            cases h10 with
                            | set h10 =>
                              cases h11 with
                              | set h11 =>
                                cases h12 with
                                | set h12 =>
                                  refine ⟨r',.seq (.call hs ?_ hBits hd hbRun') (.seq
                                    (.set h6 (by trivial)) (.seq (.set h7 (by trivial)) (.seq
                                    (.set h8 ?_) (.seq (.set h9 (by trivial)) (.seq
                                    (.set h10 ?_) (.seq (.set h11 (by trivial)) (.seq
                                    (.set h12 (by trivial)) hStores'))))))),hLive⟩
                                  · intro e he
                                    simp only [List.mem_singleton] at he
                                    subst e
                                    trivial
                                  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,
                                      hBase₇,hBase₆,hBase] using h3'
                                  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,
                                      hBase₉,hBase₈,hBase₇,hBase₆,hBase] using h4'

def oracleLightCoefficientArguments : List Expr :=
  [M (k 94),v 0,v 1,v 2,v 4,v 5,M (k 95),M (v 3 +' k 2),
    M (k 98),M (k 99),M (v 3 +' k 3),M (k 96),M (v 3 +' k 4),
    M (v 3 +' k 9),M (v 3),M (k 100),M (k 97),M (k 101)]

/-- The two-sided loader's argument expressions read only the live
packing record and the eight freshly serialized arena words. -/
theorem oracleLightCoefficientCall_arguments_initialized
    {σ : State} {r : Set ℤ}
    (hPack : ∀ i : ℕ, i < 10 → σ.loc 3+i ∈ r)
    (hArena : ∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ r) :
    ∀ e ∈ oracleLightCoefficientArguments, OracleNativeExpressionReads σ r e := by
  intro e he
  have hp (i : ℕ) (hi : i < 10) : σ.loc 3+(i : ℤ) ∈ r := hPack i hi
  have h94 : (94 : ℤ) ∈ r := hArena 0 (by decide)
  have h95 : (95 : ℤ) ∈ r := hArena 1 (by decide)
  have h96 : (96 : ℤ) ∈ r := hArena 2 (by decide)
  have h97 : (97 : ℤ) ∈ r := hArena 3 (by decide)
  have h98 : (98 : ℤ) ∈ r := hArena 4 (by decide)
  have h99 : (99 : ℤ) ∈ r := hArena 5 (by decide)
  have h100 : (100 : ℤ) ∈ r := hArena 6 (by decide)
  have h101 : (101 : ℤ) ∈ r := hArena 7 (by decide)
  have hp0 : σ.loc 3 ∈ r := by simpa using hp 0 (by decide)
  have hp2 := hp 2 (by decide)
  have hp3 := hp 3 (by decide)
  have hp4 := hp 4 (by decide)
  have hp9 := hp 9 (by decide)
  simp only [oracleLightCoefficientArguments,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [OracleNativeExpressionReads,Expr.val,Op.eval,Nat.cast_ofNat,true_and] <;>
      first | trivial | exact h94 | exact h95 | exact h96 | exact h97 | exact h98 |
      exact h99 | exact h100 | exact h101 | exact hp0 | exact hp2 | exact hp3 | exact hp4 | exact hp9

/-- Arena initialization and argument loading are composed with the
tracked two-sided table builder at its existing ABI. -/
theorem oracleLightCoefficientStage_withOutput_initialized
    {lim : Limits} {d t : ℕ} {σ σ' : State} {r : Set ℤ} {Q : Set ℤ → Prop}
    (h : Exec lim oracleLightCoefficientProcedures d oracleLightCoefficientStageBody σ σ' t)
    (hPack : ∀ i : ℕ, i < 10 → σ.loc 3+i ∈ r)
    (hTables : ∀ {allocated before after : State} {ta t : ℕ} {ready : Set ℤ},
      Exec lim oracleLightCoefficientProcedures d
        (.call 8 [v 0,v 1,v 2,v 3,v 6] 7) σ allocated ta →
      Exec lim oracleLightCoefficientProcedures (d+1) (walshTrialTablesBody 26 38) before after t →
      before.mem = allocated.mem →
      before.loc = frame (oracleLightCoefficientArguments.map (·.val allocated)) →
      (∀ e ∈ oracleLightCoefficientArguments, OracleNativeExpressionReads allocated ready e) →
      r ⊆ ready → (∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ ready) →
      ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures (d+1)
        (walshTrialTablesBody 26 38) before after t ready final ∧ Q final) :
    ∃ r', OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      oracleLightCoefficientStageBody σ σ' t r r' ∧ Q r' := by
  unfold oracleLightCoefficientStageBody at h ⊢
  cases h with
  | seq hAlloc hTablesCall =>
    have hAllocRecord := hAlloc
    have hPacking := hAlloc.loc_eq_of_notMem_assigns (y := 3) (by decide)
    cases hAlloc with
    | call hs hp hd hArena =>
      have he : oracleLightCoefficientProcedures[8]? = some (oracleLightCoefficientArenaBody 7) := rfl
      rw [he,Option.some.injEq] at hp
      cases hp
      obtain ⟨r₁,hArena',hReady⟩ := oracleLightCoefficientArena_initialized (pBits := 7)
        rfl hArena (by simpa [frame,Expr.val] using hPack 3 (by decide))
        (by simpa [frame,Expr.val] using hPack 4 (by decide))
      have hKeep := hArena'.keeps
      have hPack' := fun i hi => hKeep (hPack i hi)
      unfold oracleLightCoefficientCall at hTablesCall
      cases hTablesCall with
      | call hts htp htd hExec =>
        have ht : oracleLightCoefficientProcedures[39]? = some (walshTrialTablesBody 26 38) := rfl
        rw [ht,Option.some.injEq] at htp
        cases htp
        have hArgs := oracleLightCoefficientCall_arguments_initialized
          (fun i hi => hPacking.symm ▸ hPack' i hi) hReady
        obtain ⟨r₂,hExec',hQ⟩ := hTables hAllocRecord hExec rfl rfl hArgs hKeep hReady
        refine ⟨r₂,.seq (.call hs ?_ he hd hArena') (.call hts hArgs ht htd hExec'),hQ⟩
        · intro e he
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial

theorem oracleLightCoefficientStage_initialized
    {lim : Limits} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim oracleLightCoefficientProcedures d oracleLightCoefficientStageBody σ σ' t)
    (hPack : ∀ i : ℕ, i < 10 → σ.loc 3+i ∈ r)
    (hTables : ∀ {allocated before after : State} {ta t : ℕ} {ready : Set ℤ},
      Exec lim oracleLightCoefficientProcedures d
        (.call 8 [v 0,v 1,v 2,v 3,v 6] 7) σ allocated ta →
      Exec lim oracleLightCoefficientProcedures (d+1) (walshTrialTablesBody 26 38) before after t →
      before.mem = allocated.mem →
      before.loc = frame (oracleLightCoefficientArguments.map (·.val allocated)) →
      (∀ e ∈ oracleLightCoefficientArguments, OracleNativeExpressionReads allocated ready e) →
      r ⊆ ready → (∀ i : ℕ, i < 8 → 94+(i : ℤ) ∈ ready) →
      ∃ final, OracleNativeInitializedExec lim oracleLightCoefficientProcedures (d+1)
        (walshTrialTablesBody 26 38) before after t ready final) :
    ∃ r', OracleNativeInitializedExec lim oracleLightCoefficientProcedures d
      oracleLightCoefficientStageBody σ σ' t r r' := by
  obtain ⟨ready,hTracked,_⟩ := oracleLightCoefficientStage_withOutput_initialized
    (Q := fun _ => True) h hPack (by
      intro allocated before after ta work known hAlloc hExec hMem hLoc hArgs hKeep hArena
      obtain ⟨final,hTrack⟩ := hTables hAlloc hExec hMem hLoc hArgs hKeep hArena
      exact ⟨final,hTrack,trivial⟩)
  exact ⟨ready,hTracked⟩

end APSPResearch

end

/-! ### merged from `OracleLightRemainderInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Emod

/-- Every offset below the current count has been initialized. The base
comes from the routine's live free-pointer register. -/
private def emodInitializedPrefix (σ : State) (r : Set ℤ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j < σ.loc Count → σ.loc Free+j ∈ r

private theorem emodTableRound_initializedPrefix
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d emodTableRound σ σ' t r r')
    (hCount : 0 ≤ σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    0 ≤ σ'.loc Count ∧ emodInitializedPrefix σ' r' := by
  unfold emodTableRound at h
  cases h with
  | seq hStore hTail =>
    cases hStore
    cases hTail with
    | seq hInc hDouble =>
      cases hInc
      cases hDouble
      simp only [emodInitializedPrefix,Expr.val,Function.update_of_ne
        (show Mult ≠ Count by decide),Function.update_self]
      constructor
      · change 0 ≤ σ.loc Count+1
        omega
      · intro j hj hj'
        change j < σ.loc Count+1 at hj'
        change σ.loc Free+j ∈ insert (σ.loc Free+σ.loc Count) r
        by_cases he : j = σ.loc Count
        · subst j
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hPrefix j hj (by omega))

private theorem emodTable_initializedPrefix
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = emodTable) (hCount : 0 ≤ σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    emodInitializedPrefix σ' r' := by
  unfold emodTable at hCode
  induction h with
  | whileFalse => exact hPrefix
  | whileTrue _ _ _ hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hc,hp⟩ := emodTableRound_initializedPrefix hRound hCount hPrefix
    exact ihTail rfl hc hp
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem emodReduceRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d emodReduceRound σ σ' t)
    (hCount : 0 < σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    OracleNativeInitializedExec lim P d emodReduceRound σ σ' t r r ∧
      0 ≤ σ'.loc Count ∧ emodInitializedPrefix σ' r := by
  unfold emodReduceRound at h ⊢
  cases h with
  | seq hDec hTest =>
    cases hDec with
    | set hs =>
      have hCell : σ.loc Free+(σ.loc Count-1) ∈ r :=
        hPrefix _ (by omega) (by omega)
      refine ⟨OracleNativeInitializedExec.seq (.set hs (by trivial)) ?_,?_⟩
      · cases hTest with
        | iteTrue hSafe hYes hSub =>
          cases hSub with
          | set hSet =>
            exact .iteTrue hSafe hYes (by
              simpa [Cond.le,OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free]
                using hCell) (.set hSet (by
                  simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free] using hCell))
        | iteFalse hSafe hNo hSkip =>
          cases hSkip
          exact .iteFalse hSafe hNo (by
            simpa [Cond.le,OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free]
              using hCell) .skip
      · simp only [Count] at hCount
        cases hTest with
        | iteTrue hSafe hYes hSub =>
          cases hSub
          simp only [emodInitializedPrefix,Expr.val,Op.eval,Count,Rest,Free]
          simp [Function.update_of_ne]
          exact ⟨by omega,fun j hj hlt => hPrefix j hj (by change j < σ.loc 4; omega)⟩
        | iteFalse hSafe hNo hSkip =>
          cases hSkip
          simp only [emodInitializedPrefix,Expr.val,Op.eval,Count,Free]
          simp [Function.update_of_ne]
          exact ⟨by omega,fun j hj hlt => hPrefix j hj (by change j < σ.loc 4; omega)⟩

private theorem emodReduce_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = emodReduce)
    (hPrefix : emodInitializedPrefix σ r) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold emodReduce at hCode
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc (by trivial)
  | whileTrue hs hc hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hr,_,hp⟩ := emodReduceRound_initialized hRound (by exact hc) hPrefix
    exact .whileTrue hs hc (by trivial) hr (ihTail rfl hp)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem oracleRegisterStmtLift
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hc : oracleNativeNoHeapReads (fun _ => false) s = true) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads h (fun _ _ hAllowed _ => Bool.noConfusion hAllowed) hc r

/-- The existing remainder execution first writes the doubling table and
only then reads the entries. No initialized heap is required at entry. -/
theorem oracleLightEmod_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d emodBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d emodBody σ σ' t r r' := by
  unfold emodBody at h ⊢
  cases h with
  | seq hAbs hTail =>
    obtain ⟨r₁,hAbs'⟩ := oracleRegisterStmtLift (r := r) hAbs (by decide)
    cases hTail with
    | seq hCount hTail =>
      cases hCount with
      | set hs =>
        have hCount' := OracleNativeInitializedExec.set (P := P) (d := d) (x := Count) (r := r₁) hs (by trivial)
        cases hTail with
        | seq hMult hTail =>
          cases hMult with
          | set hm =>
            have hMult' := OracleNativeInitializedExec.set (P := P) (d := d) (x := Mult) (r := r₁) hm (by trivial)
            cases hTail with
            | seq hTable hTail =>
              obtain ⟨r₂,hTable'⟩ := oracleRegisterStmtLift (r := r₁) hTable (by decide)
              have hInit := emodTable_initializedPrefix hTable' rfl (by change (0 : ℤ) ≤ 0; decide)
                (fun j hj hlt => by
                  change j < 0 at hlt
                  omega)
              cases hTail with
              | seq hReduce hSign =>
                have hReduce' := emodReduce_initialized hReduce rfl hInit
                obtain ⟨r₃,hSign'⟩ := oracleRegisterStmtLift (r := r₂) hSign (by decide)
                exact ⟨r₃,.seq hAbs' (.seq hCount' (.seq hMult' (.seq hTable' (.seq hReduce' hSign'))))⟩

end APSPResearch

end

/-! ### merged from `SelectorLowRawHeapReentry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- Interpret the raw heap only on addresses that the Light compiler
relates. Clear the abstract, unreachable tail to satisfy boundedness. -/
def selectorLowReentryHeap {w : ℕ} (space : ℕ) (raw : ℤ → BitVec w) (i : ℕ) : ℤ :=
  if i < space then (raw (i : ℤ)).toInt else 0

theorem selectorLowReentryHeap_read {w space i : ℕ} (raw : ℤ → BitVec w) (hi : i < space) :
    selectorLowReentryHeap space raw i = (raw (i : ℤ)).toInt := if_pos hi

theorem selectorLowRawBoundedStart {w : ℕ} (S : Setting w)
    {depth pos stack : ℕ} {stmt : Stmt} {state : State} {initial raw : ℤ → BitVec w}
    (hFrame : Framed S.toSizes state stack initial)
    (hNegative : ∀ z : ℤ, z < 0 → raw z = initial z)
    (hAt : CodeAt S.code pos (compileStmt S.toCodeLayout stmt pos))
    (hBelow : pos+stmt.size S.F ≤ S.disp) (hWidth : stmt.width ≤ S.F)
    (hLoc : ∀ i, |state.loc i| ≤ S.lim.word)
    (hWords : ∀ i < S.lim.space, |(raw (i : ℤ)).toInt| ≤ S.lim.word)
    (hRoom : stack+S.F+(S.F+1)*(S.lim.depth-depth) ≤ S.Q) :
    Start S depth stmt {state with mem := selectorLowReentryHeap S.lim.space raw} pos stack raw := by
  refine ⟨oracleRawFrame_reenter hFrame _ (fun z hz _ => hNegative z hz) ?_,
    hAt,hBelow,hWidth,⟨hLoc,?_⟩,hRoom⟩
  · intro i hi
    rw [selectorLowReentryHeap_read raw hi,BitVec.ofInt_toInt]
  · intro i
    change |selectorLowReentryHeap S.lim.space raw i| ≤ S.lim.word
    by_cases hi : i < S.lim.space
    · rw [selectorLowReentryHeap_read raw hi]
      exact hWords i hi
    · have hNonneg : 0 ≤ S.lim.word := (abs_nonneg (state.loc 0)).trans (hLoc 0)
      simpa [selectorLowReentryHeap,hi] using hNonneg

end APSPResearch

end

-- ported by pkg/scripts/port.py

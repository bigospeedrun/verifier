import Submission.M31
import Submission.M32
import Submission.M36
import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M5
import Submission.M63
import Submission.M66
import Submission.M70
import Submission.M71
import Submission.M73

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleWalshHostPhaseBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate Filter
open scoped Matrix

/-- The actual host chooses its prime floor using the input bit length.
Its accumulated modulus fits the geometry assumptions of the packed oracle. -/
theorem walshHostTrialModulus_bounds (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) {ε : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ U, 1 ≤ U → 3*U ≤ n^degree →
      let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U)
        (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (n : ℝ)^phase ≤ factors.prod ∧ (factors.prod : ℝ) ≤ (n : ℝ)^(phase+ε) ∧
          factors.prod ≤ n := by
  filter_upwards [fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation hε,
    eventually_ge_atTop (1 : ℕ)] with n hPhase hn
  intro U hU hDegree floor factors hLen hPool phase
  obtain ⟨hLo,hHi⟩ := hPhase (3*U) hDegree (by omega) factors hLen hPool
  refine ⟨hLo,hHi,?_⟩
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    unfold phase
    calc
      _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hLen)
          (by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
      _ = _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : phase+ε ≤ 1 := by norm_num [fullFoldWitnessBlockExponent] at hPhaseMax; linarith
  have h := hHi.trans (Real.rpow_le_rpow_of_exponent_le hnR hExp)
  rw [Real.rpow_one] at h
  exact_mod_cast h

/-- Translation tables for an actual host trial fit the saved encoder
allowance uniformly over polynomially bounded input weights. -/
theorem walshHostAxisTranslationsFuel_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (tables : WitnessAxisTranslations x hp),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ fullFoldWitnessBlock n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
            fullFoldWitnessPrimeRounds))) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (tables.fuel : ℝ) ≤ K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  let ε : ℝ := 1/1000
  let D : ℝ := (2/Real.log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 2 (show 0 < ε by norm_num [ε])).eventuallyLE
  refine ⟨69120000*D,by positivity,?_⟩
  filter_upwards [walshHostTrialModulus_bounds threshold inflation degree hThreshold hInflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε]),
    hLog,eventually_ge_atTop (2 : ℕ)] with n hMod hLog hn
  intro x hp factors tables hx hU hDegree hs hBlock hProd hLen hPool phase
  obtain ⟨_,hModPow,hModN⟩ := hMod x.U hU hDegree factors hLen hPool
  have hnX : 0 < x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hSize := fullFoldWitnessBlock_bounds (show 1 ≤ n by omega)
  have hsN : x.s ≤ x.n := by rw [hx]; exact hBlock.trans hSize.2.2.2
  have hpN : x.p ≤ x.n^2 := by
    rw [hx]
    exact hProd.trans (hModN.trans (by nlinarith))
  have hNative := walshUnitAllAxisTranslationsTime_le (index := tables.index) hp hnX hs hsN hpN
    tables.good tables.matrix tables.cap tables.requestBits tables.certified
  change tables.fuel ≤ _ at hNative
  have hP : (x.p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans hModPow
  have hS : (x.s : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hBlock : (x.s : ℝ) ≤ fullFoldWitnessBlock n).trans hSize.2.1
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have hLog' : (Real.log n)^2 ≤ (n : ℝ)^ε := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hPos.le ε)] using hLog
  have hLsq : (Nat.log 2 n+1 : ℝ)^2 ≤ D*(n : ℝ)^ε := calc
    _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hL _
    _ = D*(Real.log n)^2 := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLog' hD
  have hEta : (0 : ℝ) ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPhase0 : 0 ≤ phase := mul_nonneg hEta (by positivity)
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    have h := mul_le_mul_of_nonneg_left (show (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds by
      exact_mod_cast hLen) hEta
    norm_num [phase,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    exact h
  rw [hx] at hNative
  calc
    _ ≤ 17280000*(n : ℝ)^2*(x.s : ℝ)^2*(x.p : ℝ)^3*(Nat.log 2 n+1 : ℝ)^2 := by
      exact_mod_cast hNative
    _ ≤ 17280000*(n : ℝ)^2*(2*(n : ℝ)^fullFoldWitnessBlockExponent)^2*
          ((n : ℝ)^(phase+ε))^3*(D*(n : ℝ)^ε) := by gcongr
    _ = 69120000*D*(n : ℝ)^(2+2*fullFoldWitnessBlockExponent+3*phase+4*ε) := by
      have hExp : (2+2*fullFoldWitnessBlockExponent+3*phase+4*ε : ℝ) =
          2+fullFoldWitnessBlockExponent*2+(phase+ε)*3+ε := by ring
      have hR : (n : ℝ)^(2+2*fullFoldWitnessBlockExponent+3*phase+4*ε) =
          (n : ℝ)^2*((n : ℝ)^fullFoldWitnessBlockExponent)^2*((n : ℝ)^(phase+ε))^3*(n : ℝ)^ε := by
        rw [hExp,Real.rpow_add hPos,Real.rpow_add hPos,Real.rpow_add hPos,Real.rpow_two]
        rw [← Real.rpow_mul_natCast hPos.le fullFoldWitnessBlockExponent 2,
          ← Real.rpow_mul_natCast hPos.le (phase+ε) 3]
        norm_num
      rw [hR,mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) (by positivity)
      have h := walshAllAxisTranslationRate_le_saved phase hPhase0 hPhaseMax
      linarith [show 4*ε ≤ (1:ℝ)/100 by norm_num [ε]]

theorem selectorLowChannels_of_phase {x : OracleInst} {index threshold : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (A phase : ℝ) (hA : 0 ≤ A) (hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (ht : 0 < threshold) (hhalf : threshold-1 ≤ (oracleUnitPackedLayout x index hp).middleBits)
    (hratio : ((threshold-1 : ℕ) : ℝ)/(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ) ≤
      (8024864471460624/10^17 : ℝ)) :
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    ((lowRunChannels (oracleUnitPackedLayout x index hp).middleBits threshold).card : ℝ) ≤
      (threshold : ℝ)*(8*A)^ψ*(x.n : ℝ)^((fullFoldWitnessBlockExponent+phase)*ψ) := by
  intro ψ
  let M := (oracleUnitPackedLayout x index hp).middleBits
  have hψ : 0 ≤ ψ := by
    unfold ψ binomialEntropy
    simp only [div_one, one_mul]
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have he := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      neg_mul, sub_eq_add_neg] using he
  have hnR : (0 : ℝ) < x.n := by exact_mod_cast (show 0 < x.n by omega)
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

theorem selectorLowScheduleCount_of_phase {Job : Type*} {x : OracleInst}
    (hp : 0 < x.p) (hn : 2 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (hpn : x.p ≤ x.n^2) (A phase : ℝ) (hA : 0 ≤ A)
    (hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (calls : Finset Job) (index threshold : Job → ℕ) (C baseRate : ℝ)
    (hcount : (calls.card : ℝ) ≤ C*(x.n : ℝ)^baseRate)
    (ht : ∀ j ∈ calls, 0 < threshold j)
    (hhalf : ∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits)
    (hratio : ∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
      (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)) :
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    (∑ j ∈ calls, ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ)) ≤
      (C*(14*(2/Real.log 2))*(8*A)^ψ)*(x.n : ℝ)^(baseRate+(fullFoldWitnessBlockExponent+phase)*ψ)*Real.log x.n := by
  intro ψ
  let L := Nat.log 2 x.n+1
  let exponent := (fullFoldWitnessBlockExponent+phase)*ψ
  let D := (14*(2/Real.log 2))*(8*A)^ψ
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < x.n := zero_lt_one.trans_le hnR
  have hsn : x.s ≤ x.n := hblock.trans (fullFoldWitnessBlock_bounds hn1).2.2.2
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
      selectorLowChannels_of_phase hp hn1 hs hblock A phase hA hpR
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

theorem selectorHostLowEntryFuel_le {Job : Type*} (thresholdGuard inflation degree : ℕ)
    (hcut : 2 ≤ thresholdGuard) (hinflation : 1 ≤ inflation) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ fullFoldWitnessBlock n → x.p ≤ factors.prod →
        factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard thresholdGuard inflation (3*x.U) (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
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
          (calls.card : ℝ) ≤ C*(n : ℝ)^(3-b) →
          (∑ j ∈ calls, (selectorLowEntryTime
            (Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits))
            (threshold j) (len j) : ℝ)) ≤
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) := by
  let ε : ℝ := 1/10^14
  let δ : ℝ := 1/10^13
  let ψ := binomialEntropy 1 (8024864471460624/10^17)
  let C' := C*(14*(2/Real.log 2))*(8 : ℝ)^ψ
  let K := C'*(137200*(2/Real.log 2)^3)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hδ2 : 0 < δ/2 := half_pos (by norm_num [δ])
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ2).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hHost := walshHostTrialModulus_bounds thresholdGuard inflation degree hcut hinflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε])
  refine ⟨K,hK,?_⟩
  filter_upwards [hlogNat,hHost,eventually_ge_atTop (2 : ℕ),
    selectorLowEntryScheduleFuel_le (Job := Job) C' (δ/2) hC' hδ2] with n hnLog hHost hn hfuel
  intro x hp factors hx hU hDegree hs hblock hmodulus hlen hpool calls index threshold len ht hhalf hratio hc horder b η phase hcount
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnLog' : Real.log n ≤ (n : ℝ)^(δ/2) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hnLog)
  obtain ⟨_,hModPow,hModN⟩ := hHost x.U hU hDegree factors hlen hpool
  have hpn : x.p ≤ n^2 := hmodulus.trans (hModN.trans (by nlinarith))
  have hpR : (x.p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    (by exact_mod_cast hmodulus : (x.p : ℝ) ≤ factors.prod).trans hModPow
  have hphase0 : 0 ≤ phase := by unfold phase η b fullFoldWitnessBlockExponent; positivity
  let rate := (3-b)+(b+phase+ε)*ψ
  have hrows := selectorLowScheduleCount_of_phase hp (by omega) hs (by simpa only [hx] using hblock)
    (by simpa only [hx] using hpn) 1 (phase+ε) (by norm_num)
    (by rw [hx,one_mul]; exact hpR) calls index threshold C (3-b)
    (by simpa only [hx] using hcount) ht hhalf hratio
  dsimp only at hrows
  rw [hx] at hrows
  simp only [mul_one, ← add_assoc] at hrows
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
  have hrate := selectorLowChannelRate_le_saved phase 0 hphase0
  have hψ : ψ ≤ 1 := by
    unfold ψ binomialEntropy
    simp only [div_one, one_mul]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      neg_mul, sub_eq_add_neg] using (Real.binEntropy_le_log_two (p := (8024864471460624/10^17 : ℝ)))
  have hεψ : ε*ψ ≤ ε := by nlinarith [show 0 ≤ ε by norm_num [ε]]
  dsimp [rate]
  rw [show (b+phase+ε)*ψ = (b+phase)*ψ+ε*ψ by ring]
  have hη : η+δ+ε ≤ (1 : ℝ)/(2*10^12) := by
    norm_num [η,b,δ,ε,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  simp only [sub_zero] at hrate
  change 3-b+(b+phase)*ψ ≤ 3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩ at hrate
  change 3-b+((b+phase)*ψ+ε*ψ)+δ/2+δ/2 ≤
    3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)
  have hExtra : ε*ψ+δ ≤ -η+1/(2*10^12) := calc
    _ ≤ ε+δ := add_le_add hεψ le_rfl
    _ = η+δ+ε-η := by ring
    _ ≤ 1/(2*10^12)-η := sub_le_sub_right hη η
    _ = _ := by ring
  calc
    _ = (3-b+(b+phase)*ψ)+(ε*ψ+δ) := by ring
    _ ≤ _ := (add_le_add hrate hExtra).trans_eq (by ring)

/-- The raw cached encoder fits term seven for the native host's
input-dependent prime floors. -/
theorem walshHostRawPackedTrialTablesFuel_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
            fullFoldWitnessPrimeRounds))) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (walshRawPackedTrialTablesTime x hp : ℝ) ≤ K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  let ε : ℝ := 1/1000
  obtain ⟨K,N,hK,hBatch⟩ := oracleWalshNativeLeftBatchFuel_of_volume 2 (by norm_num)
  obtain ⟨B,hB,hCache⟩ := walshTrialCacheTime_polynomial_weights 1 degree (by norm_num) (by positivity)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop N)
  refine ⟨10*K+B+2410,by positivity,?_⟩
  filter_upwards [walshHostTrialModulus_bounds threshold inflation degree hThreshold hInflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε]),
    hLarge,eventually_ge_atTop (1 : ℕ)] with n hMod hLarge hn
  intro x hp factors hx hU hDegree hs hsN hProd hLen hPool phase
  obtain ⟨_,hModP,hModN⟩ := hMod x.U hU hDegree factors hLen hPool
  have hN : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hpN : x.p ≤ n := hProd.trans hModN
  let layout := oracleUnitPackedLayout x 0 hp
  let bits := layout.outerBits
  let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  have hEta : (0 : ℝ) ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPhase0 : 0 ≤ phase := mul_nonneg hEta (by positivity)
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    have h := mul_le_mul_of_nonneg_left
      (show (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds by exact_mod_cast hLen) hEta
    norm_num [phase,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    exact h
  have hPsmall : (x.p : ℝ) ≤ (n : ℝ)^(1/20 : ℝ) := calc
    _ ≤ (factors.prod : ℝ) := by exact_mod_cast hProd
    _ ≤ (n : ℝ)^(phase+ε) := hModP
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      norm_num [fullFoldWitnessBlockExponent] at hPhaseMax
      unfold ε
      linarith
  have hSide : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have hOuter := layout.outerFits
  change x.n*layout.side ≤ 2^bits at hOuter
  have hRow : x.n ≤ 2^bits := (Nat.le_mul_of_pos_right _ layout.sidePos).trans hOuter
  have hSideFits : layout.side ≤ 2^bits :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < x.n)).trans hOuter
  have hSquare : x.p ≤ 2^(2*bits) := by
    rw [two_mul,pow_add]
    exact layout.squareFits.trans (Nat.mul_le_mul hSideFits hSideFits)
  have hPad := (oracleUnitPackedLayout_volume (x := x) (index := 0) (by omega) hs hp).1.le
  change 2^bits ≤ 2*x.n*layout.side at hPad
  have hVolN : x.n*x.p*2^bits ≤ 2*n^2*x.p^2 := calc
    _ ≤ x.n*x.p*(2*x.n*x.p) := Nat.mul_le_mul_left _ (hPad.trans (Nat.mul_le_mul_left _ hSide))
    _ = _ := by rw [hx]; ring
  have hVol : ((x.n*x.p*2^bits : ℕ) : ℝ) ≤ 2*(n : ℝ)^(21/10 : ℝ) := calc
    _ ≤ 2*(n : ℝ)^2*(x.p : ℝ)^2 := by exact_mod_cast hVolN
    _ ≤ 2*(n : ℝ)^2*((n : ℝ)^(1/20 : ℝ))^2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast ((n : ℝ)^(1/20 : ℝ)) 2, ← Real.rpow_mul hPos.le,
        ← Real.rpow_natCast (n : ℝ) 2,mul_assoc,← Real.rpow_add hPos]
      norm_num
  have hLeft := hBatch x.n x.p bits phase hN hp (by simpa only [hx] using hLarge) hPhase0 hRow
    (by simpa only [hx] using hVol)
  change (walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) ≤ _ at hLeft
  rw [hx] at hLeft
  have hRight : (walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ) ≤ 4*K*(n : ℝ)^rate := by
    have h := oracleWalshRightBatchTime_le_left (jobs := x.n*x.p) hRow hSquare
    exact (by exact_mod_cast h : _ ≤ 4*(walshLeftBatchTime (x.n*x.p) x.n bits : ℝ)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [hx] using hLeft) (by norm_num))
  have hRate : (21/10 : ℝ) ≤ rate := by
    have h := savedHighEncoder_volumeExponent hPhase0
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    linarith only [h]
  have hNpow : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num at hRate ⊢; linarith)
  have hNpow1 : (n : ℝ) ≤ (n : ℝ)^rate :=
    (le_self_pow₀ hnR (by decide : 2 ≠ 0)).trans hNpow
  have hDesc : ((x.n*x.p : ℕ) : ℝ) ≤ (n : ℝ)^rate := by
    have h : x.n*x.p ≤ n^2 := by rw [hx,pow_two]; gcongr
    exact (by exact_mod_cast h : _ ≤ (n : ℝ)^2).trans hNpow
  have hInv := walshNativeInverseSetupTime_le hp
  have hInvR :
      ((powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65 : ℕ) : ℝ) ≤
      400*(n : ℝ)^rate := by
    have h : 400*x.p^2 ≤ 400*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpN _)
    exact (by exact_mod_cast hInv.trans h : _ ≤ 400*(n : ℝ)^2).trans
      (mul_le_mul_of_nonneg_left hNpow (by norm_num))
  have hNative := walshNativeFixedTrialEncoderFuel_le x (by omega) hs hp
  have hNativeR : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤ (10*K+1110)*(n : ℝ)^rate := by
    have h : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤
        2*(walshLeftBatchTime (x.n*x.p) x.n bits : ℝ)+
        2*(walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ)+710*((x.n*x.p : ℕ) : ℝ)+
        ((powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65 : ℕ) : ℝ) := by
      exact_mod_cast hNative
    have hl : (walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) ≤ K*(n : ℝ)^rate := by
      simpa only [hx] using hLeft
    linarith only [h,hl,hRight,hDesc,hInvR]
  have hWeight : ((x.U+1 : ℕ) : ℝ) ≤ 1*(n : ℝ)^(degree : ℝ) := by
    rw [Real.rpow_natCast,one_mul]
    exact_mod_cast (show x.U+1 ≤ n^degree by omega)
  have hCacheR := hCache n x.U hn hWeight
  have hCacheRate := hCacheR.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) hB)
  have hPgeom : x.p ≤ x.n^2 := by rw [hx]; nlinarith
  have hRaw := walshRawPackedTrialTablesTime_le x hp (by omega) hs (by omega) hPgeom
  unfold walshCachedTrialTablesTime at hRaw
  have hRawR : (walshRawPackedTrialTablesTime x hp : ℝ) ≤
      ((walshTrialCacheTime n x.U+40 : ℕ) : ℝ)+(walshNativeFixedTrialEncoderFuel x hp : ℝ)+
        100+1200*(n : ℝ) := by
    rw [hx] at hRaw
    push_cast at hRaw ⊢
    exact_mod_cast (show walshRawPackedTrialTablesTime x hp ≤
      (walshTrialCacheTime n x.U+40)+walshNativeFixedTrialEncoderFuel x hp+100+1200*n by omega)
  have hOne : (1 : ℝ) ≤ (n : ℝ)^rate := hnR.trans hNpow1
  change _ ≤ (10*K+B+2410)*(n : ℝ)^rate
  linarith only [hRawR,hNativeR,hCacheRate,hOne,hNpow1]

/-- Sum the oracle's eleven operations at each input-dependent host phase. -/
theorem walshHostLCMWeightedOracleWork_le {Job : Type*} (slots threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation)
    (otherC routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ)
        (low : WitnessLowRequests x hp Job slots) (translations : WitnessAxisTranslations x hp)
        (routing : WitnessSparseHighRoute) (quotients : WitnessHighQuotientSchedule routing)
        (H : ℕ) (tables : Finset (ℕ × ℕ)),
        (∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) →
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s = fullFoldWitnessBlock n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
        H ≤ 6*(Nat.log 2 n+1) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := η*(factors.length : ℝ)
        routing.Priced n degree routeC phase → quotients.Priced n degree routeC phase →
        ∀ (other : Fin (savedFullFoldPhaseSavings phase).length → ℝ),
          (∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12))) →
          (∑ term, if term.val = 2 then ((walshNormalizeLCMTime x.len x.s H
              (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
              ∑ j ∈ tables, walshRedistributionWeightSetupTime j.1 j.2
                (2^(10*j.2)) (walshRedistributionWeightBits j.2) : ℕ) : ℝ)
            else if term.val = 5 then other term + ((routing.fuel+quotients.fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime x hp + translations.fuel : ℕ) : ℝ)
            else if term.val = 8 then (low.fuel : ℝ) else other term) ≤
          ∑ term : Fin (savedFullFoldPhaseSavings phase).length,
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12)) := by
  obtain ⟨Kenc,hEnc,hEncoder⟩ := walshHostRawPackedTrialTablesFuel_le threshold inflation degree hThreshold hInflation
  obtain ⟨Ktrans,hTrans,hTranslation⟩ := walshHostAxisTranslationsFuel_le threshold inflation degree hThreshold hInflation
  obtain ⟨Klow,hLow,hLowFuel⟩ := selectorHostLowEntryFuel_le (Job := Job)
    threshold inflation degree hThreshold hInflation (2*slots) (by positivity)
  obtain ⟨Knorm,hNorm,hNormalize⟩ := walshWitnessLCMNormalizeWithWeightsFuel_le (Table := ℕ × ℕ) 8
  obtain ⟨Kroute,hRoute,hRouting⟩ := walshWitnessSparseHighReadsFuel_le degree routeC hRouteC
  let K := max (Kenc+Ktrans) (max Klow (max Knorm (otherC+Kroute)))
  have hK : 0 ≤ K := (add_nonneg hEnc hTrans).trans (le_max_left ..)
  have hKenc : Kenc+Ktrans ≤ K := le_max_left ..
  have hKlow : Klow ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKnorm : Knorm ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hKroute : otherC+Kroute ≤ K :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hKother : otherC ≤ K := (le_add_of_nonneg_right hRoute).trans hKroute
  refine ⟨K,hK,?_⟩
  filter_upwards [hEncoder,hTranslation,hLowFuel,hNormalize,hRouting,eventually_ge_atTop (2 : ℕ)] with
    n hEncoder hTranslation hLowFuel hNormalize hRouting hn
  intro x hp factors low translations routing quotients H tables hTables hx hU hDegree hs hBlock hProd
    hLen hPool hH η phase hPricedRoute hPricedQuot other hOther
  have hnX : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsN : x.s ≤ n := hBlock.le.trans (fullFoldWitnessBlock_bounds (by omega : 1 ≤ n)).2.2.2
  have hη : 0 ≤ η := by dsimp [η]; norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hphase : 0 ≤ phase := mul_nonneg hη (by positivity)
  apply Finset.sum_le_sum
  intro term _
  by_cases h2 : term.val = 2
  · have he : term = ⟨2, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h2
    subst term
    simp only [if_pos h2]
    exact (hNormalize x phase H tables Prod.fst Prod.snd hx hBlock hH
      (walshRedistributionWeightInventory_card_le hn tables hTables) (fun j hj => (hTables j hj).2)).trans
      (mul_le_mul_of_nonneg_right hKnorm (by positivity))
  · by_cases h5 : term.val = 5
    · have he : term = ⟨5, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h5
      subst term
      simp only [if_neg h2,if_pos h5]
      have h := hRouting routing quotients phase hphase hPricedRoute hPricedQuot
      have h' : (((routing.fuel+quotients.fuel : ℕ)) : ℝ) ≤ Kroute*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨5, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) := by
        refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hRoute)
        unfold savedHighSparsePerTrialReadExponent η
        linarith
      have hRest := hOther ⟨5, by simp [savedFullFoldPhaseSavings]⟩ h2
        (by change (5 : ℕ) ≠ 7; decide) (by change (5 : ℕ) ≠ 8; decide)
      exact (add_le_add hRest h').trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hKroute (by positivity))
    · by_cases h7 : term.val = 7
      · have he : term = ⟨7, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h7
        subst term
        simp only [if_neg h2,if_neg h5,if_pos h7,Nat.cast_add]
        have hE := hEncoder x hp factors hx hU hDegree hs hsN hProd hLen hPool
        have hT := hTranslation x hp factors translations hx hU hDegree hs hBlock.le hProd hLen hPool
        change (walshRawPackedTrialTablesTime x hp : ℝ) ≤ Kenc*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-η) at hE
        change (translations.fuel : ℝ) ≤ Ktrans*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-η) at hT
        refine (add_le_add hE hT).trans ?_
        rw [← add_mul]
        exact mul_le_mul hKenc (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
          (by positivity) hK
      · by_cases h8 : term.val = 8
        · have he : term = ⟨8, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h8
          subst term
          simp only [if_neg h2,if_neg h5,if_neg h7,if_pos h8]
          have hCount := low.card_le hnX
          rw [hx] at hCount
          have h := hLowFuel x hp factors hx hU hDegree hs hBlock.le hProd hLen hPool
            low.calls low.index low.threshold low.len low.thresholdPos low.thresholdHalf
            low.thresholdRate low.thresholdFits low.order hCount
          rw [WitnessLowRequests.fuel,Nat.cast_sum]
          exact h.trans (mul_le_mul_of_nonneg_right hKlow (by positivity))
        · simp only [if_neg h2,if_neg h5,if_neg h7,if_neg h8]
          exact (hOther term h2 h7 h8).trans (mul_le_mul_of_nonneg_right hKother (by positivity))

/-- Sizes, schedules and charges for the concrete invocation consumed by
the host reduction. The larger operations enter through their own cost
entries in the phase ledger. -/
structure WalshHostOracleWork (Job : Type*) (degree slots n U : ℕ)
    (factors : List ℕ) (otherC routeC : ℝ) where
  x : OracleInst
  size_eq : x.n = n
  weight_eq : x.U = U
  block_pos : 0 < x.s
  block_eq : x.s = fullFoldWitnessBlock n
  modulus_eq : x.p = factors.prod
  modulus_pos : 0 < x.p
  low : WitnessLowRequests x modulus_pos Job slots
  translations : WitnessAxisTranslations x modulus_pos
  routing : WitnessSparseHighRoute
  quotients : WitnessHighQuotientSchedule routing
  privateCount : ℕ
  private_le : privateCount ≤ 6*(Nat.log 2 n+1)
  tables : Finset (ℕ × ℕ)
  table_bounds : ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)
  route_priced : routing.Priced n degree routeC
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))
  quotients_priced : quotients.Priced n degree routeC
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))
  other : Fin (savedFullFoldPhaseSavings
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length → ℕ
  other_priced : ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 →
    (other term : ℝ) ≤ otherC*(n : ℝ)^(3-(savedFullFoldPhaseSavings
      (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).get term-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12))

noncomputable def WalshHostOracleWork.fuel {Job : Type*} {degree slots n U : ℕ}
    {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) : ℕ :=
  ∑ term, if term.val = 2 then walshNormalizeLCMTime work.x.len work.x.s work.privateCount
      (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
        ∑ j ∈ work.tables, walshRedistributionWeightSetupTime j.1 j.2
          (2^(10*j.2)) (walshRedistributionWeightBits j.2)
    else if term.val = 5 then work.other term+(work.routing.fuel+work.quotients.fuel)
    else if term.val = 7 then walshRawPackedTrialTablesTime work.x work.modulus_pos+work.translations.fuel
    else if term.val = 8 then work.low.fuel else work.other term

/-- Uniform work certificates for the host calls dispatched to a
particular evaluator. -/
def WalshHostWorkBound (Job : Type*) (time : List ℕ → ℕ) (runModulus : ℕ → Prop) : Prop :=
  ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots : ℕ) (otherC routeC : ℝ), 0 ≤ routeC ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
          runModulus factors.prod →
          ∃ work : WalshHostOracleWork Job degree slots n U factors otherC routeC,
            time [n,U,s,factors.prod] ≤ work.fuel

/-- Add a fixed per-call cost to the ordinary phase-3 ledger entry. The
phase-3 exponent is uniformly positive throughout the prime schedule, so
the extra constant is paid by increasing the common coefficient. -/
noncomputable def WalshHostOracleWork.addPhaseThreeCost {Job : Type*} {degree slots n U : ℕ}
    {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) (cost : ℕ)
    (hLen : factors.length ≤ fullFoldWitnessPrimeRounds) (hN : 1 ≤ n) :
    WalshHostOracleWork Job degree slots n U factors (otherC + cost) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then work.other term + cost else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hRate : 0 ≤ 3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hN
    have hPow : 1 ≤ (n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
      Real.one_le_rpow hn hRate
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hCost : (cost : ℝ) ≤ (cost : ℝ)*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
        calc
          (cost : ℝ) = (cost : ℝ)*1 := by ring
          _ ≤ (cost : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
            mul_le_mul_of_nonneg_left hPow (by positivity)
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCost
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))
/-- A uniform fixed overhead on each scheduled call can be added to a
`WalshHostWorkBound` without changing its modulus domain. -/
theorem walshHostWorkBound_addFixedOverhead {Job : Type*} {time : List ℕ → ℕ}
    {runModulus : ℕ → Prop} (hWork : WalshHostWorkBound Job time runModulus)
    (cost : ℕ) : WalshHostWorkBound Job (fun pars => time pars + cost) runModulus := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRoute,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+cost,routeC,hRoute,?_⟩
  filter_upwards [hWork,eventually_ge_atTop (2 : ℕ)] with n hWork hn
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  refine ⟨work.addPhaseThreeCost cost hLen (by omega),?_⟩
  have hFuel : work.fuel + cost = (work.addPhaseThreeCost cost hLen (by omega)).fuel := by
    classical
    let i3 : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length :=
      ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩
    have hsum : (∑ term : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length,
          if term = i3 then cost else 0) = cost := by
      rw [Finset.sum_eq_single i3]
      · simp [i3]
      · intro term hmem hne
        simp [hne]
      · simp [i3]
    unfold WalshHostOracleWork.fuel
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro term hmem
    by_cases h3 : term.val = 3
    · have hEq : term = i3 := Fin.ext h3
      subst term
      simp [i3, WalshHostOracleWork.addPhaseThreeCost]
    · have hNe : term ≠ i3 := by
        intro heq
        apply h3
        have := congrArg Fin.val heq
        simpa [i3] using this
      simp only [hNe, ite_false]
      simp [WalshHostOracleWork.addPhaseThreeCost, h3]
  rw [← hFuel]
  exact Nat.add_le_add_right hTime cost

/-- Charge a linear-in-input-size pass to phase ledger entry 3. This is
the rate needed by workspace initialization and other per-vertex passes. -/
noncomputable def WalshHostOracleWork.addPhaseThreeLinearCost {Job : Type*}
    {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (coefficient : ℕ) (hLen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hN : 1 ≤ n) : WalshHostOracleWork Job degree slots n U factors
      (otherC + coefficient) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then work.other term + coefficient*n else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hRate : 1 ≤ 3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hN
    have hPow : (n : ℝ) ≤ (n : ℝ)^
        (3-(savedFullFoldPhaseSavings phase).get
          ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn hRate
      simpa only [Real.rpow_one] using h
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hCostR : ((coefficient*n : ℕ) : ℝ) ≤ (coefficient : ℝ)*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get
            ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
        have hc : (coefficient : ℝ) ≥ 0 := by positivity
        push_cast
        calc
          (coefficient : ℝ)*(n : ℝ) ≤ (coefficient : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get
                ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
            mul_le_mul_of_nonneg_left hPow hc
          _ = (coefficient : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get
                ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := rfl
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCostR
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))

/-- A linear pass over the vertex universe can be added to every scheduled
host call and paid for by phase 3. -/
theorem walshHostWorkBound_addLinearInputPass {Job : Type*} {time : List ℕ → ℕ}
    {runModulus : ℕ → Prop} (hWork : WalshHostWorkBound Job time runModulus)
    (coefficient : ℕ) :
    WalshHostWorkBound Job
      (fun pars => time pars + coefficient*(pars[0]?.getD 0)) runModulus := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRoute,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+coefficient,routeC,hRoute,?_⟩
  filter_upwards [hWork,eventually_ge_atTop (1 : ℕ)] with n hWork hn
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  refine ⟨work.addPhaseThreeLinearCost coefficient hLen (by omega),?_⟩
  have hFuel : work.fuel + coefficient*n =
      (work.addPhaseThreeLinearCost coefficient hLen (by omega)).fuel := by
    classical
    let i3 : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length :=
      ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩
    have hsum : (∑ term : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length,
          if term = i3 then coefficient*n else 0) = coefficient*n := by
      rw [Finset.sum_eq_single i3]
      · simp [i3]
      · intro term hmem hne
        simp [hne]
      · simp [i3]
    unfold WalshHostOracleWork.fuel
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro term hmem
    by_cases h3 : term.val = 3
    · have hEq : term = i3 := Fin.ext h3
      subst term
      simp [i3, WalshHostOracleWork.addPhaseThreeLinearCost]
    · have hNe : term ≠ i3 := by
        intro heq
        apply h3
        have := congrArg Fin.val heq
        simpa [i3] using this
      simp only [hNe, ite_false]
      simp [WalshHostOracleWork.addPhaseThreeLinearCost, h3]
  change time [n,U,s,factors.prod] + coefficient*n ≤ _
  rw [← hFuel]
  exact Nat.add_le_add_right hTime (coefficient*n)

/-- A quadratic scan with one input-length logarithm fits the phase-3
allowance. The positive fixed exponent slack absorbs the logarithm. -/
noncomputable def WalshHostOracleWork.addPhaseThreeQuadraticLogCost {Job : Type*}
    {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (coefficient : ℕ) (hLen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hN : 2 ≤ n)
    (hL : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^(1/10^14 : ℝ)) :
    WalshHostOracleWork Job degree slots n U factors
      (otherC + (coefficient : ℝ)*(2/Real.log 2)) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then
    work.other term + coefficient*n^2*(Nat.log 2 n+1) else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    let δ : ℝ := 1/10^14
    have hRate : 2+δ ≤ 3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase,δ]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hPow : (n : ℝ)^(2+δ) ≤ (n : ℝ)^
        (3-(savedFullFoldPhaseSavings phase).get
          ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
      Real.rpow_le_rpow_of_exponent_le hn hRate
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hN1 : 1 ≤ n := by omega
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN1
      have hnPos : (0 : ℝ) < n := by linarith
      have hCost : ((coefficient*n^2*(Nat.log 2 n+1) : ℕ) : ℝ) ≤
          (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(2+δ) := by
        push_cast
        have hL' : (Nat.log 2 n : ℝ)+1 ≤ (2/Real.log 2)*(n : ℝ)^δ := by
          simpa only [Nat.cast_add,Nat.cast_one] using hL
        calc
          (coefficient : ℝ)*(n : ℝ)^2*((Nat.log 2 n : ℝ)+1) ≤
              (coefficient : ℝ)*(n : ℝ)^2*((2/Real.log 2)*(n : ℝ)^δ) := by
            exact mul_le_mul_of_nonneg_left hL' (by positivity)
          _ = (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(2+δ) := by
            rw [Real.rpow_add hnPos]
            rw [Real.rpow_two]
            ring
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      have hCost' : ((coefficient*n^2*(Nat.log 2 n+1) : ℕ) : ℝ) ≤
          (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(
            3-(savedFullFoldPhaseSavings phase).get
              ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
              fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
        hCost.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCost'
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))

/-- Per-call quadratic scan overhead with one logarithmic factor is
absorbed into phase 3, uniformly over all prefix phases. -/
theorem walshHostWorkBound_addQuadraticLogPass {Job : Type*} {time : List ℕ → ℕ}
    {runModulus : ℕ → Prop} (hWork : WalshHostWorkBound Job time runModulus)
    (coefficient : ℕ) : WalshHostWorkBound Job
      (fun pars => time pars + coefficient*(pars[0]?.getD 0)^2*
        (Nat.log 2 (pars[0]?.getD 0)+1)) runModulus := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRoute,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+(coefficient : ℝ)*(2/Real.log 2),routeC,hRoute,?_⟩
  let δ : ℝ := 1/10^14
  have hLog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
    (show (0 : ℝ) < δ by dsimp [δ]; positivity)).eventuallyLE
  have hLogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLog
  have hLogBound : ∀ᶠ n : ℕ in atTop,
      ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^δ := by
    filter_upwards [hLogNat,eventually_ge_atTop (2 : ℕ)] with n hSmall hn
    have hn1 : 1 ≤ n := by omega
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnPos : (0 : ℝ) < n := by linarith
    have hLogPow : Real.log (n : ℝ) ≤ (n : ℝ)^δ := by
      apply (le_abs_self _).trans
      simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hnPos.le δ)] using hSmall
    have hLogN := equalityStageBudget_log_le (degree := 1) hn (by simp : n ≤ n^1)
    calc
      ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ 2/Real.log 2*Real.log n := by
        norm_num at hLogN ⊢
        exact hLogN
      _ ≤ (2/Real.log 2)*(n : ℝ)^δ :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
  filter_upwards [hWork,hLogBound,eventually_ge_atTop (2 : ℕ)] with n hWork hLogBound hn
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  refine ⟨work.addPhaseThreeQuadraticLogCost coefficient hLen (by omega)
    (by simpa only [δ] using hLogBound),?_⟩
  have hFuel : work.fuel + coefficient*n^2*(Nat.log 2 n+1) =
      (work.addPhaseThreeQuadraticLogCost coefficient hLen (by omega)
        (by simpa only [δ] using hLogBound)).fuel := by
    classical
    let i3 : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length :=
      ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩
    have hsum : (∑ term : Fin (savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length,
          if term = i3 then coefficient*n^2*(Nat.log 2 n+1) else 0) =
            coefficient*n^2*(Nat.log 2 n+1) := by
      rw [Finset.sum_eq_single i3]
      · simp [i3]
      · intro term hmem hne
        simp [hne]
      · simp [i3]
    unfold WalshHostOracleWork.fuel
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro term hmem
    by_cases h3 : term.val = 3
    · have hEq : term = i3 := Fin.ext h3
      subst term
      simp [i3, WalshHostOracleWork.addPhaseThreeQuadraticLogCost]
    · have hNe : term ≠ i3 := by
        intro heq
        apply h3
        have := congrArg Fin.val heq
        simpa [i3] using this
      simp only [hNe, ite_false]
      simp [WalshHostOracleWork.addPhaseThreeQuadraticLogCost, h3]
  change time [n,U,s,factors.prod] + coefficient*n^2*(Nat.log 2 n+1) ≤ _
  rw [← hFuel]
  exact Nat.add_le_add_right hTime (coefficient*n^2*(Nat.log 2 n+1))

/-- The native modulus dispatcher adds 35 steps after every nonunit
evaluator call. Charge those steps to the ordinary phase-3 ledger slot. -/
theorem walshHostWorkBound_oracleNativeModulusTime {Job : Type*}
    {manyTime : List ℕ → ℕ}
    (hWork : WalshHostWorkBound Job manyTime (fun p => p ≠ 1)) :
    WalshHostWorkBound Job (oracleNativeModulusTime manyTime) (fun p => p ≠ 1) := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRoute,hWork⟩ :=
    walshHostWorkBound_addFixedOverhead hWork 35 threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC,routeC,hRoute,?_⟩
  filter_upwards [hWork] with n hWork
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  refine ⟨work,?_⟩
  simpa [oracleNativeModulusTime,hRun] using hTime

theorem walshHostOracle_charge_of_work {Job : Type*} {time : List ℕ → ℕ} {runModulus : ℕ → Prop}
    (hWork : WalshHostWorkBound Job time runModulus)
    (hSkip : ∀ n U p : ℕ, ¬ runModulus p → time [n,U,fullFoldWitnessBlock n,p] = 0) :
    OracleLightScheduledCharge time 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRouteC,hWork⟩ := hWork threshold inflation degree hThreshold hInflation
  obtain ⟨K,hK,hBudget⟩ := walshHostLCMWeightedOracleWork_le (Job := Job) slots threshold inflation degree
    hThreshold hInflation otherC routeC hRouteC
  refine ⟨K,hK,?_⟩
  filter_upwards [hWork,hBudget] with n hWork hBudget
  intro U hU hDegree s guard floor factors hLen hPool phase
  simp only [oraclePhaseRate,sub_zero]
  by_cases hRun : runModulus factors.prod
  · obtain ⟨work,hFuel⟩ := hWork U hU hDegree factors hLen hPool hRun
    have hPool' : ∀ p ∈ factors, p ∈ foldedPrimePoolList
        (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*work.x.U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds)) := by simpa only [work.weight_eq] using hPool
    have h := hBudget work.x work.modulus_pos factors work.low work.translations work.routing work.quotients
      work.privateCount work.tables work.table_bounds work.size_eq (by simpa [work.weight_eq] using hU)
      (by simpa [work.weight_eq] using hDegree) work.block_pos work.block_eq work.modulus_eq.le hLen hPool'
      work.private_le work.route_priced work.quotients_priced (fun term => (work.other term : ℝ)) work.other_priced
    refine (show (time [n,U,s,factors.prod] : ℝ) ≤ work.fuel by exact_mod_cast hFuel).trans ?_
    unfold WalshHostOracleWork.fuel
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun term _ => ?_) h
    split_ifs <;> push_cast <;> rfl
  · rw [show s = fullFoldWitnessBlock n from rfl, hSkip n U factors.prod hRun, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- The host's all-edges and APSP reductions consume the concrete oracle
execution and charged work for its actual prime schedule. -/
theorem fullFoldAPSP_of_walshHostOracle {Job : Type*} {P : Program} {pOracle : ℕ}
    {time : List ℕ → ℕ} {need : List ℕ → Need}
    (hSolve : SolvesN oracleTask P pOracle time need) (hNeed : PolyNeedN need)
    (hWork : WalshHostWorkBound Job time (fun _ => True)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle hSolve hNeed
  simpa only [OracleLightScheduledCharge,oraclePhaseRate,sub_zero] using
    walshHostOracle_charge_of_work hWork (fun _ _ _ h => (h trivial).elim)

/-- Correctness and charged work for the native odd nonunit evaluator
suffice. The certified native dispatch handles every other call. -/
theorem fullFoldAPSP_of_walshHostNativeScratch {Job : Type*} {core : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      core pEval evalTime evalNeed)
    (hNeed : PolyNeedN evalNeed)
    (hWork : WalshHostWorkBound Job (oracleLightNonunitFuel evalTime) (fun p => p ≠ 1)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_nativeOddScratch hSolve hNeed (walshHostOracle_charge_of_work hWork (by
    intro n U p hp
    have hp' : p = 1 := by by_contra h; exact hp h
    simp [oracleLightNonunitFuel,hp']))

end APSPResearch

end

/-! ### merged from `SelectorHighRedistributionSeedSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[count,orders,values,cutoff,weights,dst]`. The caller
uses one shared weight table for the entire ranked seed interval. -/
def selectorHighRedistributionSeedSweepBody (pRead : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pRead [M (v 1 +' v 6),v 3,v 4,M (v 2 +' v 6)] 7 ;;
      .store (v 5 +' v 6) (v 7)) ;;
  .set 0 (k 0)

def selectorHighRedistributionSeedSweepTime (count : ℕ) : ℕ := 70*count+20

theorem selectorHighRedistributionSeedSweep_meets {lim : Limits} {P : Program}
    {d entry pRead count orders values t weights dst a H : ℕ} {μ : ℕ → ℤ}
    (order : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighRedistributionSeedSweepBody pRead))
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (hDepth : d < lim.depth) (hat : a ≤ t) (haH : a ≤ H)
    (hO : orders+count ≤ lim.space) (hV : values+count ≤ lim.space)
    (hD : dst+count ≤ lim.space) (hW : weights+H+1 ≤ lim.space)
    (hDO : Apart dst count orders count) (hDV : Apart dst count values count)
    (hDW : Apart dst count weights (H+1))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hT : (t : ℤ) ≤ lim.word) (hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word)
    (hInputs : ∀ i < count, order i ≤ H ∧ μ (orders+i) = (order i : ℤ) ∧
      μ (values+i) = value i ∧ |value i| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|value i| ≤ lim.word)
    (hWeights : ∀ j < H-a+1, μ (weights+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) :
    Meets lim P entry d [count,orders,values,t,weights,dst] μ
      (selectorHighRedistributionSeedSweepTime count) (fun ret out =>
        ret = 0 ∧
        (∀ i < count, out (dst+i) = (if t ≤ order i then
          ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*value i else 0)) ∧
        SameOutside μ out dst count) := by
  let seed (i : ℕ) : ℤ := if t ≤ order i then
    ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*value i else 0
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+i) = seed i) ∧ SameOutside μ mem dst count
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighRedistributionSeedSweepBody selectorHighRedistributionSeedSweepTime
  refine Ends.next (70*count+10)
    (Ends.forScratch [7] Inv count 60 ⟨by intro i hi; omega,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    obtain ⟨hOrder,hOrderRead,hValueRead,hValue,hWord⟩ := hInputs i hi
    have hOrMem := (h.2 (orders+i) (by unfold Outside Apart at *; omega)).trans hOrderRead
    have hValMem := (h.2 (values+i) (by unfold Outside Apart at *; omega)).trans hValueRead
    have hWMem (j : ℕ) (hj : j < H-a+1) :
        mem (weights+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ) :=
      (h.2 (weights+a+j) (by unfold Outside Apart at *; omega)).trans (hWeights j hj)
    have hRead := selectorHighRedistributionWeightRead_meets (d := d+1)
      hr hat hOrder hW hSpace hT hValue hWMem hScale hWord
    have hOA : ((orders : ℤ)+i).toNat = orders+i := by omega
    have hVA : ((values : ℤ)+i).toNat = values+i := by omega
    have hOW : (order i : ℤ) ≤ lim.word := by omega
    light_call hRead using hOrMem,hValMem,hOA,hVA,hOW,seed with ret after hRet
    obtain ⟨rfl,rfl⟩ := hRet
    refine Ends.storeTo (dst+i) (seed i) ?_
      (by light_side [seed,abs_mul,abs_of_nonneg]) (by light_time)
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by omega), h.1 j hj']
    · intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact h.2 z hz
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

open Classical in
/-- Initialize the actual capped zeta table at its empty coordinate schedule. -/
theorem selectorHighCappedRedistributionSeedSweep_meets {I G : Type}
    [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pRead orders values t weights dst a : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ)
    (he : P[entry]? = some (selectorHighRedistributionSeedSweepBody pRead))
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (hDepth : d < lim.depth) (hat : a ≤ t) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    a ≤ H →
    orders+count ≤ lim.space → values+count ≤ lim.space →
    dst+count ≤ lim.space → weights+H+1 ≤ lim.space →
    Apart dst count orders count → Apart dst count values count →
    Apart dst count weights (H+1) → (lim.space : ℤ) ≤ lim.word →
    (t : ℤ) ≤ lim.word → (Nat.lcmUpto H : ℤ) ≤ lim.word →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    (∀ j < H-a+1, μ (weights+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) →
    Meets lim P entry d [count,orders,values,t,weights,dst] μ
      (selectorHighRedistributionSeedSweepTime count) (fun ret out =>
        ret = 0 ∧ (∀ j : Fin count, out (dst+j.val) = seed (leaf j)) ∧
        SameOutside μ out dst count) := by
  intro count H baseline ranking leaf seed haH hO hV hD hW hDO hDV hDW hSpace hT hScale hInputs hWeights
  let order (i : ℕ) := if hi : i < count then (ordinaryLeafSites (leaf ⟨i,hi⟩)).card-baseline else 0
  let value (i : ℕ) := if hi : i < count then observe (leaf ⟨i,hi⟩) else 0
  have hCard : H+baseline = Fintype.card I := by
    simpa only [H,baseline,Fintype.card_coe] using alignedPrivateOrdinary_card_add query
  refine (selectorHighRedistributionSeedSweep_meets order value he hr hDepth hat haH
    hO hV hD hW hDO hDV hDW hSpace hT hScale ?_ hWeights).mono le_rfl ?_
  · intro i hi
    have hLeaf := Finset.card_le_univ (ordinaryLeafSites (leaf ⟨i,hi⟩))
    have hOrder : (ordinaryLeafSites (leaf ⟨i,hi⟩)).card-baseline ≤ H := by omega
    simpa only [order,value,dif_pos hi] using And.intro hOrder (hInputs ⟨i,hi⟩)
  · rintro ret out ⟨hRet,hOut,hKeep⟩
    refine ⟨hRet,fun j => ?_,hKeep⟩
    simpa only [order,value,dif_pos j.isLt,seed,alignedSharedScaledRedistributionSeed] using
      hOut j.val j.isLt

end APSPResearch

end

/-! ### merged from `SelectorHighZetaPass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaRecord (j : ℕ) : Expr := v 1 +' (k 5 *' v 3 +' k j)
private def highZetaEntry (j : ℕ) : Expr := M (M (highZetaRecord j))

/-- ABI `[count,links,out]`. Every row lists the previous table's
base address and four child addresses. A finished position lists the
shared zero cell for all four child addresses. -/
def selectorHighZetaPassBody : Stmt :=
  .for 3 (v 0) (
    .store (v 2 +' v 3) (highZetaEntry 0 +' highZetaEntry 1 +' highZetaEntry 2 +'
      highZetaEntry 3 +' highZetaEntry 4)) ;;
  .set 0 (k 0)

def selectorHighZetaPassTime (count : ℕ) : ℕ := 70*count+20

theorem selectorHighZetaPass_meets {lim : Limits} {P : Program}
    {d entry count links dst : ℕ} {μ : ℕ → ℤ}
    (ptr : ℕ → Fin 5 → ℕ) (value : ℕ → Fin 5 → ℤ) (B : ℤ)
    (he : P[entry]? = some selectorHighZetaPassBody)
    (hLinks : links+5*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 5 ≤ lim.word)
    (hApart : Apart dst count links (5*count)) (hBudget : 5*B ≤ lim.word)
    (hData : ∀ i < count, ∀ j : Fin 5,
      μ (links+(5*i+j.val)) = (ptr i j : ℤ) ∧ ptr i j < lim.space ∧
      Outside dst count (ptr i j) ∧ μ (ptr i j) = value i j ∧ |value i j| ≤ B) :
    Meets lim P entry d [count,links,dst] μ (selectorHighZetaPassTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i) = ∑ j : Fin 5, value i j) ∧ SameOutside μ out dst count) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, mem (dst+i) = ∑ j : Fin 5,value i j) ∧ SameOutside μ mem dst count
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaPassBody selectorHighZetaPassTime
  refine Ends.next (70*count+10)
    (Ends.forScratch [] Inv count 60 ⟨by intro i hi; omega,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hRead (j : Fin 5) :
        mem ((links : ℤ)+(5*(i : ℤ)+(j.val : ℤ))).toNat = (ptr i j : ℤ) ∧
        ptr i j < lim.space ∧ mem (ptr i j) = value i j ∧
        -B ≤ value i j ∧ value i j ≤ B := by
      obtain ⟨hL,hP,hOut,hV,hB⟩ := hData i hi j
      have hAddr : ((links : ℤ)+(5*(i : ℤ)+(j.val : ℤ))).toNat = links+(5*i+j.val) := by omega
      rw [hAddr]
      refine ⟨(h.2 _ ?_).trans hL,hP,(h.2 _ hOut).trans hV,(abs_le.mp hB).1,(abs_le.mp hB).2⟩
      unfold Outside Apart at *
      omega
    have h0 := hRead 0
    have h1 := hRead 1
    have h2 := hRead 2
    have h3 := hRead 3
    have h4 := hRead 4
    have hv0 : (0 : Fin 5).val = 0 := rfl
    have hv1 : (1 : Fin 5).val = 1 := rfl
    have hv2 : (2 : Fin 5).val = 2 := rfl
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    simp only [hv0,hv1,hv2,hv3,hv4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at h0 h1 h2 h3 h4
    simp only [add_zero] at h0
    have hVal : (∑ j : Fin 5, value i j) =
        value i 0+value i 1+value i 2+value i 3+value i 4 := by
      simp [Fin.sum_univ_succ]
      ring
    have hAddr (j : ℕ) (hj : j < 5) :
        (links : ℤ)+(5*(i : ℤ)+(j : ℤ)) < lim.space := by omega
    have hAddr0 := hAddr 0 (by decide)
    have hAddr1 := hAddr 1 (by decide)
    have hAddr2 := hAddr 2 (by decide)
    have hAddr3 := hAddr 3 (by decide)
    have hAddr4 := hAddr 4 (by decide)
    refine Ends.storeTo (dst+i) (∑ j : Fin 5,value i j) ?_
      (by light_side [highZetaEntry,highZetaRecord,hVal,h0.1,h1.1,h2.1,h3.1,h4.1,
        h0.2.2.1,h1.2.2.1,h2.2.2.1,h3.2.2.1,h4.2.2.1]) (by light_time [highZetaEntry,highZetaRecord])
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by omega), h.1 j hj']
    · intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact h.2 z hz
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

def highZetaLabel : Fin 4 ≃ Bool × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)

def highZetaRankAddress {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin S)
    (coord : I) (src zeroCell : ℕ) (i : Fin S) : Fin 5 → ℕ :=
  Fin.cases (src+i.val) fun j =>
    if bases i coord = none then src+(lookup (Function.update (bases i) coord (some (highZetaLabel j)))).val
    else zeroCell

/-- A native pass on a ranked table computes the exact corresponding
coordinate update of `alignedZetaTable`. -/
theorem selectorHighZetaRankPass_meets {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d entry S links src dst zeroCell : ℕ} {μ : ℕ → ℤ}
    (bases : Fin S → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin S)
    (before : Fin S → ℤ) (coord : I) (B : ℤ)
    (hBase : ∀ i, lookup (bases i) = i)
    (he : P[entry]? = some selectorHighZetaPassBody)
    (hLinks : links+5*S ≤ lim.space) (hDst : dst+S ≤ lim.space) (hSrc : src+S ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 5 ≤ lim.word)
    (hApart : Apart dst S links (5*S)) (hApartSrc : Apart dst S src S)
    (hBudget : 5*B ≤ lim.word) (hB : 0 ≤ B)
    (hZero : zeroCell < lim.space ∧ Outside dst S zeroCell ∧ μ zeroCell = 0)
    (hBefore : ∀ i : Fin S, μ (src+i.val) = before i ∧ |before i| ≤ B)
    (hRecords : ∀ (i : Fin S) (j : Fin 5), μ (links+(5*i.val+j.val)) =
      (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ)) :
    Meets lim P entry d [S,links,dst] μ (selectorHighZetaPassTime S)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (dst+i.val) = alignedZetaStep coord (before ∘ lookup) (bases i)) ∧
        SameOutside μ out dst S) := by
  let ptr (i : ℕ) (j : Fin 5) :=
    if hi : i < S then highZetaRankAddress bases lookup coord src zeroCell ⟨i,hi⟩ j else zeroCell
  let value (i : ℕ) (j : Fin 5) := μ (ptr i j)
  refine (selectorHighZetaPass_meets ptr value B he hLinks hDst hSpace hSmall
    hApart hBudget ?_).mono le_rfl ?_
  · intro i hi j
    have hSrcRead (k : Fin S) :
        src+k.val < lim.space ∧ Outside dst S (src+k.val) ∧ |μ (src+k.val)| ≤ B := by
      refine ⟨by have := k.isLt; omega,?_,by rw [(hBefore k).1]; exact (hBefore k).2⟩
      unfold Outside Apart at *
      have := k.isLt
      omega
    have hRead : ptr i j < lim.space ∧ Outside dst S (ptr i j) ∧ |μ (ptr i j)| ≤ B := by
      simp only [ptr,dif_pos hi,highZetaRankAddress]
      cases j using Fin.cases with
      | zero => exact hSrcRead ⟨i,hi⟩
      | succ j =>
        simp only [Fin.cases_succ]
        split
        · exact hSrcRead _
        · exact ⟨hZero.1,hZero.2.1,by rw [hZero.2.2,abs_zero]; exact hB⟩
    exact ⟨by simpa only [ptr,dif_pos hi] using hRecords ⟨i,hi⟩ j,
      hRead.1,hRead.2.1,rfl,hRead.2.2⟩
  · rintro ret out ⟨hRet,hOut,hKeep⟩
    refine ⟨hRet,fun i => ?_,hKeep⟩
    rw [hOut i.val i.isLt,Fin.sum_univ_succ,alignedZetaStep]
    simp only [value,ptr,dif_pos i.isLt,highZetaRankAddress,Fin.cases_zero,Fin.cases_succ,
      Function.comp_apply,hBase i,(hBefore i).1]
    split <;> rename_i hCoord
    · simp only [(hBefore _).1]
      congr 1
      exact Equiv.sum_comp highZetaLabel
        (fun label => before (lookup (Function.update (bases i) coord (some label))))
    · simp [hZero.2.2]

end APSPResearch

end

/-! ### merged from `SelectorHighZetaSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem alignedZetaStep_abs_le {I : Type*} [DecidableEq I]
    (coord : I) (value : (I → Option (Bool × Bool)) → ℤ) (base : I → Option (Bool × Bool)) {B : ℤ}
    (hB : 0 ≤ B) (hValue : ∀ word, |value word| ≤ B) :
    |alignedZetaStep coord value base| ≤ 5*B := by
  unfold alignedZetaStep
  split
  · calc
      _ ≤ |value base| + |∑ label : Bool × Bool, value (Function.update base coord (some label))| :=
        abs_add_le _ _
      _ ≤ B + ∑ _ : Bool × Bool, B := by
        apply add_le_add (hValue base)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun label _ => hValue _))
      _ = _ := by norm_num [Fintype.card_prod]; ring
  · exact (hValue base).trans (by omega)

theorem alignedZetaTable_abs_le {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I) {B : ℤ}
    (hB : 0 ≤ B) (hValue : ∀ j, |value (bases j)| ≤ B) (j : Fin S) :
    |(alignedZetaTable bases lookup value schedule).get j| ≤ 5^schedule.length*B := by
  induction schedule generalizing j with
  | nil => simpa only [alignedZetaTable,alignedVector_get_ofFn,List.length_nil,pow_zero,one_mul] using hValue j
  | cons i rest ih =>
    rw [alignedZetaTable,alignedVector_get_ofFn,List.length_cons,pow_succ',mul_assoc]
    apply alignedZetaStep_abs_le i _ _ (by positivity)
    exact fun word => ih (lookup word)

theorem alignedZetaTable_reverse_prefix {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I)
    {k : ℕ} (hk : k < schedule.length) (j : Fin S) :
    (alignedZetaTable bases lookup value (schedule.take (k+1)).reverse).get j =
      alignedZetaStep schedule[k]
        (fun word => (alignedZetaTable bases lookup value (schedule.take k).reverse).get (lookup word))
        (bases j) := by
  rw [← List.take_concat_get hk,List.concat_eq_append,List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,alignedZetaTable,alignedVector_get_ofFn]

open Light Light.Filter2

/-- ABI `[rows,passes,links,arena]`. Layer zero contains the seed.
Each pass consumes the prior layer and writes the next layer once. -/
def selectorHighZetaScheduleBody (pPass : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pPass [v 0,v 2 +' (k 5 *' v 0 *' v 4),v 3 +' (v 0 *' (v 4 +' k 1))] 5) ;;
  .set 0 (k 0)

def selectorHighZetaScheduleTime (rows passes : ℕ) : ℕ :=
  passes*(selectorHighZetaPassTime rows+45)+20

theorem selectorHighZetaSchedule_meets {I : Type*} [DecidableEq I] {S : ℕ}
    {lim : Limits} {P : Program} {d entry pPass links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I) (B : ℤ)
    (he : P[entry]? = some (selectorHighZetaScheduleBody pPass))
    (hp : P[pPass]? = some selectorHighZetaPassBody) (hDepth : d < lim.depth)
    (hLookup : ∀ j, lookup (bases j) = j)
    (hL : links+(5*S)*schedule.length ≤ lim.space)
    (hA : arena+S*(schedule.length+1) ≤ lim.space)
    (hSep : Apart arena (S*(schedule.length+1)) links ((5*S)*schedule.length))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5*S : ℕ) ≤ lim.word)
    (hConst : (5 : ℤ) ≤ lim.word) (hCount : (schedule.length : ℤ)+1 ≤ lim.word)
    (hB : 0 ≤ B) (hBudget : 5^schedule.length*B ≤ lim.word)
    (hZero : zeroCell < lim.space ∧ Outside arena (S*(schedule.length+1)) zeroCell ∧ μ zeroCell = 0)
    (hSeeds : ∀ i : Fin S, μ (arena+i.val) = value (bases i) ∧ |value (bases i)| ≤ B)
    (hLinks : ∀ k (hk : k < schedule.length) (i : Fin S) (j : Fin 5),
      μ (links+(5*S)*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+S*k) zeroCell i j : ℤ)) :
    Meets lim P entry d [S,schedule.length,links,arena] μ
      (selectorHighZetaScheduleTime S schedule.length)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (arena+S*schedule.length+i.val) =
          (alignedZetaTable bases lookup value schedule.reverse).get i) ∧
        SameOutside μ out arena (S*(schedule.length+1))) := by
  let n := schedule.length
  change links+(5*S)*n ≤ lim.space at hL
  change arena+S*(n+1) ≤ lim.space at hA
  change Apart arena (S*(n+1)) links ((5*S)*n) at hSep
  let row (k : ℕ) := arena+S*k
  let link (k : ℕ) := links+(5*S)*k
  let stage (k : ℕ) := alignedZetaTable bases lookup value (schedule.take k).reverse
  let Inv (k : ℕ) (mem : ℕ → ℤ) := (∀ i : Fin S, mem (row k+i.val) = (stage k).get i) ∧
    SameOutside μ mem arena (S*(n+1))
  have hInit : Inv 0 μ := by
    exact ⟨by intro i; simpa [row,stage,alignedZetaTable,alignedVector_get_ofFn] using (hSeeds i).1,
      SameOutside.refl⟩
  apply Meets.of_body he
  unfold selectorHighZetaScheduleBody selectorHighZetaScheduleTime
  refine Ends.next (n*(selectorHighZetaPassTime S+45)+10)
    (Ends.forScratch [5] Inv n (selectorHighZetaPassTime S+35) hInit
      ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro k loc mem hk h
    have hMul : S*(k+2) ≤ S*(n+1) := Nat.mul_le_mul_left _ (by omega)
    have hMulL : (5*S)*(k+1) ≤ (5*S)*n := Nat.mul_le_mul_left _ (by omega)
    have hR : row k+S = row (k+1) := by simp only [row,Nat.mul_succ,Nat.add_assoc]
    have hR' : row (k+1)+S = arena+S*(k+2) := by
      rw [show k+2 = (k+1)+1 by omega,Nat.mul_succ]; simp [row,Nat.add_assoc]
    have hL' : link k+5*S = links+(5*S)*(k+1) := by rw [Nat.mul_succ]; simp [link,Nat.add_assoc]
    have hSub : ∀ z, Outside arena (S*(n+1)) z → Outside (row (k+1)) S z := by
      intro z hz
      unfold Outside at *
      have hlo : arena ≤ row (k+1) := Nat.le_add_right ..
      omega
    have hLinkSep : Apart (row (k+1)) S (link k) (5*S) := by
      unfold Apart at *
      have hLoL : links ≤ link k := Nat.le_add_right ..
      have hLoR : arena ≤ row (k+1) := Nat.le_add_right ..
      omega
    have hRowSep : Apart (row (k+1)) S (row k) S := by
      unfold Apart
      omega
    have hPow : 5*(5^k*B) ≤ lim.word := by
      rw [← mul_assoc,← pow_succ']
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 5) (show k+1 ≤ n by omega)) hB).trans hBudget
    have hStage (i : Fin S) : |(stage k).get i| ≤ 5^k*B := by
      have hLength : (schedule.take k).reverse.length = k := by
        simp [List.length_take,Nat.min_eq_left (show k ≤ schedule.length from hk.le)]
      simpa only [hLength] using
        alignedZetaTable_abs_le bases lookup value (schedule.take k).reverse hB (fun i => (hSeeds i).2) i
    have hLink j (hj : j < 5*S) : Outside arena (S*(n+1)) (link k+j) := by
      unfold Outside Apart at *
      have hLo : links ≤ link k := Nat.le_add_right ..
      omega
    have hRun := selectorHighZetaRankPass_meets (d := d+1) bases lookup (stage k).get schedule[k]
      (5^k*B) hLookup hp (by omega) (by omega) (by omega) hSpace hConst hLinkSep hRowSep hPow
      (by positivity) ⟨hZero.1,hSub _ hZero.2.1,(h.2 _ hZero.2.1).trans hZero.2.2⟩
      (fun i => ⟨h.1 i,hStage i⟩)
      (fun i j => (h.2 _ (hLink _ (by
        have hM := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt i.isLt)
        rw [Nat.mul_succ] at hM
        have := j.isLt
        omega))).trans (hLinks k hk i j))
    have hLinkWord : (link k : ℤ) ≤ lim.word := by omega
    have hRowWord : (row (k+1) : ℤ) ≤ lim.word := by omega
    have hLinkCast : (link k : ℤ) = (links : ℤ)+5*S*k := by push_cast [link]; ring
    have hRowCast : (row (k+1) : ℤ) = (arena : ℤ)+S*((k : ℤ)+1) := by push_cast [row]; ring
    refine Ends.callTo hRun ?_ (by light_side [hLinkCast,hRowCast]) hDepth (by light_time)
    intro ret out hPost
    exact ⟨fun i => (hPost.2.1 i).trans
      (alignedZetaTable_reverse_prefix bases lookup value schedule hk i).symm,
      fun z hz => (hPost.2.2 z (hSub z hz)).trans (h.2 z hz)⟩
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,by simpa [stage,row,n] using h.1,h.2⟩ (by light_side) (by light_time [n])
  · intro
    light_side
  · simp only [Expr.cost]
    have hMul := Nat.mul_le_mul_left n (show 1+(selectorHighZetaPassTime S+35)+7 ≤
      selectorHighZetaPassTime S+45 by omega)
    omega
  · simp only [n]
    omega

open Classical in
/-- Run the canonical ranked capped table through all coordinates, in
the order used by its Lean specification. The seed arena is written
by the native ranked seed sweep. -/
theorem selectorHighCappedZetaSchedule_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pPass links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (seed : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorHighZetaScheduleBody pPass))
    (hp : P[pPass]? = some selectorHighZetaPassBody) (hDepth : d < lim.depth) :
    let S := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin S => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let n := schedule.length
    links+5*S*n ≤ lim.space → arena+S*(n+1) ≤ lim.space →
    Apart arena (S*(n+1)) links (5*S*n) →
    (lim.space : ℤ) ≤ lim.word → (5*S : ℕ) ≤ lim.word →
    (5 : ℤ) ≤ lim.word → (n : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^n*B ≤ lim.word →
    (zeroCell < lim.space ∧ Outside arena (S*(n+1)) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin S, μ (arena+i.val) = seed (bases i) ∧ |seed (bases i)| ≤ B) →
    (∀ k (hk : k < n) (i : Fin S) (j : Fin 5),
      μ (links+5*S*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+S*k) zeroCell i j : ℤ)) →
    Meets lim P entry d [S,n,links,arena] μ (selectorHighZetaScheduleTime S n)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (arena+S*n+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
        SameOutside μ out arena (S*(n+1))) := by
  intro S ranking bases fallback lookup schedule n hL hA hSep hSpace hSmall hConst hCount
    hB hBudget hZero hSeeds hLinks
  have hLookup (i : Fin S) : lookup (bases i) = i := by
    simp only [lookup,bases,dif_pos (ranking.symm i).property,Subtype.coe_eta,
      Equiv.apply_symm_apply]
  simpa only [schedule,List.reverse_reverse,alignedCappedZetaTable] using
    selectorHighZetaSchedule_meets bases lookup seed schedule B he hp hDepth hLookup hL hA hSep
      hSpace hSmall hConst hCount hB hBudget hZero hSeeds hLinks

end APSPResearch

end

/-! ### merged from `SelectorHighZetaRankLookup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[src, offsets, maskCode, labelRank]`. The child pointer is
computed from the same mask offsets that define the capped rank. -/
def selectorHighZetaRankLookupBody : Stmt :=
  .set 0 (v 0 +' (M (v 1 +' v 2) +' v 3))

theorem selectorHighZetaRankLookup_meets {lim : Limits} {P : Program}
    {d entry src offsets code pos offset : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighZetaRankLookupBody)
    (hCell : offsets+code < lim.space) (hRank : src+offset+pos < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRead : μ (offsets+code) = (offset : ℤ)) :
    Meets lim P entry d [src,offsets,code,pos] μ 18
      (fun ret out => ret = ((src+offset+pos : ℕ) : ℤ) ∧ out = μ) := by
  have ha : ((offsets : ℤ)+code).toNat = offsets+code := by omega
  have hValue : (offset : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaRankLookupBody
  refine Ends.setTo ((src+offset+pos : ℕ) : ℤ) ⟨rfl,rfl⟩ ?_ (by light_time)
  light_side [ha,hRead,Nat.cast_add]

/-- Load the ranked capped word using its mask and ordinary-label ranks. -/
theorem selectorHighZetaCappedRankLookup_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry src offsets : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some selectorHighZetaRankLookupBody)
    (hOff : offsets+2^Fintype.card I ≤ lim.space)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCells : ∀ code : Fin (2^Fintype.card I),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let key := alignedCappedBaseOffsetKey sites cap word
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    Meets lim P entry d [src,offsets,key.1.val,key.2.val] μ 18
      (fun ret out => ret = ((src+(rank word).val : ℕ) : ℤ) ∧ out = μ) := by
  intro key rank
  let offset := (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get key.1.castSucc
  have hk : key.1.val < 2^Fintype.card I := key.1.isLt
  have hr := (rank word).isLt
  have heq : (rank word).val = offset+key.2.val := rfl
  simpa only [heq,Nat.add_assoc] using
    selectorHighZetaRankLookup_meets (d := d) he (by omega : offsets+key.1.val < lim.space)
      (by omega : src+offset+key.2.val < lim.space) hSpace (hCells key.1)

end APSPResearch

end

/-! ### merged from `SelectorHighZetaLinks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[src,row,offsets,keys,active,zeroCell,dst]`. The key row
contains four mask and label-rank pairs and is read on private sites.
Ordinary sites use the one shared zero cell. -/
def selectorHighZetaLinksBody (pRank : ℕ) : Stmt :=
  .store (v 6) (v 0 +' v 1) ;;
  .for 7 (k 4)
    (.ite (v 4 =' k 1)
      (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),
        M (v 3 +' (k 2 *' v 7 +' k 1))] 8)
      (.set 8 (v 5)) ;;
     .store (v 6 +' (v 7 +' k 1)) (v 8)) ;;
  .set 0 (k 0)

theorem selectorHighZetaLinks_meets {lim : Limits} {P : Program}
    {d entry pRank src row offsets keys zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (active : Bool) (code pos offset : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighZetaLinksBody pRank))
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d < lim.depth) (hDst : dst+5 ≤ lim.space)
    (hParent : src+row < lim.space) (hZero : zeroCell < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (_hOffsetsFit : offsets ≤ lim.space) (hKeysFit : keys+8 ≤ lim.space)
    (hKeys : Apart dst 5 keys 8)
    (hChild : active = true → ∀ i < 4,
      offsets+code i < lim.space ∧ Outside dst 5 (offsets+code i) ∧
      μ (keys+2*i) = (code i : ℤ) ∧ μ (keys+(2*i+1)) = (pos i : ℤ) ∧
      μ (offsets+code i) = (offset i : ℤ) ∧ src+offset i+pos i < lim.space) :
    Meets lim P entry d [src,row,offsets,keys,(if active then 1 else 0),zeroCell,dst] μ 300
      (fun ret out => ret = 0 ∧ out dst = ((src+row : ℕ) : ℤ) ∧
        (∀ i < 4, out (dst+(i+1)) =
          ((if active then src+offset i+pos i else zeroCell : ℕ) : ℤ)) ∧ SameOutside μ out dst 5) := by
  let args : List ℤ := [src,row,offsets,keys,(if active then 1 else 0),zeroCell,dst]
  let child (i : ℕ) : ℤ := ((if active then src+offset i+pos i else zeroCell : ℕ) : ℤ)
  let Inv (k : ℕ) (mem : ℕ → ℤ) := mem dst = ((src+row : ℕ) : ℤ) ∧
    (∀ i < k, mem (dst+(i+1)) = child i) ∧ SameOutside μ mem dst 5
  apply Meets.of_body he
  unfold selectorHighZetaLinksBody
  change Ends _ _ _ _ ⟨frame args,μ⟩ _ _
  refine Ends.storeToThen dst ((src+row : ℕ) : ℤ) ?_
    (by light_side [args,Nat.cast_add]) (by light_time)
  have hInit : Inv 0 (Function.update μ dst ((src+row : ℕ) : ℤ)) := by
    refine ⟨Function.update_self ..,by intro i hi; omega,?_⟩
    intro z hz
    rw [Function.update_of_ne (by unfold Outside at hz; omega)]
  refine Ends.next 270 (Ends.forScratch [8] Inv 4 56 hInit
      ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi h
    let locals := setLocal (refreshLocals args loc [8]) 7 (i : ℤ)
    let post (σ : State) : Prop := σ = ⟨frame (setLocal locals 8 (child i)),mem⟩
    refine Ends.next 46 ((show Ends _ _ _ (.ite (v 4 =' k 1)
      (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),
        M (v 3 +' (k 2 *' v 7 +' k 1))] 8) (.set 8 (v 5))) _ 46 post from ?_).mono le_rfl ?_) ?_
    · refine Ends.iteLast ?_ ?_ (by cases active <;> light_side [args]) (by light_time)
      · intro hh
        have hAct : active = true := by cases active <;> simp_all [Cond.Holds,Expr.val,args,frame]
        obtain ⟨hc,hCo,hCode,hPos,hOff,hRank⟩ := hChild hAct i hi
        have hRead := (h.2.2 _ hCo).trans hOff
        have hm := (h.2.2 (keys+2*i) (by unfold Outside Apart at *; omega)).trans hCode
        have hl := (h.2.2 (keys+(2*i+1)) (by unfold Outside Apart at *; omega)).trans hPos
        have ha : ((keys : ℤ)+2*i).toNat = keys+2*i := by omega
        have hb : ((keys : ℤ)+(2*i+1)).toNat = keys+(2*i+1) := by omega
        have hcW : (code i : ℤ) ≤ lim.word := by omega
        have hpW : (pos i : ℤ) ≤ lim.word := by omega
        refine Ends.callTo (selectorHighZetaRankLookup_meets hr hc hRank hSpace hRead) ?_
          (by light_side [args,ha,hb,hm,hl]) hDepth (by light_time)
        rintro ret out ⟨rfl,rfl⟩
        simp [post,locals,child,hAct]
      · intro hh
        have hAct : active = false := by cases active <;> simp_all [Cond.Holds,Expr.val,args,frame]
        exact Ends.setTo (zeroCell : ℤ) (by simp [post,locals,child,hAct])
          (by light_side [args]) (by light_time)
    · rintro σ rfl
      have hBound : (if active then src+offset i+pos i else zeroCell : ℕ) < lim.space := by
        split
        · rename_i ha
          exact (hChild ha i hi).2.2.2.2.2
        · exact hZero
      have hVal : |child i| ≤ lim.word := by
        dsimp [child]
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      have h0 : frame (setLocal locals 8 (child i)) 8 = child i := by rw [frame_setLocal,if_pos rfl]
      refine Ends.storeTo (dst+(i+1)) (child i) ?_ (by light_side [h0,locals,args]) (by light_time)
      dsimp only
      refine ⟨by rw [Function.update_of_ne (by omega),h.1],?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · exact Function.update_self ..
        · rw [Function.update_of_ne (by omega),h.2.1 j hj']
      · intro z hz
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact h.2.2 z hz
    · decide
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

open Classical in
/-- The emitted row contains exactly the five native links expected by
the capped zeta pass. Source keys are mask/label positions in the
original ranked layout and the rank offset is read from shared memory. -/
theorem selectorHighCappedZetaLinks_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pRank src offsets keys zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : I) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaLinksBody pRank))
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d < lim.depth) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hKeysFit : keys+8 ≤ lim.space)
    (hKeys : Apart dst 5 keys 8)
    (hOff : offsets+2^Fintype.card I ≤ lim.space)
    (hOffSep : Apart dst 5 offsets (2^Fintype.card I))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card I),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false), by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let child := fun j : Fin 4 =>
      let word := Function.update (bases row) coord (some (highZetaLabel j))
      alignedCappedBaseOffsetKey sites cap
        ⟨word,alignedBaseWithinCaps_update sites cap _ (ranking.symm row).property coord (highZetaLabel j)⟩
    let active := decide (bases row coord = none)
    (active = true → ∀ j : Fin 4, μ (keys+2*j.val) = ((child j).1.val : ℤ) ∧
      μ (keys+(2*j.val+1)) = ((child j).2.val : ℤ)) →
    Meets lim P entry d [src,row.val,offsets,keys,(if active then 1 else 0),zeroCell,dst] μ 300
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        SameOutside μ out dst 5) := by
  intro ranking bases fallback lookup child active hChild
  let code (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).1.val else 0
  let pos (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).2.val else 0
  let offset (i : ℕ) := if hi : i < 4 then
    (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get (child ⟨i,hi⟩).1.castSucc else 0
  have hRank (j : Fin 4) :
      (lookup (Function.update (bases row) coord (some (highZetaLabel j)))).val =
        offset j.val+pos j.val := by
    simp only [lookup,offset,pos,dif_pos j.isLt]
    split
    · rfl
    · rename_i hbad
      exact (hbad (alignedBaseWithinCaps_update sites cap _
        (ranking.symm row).property coord (highZetaLabel j))).elim
  have hParent : src+row.val < lim.space := by have := row.isLt; omega
  refine (selectorHighZetaLinks_meets active code pos offset he hr hDepth hDst hParent
    hZero hSpace hSmall ((Nat.le_add_right ..).trans hOff) hKeysFit hKeys ?_).mono le_rfl ?_
  · intro hAct i hi
    let j : Fin 4 := ⟨i,hi⟩
    have hCell := (child j).1.isLt
    have hSlot := (lookup (Function.update (bases row) coord (some (highZetaLabel j)))).isLt
    rw [hRank j] at hSlot
    have hkeys := hChild hAct j
    simp only [code,pos,offset,dif_pos hi]
    refine ⟨by omega,?_,hkeys.1,hkeys.2,hOffsets (child j).1,?_⟩
    · unfold Outside Apart at *
      omega
    · simp only [offset,pos,j,dif_pos hi] at hSlot
      omega
  · rintro ret out ⟨hRet,hBase,hRows,hKeep⟩
    refine ⟨hRet,?_ ,hKeep⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.val_zero,Nat.add_zero,highZetaRankAddress,Fin.cases_zero] using hBase
    | succ j =>
      have hRow := hRows j.val j.isLt
      simp only [Fin.val_succ,highZetaRankAddress,Fin.cases_succ,hRank j]
      simpa [active,Nat.add_assoc] using hRow

end APSPResearch

end

/-! ### merged from `SelectorHighZetaLinkSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[rows,src,offsets,keys,flags,zeroCell,dst]`. The sweep writes
five links per table row and reuses the mask-offset array. -/
def selectorHighZetaLinkSweepBody (pRow : ℕ) : Stmt :=
  .for 7 (v 0)
    (.call pRow [v 1,v 7,v 2,v 3 +' k 8 *' v 7,M (v 4 +' v 7),
      v 5,v 6 +' k 5 *' v 7] 8) ;;
  .set 0 (k 0)

def selectorHighZetaLinkSweepTime (S : ℕ) := 350*S+20

theorem selectorHighZetaLinkSweep_meets {lim : Limits} {P : Program}
    {d entry pRow S src offsets keys flags zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (active : ℕ → Bool) (link : ℕ → Fin 5 → ℕ)
    (he : P[entry]? = some (selectorHighZetaLinkSweepBody pRow))
    (hDepth : d < lim.depth) (hDst : dst+5*S ≤ lim.space)
    (hKeys : keys+8*S ≤ lim.space) (hFlags : flags+S ≤ lim.space)
    (_hSrc : src ≤ lim.space) (_hOff : offsets ≤ lim.space) (_hZero : zeroCell ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (hFlagSep : Apart dst (5*S) flags S)
    (hFlag : ∀ k < S, μ (flags+k) = if active k then 1 else 0)
    (hJob : ∀ k < S, ∀ mem, SameOutside μ mem dst (5*S) →
      Meets lim P pRow (d+1) [src,k,offsets,keys+8*k,(if active k then 1 else 0),zeroCell,dst+5*k]
        mem 300 (fun ret out => ret = 0 ∧
          (∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
          SameOutside mem out (dst+5*k) 5)) :
    Meets lim P entry d [S,src,offsets,keys,flags,zeroCell,dst] μ (selectorHighZetaLinkSweepTime S)
      (fun ret out => ret = 0 ∧
        (∀ k < S, ∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
        SameOutside μ out dst (5*S)) := by
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < k, ∀ j : Fin 5, mem (dst+5*i+j.val) = (link i j : ℤ)) ∧ SameOutside μ mem dst (5*S)
  have hCount : (S : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaLinkSweepBody selectorHighZetaLinkSweepTime
  refine Ends.next (350*S+10)
    (Ends.forScratch [8] Inv S 340 ⟨by intro i hi; omega,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro k loc mem hk h
    have hRead := (h.2 (flags+k) (by unfold Outside Apart at *; omega)).trans (hFlag k hk)
    have hFlagAddr : ((flags : ℤ)+k).toNat = flags+k := by omega
    have hRun := hJob k hk mem h.2
    refine Ends.callTo hRun ?_ (by cases ha : active k <;> light_side [hRead,hFlagAddr,ha,Nat.cast_mul,Nat.cast_add])
      hDepth (by light_time)
    rintro ret out ⟨hRet,hOut,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,?_⟩
    · intro i hi j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hj
      · exact hOut j
      · rw [hKeep (dst+5*i+j.val) (by
          unfold Outside
          have := j.isLt
          omega)]
        exact h.1 i hj j
    · intro x hx
      exact (hKeep x (by unfold Outside at *; omega)).trans (h.2 x hx)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

open Classical in
theorem selectorHighCappedZetaLinkSweep_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pRow pRank src offsets keys flags zeroCell dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : I)
    (he : P[entry]? = some (selectorHighZetaLinkSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (hZero : zeroCell < lim.space) (hOff : offsets+2^Fintype.card I ≤ lim.space)
    (hOffset : ∀ code : Fin (2^Fintype.card I),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let S := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin S => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false), by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let child := fun (i : Fin S) (j : Fin 4) =>
      let word := Function.update (bases i) coord (some (highZetaLabel j))
      alignedCappedBaseOffsetKey sites cap
        ⟨word,alignedBaseWithinCaps_update sites cap _ (ranking.symm i).property coord (highZetaLabel j)⟩
    dst+5*S ≤ lim.space → src+S ≤ lim.space → keys+8*S ≤ lim.space →
    flags+S ≤ lim.space →
    Apart dst (5*S) keys (8*S) → Apart dst (5*S) flags S → Apart dst (5*S) offsets (2^Fintype.card I) →
    (∀ i : Fin S, μ (flags+i.val) = if bases i coord = none then 1 else 0) →
    (∀ i : Fin S, bases i coord = none → ∀ j : Fin 4,
      μ (keys+8*i.val+2*j.val) = ((child i j).1.val : ℤ) ∧
      μ (keys+8*i.val+(2*j.val+1)) = ((child i j).2.val : ℤ)) →
    Meets lim P entry d [S,src,offsets,keys,flags,zeroCell,dst] μ (selectorHighZetaLinkSweepTime S)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, ∀ j : Fin 5, out (dst+5*i.val+j.val) =
          (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ)) ∧
        SameOutside μ out dst (5*S)) := by
  intro S ranking bases fallback lookup child hDst hSrc hKeys hFlags hKeySep hFlagSep hOffSep hFlag hKey
  let active (k : ℕ) := if h : k < S then decide (bases ⟨k,h⟩ coord = none) else false
  let link (k : ℕ) (j : Fin 5) :=
    if h : k < S then highZetaRankAddress bases lookup coord src zeroCell ⟨k,h⟩ j else zeroCell
  refine (selectorHighZetaLinkSweep_meets active link he (by omega) hDst hKeys hFlags
    (by omega) ((Nat.le_add_right ..).trans hOff) hZero.le hSpace hSmall hFlagSep ?_ ?_).mono le_rfl ?_
  · intro k hk
    simpa only [active,dif_pos hk,decide_eq_true_eq] using hFlag ⟨k,hk⟩
  · intro k hk mem hKeep
    have hδ : 5*(k+1) ≤ 5*S := Nat.mul_le_mul_left _ (by omega)
    have hκ : 8*(k+1) ≤ 8*S := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_add,Nat.mul_one] at hδ hκ
    have hOffKeep (code : Fin (2^Fintype.card I)) :
        mem (offsets+code.val) =
          ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      refine (hKeep _ ?_).trans (hOffset code)
      have := code.isLt
      unfold Outside Apart at *
      omega
    have hOffSep' : Apart (dst+5*k) 5 offsets (2^Fintype.card I) := by
      unfold Apart at *
      omega
    have hKeySep' : Apart (dst+5*k) 5 (keys+8*k) 8 := by
      unfold Apart at *
      omega
    have hOutKey {j : ℕ} (hj : j < 8) : Outside dst (5*S) (keys+8*k+j) := by
      unfold Outside Apart at *
      omega
    have hKey' : decide (bases ⟨k,hk⟩ coord = none) = true → ∀ j : Fin 4,
        mem (keys+8*k+2*j.val) = ((child ⟨k,hk⟩ j).1.val : ℤ) ∧
        mem (keys+8*k+(2*j.val+1)) = ((child ⟨k,hk⟩ j).2.val : ℤ) := by
      intro hAct j
      have hh := hKey ⟨k,hk⟩ (of_decide_eq_true hAct) j
      have hJ := j.isLt
      exact ⟨(hKeep _ (hOutKey (by omega))).trans hh.1,(hKeep _ (hOutKey (by omega))).trans hh.2⟩
    simpa only [active,link,dif_pos hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      selectorHighCappedZetaLinks_meets sites cap coord (⟨k,hk⟩ : Fin S)
        hRow hRank hDepth (by omega) hZero hSpace hSmall (by omega) hKeySep'
        hOff hOffSep' hSrc hOffKeep hKey'
  · rintro ret out ⟨hRet,hLinks,hKeep⟩
    exact ⟨hRet,fun i j => by simpa only [link,dif_pos i.isLt] using hLinks i.val i.isLt j,hKeep⟩

end APSPResearch

end

/-! ### merged from `SelectorHighCSRTensorInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run the CSR gather into its row-major scratch operand, then pack its
values into the rectangular kernel's contiguous tensor leaf order. -/
def selectorHighCSRTensorInputBody (pCSR pTensor : ℕ) : Stmt :=
  .call pCSR ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].map v) 21 ;;
  .call pTensor [v 16,v 17,v 18,v 1,v 15,v 19,v 0 *' v 1,v 20] 0

def selectorHighCSRTensorInputTime (a b n : ℕ) : ℕ :=
  selectorHighCSRInputsTime (a^n) (b^n)+
    selectorTensorMapGenerateTime a b n+45*((a*b)^n)+130

theorem selectorHighCSRTensorInputTime_le {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hCount : 2 ≤ a^n*b^n) :
    selectorHighCSRTensorInputTime a b n ≤
      selectorTensorMapGenerateTime a b n+565*(a^n*b^n)+140 := by
  have hra : 0 < a^n := pow_pos ha _
  have hrb : 0 < b^n := pow_pos hb _
  have h := selectorHighCSRInputsTime_le hra hrb
  unfold selectorHighCSRTensorInputTime
  rw [mul_pow]
  omega

theorem selectorHighCSRTensorInput_meets {lim : Limits} {P : Program}
    {d entry pCSR pTensor pGenerate pStage pRow pCopy pPack a b n
      rowGroup rowPtr rowIDs rowTagBase zetaBase jobs colGroup colPtr colIDs colTagBase rowTmp colTmp
      table src tensorMap dst : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighCSRTensorInputBody pCSR pTensor))
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : tensorMap+(a*b)^n ≤ lim.space)
    (hSrcFit : src+(a*b)^n ≤ lim.space) (hDstFit : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) tensorMap ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) tensorMap ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ i < a^n, ∀ j < b^n, |value i j| ≤ lim.word)
    (hCSR : Meets lim P pCSR (d+1) [((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),
      rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,src]
      μ (selectorHighCSRInputsTime (a^n) (b^n)) (fun _ out =>
        (∀ i < a^n, ∀ j < b^n, out (src+(i*b^n+j)) = value i j) ∧
        (∀ z, keep z → out z = μ z))) :
    Meets lim P entry d [((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),
      rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,src,
      n,a,b,tensorMap,dst] μ (selectorHighCSRTensorInputTime a b n) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          value (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val) ∧
        ∀ z, keep z → Outside tensorMap ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  let csrFuel := selectorHighCSRInputsTime (a^n) (b^n)
  let mapFuel := selectorTensorMapGenerateTime a b n
  let count := (a*b)^n
  have hCount : a^n*b^n = count := (mul_pow a b n).symm
  have hCountZ : (a : ℤ)^n*(b : ℤ)^n = (count : ℤ) := by exact_mod_cast hCount
  have hCountFit : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighCSRTensorInputBody selectorHighCSRTensorInputTime
  refine Ends.callToThen hCSR ?_ ?_ (by omega) ?_
  swap
  · constructor
    · intro e he'
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he'
      trivial
    · rfl
  swap
  · change 18+csrFuel ≤ csrFuel+mapFuel+45*count+130
    omega
  intro ret mid hm
  have hMidWord (j : ℕ) (hj : j < count) : |mid (src+j)| ≤ lim.word := by
    have hbP : 0 < b^n := pow_pos hb _
    have hr : j/(b^n) < a^n := (Nat.div_lt_iff_lt_mul hbP).2 (by rw [hCount]; exact hj)
    have hc := Nat.mod_lt j hbP
    have hAddr : j/(b^n)*b^n+j%(b^n) = j := by simpa only [Nat.mul_comm] using Nat.div_add_mod j (b^n)
    rw [← hAddr,hm.1 _ hr _ hc]
    exact hWord _ hr _ hc
  have hRun := selectorGenerateAndPackTensorOperand_meets (d := d+1) hTensor hGenerate hStage
    hRow hCopy hPack ha hb hN hA hB hMul hMapFit hSrcFit hDstFit hSrcMap hDstMap hDstSrc
    hMidWord hSpace (by omega)
  refine Ends.callTo hRun ?_ ?_ (by omega) ?_
  · intro r out h
    refine ⟨?_,fun z hk hmo hdo => (h.2 z hmo hdo).trans (hm.2 z hk)⟩
    intro word
    exact (h.1 word).trans (hm.1 _ (finFunctionFinEquiv
      (fun s => (finProdFinEquiv.symm (word s)).1)).isLt _ (finFunctionFinEquiv
      (fun s => (finProdFinEquiv.symm (word s)).2)).isLt)
  · light_side [mul_pow,Nat.cast_pow,Nat.cast_mul]
  · change 12+(mapFuel+45*count+90) ≤ csrFuel+mapFuel+45*count+130-(18+csrFuel)
    omega

/-- The tensor-indexed owner coefficient matrix represented by two compact
axes. A missing row or column marks padding. -/
def selectorHighCSRPaddedMatrix {B : Type*} {groups coeffs jobs a b n : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (source : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (slots : ℕ → Option (Fin (width g)))
    (selected : ℕ → Option (Fin jobs)) : Matrix (Fin n → Fin a) (Fin n → Fin b) ℤ :=
  fun u v =>
    ((slots (finFunctionFinEquiv u).val).bind fun k =>
      (selected (finFunctionFinEquiv v).val).map fun fj =>
        compressedCoefficientMatrices width copies key source g c k fj).getD 0

/-- A live CSR slot contains the owner coefficient represented by its
key and job tags. This is the entry identity used by the high readout. -/
theorem selectorHighCSRPaddedMatrix_live
    {B : Type*} [Fintype B] {groups coeffs jobs a b n : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hCopies : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (source : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (slots : ℕ → Option (Fin (width g)))
    (selected : ℕ → Option (Fin jobs))
    (u : Fin n → Fin a) (v : Fin n → Fin b) (k : Fin (width g)) (j : Fin jobs)
    (hSlot : slots (finFunctionFinEquiv u).val = some k)
    (hJob : selected (finFunctionFinEquiv v).val = some j) :
    selectorHighCSRPaddedMatrix width copies key source g c slots selected u v =
      alignedCompressedOwnerValue (fun g b => b ∈ copies g) key (fun b => source b c j) g k := by
  simp only [selectorHighCSRPaddedMatrix,hSlot,hJob,Option.bind_some,Option.map_some,Option.getD_some]
  exact compressedCoefficientMatrices_correct width copies hCopies key source g c k j

/-- Specialization to the existing owner coefficient matrix. The temporary
gather and tensor pack together preserve the exact bilinear operand. -/
theorem selectorHighCSRTensorInput_owner_meets {B : Type*} [Fintype B] {lim : Limits} {P : Program}
    {d entry pCSR pTensor pGenerate pStage pRow pCopy pPack a b n
      rowGroup rowPtr rowIDs rowTagBase zetaBase jobs colGroup colPtr colIDs colTagBase rowTmp colTmp
      table src tensorMap dst groups coeffs : ℕ} {μ : ℕ → ℤ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hn : ∀ g, (copies g).Nodup) (key : ∀ g, B → Fin (width g))
    (source : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs)
    (hKey : Set.InjOn (key g) {b | b ∈ copies g})
    (slots : ℕ → Option (Fin (width g))) (selected : ℕ → Option (Fin jobs))
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighCSRTensorInputBody pCSR pTensor))
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : tensorMap+(a*b)^n ≤ lim.space)
    (hSrcFit : src+(a*b)^n ≤ lim.space) (hDstFit : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) tensorMap ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) tensorMap ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hZero : 0 ≤ lim.word)
    (hWord : ∀ x ∈ copies g, ∀ j : Fin jobs, |source x c j| ≤ lim.word)
    (hCSR : Meets lim P pCSR (d+1) [((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),
      rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,src]
      μ (selectorHighCSRInputsTime (a^n) (b^n)) (fun _ out =>
        (∀ i < a^n, ∀ j < b^n, out (src+(i*b^n+j)) =
          ((slots i).bind fun k => (selected j).map fun fj =>
            compressedCoefficientMatrices width copies key source g c k fj).getD 0) ∧
        (∀ z, keep z → out z = μ z))) :
    Meets lim P entry d [((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),
      rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,src,
      n,a,b,tensorMap,dst] μ (selectorHighCSRTensorInputTime a b n) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices
            (0 : Matrix (Fin n → Fin 1) (Fin n → Fin a) ℤ)
            (selectorHighCSRPaddedMatrix width copies key source g c slots selected) (Sum.inr word)) ∧
        ∀ z, keep z → Outside tensorMap ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  let value (i j : ℕ) :=
    ((slots i).bind fun k => (selected j).map fun fj =>
      compressedCoefficientMatrices width copies key source g c k fj).getD 0
  have hValue (i j : ℕ) : |value i j| ≤ lim.word := by
    unfold value
    cases hs : slots i with
    | none => simpa using hZero
    | some k =>
      cases hj : selected j with
      | none => simpa using hZero
      | some fj =>
        simp only [Option.bind_some,Option.map_some,Option.getD_some]
        rw [compressedCoefficientMatrices_eq_occupiedGather width copies hn key source g c k fj hKey]
        cases hb : selectorHighCompressedSlot (copies g) (key g) k with
        | none => simpa using hZero
        | some base =>
          exact hWord base
            ((selectorHighCompressedSlot_eq_some (copies g) (key g) k hKey base).1 hb).1 fj
  exact selectorHighCSRTensorInput_meets value keep he hTensor hGenerate hStage hRow hCopy hPack
    hDepth hSpace ha hb hN hA hB hMul hMapFit hSrcFit hDstFit hSrcMap hDstMap hDstSrc
    (fun i _ j _ => hValue i j) hCSR

/-- The right-hand tile uses its nontrivial inner radix and positive depth,
so the composed gather fits the same per-tile coefficient allowance. -/
theorem selectorHighCSRTensorInputTime_le_positiveDepth {a b n : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hn : 0 < n) :
    selectorHighCSRTensorInputTime a b n ≤
      selectorTensorMapGenerateTime a b n+565*(a^n*b^n)+140 := by
  apply selectorHighCSRTensorInputTime_le (by omega) hb
  have hAp : a ≤ a^n := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ n by omega)
  exact (show 2 ≤ a by omega).trans
    (hAp.trans (Nat.le_mul_of_pos_right _ (pow_pos hb _)))

/-- The tensor pack supplies the exact right-input contract of the raw
rectangular dispatcher when its scheduled matrix is the packed matrix. -/
theorem SelectorTileScheduledJob.rightInputReady_of_csrTensorInput {w : ℕ}
    (J : SelectorTileScheduledJob w) {out : ℕ → ℤ} {m : ℤ → BitVec w}
    (hEncode : ∀ x : ℕ, m (x : ℤ) = BitVec.ofInt w (out x))
    (hValue : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      out (J.p.rightInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inr word)) :
    (J.p.rightPhase J.h).InputReady J.inputR m := by
  intro i hi
  change J.p.rightInput ≤ i ∧ i < J.p.rightInput+J.p.rightWidth^J.p.depth at hi
  let j : Fin (J.p.rightWidth^J.p.depth) := ⟨i-J.p.rightInput,by omega⟩
  let word := finFunctionFinEquiv.symm j
  have haddr : J.p.rightInput+(finFunctionFinEquiv word).val = i := by
    simp [word,j,Nat.add_sub_of_le hi.1]
  rw [← haddr,hEncode,hValue,J.packR]

end APSPResearch

end

/-! ### merged from `SelectorHighCSRTensorDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The high CSR tensor operand completes a job whose descriptor and
left selector matrix are already present. Its frame carries both through
the right-input materialization. -/
theorem selectorHighCSRTensor_prepared_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry row fuel : ℕ} {μ : ℕ → ℤ}
    (J : SelectorTileScheduledJob w) (args : List ℤ) (keep : ℕ → Prop)
    (hDesc : J.LightDescriptorData lim μ row)
    (hRowEnd : row+11 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hDescKeep : ∀ z, J.LightDescriptorCell row z → keep z)
    (hLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → keep z)
    (hLeft : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      μ (J.p.leftInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inl word))
    (hRun : Meets lim P entry d args μ fuel (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
        out (J.p.rightInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
      ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d args μ fuel
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z, keep z → out z = μ z) := by
  refine hRun.mono le_rfl ?_
  rintro ret out ⟨hRight,hKeep⟩
  have data := hDesc.transport (fun z hz => hKeep z (hDescKeep z hz))
  refine ⟨⟨data.rowData,hRowEnd,data.metadata,hMetaEnd,data.coefficients,
    data.scatter,hScatterEnd,hLeftEnd,hRightEnd,?_,hRight,data.ids,data.offsets⟩,hKeep⟩
  intro word
  have hRank := (finFunctionFinEquiv word).isLt
  exact (hKeep _ (hLeftKeep _ (by omega) (by omega))).trans (hLeft word)

/-- Select the standard right radix pair for a scheduled job. Finite
reindexing identifies the scheduled matrix with the CSR tensor operand. -/
theorem selectorHighCSRTensorRight_word_eq {w : ℕ}
    (J : SelectorTileScheduledJob w)
    (B : Matrix (Fin J.p.depth → Fin J.p.inner) (Fin J.p.depth → Fin J.p.cols) ℤ)
    (hB : J.B = B) (word : Fin J.p.depth → Fin J.p.rightWidth) :
    selectorTraceReadMatrices (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
      B (Sum.inr word) = selectorTraceReadMatrices J.A J.B (Sum.inr word) := by
  rw [hB]
  rfl

/-- Compile the authenticated right-input preparation and immediately
execute the existing raw scheduled dispatcher on that exact heap. -/
theorem selectorHighCSRTensor_dispatch_compiled
    {w : ℕ} (S : Setting w)
    {d pos stack entry pCSR pTensor row fuel t : ℕ}
    (J : SelectorTileScheduledJob w) (args : List ℤ) (μ : ℕ → ℤ)
    (initial : ℤ → BitVec w) (before after : List EndStatement.Instr)
    (baseCell countCell : ℤ) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout (fun _ => J) (row : ℤ) 1 tracked)
    (he : S.P[entry]? = some (selectorHighCSRTensorInputBody pCSR pTensor))
    (hStart : Start S d (selectorHighCSRTensorInputBody pCSR pTensor)
      ⟨frame args, μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorHighCSRTensorInputBody pCSR pTensor).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hPrepared : Meets S.lim S.P entry d args μ fuel (fun _ out =>
      J.LightPrepared S.lim out row ∧ out baseCell.toNat = (row : ℤ) ∧ out countCell.toNat = 1)) :
    let rawFuel := 7+selectorBatchDispatchCharge J.b.count J.fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*fuel ∧ Framed S.toSizes out stack mid ∧ J.Prepared mid row ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*fuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w (J.contribution z)) ∧
      ∀ z : ℤ, z < 0 → next z = mid z := by
  intro rawFuel
  obtain ⟨body,hBody,hEnds⟩ := hPrepared
  rw [he] at hBody
  cases hBody
  obtain ⟨mid,out,slack,hSlack,hReady,hFrame,hPrepExec⟩ :=
    oracleCompiledPrefix_reserved (t := t+rawFuel) S hStart hEnds
  obtain ⟨hTile,hBase,hCount⟩ := hReady
  have hRaw : J.Prepared mid row := hTile.raw hFrame
  have hb : mid baseCell = BitVec.ofInt w (row : ℤ) := by rw [hFrame.rel.read hBaseAddr,hBase]
  have hc : mid countCell = BitVec.ofInt w 1 := by rw [hFrame.rel.read hCountAddr,hCount]
  obtain ⟨next,hExec,_,hTracked,hNegative⟩ :=
    selectorTileScheduledDispatch_fromCells (fun _ => J) (row : ℤ) 1 (t+slack)
      tracked layout before after mid baseCell countCell hw hBaseCell hCountCell hb hc (by
        intro j hj
        have e : j = 0 := by omega
        subst j
        simpa using hRaw)
  refine ⟨mid,next,out,slack,hSlack,hFrame,hRaw,?_,?_,hNegative⟩
  · have hp : t+stepsPerStep S.disp*fuel+rawFuel = (t+rawFuel)+stepsPerStep S.disp*fuel := by omega
    have hs : (t+rawFuel)+slack = (t+slack)+7+selectorBatchDispatchCharge J.b.count J.fuel := by
      dsimp [rawFuel]
      omega
    rw [hp,hPrepExec,← hBefore,hs,hCode]
    simpa only [Finset.sum_range_one] using hExec
  · intro z hz
    simpa only [Finset.sum_range_one] using hTracked z hz

/-- A CSR-packed coefficient matrix can launch a scheduled right operand
directly. The proof authenticates the raw heap from the concrete packed
matrix, the existing left operand, and the descriptor frame. -/
theorem selectorHighCSRTensor_ownerDispatch_compiled
    {B : Type*} {w : ℕ} (S : Setting w)
    {d pos stack entry pCSR pTensor row t groups coeffs jobs : ℕ}
    (J : SelectorTileScheduledJob w) (args : List ℤ) (μ : ℕ → ℤ)
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (source : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (slots : ℕ → Option (Fin (width g)))
    (selected : ℕ → Option (Fin jobs))
    (hB : J.B = selectorHighCSRPaddedMatrix width copies key source g c slots selected)
    (initial : ℤ → BitVec w) (before after : List EndStatement.Instr)
    (baseCell countCell : ℤ) (tracked : Set ℤ) (keep : ℕ → Prop)
    (layout : SelectorTileScheduledLayout (fun _ => J) (row : ℤ) 1 tracked)
    (he : S.P[entry]? = some (selectorHighCSRTensorInputBody pCSR pTensor))
    (hStart : Start S d (selectorHighCSRTensorInputBody pCSR pTensor)
      ⟨frame args, μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorHighCSRTensorInputBody pCSR pTensor).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : μ baseCell.toNat = (row : ℤ)) (hCount : μ countCell.toNat = 1)
    (hBaseKeep : keep baseCell.toNat) (hCountKeep : keep countCell.toNat)
    (hDesc : J.LightDescriptorData S.lim μ row)
    (hRowEnd : row+11 ≤ S.lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ S.lim.space)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ S.lim.space)
    (hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ S.lim.space)
    (hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ S.lim.space)
    (hDescKeep : ∀ z, J.LightDescriptorCell row z → keep z)
    (hLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → keep z)
    (hLeft : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      μ (J.p.leftInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inl word))
    (hOperand : Meets S.lim S.P entry d args μ
      (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
        out (J.p.rightInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices
            (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
            (selectorHighCSRPaddedMatrix width copies key source g c slots selected) (Sum.inr word)) ∧
      ∀ z, keep z → out z = μ z)) :
    let fuel := selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth
    let rawFuel := 7+selectorBatchDispatchCharge J.b.count J.fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*fuel ∧ Framed S.toSizes out stack mid ∧ J.Prepared mid row ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*fuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w (J.contribution z)) ∧
      ∀ z : ℤ, z < 0 → next z = mid z := by
  intro fuel rawFuel
  have hInput : Meets S.lim S.P entry d args μ fuel (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
        out (J.p.rightInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
      ∀ z, keep z → out z = μ z) :=
    hOperand.mono le_rfl (fun _ _ h => ⟨fun word =>
      (h.1 word).trans (selectorHighCSRTensorRight_word_eq J _ hB word),h.2⟩)
  have hPrepared := selectorHighCSRTensor_prepared_meets J args keep
    hDesc hRowEnd hMetaEnd hScatterEnd hLeftEnd hRightEnd
    hDescKeep hLeftKeep hLeft hInput
  exact selectorHighCSRTensor_dispatch_compiled S J args μ initial before after
    baseCell countCell tracked layout he hStart hBefore hCode hw hBaseCell hCountCell hBaseAddr hCountAddr
    (hPrepared.mono le_rfl (fun _ _ h =>
      ⟨h.1,(h.2 _ hBaseKeep).trans hBase,(h.2 _ hCountKeep).trans hCount⟩))

/-- Adapt the CSR producer to the right-stage contract of the heterogeneous
job preparation sweep. Its preserved cells include the earlier left
operand, descriptors and any previous jobs' prepared data. -/
theorem selectorHighCSRTensor_pipeline_rightStage
    {w : ℕ} {lim : Limits} {P : Program} {d entry row : ℕ}
    (J : SelectorTileScheduledJob w) (args : List ℤ)
    (packed : Matrix (Fin J.p.depth → Fin J.p.inner) (Fin J.p.depth → Fin J.p.cols) ℤ)
    (hMatrix : J.B = packed) (keep : ℕ → Prop) (saved : Set ℕ)
    (hDescKeep : ∀ z, J.LightDescriptorCell row z → keep z)
    (hLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → keep z)
    (hSavedKeep : ∀ z ∈ saved, keep z)
    (hTensor : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P entry d args mem (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth)
        (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices
                (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
                packed (Sum.inr word)) ∧
          ∀ z, keep z → out z = mem z)) :
    ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P entry d args mem (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth)
        (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
          (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧
          (∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → out z = mem z) ∧
          ∀ z ∈ saved, out z = mem z) := by
  intro mem hDesc
  exact (hTensor mem hDesc).mono le_rfl (fun _ _ h =>
    ⟨fun word => (h.1 word).trans (selectorHighCSRTensorRight_word_eq J packed hMatrix word),
      fun z hz => h.2 z (hDescKeep z hz),
      fun z hlo hhi => h.2 z (hLeftKeep z hlo hhi),
      fun z hz => h.2 z (hSavedKeep z hz)⟩)

end APSPResearch

end

/-! ### merged from `SelectorHighCSRSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The bucket visitor supplies a context and a job index. Load that
job's immutable argument row and enter the shared three-stage pipeline. -/
def selectorHighCSRScheduleStepBody (pPipeline argc : ℕ) : Stmt :=
  .set 4 (v 0 +' k argc *' v 1) ;;
  .call pPipeline ((List.range argc).map fun i => M (v 4 +' k i)) 0

def selectorHighCSRScheduleLoadTime (argc : ℕ) : ℕ := 4*argc+12

theorem selectorHighCSRScheduleStep_meets {lim : Limits} {P : Program}
    {d entry pPipeline argc ctx j item bucketSize fuel : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (args : List ℤ)
    (he : P[entry]? = some (selectorHighCSRScheduleStepBody pPipeline argc))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (argc : ℤ) ≤ lim.word)
    (hFit : ctx+argc*j+argc ≤ lim.space)
    (hLen : args.length = argc)
    (hData : ∀ i (hi : i < args.length), μ (ctx+argc*j+i) = args[i])
    (hPipeline : Meets lim P pPipeline (d+1) args μ fuel post) :
    Meets lim P entry d [ctx,j,item,bucketSize] μ
      (fuel+selectorHighCSRScheduleLoadTime argc) post := by
  let address := ctx+argc*j
  have hBase : (address : ℤ) ≤ lim.word := by dsimp [address]; omega
  have hProduct : (argc : ℤ)*(j : ℤ) ≤ lim.word := by
    have h : ((argc*j : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast h
  have hProductPos : 0 ≤ (argc : ℤ)*(j : ℤ) := by positivity
  apply Meets.of_body he
  unfold selectorHighCSRScheduleStepBody selectorHighCSRScheduleLoadTime
  light_set (address : ℤ) using address,Nat.cast_add,Nat.cast_mul
  refine Ends.callTo hPipeline (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he'
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he'
      have hi' := List.mem_range.mp hi
      simp [Limits.Addr,abs_le]
      dsimp [address] at *
      omega
    · rw [List.map_map]
      apply List.ext_getElem
      · simpa only [List.length_map,List.length_range] using hLen.symm
      · intro i hi hi'
        simp only [List.getElem_map,List.getElem_range]
        change μ (((address : ℤ)+(i : ℤ)).toNat) = args[i]
        rw [← Nat.cast_add,Int.toNat_natCast]
        exact hData i hi'
  · have hCost : (((List.range argc).map (fun i => M (v 4 +' k i))).map Expr.cost).sum = 4*argc := by
      rw [List.map_map]
      change ((List.range argc).map (fun _ => 4)).sum = 4*argc
      simp [List.map_const',Nat.mul_comm]
    change _ ≤ fuel+(4*argc+12)-6
    rw [hCost]
    omega

/-- One fixed ABI is shared by all entries, although their shapes, matrix
values and stage fuel may vary. -/
structure SelectorHighCSRScheduleABI where
  pPipeline : ℕ
  pMeta : ℕ
  pLeft : ℕ
  pRight : ℕ
  discard : ℕ
  argc : ℕ
  metaArgs : List ℕ
  leftArgs : List ℕ
  rightArgs : List ℕ

namespace SelectorHighCSRScheduleABI

def stageTime (A : SelectorHighCSRScheduleABI) {w : ℕ}
    (J : SelectorTileScheduledJob w) (metaFuel leftFuel : ℕ) : ℕ :=
  selectorLightJobPipelineTime metaFuel leftFuel
    (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) A.metaArgs A.leftArgs A.rightArgs

def stepTime (A : SelectorHighCSRScheduleABI) {w : ℕ}
    (J : SelectorTileScheduledJob w) (metaFuel leftFuel : ℕ) : ℕ :=
  A.stageTime J metaFuel leftFuel+selectorHighCSRScheduleLoadTime A.argc

end SelectorHighCSRScheduleABI

/-- The actual high CSR stage supplies the right operand and its frame.
The other two stages have the exact descriptor and left-matrix contracts
used by the existing tile pipeline. -/
structure SelectorHighCSRScheduleStages {w : ℕ} (A : SelectorHighCSRScheduleABI)
    (J : SelectorTileScheduledJob w) (lim : Limits) (P : Program)
    (depth row metaFuel leftFuel : ℕ) (args : List ℤ) (μ : ℕ → ℤ) (saved : Set ℕ) : Prop where
  rowEnd : row+11 ≤ lim.space
  metaEnd : J.p.metadata.start+51 ≤ lim.space
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  metadata : Meets lim P A.pMeta (depth+1) (A.metaArgs.map (frame args)) μ metaFuel
    (fun _ out => J.LightDescriptorData lim out row ∧ ∀ z ∈ saved, out z = μ z)
  left : ∀ mem, J.LightDescriptorData lim mem row →
    Meets lim P A.pLeft (depth+1) (A.leftArgs.map (frame args)) mem leftFuel (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
        out (J.p.leftInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
      (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧ ∀ z ∈ saved, out z = mem z)
  right : ∀ mem, J.LightDescriptorData lim mem row →
    Meets lim P A.pRight (depth+1) (A.rightArgs.map (frame args)) mem
      (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
        out (J.p.rightInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
      (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧
      (∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → out z = mem z) ∧
      ∀ z ∈ saved, out z = mem z)

theorem SelectorHighCSRScheduleStages.prepared {w : ℕ} {lim : Limits} {P : Program}
    {A : SelectorHighCSRScheduleABI} {J : SelectorTileScheduledJob w}
    {depth row metaFuel leftFuel : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {saved : Set ℕ}
    (h : SelectorHighCSRScheduleStages A J lim P depth row metaFuel leftFuel args μ saved)
    (he : P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs)) (hDepth : depth < lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs) :
    Meets lim P A.pPipeline depth args μ (A.stageTime J metaFuel leftFuel)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = μ z) :=
  selectorLightJobPipeline_prepared_meets J args A.metaArgs A.leftArgs A.rightArgs saved he hDepth hL hR
    h.rowEnd h.metaEnd h.scatterEnd h.leftEnd h.rightEnd h.metadata h.left h.right

/-- Schedule stage inputs and all earlier prepared jobs are stable across
the next preparation callback. -/
def selectorHighCSRScheduleSaved {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (rows : ℕ → ℕ) (immutable : Set ℕ) (j : ℕ) : Set ℕ :=
  immutable ∪ {z | ∃ i < j, (jobs i).LightPreparedCell (rows i) z}

theorem selectorHighCSRSchedule_step {w : ℕ} {lim : Limits} {P : Program}
    {d pJob ctx ids j metaFuel leftFuel : ℕ} {μ original : ℕ → ℤ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (rows : ℕ → ℕ) (immutable : Set ℕ) (args : List ℤ)
    (he : P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPipeline : P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ lim.word) (hFit : ctx+A.argc*j+A.argc ≤ lim.space)
    (hLen : args.length = A.argc)
    (hData : ∀ i (hi : i < args.length), μ (ctx+A.argc*j+i) = args[i])
    (hStable : ∀ z ∈ immutable, μ z = original z)
    (hStages : SelectorHighCSRScheduleStages A (jobs j) lim P (d+2) (rows j)
      metaFuel leftFuel args μ (selectorHighCSRScheduleSaved jobs rows immutable j)) :
    Meets lim P pJob (d+1) [ctx,j,((ids+j : ℕ) : ℤ),1] μ (A.stepTime (jobs j) metaFuel leftFuel)
      (fun _ out =>
        (∀ z ∈ immutable, out z = original z) ∧ (jobs j).LightPrepared lim out (rows j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (rows i) z → out z = μ z) := by
  have hRun := selectorHighCSRScheduleStep_meets (d := d+1) (item := ids+j) (bucketSize := 1) args he (by omega) hSpace hSmall hFit hLen hData
    (hStages.prepared hPipeline hDepth hL hR)
  refine hRun.mono le_rfl ?_
  intro ret out h
  exact ⟨fun z hz => (h.2 z (Or.inl hz)).trans (hStable z hz),h.1,
    fun i hi z hz => h.2 z (Or.inr ⟨i,hi,hz⟩)⟩

/-- Prepare every heterogeneous job using the shared runtime ABI and run
the existing raw dispatcher on the resulting schedule. The immutable
cells comprise the argument records, route inputs and caller controls. -/
theorem selectorHighCSRSchedule_dispatch_compiled
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked : Set ℤ)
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
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      ∀ z : ℤ, z < 0 → next z = mid z := by
  intro prepFuel rawFuel
  let Stable (mem : ℕ → ℤ) := ∀ z ∈ immutable, mem z = μ z
  let rows (j : ℕ) := base+11*j
  let work (j : ℕ) := A.stepTime (jobs j) (metaFuel j) (leftFuel j)
  have hStep (j : ℕ) (hj : j < total) (mem : ℕ → ℤ) (hs : Stable mem) :
      Meets S.lim S.P pJob (d+1) [ctx,j,((ids+j : ℕ) : ℤ),1] mem (work j) (fun _ out =>
        Stable out ∧ (jobs j).LightPrepared S.lim out (rows j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (rows i) z → out z = mem z) := by
    have hArgFit : ctx+A.argc*j+A.argc ≤ S.lim.space := by
      have hm := Nat.mul_le_mul_left A.argc (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hm
      omega
    exact selectorHighCSRSchedule_step A jobs rows immutable (args j) hJob hPipeline hDepth
      hSpace hL hR hSmall hArgFit (hArgs j hj)
      (fun i hi => (hs _ (hArgData j hj i hi).1).trans (hArgData j hj i hi).2) hs
      (hStages j hj mem hs)
  obtain ⟨mid,out,slack,hSlack,hStable,hFrame,hReady,hPrep⟩ :=
    selectorCompiledJobPreparation_reserved (t := t+rawFuel) S jobs rows work μ initial Stable he hStart
      (fun _ _ => rfl)
      (fun mem hs j hj => (hs _ (hPtr j hj).1).trans (hPtr j hj).2)
      hPtrFit hIdsFit hSpace (by omega) hStep
  have hb : mid baseCell = BitVec.ofInt w (base : ℤ) := by
    rw [hFrame.rel.read hBaseAddr,(hStable _ hBase.1).trans hBase.2]
  have hc : mid countCell = BitVec.ofInt w (total : ℤ) := by
    rw [hFrame.rel.read hCountAddr,(hStable _ hCount.1).trans hCount.2]
  have hp : ∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ)) := by
    intro j hj
    simpa only [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hReady j hj
  obtain ⟨next,hRun,_,hEffect,hNeg⟩ := selectorTileScheduledDispatch_fromCells
    jobs base total (t+slack) tracked layout before after mid baseCell countCell hw hBaseCell hCountCell hb hc hp
  refine ⟨mid,next,out,slack,hSlack,hFrame,hp,?_,hEffect,hNeg⟩
  have hSwap : t+stepsPerStep S.disp*prepFuel+rawFuel = (t+rawFuel)+stepsPerStep S.disp*prepFuel := by omega
  rw [hSwap,hPrep,← hBefore,hCode]
  have hTime : t+rawFuel+slack = (t+slack)+7+
      ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel := by
    dsimp [rawFuel]
    omega
  rw [hTime]
  exact hRun

end APSPResearch

end

/-! ### merged from `SelectorHighSelectorInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The sparse stream enumerates occupied selector cells as row-major
ranks. Clear the rectangular operand, then set those cells to one. -/
def selectorHighSelectorMarksBody : Stmt :=
  pass 4 (v 0) (v 3) (k 0) ;;
  .for 4 (v 1) (.store (v 3 +' M (v 2 +' v 4)) (k 1)) ;;
  .set 0 (k 0)

def selectorHighSelectorMarksTime (span live : ℕ) : ℕ :=
  13*span+35*live+35

theorem selectorHighSelectorMarks_meets {lim : Limits} {P : Program}
    {d entry span live src dst : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ)
    (he : P[entry]? = some selectorHighSelectorMarksBody)
    (hSrc : src+live ≤ lim.space) (hDst : dst+span ≤ lim.space)
    (hSep : Apart src live dst span)
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRank : ∀ i < live, rank i < span)
    (hData : ∀ i < live, μ (src+i) = (rank i : ℤ)) :
    Meets lim P entry d [span,live,src,dst] μ (selectorHighSelectorMarksTime span live)
      (fun _ out =>
        (∀ k < span, out (dst+k) = if ∃ i < live, rank i = k then 1 else 0) ∧
        SameOutside μ out dst span) := by
  classical
  let zero : ℕ → ℤ := fun _ => 0
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < span, mem (dst+k) = if ∃ i < j, rank i = k then 1 else 0) ∧
    SameOutside μ mem dst span
  have hLive : (live : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighSelectorMarksBody selectorHighSelectorMarksTime
  refine Ends.next (13*span+6)
    (Ends.pass (c := 4) (x := 0) (y := 3) (n := span) (dst := dst) (e := k 0)
      zero ?_ ?_ hw hDst (by light_side) (by light_side) (hT := by light_time)) ?_
  · intro i hi
    light_side [zero]
  · rw [update_frame_setLocal]
    refine Ends.next (35*live+20)
      (Ends.forScratch [] inv live 25 ?_ ?_ ?_ ?_ (by simp) (by simp) hLive ?_) ?_
    · refine ⟨?_,sameOutside_wrote (μ := μ) (dst := dst) (f := zero) le_rfl⟩
      intro k hk
      simp [wrote_done (μ := μ) (dst := dst) (f := zero) hk,zero]
    · intro i loc mem hi hInv
      have hRi := hRank i hi
      have hRead : mem (src+i) = (rank i : ℤ) :=
        (hInv.2 _ (by unfold Apart Outside at *; omega)).trans (hData i hi)
      have hAddr : ((src : ℤ)+(i : ℤ)).toNat = src+i := by omega
      refine Ends.storeTo (dst+rank i) 1 ?_ (by light_side [hRead,hAddr,Nat.cast_add]) (by light_time)
      dsimp only
      refine ⟨?_,?_⟩
      · intro k hk
        by_cases e : k = rank i
        · subst k
          rw [Function.update_self]
          exact (if_pos ⟨i,by omega,rfl⟩).symm
        · have hn : dst+k ≠ dst+rank i := by omega
          rw [Function.update_of_ne hn,hInv.1 k hk]
          have hEq : (∃ p < i+1, rank p = k) ↔ ∃ p < i, rank p = k := by
            constructor
            · rintro ⟨p,hp,he⟩
              have hne : p ≠ i := fun H => e (H ▸ he).symm
              exact ⟨p,by omega,he⟩
            · rintro ⟨p,hp,he⟩
              exact ⟨p,by omega,he⟩
          exact if_congr hEq.symm rfl rfl
      · intro z hz
        have hn : z ≠ dst+rank i := by unfold Outside at hz; omega
        exact (Function.update_of_ne hn _ _).trans (hInv.2 z hz)
    · intro loc mem h
      exact Ends.setTo 0 h (by light_side) (by light_time)
    · intro
      light_side
    · simp only [Expr.cost]
      omega
    · omega
  · omega

/-- The common high selector uses one sparse mark pass followed by the
existing tensor packer. -/
def selectorHighSelectorInputBody (pMarks pTensor : ℕ) : Stmt :=
  .call pMarks [v 6,v 8,v 9,v 4] 10 ;;
  .call pTensor [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

def selectorHighSelectorInputTime (a b n live : ℕ) : ℕ :=
  selectorHighSelectorMarksTime ((a*b)^n) live+
    selectorTensorMapGenerateTime a b n+45*((a*b)^n)+120

theorem selectorHighSelectorInputTime_le {a b n live : ℕ} (hLive : live ≤ (a*b)^n) :
    selectorHighSelectorInputTime a b n live ≤
      selectorTensorMapGenerateTime a b n+93*((a*b)^n)+155 := by
  unfold selectorHighSelectorInputTime selectorHighSelectorMarksTime
  omega

theorem selectorHighSelectorInputTime_le_existingAllowance {a b n live : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hLive : live ≤ (a*b)^n) :
    selectorHighSelectorInputTime a b n live ≤
      selectorTensorMapGenerateTime a b n+565*(a^n*b^n)+140 := by
  have hPos : 0 < (a*b)^n := pow_pos (Nat.mul_pos ha hb) _
  have h := selectorHighSelectorInputTime_le hLive
  rw [← mul_pow]
  omega

theorem selectorHighSelectorInput_meets {lim : Limits} {P : Program}
    {d entry pMarks pTensor pGenerate pStage pRow pCopy pPack a b n live ranks src table dst : ℕ}
    {μ : ℕ → ℤ}
    (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighSelectorInputBody pMarks pTensor))
    (hMarks : P[pMarks]? = some selectorHighSelectorMarksBody)
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hRankFit : ranks+live ≤ lim.space)
    (hSrc : src+(a*b)^n ≤ lim.space) (hMap : table+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hRankSrc : Apart ranks live src ((a*b)^n))
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hRank : ∀ i < live, rank i < (a*b)^n)
    (hData : ∀ i < live, μ (ranks+i) = (rank i : ℤ)) :
    Meets lim P entry d [n,a,b,b^n,src,table,(((a*b)^n : ℕ) : ℤ),dst,live,ranks]
      μ (selectorHighSelectorInputTime a b n live) (fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        if ∃ i < live, rank i = selectorTensorRowMajor word then 1 else 0) ∧
      ∀ z, Outside src ((a*b)^n) z → Outside table ((a*b)^n) z →
        Outside dst ((a*b)^n) z → out z = μ z) := by
  classical
  let count := (a*b)^n
  let markFuel := selectorHighSelectorMarksTime count live
  let mapFuel := selectorTensorMapGenerateTime a b n
  have hMarkRun := selectorHighSelectorMarks_meets (d := d+1) rank hMarks hRankFit hSrc
    hRankSrc hSpace hOne hRank hData
  apply Meets.of_body he
  unfold selectorHighSelectorInputBody selectorHighSelectorInputTime
  refine Ends.callToThen hMarkRun ?_ ?_ (by omega) ?_
  swap
  · constructor
    · simp
    · rfl
  swap
  · change 6+markFuel ≤ markFuel+mapFuel+45*count+120
    omega
  intro ret mid hMid
  have hWord (i : ℕ) (hi : i < count) : |mid (src+i)| ≤ lim.word := by
    rw [hMid.1 i hi]
    split <;> simp <;> omega
  have hPackRun := selectorGenerateAndPackTensorOperand_meets (d := d+1) hTensor hGenerate hStage
    hRow hCopy hPack ha hb hN hA hB hMul hMap hSrc hDst hSrcMap hDstMap hDstSrc hWord hSpace (by omega)
  refine Ends.callTo hPackRun ?_ ?_ (by omega) ?_
  · intro r out h
    exact ⟨fun word => (h.1 word).trans (hMid.1 _ (selectorTensorRowMajor_lt word)),
      fun z hs hm hd => (h.2 z hm hd).trans (hMid.2 z hs)⟩
  · constructor
    · simp
    · rfl
  · change 10+(mapFuel+45*count+90) ≤ (markFuel+mapFuel+45*count+120)-(6+markFuel)
    omega

/-- A checked sparse selector producer meets the left-stage contract
whenever its marks enumerate the occupied owner incidences of the tile. -/
theorem selectorHighSelectorInput_pipeline_leftStage {w : ℕ} {lim : Limits} {P : Program}
    {d entry row live src table : ℕ} (J : SelectorTileScheduledJob w) (args : List ℤ)
    (rank : ℕ → ℕ) (saved : Set ℕ)
    (hMatrix : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      selectorTraceReadMatrices J.A J.B (Sum.inl word) =
        if ∃ i < live, rank i = selectorTensorRowMajor word then 1 else 0)
    (hFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved →
      Outside src (J.p.leftWidth^J.p.depth) z ∧ Outside table (J.p.leftWidth^J.p.depth) z ∧
      Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z)
    (hRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P entry d args mem (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live)
        (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              if ∃ i < live, rank i = selectorTensorRowMajor word then 1 else 0) ∧
          ∀ z, Outside src (J.p.leftWidth^J.p.depth) z → Outside table (J.p.leftWidth^J.p.depth) z →
            Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z → out z = mem z)) :
    ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P entry d args mem (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live)
        (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
          (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧ ∀ z ∈ saved, out z = mem z) := by
  intro mem hDesc
  refine (hRun mem hDesc).mono le_rfl ?_
  intro ret out h
  have hKeep (z : ℕ) (hz : J.LightDescriptorCell row z ∨ z ∈ saved) : out z = mem z := by
    obtain ⟨hs,ht,hl⟩ := hFrame z hz
    exact h.2 z hs ht hl
  exact ⟨fun word => (h.1 word).trans (hMatrix word).symm,
    fun z hz => hKeep z (Or.inl hz),fun z hz => hKeep z (Or.inr hz)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighConcreteScheduleStages` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorHighConcreteMetadataTime {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
    selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
    selectorJobDispatchRowTime+selectorJobScatterTime+640

/-- The fixed metadata emitter, sparse owner selector and CSR coefficient
gather fill the three concrete stages of a heterogeneous high job. -/
theorem selectorHighConcreteScheduleStages {w : ℕ} {lim : Limits} {P : Program}
    {d pFormula pGenerate pShapes pShape pPlace pEmit pCoef pRow pScatter scratch row live leftScratch leftMap : ℕ}
    {μ : ℕ → ℤ} (A : SelectorHighCSRScheduleABI) (J : SelectorTileScheduledJob w)
    (args : List ℤ) (rank : ℕ → ℕ)
    (packed : Matrix (Fin J.p.depth → Fin J.p.inner) (Fin J.p.depth → Fin J.p.cols) ℤ)
    (hRightMatrix : J.B = packed)
    (keep : ℕ → Prop)
    (hMetaArgs : A.metaArgs.map (frame args) = J.prepareArgs scratch row)
    (hentry : P[A.pMeta]? = some (selectorArenaPrepareJobBody pFormula pRow pScatter))
    (hFormula : P[pFormula]? = some (selectorArenaPrepareFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F)))
    (hRow : P[pRow]? = some selectorJobDispatchRowBody)
    (hScatter : P[pScatter]? = some selectorJobScatterBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : J.p.endAddress ≤ lim.space)
    (hRowPlace : row+11 ≤ J.p.start)
    (hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start)
    (hApart : Apart row 11 J.scatter.desc.toNat 6)
    (hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word)
    (hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth)
    (saved : Set ℕ)
    (hSavedClear : ∀ z ∈ saved,
      Outside scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z)
    (hIds : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j)
    (hOffsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
      μ (J.offsets+J.request j).toNat = J.offset j)
    (hRouteClear : ∀ j < J.b.count, ∀ z,
      z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat →
      Outside scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z) 
    (hRowEnd : row+11 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hLeftMatrix : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      selectorTraceReadMatrices J.A J.B (Sum.inl word) =
        if ∃ i < live, rank i = selectorTensorRowMajor word then 1 else 0)
    (hLeftFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved →
      Outside leftScratch (J.p.leftWidth^J.p.depth) z ∧
      Outside leftMap (J.p.leftWidth^J.p.depth) z ∧
      Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z)
    (hLeftRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pLeft (d+1) (A.leftArgs.map (frame args)) mem
        (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              if ∃ i < live, rank i = selectorTensorRowMajor word then 1 else 0) ∧
          ∀ z, Outside leftScratch (J.p.leftWidth^J.p.depth) z →
            Outside leftMap (J.p.leftWidth^J.p.depth) z →
            Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z → out z = mem z))
    (hRightDescKeep : ∀ z, J.LightDescriptorCell row z → keep z)
    (hRightLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → keep z)
    (hRightSavedKeep : ∀ z ∈ saved, keep z)
    (hRightRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pRight (d+1) (A.rightArgs.map (frame args)) mem
        (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices
                (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
                packed (Sum.inr word)) ∧
          ∀ z, keep z → out z = mem z)) :
    SelectorHighCSRScheduleStages A J lim P d row (selectorHighConcreteMetadataTime J)
      (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live) args μ saved := by
  constructor
  · exact hRowEnd
  · exact hMetaEnd
  · exact hScatterEnd
  · exact hLeftEnd
  · exact hRightEnd
  · rw [hMetaArgs]
    exact selectorArenaPrepareJob_descriptorData_meets (d := d+1) J hentry hFormula hGen
      hShapes hShape hPlace hEmit hCoef hRow hScatter hScratch hArena hRowPlace hScatterPlace
      hApart hCoefficient hAbi hBase hw (by omega) saved hSavedClear hIds hOffsets hRouteClear
  · exact selectorHighSelectorInput_pipeline_leftStage J _ rank saved hLeftMatrix hLeftFrame hLeftRun
  · exact selectorHighCSRTensor_pipeline_rightStage J _ packed hRightMatrix keep saved
      hRightDescKeep hRightLeftKeep hRightSavedKeep hRightRun

end APSPResearch

end

/-! ### merged from `SelectorHighConcreteScheduleDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The data read by one fixed-ABI high job. These are addresses and
reference maps; their heap authenticity is carried by JobReady. -/
structure SelectorHighConcreteJobPlan {w : ℕ} (J : SelectorTileScheduledJob w) where
  pFormula : ℕ
  pGenerate : ℕ
  pShapes : ℕ
  pShape : ℕ
  pPlace : ℕ
  pEmit : ℕ
  pCoef : ℕ
  pRow : ℕ
  pScatter : ℕ
  scratch : ℕ
  live : ℕ
  leftScratch : ℕ
  leftMap : ℕ
  rank : ℕ → ℕ
  packed : Matrix (Fin J.p.depth → Fin J.p.inner) (Fin J.p.depth → Fin J.p.cols) ℤ
  keep : ℕ → Prop

/-- Per-job prerequisites after routing and encoding. The left and right
calls authenticate the sparse owner marks and the stored redistributed
coefficients, respectively. -/
structure SelectorHighConcreteJobReady {w : ℕ} {J : SelectorTileScheduledJob w}
    (plan : SelectorHighConcreteJobPlan J) (A : SelectorHighCSRScheduleABI)
    (lim : Limits) (P : Program) (d row : ℕ) (args : List ℤ)
    (μ : ℕ → ℤ) (saved : Set ℕ) : Prop where
  hRightMatrix : J.B = plan.packed
  hMetaArgs : A.metaArgs.map (frame args) = J.prepareArgs plan.scratch row
  hentry : P[A.pMeta]? = some (selectorArenaPrepareJobBody plan.pFormula plan.pRow plan.pScatter)
  hFormula : P[plan.pFormula]? = some (selectorArenaPrepareFormulaBody plan.pGenerate plan.pCoef)
  hGen : P[plan.pGenerate]? = some (selectorArenaGenerateMetadataBody plan.pShapes plan.pPlace)
  hShapes : P[plan.pShapes]? = some (selectorArenaShapesBody plan.pShape)
  hShape : P[plan.pShape]? = some selectorArenaShapeBody
  hPlace : P[plan.pPlace]? = some (selectorArenaMetadataFromShapesBody plan.pEmit)
  hEmit : P[plan.pEmit]? = some selectorArenaMetadataBody
  hCoef : P[plan.pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F))
  hRow : P[plan.pRow]? = some selectorJobDispatchRowBody
  hScatter : P[plan.pScatter]? = some selectorJobScatterBody
  hScratch : plan.scratch+9 ≤ lim.space
  hArena : J.p.endAddress ≤ lim.space
  hRowPlace : row+11 ≤ J.p.start
  hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start
  hApart : Apart row 11 J.scatter.desc.toNat 6
  hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word
  hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word
  hBase : |J.scatter.base| ≤ lim.word
  hSavedClear : ∀ z ∈ saved,
      Outside plan.scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z
  hIds : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  hOffsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
      μ (J.offsets+J.request j).toNat = J.offset j
  hRouteClear : ∀ j < J.b.count, ∀ z,
      z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat →
      Outside plan.scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z
  hRowEnd : row+11 ≤ lim.space
  hMetaEnd : J.p.metadata.start+51 ≤ lim.space
  hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  hLeftMatrix : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      selectorTraceReadMatrices J.A J.B (Sum.inl word) =
        if ∃ i < plan.live, plan.rank i = selectorTensorRowMajor word then 1 else 0
  hLeftFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved →
      Outside plan.leftScratch (J.p.leftWidth^J.p.depth) z ∧
      Outside plan.leftMap (J.p.leftWidth^J.p.depth) z ∧
      Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z
  hLeftRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pLeft (d+1) (A.leftArgs.map (frame args)) mem
        (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              if ∃ i < plan.live, plan.rank i = selectorTensorRowMajor word then 1 else 0) ∧
          ∀ z, Outside plan.leftScratch (J.p.leftWidth^J.p.depth) z →
            Outside plan.leftMap (J.p.leftWidth^J.p.depth) z →
            Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z → out z = mem z)
  hRightDescKeep : ∀ z, J.LightDescriptorCell row z → plan.keep z
  hRightLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → plan.keep z
  hRightSavedKeep : ∀ z ∈ saved, plan.keep z
  hRightRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pRight (d+1) (A.rightArgs.map (frame args)) mem
        (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices
                (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
                plan.packed (Sum.inr word)) ∧
          ∀ z, plan.keep z → out z = mem z)

theorem SelectorHighConcreteJobReady.stages {w : ℕ} {J : SelectorTileScheduledJob w}
    {plan : SelectorHighConcreteJobPlan J} {A : SelectorHighCSRScheduleABI}
    {lim : Limits} {P : Program} {d row : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {saved : Set ℕ}
    (h : SelectorHighConcreteJobReady plan A lim P d row args μ saved)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth) :
    SelectorHighCSRScheduleStages A J lim P d row (selectorHighConcreteMetadataTime J)
      (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live) args μ saved := by
  exact selectorHighConcreteScheduleStages A J args plan.rank plan.packed h.hRightMatrix plan.keep
    h.hMetaArgs h.hentry h.hFormula h.hGen h.hShapes h.hShape h.hPlace
    h.hEmit h.hCoef h.hRow h.hScatter h.hScratch h.hArena h.hRowPlace
    h.hScatterPlace h.hApart h.hCoefficient h.hAbi h.hBase hSpace hDepth
    saved h.hSavedClear h.hIds h.hOffsets h.hRouteClear h.hRowEnd h.hMetaEnd
    h.hScatterEnd h.hLeftEnd h.hRightEnd h.hLeftMatrix h.hLeftFrame h.hLeftRun h.hRightDescKeep
    h.hRightLeftKeep h.hRightSavedKeep h.hRightRun

theorem selectorHighConcreteSchedule_dispatch_compiled
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (plan : ∀ j, SelectorHighConcreteJobPlan (jobs j))
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked : Set ℤ)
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
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+6 < S.lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hReady : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      SelectorHighConcreteJobReady (plan j) A S.lim S.P (d+2) (base+11*j) (args j) mem
        (selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j))
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let metaFuel := fun j => selectorHighConcreteMetadataTime (jobs j)
    let leftFuel := fun j => selectorHighSelectorInputTime (jobs j).p.rows (jobs j).p.inner
      (jobs j).p.depth (plan j).live
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      ∀ z : ℤ, z < 0 → next z = mid z := by
  intro metaFuel leftFuel prepFuel rawFuel
  exact selectorHighCSRSchedule_dispatch_compiled S A jobs args metaFuel leftFuel immutable μ initial
    before after baseCell countCell tracked layout he hJob hPipeline hStart hBefore hCode
    hPtrFit hIdsFit hSpace (by omega) hL hR hSmall hArgsFit hPtr hArgs hArgData
    (fun j hj mem hs => (hReady j hj mem hs).stages hSpace (by omega))
    hw hBaseCell hCountCell hBaseAddr hCountAddr hBase hCount

/-- The concrete descriptor cost is the descriptor cost already charged
by the executable high product ledger. Only the fixed argument transport
and visitor overhead is added per occupied tile. -/
theorem selectorHighConcreteSchedule_stepFuel_eq {w : ℕ} (A : SelectorHighCSRScheduleABI)
    (J : SelectorTileScheduledJob w) (plan : SelectorHighConcreteJobPlan J) :
    A.stepTime J (selectorHighConcreteMetadataTime J)
      (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live)+80+
      selectorBatchDispatchCharge J.b.count J.fuel =
      J.productFuel (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live)
        (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth)+
        (A.metaArgs.length+A.leftArgs.length+A.rightArgs.length+4*A.argc+98) := by
  unfold SelectorHighCSRScheduleABI.stepTime SelectorHighCSRScheduleABI.stageTime
    selectorLightJobPipelineTime selectorHighCSRScheduleLoadTime
    SelectorTileScheduledJob.productFuel SelectorTileScheduledJob.descriptorFuel
    selectorHighConcreteMetadataTime
  ring

/-- A uniform coefficient for the actual three-stage visitor with a
fixed tensor formula and a fixed argument layout. -/
def selectorHighConcreteVisitCoeff (A : SelectorHighCSRScheduleABI) (i k j rank : ℕ) : ℕ :=
  105+(94*i*k+60*i+105)+(94*k*j+60*k+105)+1510+
  (9*(rank*(i*k)+rank*(k*j)+(i*j)*rank)+2+180+selectorArenaMetadataTime+
    selectorJobDispatchRowTime+selectorJobScatterTime+640+
    A.metaArgs.length+A.leftArgs.length+A.rightArgs.length+4*A.argc+18)

theorem selectorHighConcreteSchedule_stepTime_le {w : ℕ}
    (A : SelectorHighCSRScheduleABI) (J : SelectorTileScheduledJob w) (live : ℕ)
    (hi : 0 < J.p.rows) (hk : 1 < J.p.inner) (hj : 0 < J.p.cols)
    (hDepth : 0 < J.p.depth)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank)
    (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hLive : live ≤ (J.p.rows*J.p.inner)^J.p.depth) :
    A.stepTime J (selectorHighConcreteMetadataTime J)
      (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live) ≤
      selectorHighConcreteVisitCoeff A J.p.rows J.p.inner J.p.cols J.p.rank*
        (J.p.depth+1)*J.p.rank^J.p.depth := by
  let width := J.p.rank^J.p.depth
  let G := 94*J.p.rows*J.p.inner+60*J.p.rows+105 + (94*J.p.inner*J.p.cols+60*J.p.inner+105)
  let M := 9*(J.p.rank*(J.p.rows*J.p.inner)+J.p.rank*(J.p.inner*J.p.cols)+(J.p.rows*J.p.cols)*J.p.rank)+2+
    180+selectorArenaMetadataTime+selectorJobDispatchRowTime+selectorJobScatterTime+640+
    A.metaArgs.length+A.leftArgs.length+A.rightArgs.length+4*A.argc+18
  have hk0 : 0 < J.p.inner := by omega
  have hRank : 0 < J.p.rank := (Nat.mul_pos hi hk0).trans_le hLeft
  have hWidth : 1 ≤ width := pow_pos hRank _
  have hl := selectorHighSelectorInputTime_le_existingAllowance hi hk0 hLive
  have hr := selectorHighCSRTensorInputTime_le_positiveDepth hk hj hDepth
  have hOperands := selectorTensorOperands_withMapsFuel_le J.p.depth hi hk0 hj hLeft hRight
  have hOperands' : selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live+
      selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth ≤ (J.p.depth*G+1510)*width := by
    have h := add_le_add hl hr
    have hCoeff : J.p.depth*(94*J.p.rows*J.p.inner+60*J.p.rows+105)+
        J.p.depth*(94*J.p.inner*J.p.cols+60*J.p.inner+105)+1510 = J.p.depth*G+1510 := by
      unfold G
      ring
    rw [hCoeff] at hOperands
    change _ ≤ (J.p.depth*G+1510)*width at hOperands
    omega
  have hWords : (J.p.coefficientWords J.F).length =
      J.p.rank*(J.p.rows*J.p.inner)+J.p.rank*(J.p.inner*J.p.cols)+(J.p.rows*J.p.cols)*J.p.rank := by
    simp [SelectorTileArena.coefficientWords,SelectorTileArena.leftWidth,
      SelectorTileArena.rightWidth,SelectorTileArena.outWidth,Nat.add_assoc]
  have hMeta := selectorArenaInstallCoefficientsTime_le (J.p.coefficientWords J.F)
  rw [hWords] at hMeta
  have hStep : A.stepTime J (selectorHighConcreteMetadataTime J)
      (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth live) ≤
      (J.p.depth*G+1510)*width+(105*J.p.depth+M) := by
    unfold SelectorHighCSRScheduleABI.stepTime SelectorHighCSRScheduleABI.stageTime
      selectorLightJobPipelineTime selectorHighCSRScheduleLoadTime
      selectorHighConcreteMetadataTime selectorArenaShapeTime
    unfold M
    omega
  refine hStep.trans ?_
  have hM := Nat.mul_le_mul_left (105*J.p.depth+M) hWidth
  calc
    _ ≤ (J.p.depth*G+1510)*width+(105*J.p.depth+M)*width :=
      add_le_add le_rfl (by simpa using hM)
    _ = ((J.p.depth*G+1510)+(105*J.p.depth+M))*width := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      change _ ≤ (105+ (94*J.p.rows*J.p.inner+60*J.p.rows+105)+
        (94*J.p.inner*J.p.cols+60*J.p.inner+105)+1510+M)*(J.p.depth+1)
      rw [show 105+(94*J.p.rows*J.p.inner+60*J.p.rows+105)+(94*J.p.inner*J.p.cols+60*J.p.inner+105)+1510+M =
        105+G+1510+M by unfold G; ring]
      nlinarith only [Nat.zero_le J.p.depth,Nat.zero_le G,Nat.zero_le M,Nat.zero_le (M*J.p.depth)]

end APSPResearch

end

/-! ### merged from `SelectorHighJobRouteAuth` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Translate a grouped occurrence slice to original request IDs. Store
the offset at the same original ID that the raw scatter consumes. Only
occupied entries of the offset region are written. -/
def selectorHighJobRouteBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' k 2 *' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 4 +' v 7) (v 9) ;;
    .store (v 5 +' v 9) (v 10)) ;;
  .set 0 (k 0)

def selectorHighJobRouteTime (count : ℕ) : ℕ := 85*count+20

private theorem selectorHighRouteOutside {p n q m i : ℕ}
    (h : Apart p n q m) (hi : i < n) : Outside q m (p+i) := by
  unfold Apart Outside at *
  omega

theorem selectorHighJobRoute_meets {lim : Limits} {P : Program}
    {d entry count all requests bucket incidence offsets ids dst : ℕ} {μ : ℕ → ℤ}
    (occurrence request : ℕ → ℕ) (offset : ℕ → ℤ)
    (he : P[entry]? = some selectorHighJobRouteBody)
    (hOcc : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all)
    (hIDs : ∀ j < all, μ (incidence+2*j) = (request j : ℤ) ∧ request j < requests)
    (hOffsets : ∀ j < all, μ (offsets+j) = offset j ∧ |offset j| ≤ lim.word)
    (hUnique : Set.InjOn (request ∘ occurrence) (Set.Iio count))
    (hBucket : bucket+count ≤ lim.space) (hIncidence : incidence+2*all ≤ lim.space)
    (hOffsetsFit : offsets+all ≤ lim.space) (hIdsFit : ids+count ≤ lim.space)
    (hDstFit : dst+requests ≤ lim.space)
    (hBucketI : Apart bucket count ids count) (hBucketD : Apart bucket count dst requests)
    (hIncI : Apart incidence (2*all) ids count) (hIncD : Apart incidence (2*all) dst requests)
    (hOffI : Apart offsets all ids count) (hOffD : Apart offsets all dst requests)
    (hSep : Apart ids count dst requests)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [count,bucket,incidence,offsets,ids,dst,requests] μ
      (selectorHighJobRouteTime count) (fun _ out =>
        (∀ i < count, out (ids+i) = (request (occurrence i) : ℤ) ∧
          out (dst+request (occurrence i)) = offset (occurrence i)) ∧
        ∀ z, Outside ids count z → Outside dst requests z → out z = μ z) := by
  let inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, mem (ids+i) = (request (occurrence i) : ℤ) ∧
      mem (dst+request (occurrence i)) = offset (occurrence i)) ∧
    ∀ z, Outside ids count z → Outside dst requests z → mem z = μ z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighJobRouteBody selectorHighJobRouteTime
  refine Ends.next (85*count+10)
    (Ends.forScratch [8,9,10] inv count 75 ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    let j := occurrence i
    let r := request j
    obtain ⟨hOccMem,hj⟩ := hOcc i hi
    obtain ⟨hReqMem,hr⟩ := hIDs j hj
    obtain ⟨hOffMem,hOffW⟩ := hOffsets j hj
    have hReadOcc : mem (bucket+i) = (j : ℤ) :=
      (hInv.2 _ (selectorHighRouteOutside hBucketI hi) (selectorHighRouteOutside hBucketD hi)).trans hOccMem
    have hReadReq : mem (incidence+2*j) = (r : ℤ) :=
      (hInv.2 _ (selectorHighRouteOutside hIncI (by omega))
        (selectorHighRouteOutside hIncD (by omega))).trans hReqMem
    have hReadOff : mem (offsets+j) = offset j :=
      (hInv.2 _ (selectorHighRouteOutside hOffI hj) (selectorHighRouteOutside hOffD hj)).trans hOffMem
    have ha : ((bucket : ℤ)+(i : ℤ)).toNat = bucket+i := by omega
    have hb : ((incidence : ℤ)+2*(j : ℤ)).toNat = incidence+2*j := by omega
    have hc : ((offsets : ℤ)+(j : ℤ)).toNat = offsets+j := by omega
    light_set (j : ℤ) using hReadOcc,ha
    light_set (r : ℤ) using hReadReq,hb
    light_set (offset j) using hReadOff,hc
    light_store (ids+i) (r : ℤ) using Nat.cast_add
    refine Ends.storeTo (dst+r) (offset j) ?_ (by light_side [Nat.cast_add]) (by light_time)
    dsimp only
    refine ⟨?_,?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst k
        have heq : ids+i ≠ dst+r := by unfold Apart at hSep; omega
        exact ⟨by rw [Function.update_of_ne heq,Function.update_self],Function.update_self ..⟩
      · have hPrev : k < i := by omega
        have hOld := hInv.1 k hPrev
        have hrOld := (hIDs _ (hOcc k (by omega)).2).2
        have hDifferent : request (occurrence k) ≠ r := by
          intro h
          exact hki (hUnique (by exact (show k < count by omega)) hi h)
        have hi1 : ids+k ≠ dst+r := by unfold Apart at hSep; omega
        have hi2 : ids+k ≠ ids+i := by omega
        have hr1 : dst+request (occurrence k) ≠ dst+r := by omega
        have hr2 : dst+request (occurrence k) ≠ ids+i := by unfold Apart at hSep; omega
        refine ⟨?_,?_⟩
        · rw [Function.update_of_ne hi1,Function.update_of_ne hi2]
          exact hOld.1
        · rw [Function.update_of_ne hr1,Function.update_of_ne hr2]
          exact hOld.2
    · intro z hi hd
      have h1 : z ≠ dst+r := by unfold Outside at hd; omega
      have h2 : z ≠ ids+i := by unfold Outside at hi; omega
      rw [Function.update_of_ne h1,Function.update_of_ne h2]
      exact hInv.2 _ hi hd
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- Within one owner group, the same original request cannot be routed twice. -/
theorem selectorHighJobRoute_unique {requests groups count : ℕ}
    (route : Fin requests → Finset (Fin groups)) (g : Fin groups)
    (occ : Fin count ↪ Fin (ownerRouteIncidences route).length)
    (hGroup : ∀ i, ((ownerRouteIncidenceVector route).get (occ i)).2 = g) :
    Function.Injective (fun i => ((ownerRouteIncidenceVector route).get (occ i)).1.val) := by
  intro i j h
  apply occ.injective
  apply (ownerRouteIncidences_nodup route).injective_get
  change (ownerRouteIncidenceVector route).get (occ i) =
    (ownerRouteIncidenceVector route).get (occ j)
  exact Prod.ext (Fin.ext h) ((hGroup i).trans (hGroup j).symm)

/-- Load a grouped slice of authentic incidence ranks and produce its dispatcher
addresses. Uniqueness of the sparse stores follows from the route itself. -/
theorem selectorHighJobRoute_owner_meets {lim : Limits} {P : Program}
    {d entry count requests groups bucket incidence offsets ids dst : ℕ} {μ : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups)) (g : Fin groups)
    (occ : Fin count ↪ Fin (ownerRouteIncidences route).length)
    (value : Fin (ownerRouteIncidences route).length → ℤ)
    (hGroup : ∀ i, ((ownerRouteIncidenceVector route).get (occ i)).2 = g)
    (he : P[entry]? = some selectorHighJobRouteBody)
    (hOcc : ∀ i : Fin count, μ (bucket+i.val) = ((occ i).val : ℤ))
    (hIDs : ∀ j : Fin (ownerRouteIncidences route).length,
      μ (incidence+2*j.val) = (((ownerRouteIncidenceVector route).get j).1.val : ℤ))
    (hOffsets : ∀ j : Fin (ownerRouteIncidences route).length,
      μ (offsets+j.val) = value j ∧ |value j| ≤ lim.word)
    (hBucket : bucket+count ≤ lim.space)
    (hIncidence : incidence+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hOffsetsFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hIdsFit : ids+count ≤ lim.space) (hDstFit : dst+requests ≤ lim.space)
    (hBucketI : Apart bucket count ids count) (hBucketD : Apart bucket count dst requests)
    (hIncI : Apart incidence (2*(ownerRouteIncidences route).length) ids count)
    (hIncD : Apart incidence (2*(ownerRouteIncidences route).length) dst requests)
    (hOffI : Apart offsets (ownerRouteIncidences route).length ids count)
    (hOffD : Apart offsets (ownerRouteIncidences route).length dst requests)
    (hSep : Apart ids count dst requests)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [count,bucket,incidence,offsets,ids,dst,requests] μ
      (selectorHighJobRouteTime count) (fun _ out =>
        (∀ i : Fin count,
          let r := ((ownerRouteIncidenceVector route).get (occ i)).1.val
          out (ids+i.val) = (r : ℤ) ∧ out (dst+r) = value (occ i)) ∧
        ∀ z, Outside ids count z → Outside dst requests z → out z = μ z) := by
  let occurrence (i : ℕ) := if hi : i < count then (occ ⟨i,hi⟩).val else 0
  let request (j : ℕ) :=
    if hj : j < (ownerRouteIncidences route).length
    then ((ownerRouteIncidenceVector route).get ⟨j,hj⟩).1.val else 0
  let offset (j : ℕ) :=
    if hj : j < (ownerRouteIncidences route).length then value ⟨j,hj⟩ else 0
  have hOcc' : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧
      occurrence i < (ownerRouteIncidences route).length := by
    intro i hi
    simpa [occurrence, hi] using And.intro (hOcc ⟨i,hi⟩) (occ ⟨i,hi⟩).isLt
  have hIDs' : ∀ j < (ownerRouteIncidences route).length,
      μ (incidence+2*j) = (request j : ℤ) ∧ request j < requests := by
    intro j hj
    simpa [request, hj] using And.intro (hIDs ⟨j,hj⟩)
      ((ownerRouteIncidenceVector route).get ⟨j,hj⟩).1.isLt
  have hOffsets' : ∀ j < (ownerRouteIncidences route).length,
      μ (offsets+j) = offset j ∧ |offset j| ≤ lim.word := by
    intro j hj
    simpa [offset, hj] using hOffsets ⟨j,hj⟩
  have hUnique : Set.InjOn (request ∘ occurrence) (Set.Iio count) := by
    intro i hi j hj h
    change i < count at hi
    change j < count at hj
    have hEq := selectorHighJobRoute_unique route g occ hGroup
    apply congrArg Fin.val (hEq (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) ?_)
    simpa [Function.comp_def, occurrence, request, hi, hj, (occ ⟨i,hi⟩).isLt,
      (occ ⟨j,hj⟩).isLt] using h
  have hRun := selectorHighJobRoute_meets (d := d) occurrence request offset he hOcc' hIDs' hOffsets'
    hUnique hBucket hIncidence hOffsetsFit hIdsFit hDstFit hBucketI hBucketD
    hIncI hIncD hOffI hOffD hSep hSpace hTwo
  obtain ⟨body,hBody,hEnd⟩ := hRun
  refine ⟨body,hBody,hEnd.mono le_rfl ?_⟩
  intro result ho
  let out := result.mem
  refine ⟨?_,ho.2⟩
  intro i
  simpa [occurrence, request, offset, i.isLt, (occ i).isLt] using ho.1 i.val i.isLt

/-- Decode the incidence embedding of a materialized counting-sort bucket. -/
theorem selectorHighJobRoute_sortedBucket {requests groups dst : ℕ} {mem : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    (keyOf : ℕ → ℕ) (g : Fin groups) (tag : ℕ)
    (hkey : ∀ j : Fin (ownerRouteIncidences route).length,
      keyOf j.val = tag → ((ownerRouteIncidenceVector route).get j).2 = g)
    (hsorted : ∀ i < (ownerRouteIncidences route).length,
      mem (dst+sortPos keyOf (ownerRouteIncidences route).length i) = (i : ℤ)) :
    let n := (ownerRouteIncidences route).length
    let lo := cntLt keyOf tag n
    let hi := cntLt keyOf (tag+1) n
    ∃ occ : Fin (hi-lo) ↪ Fin n,
      (∀ i, mem (dst+lo+i.val) = ((occ i).val : ℤ)) ∧
      ∀ i, ((ownerRouteIncidenceVector route).get (occ i)).2 = g := by
  classical
  dsimp only
  let n := (ownerRouteIncidences route).length
  let lo := cntLt keyOf tag n
  let hi := cntLt keyOf (tag+1) n
  have pick (i : Fin (hi-lo)) :
      ∃ j : Fin n, keyOf j.val = tag ∧ sortPos keyOf n j.val = lo+i.val ∧
        mem (dst+lo+i.val) = (j.val : ℤ) := by
    have h := i.isLt
    obtain ⟨j,⟨hj,hKey,hPos,hMem⟩,_⟩ :=
      selectorBucket_request_at hsorted (pos := lo+i.val) (b := tag)
        (by change lo ≤ lo+i.val; omega) (by change lo+i.val < hi; omega)
    exact ⟨⟨j,hj⟩,hKey,hPos,by simpa [Nat.add_assoc] using hMem⟩
  let f := fun i => (pick i).choose
  refine ⟨⟨f,?_⟩,fun i => (pick i).choose_spec.2.2,
    fun i => hkey _ (pick i).choose_spec.1⟩
  intro i j h
  have hiPos := (pick i).choose_spec.2.1
  have hjPos := (pick j).choose_spec.2.1
  change sortPos keyOf n (f i).val = lo+i.val at hiPos
  change sortPos keyOf n (f j).val = lo+j.val at hjPos
  rw [h,hjPos] at hiPos
  exact Fin.ext (by omega)

/-- Specialize a sorted hardware bucket to its canonical owner. -/
theorem selectorHighJobRoute_ownerSortedBucket {requests groups dst : ℕ} {mem : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    (C : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length,
      C.group i = tag ((ownerRouteIncidenceVector route).get i).2)
    (g : Fin groups)
    (hsorted : ∀ i < (ownerRouteIncidences route).length,
      mem (dst+sortPos C.groupRank (ownerRouteIncidences route).length i) = (i : ℤ)) :
    let n := (ownerRouteIncidences route).length
    let key := (alignedSampledGroupRanks C.masks C.labels (tag g)).val
    let lo := cntLt C.groupRank key n
    let hi := cntLt C.groupRank (key+1) n
    ∃ occ : Fin (hi-lo) ↪ Fin n,
      (∀ i, mem (dst+lo+i.val) = ((occ i).val : ℤ)) ∧
      ∀ i, ((ownerRouteIncidenceVector route).get (occ i)).2 = g := by
  refine selectorHighJobRoute_sortedBucket route C.groupRank g _ ?_ hsorted
  intro j h
  rw [C.groupRank_at j] at h
  apply tag.injective
  rw [← hGroup j]
  apply (alignedSampledGroupRanks C.masks C.labels).injective
  exact Fin.ext h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerMarks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Gather the authenticated row-major tensor ranks of one owner bucket. -/
def selectorHighOwnerMarksBody : Stmt :=
  .for 5 (v 0) (
    .set 6 (M (v 1 +' v 5)) ;;
    .store (v 3 +' v 5) (M (v 2 +' v 6))) ;;
  .set 0 (k 0)

def selectorHighOwnerMarksTime (count : ℕ) : ℕ := 48*count+20

theorem selectorHighOwnerMarks_meets {lim : Limits} {P : Program}
    {d entry count all bucket source marks : ℕ} {μ : ℕ → ℤ}
    (occurrence rank : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerMarksBody)
    (hOcc : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all)
    (hRank : ∀ j < all, μ (source+j) = (rank j : ℤ) ∧ (rank j : ℤ) ≤ lim.word)
    (hBucket : bucket+count ≤ lim.space) (hSource : source+all ≤ lim.space)
    (hMarks : marks+count ≤ lim.space)
    (hBucketSep : Apart marks count bucket count) (hSourceSep : Apart marks count source all)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,bucket,source,marks,all] μ
      (selectorHighOwnerMarksTime count) (fun _ out =>
        (∀ i < count, out (marks+i) = (rank (occurrence i) : ℤ)) ∧
        SameOutside μ out marks count) := by
  let value (i : ℕ) : ℤ := rank (occurrence i)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerMarksBody selectorHighOwnerMarksTime
  refine Ends.next (48*count+10)
    (Ends.forScratch [6] (fun i mem => mem = wrote μ marks value i) count 38
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hmem
    subst mem
    let j := occurrence i
    obtain ⟨hOccMem,hj⟩ := hOcc i hi
    obtain ⟨hRankMem,hr⟩ := hRank j hj
    have hOccRead : wrote μ marks value i (bucket+i) = (j : ℤ) :=
      (wrote_rest (by unfold Apart at hBucketSep; omega)).trans hOccMem
    have hRankRead : wrote μ marks value i (source+j) = (rank j : ℤ) :=
      (wrote_rest (by unfold Apart at hSourceSep; omega)).trans hRankMem
    have hReadValue : wrote μ marks value i (source+j) = value i := hRankRead
    have ha : ((bucket : ℤ)+(i : ℤ)).toNat = bucket+i := by omega
    have hb : ((source : ℤ)+(j : ℤ)).toNat = source+j := by omega
    light_set (j : ℤ) using hOccRead,ha
    refine Ends.storeTo (marks+i) (value i) ?_
      (by light_side [hReadValue,hb,Nat.cast_add]) (by light_time)
    exact wrote_succ (μ := μ) (dst := marks) (f := value) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := marks) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := marks) (f := value) le_rfl⟩
      (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- A bucket whose entries are canonical incidence indices materializes
the exact rank stream of an authenticated packed column. -/
theorem selectorHighOwnerMarks_column_meets {lim : Limits} {P : Program}
    {d entry count all bucket marks : ℕ} {μ : ℕ → ℤ}
    (C : SelectorPackedRankRouteColumn all) (occ : Fin count → Fin all)
    (he : P[entry]? = some selectorHighOwnerMarksBody)
    (hOcc : ∀ i : Fin count, μ (bucket+i.val) = ((occ i).val : ℤ))
    (hRank : ∀ j : Fin all, μ (C.output+j.val) = ((C.rank j).val : ℤ))
    (hBucket : bucket+count ≤ lim.space) (hSource : C.output+all ≤ lim.space)
    (hMarks : marks+count ≤ lim.space)
    (hBucketSep : Apart marks count bucket count) (hSourceSep : Apart marks count C.output all)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hBound : (C.count : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,bucket,C.output,marks,all] μ
      (selectorHighOwnerMarksTime count) (fun _ out =>
        (∀ i : Fin count, out (marks+i.val) = ((C.rank (occ i)).val : ℤ)) ∧
        SameOutside μ out marks count) := by
  let occurrence (i : ℕ) := if hi : i < count then (occ ⟨i,hi⟩).val else 0
  have hOcc' : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all := by
    intro i hi
    simpa [occurrence,hi] using And.intro (hOcc ⟨i,hi⟩) (occ ⟨i,hi⟩).isLt
  have hRank' : ∀ j < all, μ (C.output+j) = (C.groupRank j : ℤ) ∧
      (C.groupRank j : ℤ) ≤ lim.word := by
    intro j hj
    rw [C.groupRank_at ⟨j,hj⟩]
    have hb := (C.rank ⟨j,hj⟩).isLt
    exact ⟨hRank ⟨j,hj⟩,by omega⟩
  obtain ⟨body,hBody,hEnd⟩ := selectorHighOwnerMarks_meets (d := d) occurrence C.groupRank he
    hOcc' hRank' hBucket hSource hMarks hBucketSep hSourceSep hSpace
  refine ⟨body,hBody,hEnd.mono le_rfl ?_⟩
  intro _ h
  refine ⟨?_,h.2⟩
  intro i
  simpa only [occurrence,dif_pos i.isLt,Fin.eta,C.groupRank_at (occ i)] using h.1 i.val i.isLt

end APSPResearch

end

/-! ### merged from `SelectorHighPairedMarks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read an occurrence ID and its paired rank columns, then emit a row-major mark. -/
def selectorHighPairedMarksBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 4 +' v 7) (v 9 *' v 5 +' v 10)) ;;
  .set 0 (k 0)

def selectorHighPairedMarksTime (count : ℕ) : ℕ := 80*count+20

theorem selectorHighPairedMarks_meets {lim : Limits} {P : Program}
    {d entry count all bucket rows inners marks width : ℕ} {μ : ℕ → ℤ}
    (occurrence row inner : ℕ → ℕ)
    (he : P[entry]? = some selectorHighPairedMarksBody)
    (hOcc : ∀ i < count, μ (bucket+i) = (occurrence i : ℤ) ∧ occurrence i < all)
    (hRows : ∀ j < all, μ (rows+j) = (row j : ℤ))
    (hInners : ∀ j < all, μ (inners+j) = (inner j : ℤ))
    (hWord : ∀ j < all, ((row j*width+inner j : ℕ) : ℤ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word)
    (hBucket : bucket+count ≤ lim.space) (hRowsFit : rows+all ≤ lim.space)
    (hInnersFit : inners+all ≤ lim.space)
    (hMarks : marks+count ≤ lim.space)
    (hBucketSep : Apart marks count bucket count) (hRowsSep : Apart marks count rows all)
    (hInnersSep : Apart marks count inners all)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,bucket,rows,inners,marks,width,all] μ
      (selectorHighPairedMarksTime count) (fun _ out =>
        (∀ i < count, out (marks+i) = ((row (occurrence i)*width+inner (occurrence i) : ℕ) : ℤ)) ∧
        SameOutside μ out marks count) := by
  let value (i : ℕ) : ℤ := (row (occurrence i) : ℤ)*width+inner (occurrence i)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighPairedMarksBody selectorHighPairedMarksTime
  refine Ends.next (80*count+10)
    (Ends.forScratch [8,9,10] (fun i mem => mem = wrote μ marks value i) count 70
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hmem
    subst mem
    let j := occurrence i
    obtain ⟨hOccMem,hj⟩ := hOcc i hi
    have hOccRead : wrote μ marks value i (bucket+i) = (j : ℤ) :=
      (wrote_rest (by unfold Apart at hBucketSep; omega)).trans hOccMem
    have hRowRead : wrote μ marks value i (rows+j) = (row j : ℤ) :=
      (wrote_rest (by unfold Apart at hRowsSep; omega)).trans (hRows j hj)
    have hInnerRead : wrote μ marks value i (inners+j) = (inner j : ℤ) :=
      (wrote_rest (by unfold Apart at hInnersSep; omega)).trans (hInners j hj)
    have ha : ((bucket : ℤ)+(i : ℤ)).toNat = bucket+i := by omega
    have hb : ((rows : ℤ)+(j : ℤ)).toNat = rows+j := by omega
    have hc : ((inners : ℤ)+(j : ℤ)).toNat = inners+j := by omega
    have hw : (row j : ℤ)*width+inner j ≤ lim.word := by exact_mod_cast hWord j hj
    have hp : 0 ≤ (row (occurrence i) : ℤ)*width := by positivity
    have hwExact : (row (occurrence i) : ℤ)*width+inner (occurrence i) ≤ lim.word := hw
    light_set (j : ℤ) using hOccRead,ha
    light_set (row j : ℤ) using hRowRead,hb
    light_set (inner j : ℤ) using hInnerRead,hc
    refine Ends.storeTo (marks+i) (value i) ?_
      (by light_side [value,j,Nat.cast_add]) (by light_time)
    exact wrote_succ (μ := μ) (dst := marks) (f := value) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => by simpa [value] using wrote_done (μ := μ) (dst := marks) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := marks) (f := value) le_rfl⟩
      (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- A paired mark stream describes the compiled selector exactly when
its pairs enumerate the nonzero row and inner coordinates. -/
theorem selectorHighPairedMarks_tensor {a b depth count : ℕ}
    (row : ℕ → Fin (a^depth)) (inner : ℕ → Fin (b^depth))
    (word : Fin depth → Fin (a*b)) :
    (∃ i < count, (row i).val*b^depth+(inner i).val = selectorTensorRowMajor word) ↔
      ∃ i < count,
        row i = finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1) ∧
        inner i = finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2) := by
  let r : Fin (a^depth) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let c : Fin (b^depth) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change (∃ i < count, (row i).val*b^depth+(inner i).val = r.val*b^depth+c.val) ↔
    ∃ i < count, row i = r ∧ inner i = c
  constructor
  · rintro ⟨i,hi,h⟩
    have hp : finProdFinEquiv (row i,inner i) = finProdFinEquiv (r,c) := by
      apply Fin.ext
      simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using h
    have he := finProdFinEquiv.injective hp
    exact ⟨i,hi,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨i,hi,hr,hc⟩
    exact ⟨i,hi,by rw [hr,hc]⟩

end APSPResearch

end

/-! ### merged from `SelectorHighTrueInnerKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The anchor stream describes the entire compressed selector. Duplicate
keys can remain in the stream since the runtime mark pass sets a bit. -/
theorem indexedCompressedOwnerSelector_true_iff_anchor
    {B : Type*} {groups rows : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (test : Fin rows → Fin groups → B → Bool)
    (Anchor : Fin rows → Type*) (base : ∀ u, Anchor u → B)
    (owner : Fin rows → B → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (base u) → b ∈ copies (owner u b))
    (htest : ∀ u g b, b ∈ copies g →
      (test u g b = true ↔ b ∈ Set.range (base u) ∧ owner u b = g))
    (hfiber : ∀ u g b c, b ∈ copies g → c ∈ copies g → key g b = key g c →
      test u g b = test u g c)
    (u : Fin rows) (g : Fin groups) (k : Fin (width g)) :
    indexedCompressedOwnerSelector width copies key test u g k = true ↔
      ∃ anchor : Anchor u, owner u (base u anchor) = g ∧ key g (base u anchor) = k := by
  rw [indexedCompressedOwnerSelector_eq]
  let repr := fun g (k : Fin (width g)) => (compressedRepresentativeTable (key g) (copies g))[k.val]
  change compressedOwnerSelector repr (test u) g k = true ↔ _
  constructor
  · intro h
    cases he : repr g k with
    | none =>
      simp [compressedOwnerSelector,he] at h
    | some b =>
      have hSound := compressedRepresentativeTable_sound (key g) (copies g) k b he
      have ht : test u g b = true := by simpa [compressedOwnerSelector,he] using h
      obtain ⟨⟨i,rfl⟩,ho⟩ := (htest u g b hSound.1).mp ht
      exact ⟨i,ho,hSound.2⟩
  · rintro ⟨i,ho,hk⟩
    let b := base u i
    have hMem : b ∈ copies g := by
      rw [← ho]
      exact hcopy u b ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := compressedRepresentativeTable_complete (key g) (copies g) b hMem
    have hre : repr g k = some c := by
      rw [← hk]
      exact hc
    have hs := compressedRepresentativeTable_sound (key g) (copies g) k c hre
    have ht : test u g b = true := (htest u g b hMem).mpr ⟨⟨i,rfl⟩,ho⟩
    have hmatch : key g b = key g c := hk.trans hs.2.symm
    have ht' := (hfiber u g b c hMem hs.1 hmatch).symm.trans ht
    simpa [compressedOwnerSelector,hre] using ht'

/-- Emit one inner key per anchor and retain duplicates if different
anchors compress to the same key. The size is the anchor count, irrespective
of the number of keys in the rectangular tensor. -/
def selectorHighAnchorInnerKeys {Anchor B : Type*}
    (anchors : List Anchor) (base : Anchor → B) (key : B → ℕ) : List ℕ :=
  anchors.map (key ∘ base)

theorem selectorHighAnchorInnerKeys_length {Anchor B : Type*}
    (anchors : List Anchor) (base : Anchor → B) (key : B → ℕ) :
    (selectorHighAnchorInnerKeys anchors base key).length = anchors.length := by
  simp [selectorHighAnchorInnerKeys]

/-- The concrete high selector can enumerate its order-exact anchors
before projecting their owner and compressed key. -/
theorem indexedCompressedOwnerSelector_true_iff_cappedAnchor
    {I G : Type} [Fintype I] [DecidableEq I]
    {groups rows : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (query : Fin rows → I → Option (Bool × Bool)) (order : ℕ)
    (hc : ∀ u (anchor : AlignedHighBoxKey (alignedBasePrivateSites (query u)) order),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv order).symm anchor).val).val)
    (width : Fin groups → ℕ)
    (copies : Fin groups → List {base // AlignedBaseWithinCaps sites cap base})
    (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (width g))
    (test : Fin rows → Fin groups → {base // AlignedBaseWithinCaps sites cap base} → Bool)
    (owner : Fin rows → {base // AlignedBaseWithinCaps sites cap base} → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) order (hc u)) →
      b ∈ copies (owner u b))
    (htest : ∀ u g b, b ∈ copies g →
      (test u g b = true ↔
        b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) order (hc u)) ∧ owner u b = g))
    (hfiber : ∀ u g b c, b ∈ copies g → c ∈ copies g → key g b = key g c →
      test u g b = test u g c)
    (u : Fin rows) (g : Fin groups) (k : Fin (width g)) :
    indexedCompressedOwnerSelector width copies key test u g k = true ↔
      ∃ a : AlignedHighBoxKey (alignedBasePrivateSites (query u)) order,
        let b := alignedAnchorCappedBase sites cap (query u) order (hc u) a
        owner u b = g ∧ key g b = k :=
  indexedCompressedOwnerSelector_true_iff_anchor width copies key test _
    (fun u => alignedAnchorCappedBase sites cap (query u) order (hc u))
    owner hcopy htest hfiber u g k

theorem selectorHighAnchorStream_card {I : Type} [Fintype I] [DecidableEq I]
    {rows H : ℕ} (query : Fin rows → I → Option (Bool × Bool)) (order : ℕ)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H) :
    Fintype.card (Σ u, AlignedHighBoxKey (alignedBasePrivateSites (query u)) order) =
      rows * (H.choose order * 4^order) := by
  rw [Fintype.card_sigma]
  simp only [alignedHighBoxKey_card, hH, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

end APSPResearch

end

/-! ### merged from `SelectorHighAnchorVisit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- For one subset, visit every packed base-four labeling in rank order.
The callback receives [support length, support pointer, label rank, context]. -/
def selectorHighAnchorLabelsBody (pEmit : ℕ) : Stmt :=
  .for 4 (v 0) (.call pEmit [v 1,v 2,v 4,v 3] 5) ;;
  .set 0 (k 0)

def selectorHighAnchorLabelsTime (order work : ℕ) : ℕ :=
  4^order*(work+18)+20

theorem selectorHighAnchorLabels_meets {lim : Limits} {P : Program}
    {d entry pEmit order ptr ctx work : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighAnchorLabelsBody pEmit))
    (hinit : inv 0 μ) (hCount : ((4^order : ℕ) : ℤ) ≤ lim.word)
    (hDepth : d < lim.depth)
    (hEmit : ∀ j < (4 : ℕ)^order, ∀ mem, inv j mem →
      Meets lim P pEmit (d+1) [order,ptr,j,ctx] mem work
        (fun _ out => inv (j+1) out)) :
    Meets lim P entry d [4^order,order,ptr,ctx] μ (selectorHighAnchorLabelsTime order work)
      (fun _ out => inv (4^order) out) := by
  have hNonneg : 0 ≤ lim.word := (by positivity : 0 ≤ ((4^order : ℕ) : ℤ)).trans hCount
  apply Meets.of_body he
  unfold selectorHighAnchorLabelsBody selectorHighAnchorLabelsTime
  refine Ends.next (4^order*(work+18)+10)
    (Ends.forScratch [5] inv (4^order) (work+8) hinit
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    refine Ends.callTo (hEmit i hi mem hInv) (fun _ _ h => h) ?_ hDepth ?_
    · light_side
    · light_time
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left (4^order) (show 1+(work+8)+7 ≤ work+18 by omega)
    omega
  · omega

/-- Adapt the existing subset callback ABI. The context starts with the
fixed label count and remains available to the emit callback. -/
def selectorHighAnchorSubsetBody (pLabels : ℕ) : Stmt :=
  .call pLabels [M (v 2),v 0,v 1,v 2] 0

theorem selectorHighAnchorSubset_meets {lim : Limits} {P : Program}
    {d entry pLabels pEmit order ptr ctx work : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (hEntry : P[entry]? = some (selectorHighAnchorSubsetBody pLabels))
    (hLabels : P[pLabels]? = some (selectorHighAnchorLabelsBody pEmit))
    (hinit : inv 0 μ) (hCount : ((4^order : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx < lim.space) (hCtxData : μ ctx = ((4^order : ℕ) : ℤ))
    (hDepth : d+1 < lim.depth)
    (hEmit : ∀ j < (4 : ℕ)^order, ∀ mem, inv j mem →
      Meets lim P pEmit (d+2) [order,ptr,j,ctx] mem work
        (fun _ out => inv (j+1) out)) :
    Meets lim P entry d [order,ptr,ctx] μ (selectorHighAnchorLabelsTime order work+10)
      (fun _ out => inv (4^order) out) := by
  apply Meets.of_body hEntry
  unfold selectorHighAnchorSubsetBody
  refine Ends.callTo (selectorHighAnchorLabels_meets inv hLabels hinit hCount (by omega) hEmit)
    (fun _ _ h => h) ?_ (by omega) (by light_time)
  have hn : 0 ≤ ((4^order : ℕ) : ℤ) := by positivity
  light_side [hCtxData]

def selectorHighAnchorVisitTime (n order work : ℕ) : ℕ :=
  16*order+n.choose order*(selectorHighAnchorLabelsTime order work+60*order+145)+65

/-- Visit exactly the capped supports and all their base-four label ranks,
keeping the current support stable for each emit call. -/
theorem selectorHighAnchorVisit_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop pSubset pLabels pEmit pStep pPivot pSuffix order n ptr ctx work : ℕ}
    {μ : ℕ → ℤ} (acc : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pSubset pStep))
    (hSubset : P[pSubset]? = some (selectorHighAnchorSubsetBody pLabels))
    (hLabels : P[pLabels]? = some (selectorHighAnchorLabelsBody pEmit))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hinitFrame : ∀ mem, SameOutside μ mem ptr order → acc 0 0 mem)
    (hk : order ≤ n) (hp : ptr+order ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : ctx < lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+4 < lim.depth)
    (hCount : ((4^order : ℕ) : ℤ) ≤ lim.word)
    (hCtxData : ∀ s mem, acc s 0 mem → mem ctx = ((4^order : ℕ) : ℤ))
    (hEmit : ∀ s < n.choose order, ∀ j < (4 : ℕ)^order, ∀ mem, acc s j mem →
      (∀ i < order, mem (ptr+i) = ((selectorSubsetSequence hk s).coords i : ℤ)) →
      Meets lim P pEmit (d+4) [order,ptr,j,ctx] mem work (fun _ out =>
        acc s (j+1) out ∧ ∀ i < order, out (ptr+i) = ((selectorSubsetSequence hk s).coords i : ℤ)))
    (hNext : ∀ s < n.choose order, ∀ mem, acc s (4^order) mem → acc (s+1) 0 mem)
    (hstable : ∀ s ≤ n.choose order, ∀ mem out, acc s 0 mem →
      SameOutside mem out ptr order → acc s 0 out) :
    Meets lim P entry d [order,n,ptr,ctx] μ (selectorHighAnchorVisitTime n order work)
      (fun _ out => acc (n.choose order) 0 out) := by
  have hVisit := selectorVisitAllSubsets_meets (d := d) (ctx := ctx) (fun _ => selectorHighAnchorLabelsTime order work+10)
    (fun s => acc s 0) hentry hInit hLoop hstepCode hpivot hsuffix hinitFrame hk hp hn
    (by omega) hw hone (by omega) ?_ hstable
  · unfold selectorHighAnchorVisitTime
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
      show selectorHighAnchorLabelsTime order work+10+(60*order+95)+40 =
        selectorHighAnchorLabelsTime order work+60*order+145 by omega] using hVisit
  · intro s hs mem ha hm
    refine (selectorHighAnchorSubset_meets
      (fun j out => acc s j out ∧
        ∀ i < order, out (ptr+i) = ((selectorSubsetSequence hk s).coords i : ℤ))
      hSubset hLabels ⟨ha,hm⟩ hCount hctx (hCtxData s mem ha) (by omega)
      (fun j hj mid h => hEmit s hs j hj mid h.1 h.2)).mono le_rfl ?_
    intro _ out h
    exact ⟨hNext s hs out h.1,h.2⟩

/-- The two loop counters index the anchor type bijectively. The
support equivalence uses the same sorted coordinates as the RAM visitor. -/
noncomputable def selectorHighAnchorLoopEquiv (n order : ℕ) :
    Fin (n.choose order) × Fin (4^order) ≃ AlignedHighBoxKey (Fin n) order := by
  let support : Fin (n.choose order) ≃ Set.powersetCard (Fin n) order :=
    ((SelectorSubset.enumerate n order).toEquiv.trans
      (SelectorSubset.embeddingEquiv n order)).trans Set.powersetCard.ofFinEmbEquiv
  let label : Fin 4 ≃ Bool × Bool :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)
  let labels (s : Set.powersetCard (Fin n) order) :
      Fin (4^order) ≃ (s.val → Bool × Bool) :=
    finFunctionFinEquiv.symm.trans
      (Equiv.arrowCongr (Set.powersetCard.orderIsoOfFin s).toEquiv label)
  exact (Equiv.prodCongr support (Equiv.refl _)).trans
    (Equiv.sigmaEquivProdOfEquiv fun s => (labels s).symm).symm

section

open APSP.PriceCertificate

/-- Finite anchor inventory at a fixed order, including all base-four labels. -/
theorem selectorHighAnchorCount_le_exp (H order : ℕ) (hOrder : order ≤ H) :
    ((H.choose order*4^order : ℕ) : ℝ) ≤
      Real.exp (selectionEntropy H order+(order : ℝ)*Real.log 4) := by
  have hChoose : (0 : ℝ) < H.choose order := by exact_mod_cast Nat.choose_pos hOrder
  have hLog : Real.log (H.choose order : ℝ) ≤ selectionEntropy H order :=
    (log_choose_entropy_bounds H order hOrder).2
  have hExp := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log hChoose] at hExp
  have hPow : Real.exp ((order : ℝ)*Real.log 4) = (4 : ℝ)^order := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  push_cast
  rw [Real.exp_add,hPow]
  exact mul_le_mul_of_nonneg_right hExp (by positivity)

/-- Sum anchor counts at varying query sizes and orders. The supplied
rate bounds the entropy of the actual query/order pairs. -/
theorem selectorHighAnchorInventory_le {ι : Type*}
    (visits : Finset ι) (privateSize order : ι → ℕ) (n rate C : ℝ)
    (hn : 0 < n)
    (hOrder : ∀ i ∈ visits, order i ≤ privateSize i)
    (hEntropy : ∀ i ∈ visits,
      selectionEntropy (privateSize i) (order i)+(order i : ℝ)*Real.log 4 ≤ rate*Real.log n)
    (hVisits : (visits.card : ℝ) ≤ C) :
    (∑ i ∈ visits, (((privateSize i).choose (order i)*4^(order i) : ℕ) : ℝ)) ≤ C*n^rate := by
  calc
    _ ≤ ∑ _i ∈ visits, n^rate := by
      apply Finset.sum_le_sum
      intro i hi
      refine (selectorHighAnchorCount_le_exp _ _ (hOrder i hi)).trans ?_
      rw [Real.rpow_def_of_pos hn, mul_comm (Real.log n) rate]
      exact Real.exp_le_exp.mpr (hEntropy i hi)
    _ = (visits.card : ℝ)*n^rate := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hVisits (by positivity)

end

end APSPResearch

end

/-! ### merged from `SelectorHighAnchorDigit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Resolve one private support coordinate, extract the least significant
base-four label, and install its positive code in a copied query word.
The quotient is returned for the next support coordinate. -/
def selectorHighAnchorDigitBody (pDiv : ℕ) : Stmt :=
  .set 7 (v 3 +' M (v 2 +' v 1)) ;;
  .call pDiv [v 0,k 4,v 4,v 5,v 6,v 7] 0 ;;
  .store (v 7) (M (v 7) +' k 1)

def selectorHighAnchorDigitTime (rank bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank 4 bits+25

theorem selectorHighAnchorDigit_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rank coord sites dst fr powers bits V n size : ℕ}
    {μ : ℕ → ℤ} (site : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighAnchorDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth) (hmod : Emod.Pre lim 4 V fr)
    (hrank : rank ≤ V) (hbits : rank/4 < 2^bits)
    (hmax : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hCoord : coord < n) (hSites : sites+n ≤ fr)
    (hSite : site coord < size) (hDest : dst+size ≤ fr)
    (hRead : μ (sites+coord) = (site coord : ℤ)) :
    Meets lim P entry d [rank,coord,sites,dst,fr,powers,bits] μ
      (selectorHighAnchorDigitTime rank bits) (fun ret out =>
        ret = ((rank/4 : ℕ) : ℤ) ∧
        out (dst+site coord) = ((rank%4+1 : ℕ) : ℤ) ∧
        ∀ i < fr, i ≠ dst+site coord → out i = μ i) := by
  let addr := dst+site coord
  have hSpace := hmod.word
  have hFree := hmod.space
  have hScratch := hmod.free
  have hAddr : addr < fr := by dsimp [addr]; omega
  have hSide : ((sites : ℤ)+coord).toNat = sites+coord := by omega
  have hRem := Nat.mod_lt rank (show 0 < 4 by decide)
  have hFour : (4 : ℤ) ≤ lim.word := by
    have hp : (1 : ℤ) ≤ 2^bits := one_le_pow₀ (by decide)
    omega
  apply Meets.of_body he
  unfold selectorHighAnchorDigitBody selectorHighAnchorDigitTime
  light_set (addr : ℤ) using hRead,hSide,addr,Nat.cast_add
  have hCall := selectorNatDivmod_meets (d := d+1) (dst := addr)
    hDiv hm hq (by omega) hmod hrank hbits hmax hpow hregion hAddr
  light_call hCall with quot mem hPost
  obtain ⟨rfl,hLabel,hKeep⟩ := hPost
  light_store addr ((rank%4+1 : ℕ) : ℤ) using hLabel,Nat.cast_add
  refine ⟨rfl,Function.update_self ..,?_⟩
  intro i hi hne
  change Function.update mem addr ((rank%4+1 : ℕ) : ℤ) i = μ i
  change i ≠ addr at hne
  rw [Function.update_of_ne hne]
  exact hKeep i hi hne

end APSPResearch

end

/-! ### merged from `SelectorHighAnchorWord` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Visit the support in increasing order, threading the quotient through
the packed label stream. -/
def selectorHighAnchorWordLoopBody (pDigit : ℕ) : Stmt :=
  .for 8 (v 0) (
    .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7] 1) ;;
  .set 0 (k 0)

def selectorHighAnchorWordLoopTime (count tick : ℕ) : ℕ := count*(tick+25)+20

theorem selectorHighAnchorWordLoop_meets {lim : Limits} {P : Program}
    {d entry pDigit count rank support sites dst fr powers bits tick : ℕ} {μ : ℕ → ℤ}
    (coord : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighAnchorWordLoopBody pDigit))
    (hinit : inv 0 μ) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSupport : support+count ≤ lim.space)
    (hCoord : ∀ i < count, (coord i : ℤ) ≤ lim.word)
    (hRead : ∀ i < count, ∀ mem, inv i mem → mem (support+i) = (coord i : ℤ))
    (hStep : ∀ i < count, ∀ mem, inv i mem →
      Meets lim P pDigit (d+1) [(rank/4^i : ℕ),coord i,sites,dst,fr,powers,bits] mem tick
        (fun ret out => ret = ((rank/4^(i+1) : ℕ) : ℤ) ∧ inv (i+1) out)) :
    Meets lim P entry d [count,rank,support,sites,dst,fr,powers,bits] μ
      (selectorHighAnchorWordLoopTime count tick) (fun _ out => inv count out) := by
  let args (i : ℕ) : List ℤ := [count,(rank/4^i : ℕ),support,sites,dst,fr,powers,bits,i]
  let I (i : ℕ) (σ : State) := ∃ mem, σ = ⟨frame (args i),mem⟩ ∧ inv i mem
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighAnchorWordLoopBody selectorHighAnchorWordLoopTime
  refine Ends.pieceThen (T₁ := count*(tick+25)+10)
    (Ends.for (Q := I count) I count (tick+15) ?_ ?_ ?_ ?_ hCount ?_) ?_ ?_
  · refine ⟨μ,?_,hinit⟩
    rw [update_frame_setLocal]
    simp [args,setLocal]
  · intro i _ hi _ h
    obtain ⟨mem,rfl,hInv⟩ := h
    refine Ends.callTo (hStep i hi mem hInv) ?_ ?_ hDepth ?_
    · rintro _ out ⟨rfl,hOut⟩
      refine ⟨by simp [args,setLocal],out,?_,hOut⟩
      simp [args,update_frame_setLocal,setLocal]
    · have hAddr : ((support : ℤ)+(i : ℤ)).toNat = support+i := by omega
      have hh := hRead i hi mem hInv
      have hs := hCoord i hi
      light_side [args,hAddr,hh]
    · light_time
  · intro _ _ h
    exact h
  · intro i _ hi _ h
    obtain ⟨mem,rfl,_⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+15)+7 ≤ tick+25 by omega)
    omega
  · intro _ h
    obtain ⟨mem,rfl,hInv⟩ := h
    exact Ends.setTo 0 hInv (by light_side [args]) (by light_time)
  · light_time

/-- Copy the authenticated query, then install every anchor digit. -/
def selectorHighAnchorWordBody (pCopy pLoop : ℕ) : Stmt :=
  .call pCopy [v 9,v 4,v 8] 10 ;;
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

def selectorHighAnchorDigitBudget (V bits : ℕ) : ℕ  :=
  43*(Nat.log 2 (V+1)+1)+exactQuotientTime bits+94

theorem selectorHighAnchorDigitTime_le {rank V bits : ℕ} (h : rank ≤ V) :
    selectorHighAnchorDigitTime rank bits ≤ selectorHighAnchorDigitBudget V bits := by
  unfold selectorHighAnchorDigitBudget selectorHighAnchorDigitTime selectorNatDivmodTime emodTime
  have ht := emodRounds_le (M := 4) h
  omega

theorem selectorHighAnchorWord_meets {lim : Limits} {P : Program}
    {d entry pCopy pLoop pDigit pDiv pMod pQuot count rank support sites dst fr powers bits V
      query n size : ℕ} {μ : ℕ → ℤ}
    (coord site : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighAnchorWordBody pCopy pLoop))
    (hCopy : P[pCopy]? = some copyBody)
    (hLoop : P[pLoop]? = some (selectorHighAnchorWordLoopBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighAnchorDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hmod : Emod.Pre lim 4 V fr)
    (hrank : rank ≤ V) (hbits : rank/4 < 2^bits)
    (hmax : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hQuery : query+size ≤ lim.space) (hSup : support+count ≤ fr)
    (hSites : sites+n ≤ fr) (hDst : dst+size ≤ fr)
    (hSepQuery : Apart query size dst size)
    (hSepSup : Apart dst size support count) (hSepSites : Apart dst size sites n)
    (hSepPow : Apart dst size powers bits)
    (hCoord : ∀ i < count, coord i < n) (hSite : ∀ j < n, site j < size)
    (hUnique : Set.InjOn (site ∘ coord) (Set.Iio count))
    (hSupportData : ∀ i < count, μ (support+i) = (coord i : ℤ))
    (hSiteData : ∀ j < n, μ (sites+j) = (site j : ℤ)) :
    Meets lim P entry d [count,rank,support,sites,dst,fr,powers,bits,size,query] μ
      (copyTime size+selectorHighAnchorWordLoopTime count (selectorHighAnchorDigitBudget V bits)+30)
      (fun _ out =>
        (∀ i < count, out (dst+site (coord i)) = ((rank/4^i%4+1 : ℕ) : ℤ)) ∧
        (∀ i < size, (∀ j < count, site (coord j) ≠ i) → out (dst+i) = μ (query+i)) ∧
        ∀ i < fr, Outside dst size i → out i = μ i) := by
  let inv (step : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < step, mem (dst+site (coord i)) = ((rank/4^i%4+1 : ℕ) : ℤ)) ∧
    (∀ i < size, (∀ j < step, site (coord j) ≠ i) → mem (dst+i) = μ (query+i)) ∧
    ∀ i < fr, Outside dst size i → mem i = μ i
  have hSpace := hmod.space
  have hScratch := hmod.free
  have hWord := hmod.word
  apply Meets.of_body he
  unfold selectorHighAnchorWordBody
  refine Ends.callToThen (copy_meets hCopy hSpace hQuery (by omega) hSepQuery) ?_
    (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨hCopyData,hCopyFrame⟩
  have hInit : inv 0 mid :=
    ⟨by simp,fun i hi _ => hCopyData i hi,fun _ _ hi => hCopyFrame _ hi⟩
  have hRun := selectorHighAnchorWordLoop_meets (d := d+1) (pDigit := pDigit) (rank := rank)
    (sites := sites) (dst := dst) (fr := fr) (powers := powers) (bits := bits)
    (tick := selectorHighAnchorDigitBudget V bits) coord inv hLoop hInit (by omega)
    hSpace (by omega) (fun i hi => by have := hCoord i hi; omega)
    (fun i hi mem h => (h.2.2 _ (by omega)
      (by unfold Outside Apart at *; omega)).trans (hSupportData i hi)) ?_
  · exact Ends.callTo hRun (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · intro i hi mem h
    let r := rank/4^i
    let addr := dst+site (coord i)
    have hCoord' := hCoord i hi
    have hSite' := hSite _ hCoord'
    have hLe : r ≤ rank := Nat.div_le_self _ _
    have hBits' : r/4 < 2^bits :=
      (Nat.div_le_div_right (c := 4) hLe).trans_lt hbits
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hpow.congr
      intro j hj
      rw [length_powList] at hj
      exact h.2.2 _ (by omega) (by unfold Outside Apart at *; omega)
    have hData := (h.2.2 (sites+coord i) (by omega)
      (by unfold Outside Apart at *; omega)).trans (hSiteData _ hCoord')
    have hDigitRun := selectorHighAnchorDigit_meets (d := d+2) (rank := r) site hDigit hDiv hm hq
      (by omega) hmod (hLe.trans hrank) hBits' hmax hPow' hregion hCoord' hSites hSite' hDst hData
    refine hDigitRun.mono (selectorHighAnchorDigitTime_le (hLe.trans hrank)) ?_
    rintro _ out ⟨hRet,hWrite,hFrame⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [r,Nat.div_div_eq_div_mul,pow_succ] using hRet
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact hWrite
      · have hNe : site (coord j) ≠ site (coord i) := by
          intro heq
          have hh := hUnique (show j < count by omega) hi heq
          omega
        have hFit := hSite _ (hCoord j (by omega))
        exact (hFrame _ (by omega) (by omega)).trans (h.1 j hj')
    · intro j hj hNot
      exact (hFrame _ (by omega) (by
        have hh := hNot i (by omega)
        dsimp [addr]
        omega)).trans (h.2.1 j hj (fun a ha => hNot a (by omega)))
    · intro j hj hout
      exact (hFrame _ hj (by unfold Outside at hout; dsimp [addr]; omega)).trans (h.2.2 j hj hout)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerMinimum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Least eligible code in one bounded block. Initialize with an upper
sentinel, and encode every ineligible candidate by the same sentinel. -/
def selectorHighOwnerMinimumBody : Stmt :=
  .for 3 (v 0) (
    .set 4 (M (v 1 +' v 3)) ;;
    .ite (v 4 <' v 2) (.set 2 (v 4)) .skip) ;;
  .set 0 (v 2)

def selectorHighOwnerPrefixMin (value : ℕ → ℕ) (sentinel : ℕ) : ℕ → ℕ
  | 0 => sentinel
  | i+1 => min (value i) (selectorHighOwnerPrefixMin value sentinel i)

def selectorHighOwnerMinimumTime (count : ℕ) : ℕ := 38*count+20

theorem selectorHighOwnerMinimum_meets {lim : Limits} {P : Program}
    {d entry count src sentinel : ℕ} {μ : ℕ → ℤ} (value : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerMinimumBody)
    (hSrc : src+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData : ∀ i < count, μ (src+i) = (value i : ℤ) ∧ value i ≤ sentinel) :
    Meets lim P entry d [count,src,sentinel] μ (selectorHighOwnerMinimumTime count)
      (fun ret out => ret = (selectorHighOwnerPrefixMin value sentinel count : ℤ) ∧ out = μ) := by
  let best := selectorHighOwnerPrefixMin value sentinel
  let args (i : ℕ) (scratch : ℤ) : List ℤ := [count,src,best i,i,scratch]
  let I (i : ℕ) (σ : State) := ∃ scratch, σ = ⟨frame (args i scratch),μ⟩
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hBest (i : ℕ) : best i ≤ sentinel := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change min (value i) (best i) ≤ sentinel
      exact (min_le_right _ _).trans ih
  apply Meets.of_body he
  unfold selectorHighOwnerMinimumBody selectorHighOwnerMinimumTime
  refine Ends.pieceThen (T₁ := 38*count+10)
    (Ends.for (Q := I count) I count 28 ?_ ?_ ?_ ?_ hCount ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [update_frame_setLocal]
    change State.mk (frame (setLocal [↑count,↑src,↑sentinel] 3 0)) μ =
      State.mk (frame [↑count,↑src,↑sentinel,0,0]) μ
    rw [show setLocal ([↑count,↑src,↑sentinel] : List ℤ) 3 0 = [↑count,↑src,↑sentinel,0] by rfl]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 1).symm
  · intro i _ hi _ h
    obtain ⟨scratch,rfl⟩ := h
    have ⟨hRead,hLe⟩ := hData i hi
    have hAddr : ((src : ℤ)+(i : ℤ)).toNat = src+i := by omega
    have hb := hBest i
    have hv : (value i : ℤ) ≤ lim.word := by omega
    light_set (value i : ℤ) using args,hRead,hAddr
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hlt
      have hz : (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hlt
      have hEq : best (i+1) = value i := min_eq_left (by exact_mod_cast hz.le)
      refine Ends.setTo (value i : ℤ) ?_ (by light_side [args]) (by light_time)
      refine ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
    · intro hn
      have hz : ¬ (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hn
      have hEq : best (i+1) = best i := min_eq_right (by exact_mod_cast le_of_not_gt hz)
      refine Ends.skip ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    obtain ⟨scratch,rfl⟩ := h
    light_side [args]
  · light_time
  · intro _ h
    obtain ⟨scratch,rfl⟩ := h
    have h := hBest count
    exact Ends.setTo (best count : ℤ) ⟨rfl,rfl⟩
      (by light_side [args]) (by light_time)
  · light_time

/-- The streamed minimum is exact even when the catalog is empty and
all its evaluated entries equal the sentinel. -/
theorem selectorHighOwnerPrefixMin_le_value (value : ℕ → ℕ) (sentinel count : ℕ)
    {i : ℕ} (hi : i < count) :
    selectorHighOwnerPrefixMin value sentinel count ≤ value i := by
  induction count with
  | zero => omega
  | succ count ih =>
    change min (value count) (selectorHighOwnerPrefixMin value sentinel count) ≤ value i
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem selectorHighOwnerPrefixMin_witness (value : ℕ → ℕ) (sentinel count : ℕ) :
    selectorHighOwnerPrefixMin value sentinel count = sentinel ∨
      ∃ i < count, selectorHighOwnerPrefixMin value sentinel count = value i := by
  induction count with
  | zero => exact Or.inl rfl
  | succ count ih =>
    change min (value count) (selectorHighOwnerPrefixMin value sentinel count) = sentinel ∨ _
    by_cases h : value count ≤ selectorHighOwnerPrefixMin value sentinel count
    · right
      exact ⟨count,by omega,min_eq_left h⟩
    · simp only [selectorHighOwnerPrefixMin,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      rcases ih with hsent | ⟨i,hi,hval⟩
      · exact Or.inl hsent
      · exact Or.inr ⟨i,by omega,hval⟩

/-- Pack the nonnegative block ranks with fixed positive place values.
Independent eligible catalogs then have a coordinatewise canonical
minimum, eliminating Cartesian-product search. -/
theorem selectorHighOwnerBlockMin {B : Type*} [Fintype B]
    (catalog : B → Finset ℕ) (hLive : ∀ i, (catalog i).Nonempty)
    (stride : B → ℕ) (hStride : ∀ i, 0 < stride i) :
    let smallest := fun i => (catalog i).min' (hLive i)
    (∀ i, smallest i ∈ catalog i) ∧
    ∀ candidate : B → ℕ, (∀ i, candidate i ∈ catalog i) →
      (∑ i, stride i*smallest i) ≤ (∑ i, stride i*candidate i) ∧
      ((∑ i, stride i*smallest i) = (∑ i, stride i*candidate i) → candidate = smallest) := by
  classical
  let smallest := fun i => (catalog i).min' (hLive i)
  change (∀ i, smallest i ∈ catalog i) ∧ _
  refine ⟨fun i => Finset.min'_mem _ _,?_⟩
  intro candidate hc
  have hle (i : B) : smallest i ≤ candidate i := (catalog i).min'_le _ (hc i)
  refine ⟨Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hle i)),?_⟩
  intro he
  funext i
  by_contra hne
  have hlt : smallest i < candidate i := lt_of_le_of_ne (hle i) (Ne.symm hne)
  have hsum : (∑ j, stride j*smallest j) < (∑ j, stride j*candidate j) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact Nat.mul_le_mul_left _ (hle j)
    · exact ⟨i,Finset.mem_univ i,Nat.mul_lt_mul_of_pos_left hlt (hStride i)⟩
  exact (ne_of_lt hsum) he

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerFactorization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The sampled eligible mask table for one fixed numerical profile. -/
def eligibleMasks (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool)) :
    Finset (Fin (2^Fintype.card I)) :=
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) ((alignedMaskCode (I := I)).symm m) p.remove p.add) :=
    fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  p.sampleMasks.filter fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
    (alignedBasePrivateSites base) ((alignedMaskCode (I := I)).symm m) p.remove p.add

/-- The sampled eligible label table is evaluated at the chosen mask. -/
def eligibleLabels (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool))
    (m : Fin (2^Fintype.card I)) : Finset ℕ :=
  let mask := (alignedMaskCode (I := I)).symm m
  (p.sampleLabels m).filter fun l =>
    alignedBasePrivateSites (alignedIndexedOwnerWord mask l) = mask ∧
    (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask l) base true).card =
      p.privateChanges ∧
    (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask l) base false).card =
      p.ordinaryChanges

theorem owner_eq_canonicalEligible (p : AlignedLocalOwnerProfile I)
    (query base : I → Option (Bool × Bool)) :
    p.owner query base = alignedCanonicalOwner (p.eligibleMasks query base)
      (p.eligibleLabels query base) := rfl

end AlignedLocalOwnerProfile

/-- A sampled blockwise group has a unique two-stage packed minimum.
The chosen vector comes from the already authenticated product route,
and the first minimum is over masks alone. -/
theorem selectorHighOwnerProfileFactorization {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b))
    (query base : ∀ b, I b → Option (Bool × Bool))
    (incidence : ∀ b, (query b, base b) ∈ (profiles b).incidences)
    (maskStride labelStride : Fin blocks → ℕ)
    (hMaskStride : ∀ b, 0 < maskStride b) (hLabelStride : ∀ b, 0 < labelStride b) :
    ∃ owner ∈ prepareProfiledBlockRoutes profiles query,
      (∀ b, (profiles b).prepareOwner (query b) (base b) = some ((owner b).1,(owner b).2)) ∧
      (∀ (mask : ∀ b, Fin (2^Fintype.card (I b))),
        (∀ b, mask b ∈ (profiles b).eligibleMasks (query b) (base b)) →
        (∑ b, maskStride b*(owner b).1.val) ≤ (∑ b, maskStride b*(mask b).val) ∧
        ((∑ b, maskStride b*(owner b).1.val) = (∑ b, maskStride b*(mask b).val) →
          ∀ b, mask b = (owner b).1)) ∧
      (∀ label : Fin blocks → ℕ,
        (∀ b, label b ∈ (profiles b).eligibleLabels (query b) (base b) (owner b).1) →
        (∑ b, labelStride b*(owner b).2) ≤ (∑ b, labelStride b*label b) ∧
        ((∑ b, labelStride b*(owner b).2) = (∑ b, labelStride b*label b) →
          ∀ b, label b = (owner b).2)) := by
  let bound := fun b => ((profiles b).route (query b)).card
  obtain ⟨_,owner,hRouted,hOwner⟩ :=
    prepareProfiledBlockRoutes_correct profiles query base incidence bound (fun _ => le_rfl)
  have hMin (b : Fin blocks) := (alignedCanonicalOwner_eq_iff
    ((profiles b).eligibleMasks (query b) (base b)) ((profiles b).eligibleLabels (query b) (base b))
    (owner b).1 (owner b).2).mp (by simpa only [AlignedLocalOwnerProfile.prepareOwner_eq,
      AlignedLocalOwnerProfile.owner_eq_canonicalEligible] using hOwner b)
  let masks (b : Fin blocks) :=
    ((profiles b).eligibleMasks (query b) (base b)).map Fin.valEmbedding
  let labels (b : Fin blocks) := (profiles b).eligibleLabels (query b) (base b) (owner b).1
  have hMasks (b : Fin blocks) : (owner b).1.val ∈ masks b :=
    Finset.mem_map.mpr ⟨_,(hMin b).1.1,rfl⟩
  have hLabels (b : Fin blocks) : (owner b).2 ∈ labels b := (hMin b).2.1
  let hMaskLive (b : Fin blocks) : (masks b).Nonempty := ⟨_,hMasks b⟩
  let hLabelLive (b : Fin blocks) : (labels b).Nonempty := ⟨_,hLabels b⟩
  have hMaskEq (b : Fin blocks) : (masks b).min' (hMaskLive b) = (owner b).1.val := by
    apply le_antisymm ((masks b).min'_le _ (hMasks b))
    obtain ⟨m,hm,he⟩ := Finset.mem_map.mp (Finset.min'_mem _ (hMaskLive b))
    exact he ▸ (hMin b).1.2 m hm
  have hLabelEq (b : Fin blocks) : (labels b).min' (hLabelLive b) = (owner b).2 :=
    le_antisymm ((labels b).min'_le _ (hLabels b))
      ((hMin b).2.2 _ (Finset.min'_mem _ (hLabelLive b)))
  refine ⟨owner,hRouted,hOwner,?_,?_⟩
  · intro mask h
    have hp := (selectorHighOwnerBlockMin masks hMaskLive maskStride hMaskStride).2
      (fun b => (mask b).val) (fun b => Finset.mem_map.mpr ⟨mask b,h b,rfl⟩)
    simp only [hMaskEq] at hp
    exact ⟨hp.1,fun he b => Fin.ext (congrFun (hp.2 he) b)⟩
  · intro label h
    have hp := (selectorHighOwnerBlockMin labels hLabelLive labelStride hLabelStride).2 label h
    simp only [hLabelEq] at hp
    exact ⟨hp.1,fun he b => congrFun (hp.2 he) b⟩

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- A small block table can cache the whole owner search by its local
query/base word pair. These are exactly the five-letter word pairs and
there are no global owner tuples among the table axes. -/
theorem ownerLookupCard :
    Fintype.card ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) =
      25^Fintype.card I := by
  rw [Fintype.card_prod, Fintype.card_fun, ← mul_pow]
  simp

/-- Cache local canonical owners once for a fixed sampled numerical profile. -/
noncomputable def ownerLookupTable (p : AlignedLocalOwnerProfile I) :
    Vector (Option (Fin (2^Fintype.card I) × ℕ)) (25^Fintype.card I) :=
  let index := (Fintype.equivFin ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool)))).trans
    (finCongr (ownerLookupCard (I := I)))
  Vector.ofFn fun i =>
    let words := index.symm i
    p.prepareOwner words.1 words.2

theorem ownerLookupTable_get (p : AlignedLocalOwnerProfile I)
    (query base : I → Option (Bool × Bool)) :
    let index := (Fintype.equivFin ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool)))).trans
      (finCongr (ownerLookupCard (I := I)))
    p.ownerLookupTable.get (index (query,base)) = p.owner query base := by
  intro index
  unfold ownerLookupTable
  change (Vector.ofFn (fun i => p.prepareOwner (index.symm i).1 (index.symm i).2)).get
    (index (query,base)) = p.owner query base
  rw [alignedVector_get_ofFn,index.symm_apply_apply,p.prepareOwner_eq]

end AlignedLocalOwnerProfile

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerTableRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Base-five word coding used by the fixed local lookup. -/
def selectorHighOwnerWordEquiv (size : ℕ) :
    (Fin size → Option (Bool × Bool)) ≃ Fin (5^size) :=
  let letter : Fin 5 ≃ Option (Bool × Bool) :=
    (finSuccEquiv 4).trans (Equiv.optionCongr
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
  (Equiv.arrowCongr (Equiv.refl _) letter.symm).trans finFunctionFinEquiv

/-- Native return code uses zero for an absent owner. -/
def selectorHighOwnerReturnCode {m : ℕ} : Option (Fin m × ℕ) → ℕ
  | none => 0
  | some (mask,label) => Nat.pair mask.val label+1

/-- Index a local owner table by the row-major pair of base-five codes. -/
def selectorHighOwnerTableLookupBody : Stmt :=
  .set 0 (M (v 3 +' (v 0 *' v 2 +' v 1)))

theorem selectorHighOwnerTableLookup_meets {lim : Limits} {P : Program}
    {d entry size table : ℕ} {μ : ℕ → ℤ}
    (p : AlignedLocalOwnerProfile (Fin size))
    (query base : Fin size → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighOwnerTableLookupBody)
    (hTable : table+(5^size)^2 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : ∀ q b : Fin (5^size),
      let word := (selectorHighOwnerWordEquiv size).symm
      μ (table+q.val*5^size+b.val) =
        (selectorHighOwnerReturnCode (p.prepareOwner (word q) (word b)) : ℤ) ∧
      (selectorHighOwnerReturnCode (p.prepareOwner (word q) (word b)) : ℤ) ≤ lim.word) :
    let q := (selectorHighOwnerWordEquiv size) query
    let b := (selectorHighOwnerWordEquiv size) base
    Meets lim P entry d [q.val,b.val,(5^size : ℕ),table] μ 15
      (fun ret out => ret = (selectorHighOwnerReturnCode (p.owner query base) : ℤ) ∧ out = μ) := by
  intro q b
  let width := 5^size
  have hq : q.val < width := q.isLt
  have hb : b.val < width := b.isLt
  have hBound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul,← pow_two] at hBound
  have hAddr : table+(q.val*width+b.val) < lim.space := by
    change table+width^2 ≤ lim.space at hTable
    omega
  have hAddrZ : ((table : ℤ)+((q.val : ℤ)*width+b.val)).toNat =
      table+q.val*width+b.val := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
  have hrank := hLoad q b
  dsimp only [q,b] at hrank
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,p.prepareOwner_eq] at hrank
  have hRead : μ (table+q.val*width+b.val) =
      (selectorHighOwnerReturnCode (p.owner query base) : ℤ) := hrank.1
  have hWord := hrank.2
  have hMul : 0 ≤ (q.val : ℤ)*width := by positivity
  have hMulWord : (q.val : ℤ)*width ≤ lim.word := by
    have : ((q.val*width : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast this
  have hMulZ : 0 ≤ (q.val : ℤ)*(5 : ℤ)^size := by positivity
  have hMulWordZ : (q.val : ℤ)*(5 : ℤ)^size ≤ lim.word := by
    simpa [width] using hMulWord
  have hPairWord : (q.val : ℤ)*(5 : ℤ)^size+b.val ≤ lim.word := by
    have hbnd : ((q.val*5^size+b.val : ℕ) : ℤ) ≤ lim.word := by
      change ((q.val*width+b.val : ℕ) : ℤ) ≤ lim.word
      omega
    exact_mod_cast hbnd
  have hAddrZExact : ((table : ℤ)+((q.val : ℤ)*(5 : ℤ)^size+b.val)).toNat =
      table+q.val*width+b.val := by simpa [width] using hAddrZ
  apply Meets.of_body he
  unfold selectorHighOwnerTableLookupBody
  refine Ends.setTo (selectorHighOwnerReturnCode (p.owner query base) : ℤ) ?_
    (by light_side [hAddrZExact,hRead]) (by light_time)
  exact ⟨rfl,rfl⟩

theorem selectorHighOwnerReturnCode_injective {m : ℕ} :
    Function.Injective (@selectorHighOwnerReturnCode m) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simp [selectorHighOwnerReturnCode] at h
  | some a =>
    cases b with
    | none => simp [selectorHighOwnerReturnCode] at h
    | some b =>
      obtain ⟨am,al⟩ := a
      obtain ⟨bm,bl⟩ := b
      simp only [selectorHighOwnerReturnCode, Nat.add_right_cancel_iff] at h
      obtain ⟨hm,hl⟩ := Nat.pair_eq_pair.mp h
      cases Fin.ext hm
      cases hl
      rfl

/-- Adapt the local owner table to the gate's three arguments. Query and
base words have cached base-five indices immediately before their first
letter. The context supplies the table width and address. -/
def selectorHighOwnerContextLookupBody (pLookup : ℕ) : Stmt :=
  .call pLookup [M (v 0 -' k 1),M (v 1 -' k 1),M (v 2),M (v 2 +' k 1)] 0

theorem selectorHighOwnerContextLookup_meets {lim : Limits} {P : Program}
    {d entry pLookup q b ctx size table : ℕ} {μ : ℕ → ℤ}
    (profile : AlignedLocalOwnerProfile (Fin size))
    (query base : Fin size → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerContextLookupBody pLookup))
    (hLookup : P[pLookup]? = some selectorHighOwnerTableLookupBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hQ : 0 < q) (hB : 0 < b) (hQFit : q ≤ lim.space) (hBFit : b ≤ lim.space)
    (hCtx : ctx+2 ≤ lim.space)
    (hQCode : μ (q-1) = ((selectorHighOwnerWordEquiv size) query).val)
    (hBCode : μ (b-1) = ((selectorHighOwnerWordEquiv size) base).val)
    (hWidth : μ ctx = (5^size : ℕ))
    (hPointer : μ (ctx+1) = (table : ℤ))
    (hTable : table+(5^size)^2 ≤ lim.space)
    (hLoad : ∀ q b : Fin (5^size),
      let word := (selectorHighOwnerWordEquiv size).symm
      μ (table+q.val*5^size+b.val) =
        (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ) ∧
      (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ) ≤ lim.word) :
    Meets lim P entry d [q,b,ctx] μ 42
      (fun ret out => ret = (selectorHighOwnerReturnCode (profile.owner query base) : ℤ) ∧
        |ret| ≤ lim.word ∧ out = μ) := by
  have hDim : 0 < (5 : ℕ)^size := by positivity
  have hSq : 5^size ≤ ((5 : ℕ)^size)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hDim
  have hWidthWord : ((5^size : ℕ) : ℤ) ≤ lim.word := by omega
  have hTableWord : (table : ℤ) ≤ lim.word := by omega
  have hQWord := (selectorHighOwnerWordEquiv size query).isLt
  have hBWord := (selectorHighOwnerWordEquiv size base).isLt
  have hQAddr : ((q : ℤ)-1).toNat = q-1 := by omega
  have hBAddr : ((b : ℤ)-1).toNat = b-1 := by omega
  have hNext : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hResult := (hLoad (selectorHighOwnerWordEquiv size query)
    (selectorHighOwnerWordEquiv size base)).2
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,profile.prepareOwner_eq] at hResult
  apply Meets.of_body he
  unfold selectorHighOwnerContextLookupBody
  have hCall := selectorHighOwnerTableLookup_meets (d := d+1)
    profile query base hLookup hTable hSpace hLoad
  refine Ends.callTo hCall ?_ (by light_side [hQCode,hBCode,hWidth,hPointer,hNext,hQAddr,hBAddr])
    hDepth (by light_time)
  intro ret out ⟨hr,hm⟩
  exact ⟨hr,by rw [hr]; simpa using hResult,hm⟩

/-- Appending one local owner digit in its own radix avoids allocating a
uniform digit range for blocks with smaller owner catalogs. -/
def selectorHighBlockOwnerCode (radix digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => selectorHighBlockOwnerCode radix digit n * radix n + digit n

theorem selectorHighBlockOwnerCode_lt (radix digit : ℕ → ℕ) (n : ℕ)
    (hDigit : ∀ i < n, digit i < radix i) :
    selectorHighBlockOwnerCode radix digit n < ∏ i ∈ Finset.range n, radix i := by
  induction n with
  | zero => simp [selectorHighBlockOwnerCode]
  | succ n ih =>
    have hPrev := ih (fun i hi => hDigit i (Nat.lt_succ_of_lt hi))
    have hLast := hDigit n (Nat.lt_succ_self n)
    rw [selectorHighBlockOwnerCode, Finset.prod_range_succ]
    have hStep := Nat.mul_le_mul_right (radix n) (Nat.succ_le_of_lt hPrev)
    rw [Nat.succ_mul] at hStep
    omega

theorem selectorHighBlockOwnerCode_injective (radix left right : ℕ → ℕ) (n : ℕ)
    (hLeft : ∀ i < n, left i < radix i) (hRight : ∀ i < n, right i < radix i)
    (hCode : selectorHighBlockOwnerCode radix left n =
      selectorHighBlockOwnerCode radix right n) :
    ∀ i < n, left i = right i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hL := hLeft n (Nat.lt_succ_self n)
    have hR := hRight n (Nat.lt_succ_self n)
    simp only [selectorHighBlockOwnerCode] at hCode
    have hLast := congrArg (· % radix n) hCode
    have hDigit : left n = right n := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] using hLast
    rw [hDigit, Nat.add_right_cancel_iff] at hCode
    have hPrev := (Nat.mul_right_cancel_iff (by omega : 0 < radix n)).mp hCode
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hLt
    · exact hDigit
    · exact ih (fun j hj => hLeft j (Nat.lt_succ_of_lt hj))
        (fun j hj => hRight j (Nat.lt_succ_of_lt hj)) hPrev i hLt

/-- Each descriptor gives the query and base offsets, the local owner
context address, and the radix for that block. -/
def selectorHighBlockOwnerBody (pLocal blocks : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .for 3 (k blocks) (
    .set 6 (v 2 +' k 4 *' v 3) ;;
    .call pLocal [v 0 +' M (v 6),v 1 +' M (v 6 +' k 1),M (v 6 +' k 2)] 5 ;;
    .set 4 (v 4 *' M (v 6 +' k 3) +' v 5)) ;;
  .set 0 (v 4)

theorem selectorHighBlockOwner_meets {lim : Limits} {P : Program}
    {d entry pLocal blocks q b ctx tick : ℕ} {μ : ℕ → ℤ}
    (qOffset bOffset localCtx radix digit : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighBlockOwnerBody pLocal blocks))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCtx : ctx+4*blocks ≤ lim.space)
    (hLoad : ∀ i < blocks, μ (ctx+4*i) = qOffset i ∧
      μ (ctx+4*i+1) = bOffset i ∧ μ (ctx+4*i+2) = localCtx i ∧
      μ (ctx+4*i+3) = radix i)
    (hWords : ∀ i < blocks, ((q+qOffset i : ℕ) : ℤ) ≤ lim.word ∧
      ((b+bOffset i : ℕ) : ℤ) ≤ lim.word ∧ (localCtx i : ℤ) ≤ lim.word ∧
      (radix i : ℤ) ≤ lim.word)
    (hDigit : ∀ i < blocks, digit i < radix i)
    (hBound : ∀ n ≤ blocks, ((∏ i ∈ Finset.range n, radix i : ℕ) : ℤ) ≤ lim.word)
    (hLocal : ∀ i < blocks, Meets lim P pLocal (d+1)
      [q+qOffset i,b+bOffset i,localCtx i] μ tick
      (fun ret out => ret = digit i ∧ out = μ)) :
    Meets lim P entry d [q,b,ctx] μ (blocks*(tick+100)+50)
      (fun ret out => ret = selectorHighBlockOwnerCode radix digit blocks ∧ out = μ) := by
  let total := selectorHighBlockOwnerCode radix digit
  let args (i : ℕ) (ret addr : ℤ) : List ℤ := [q,b,ctx,i,total i,ret,addr]
  let Inv (i : ℕ) (σ : State) := ∃ ret addr, σ = ⟨frame (args i ret addr),μ⟩
  have hTotal : ∀ i ≤ blocks, (total i : ℤ) ≤ lim.word := by
    intro i hi
    have h := selectorHighBlockOwnerCode_lt radix digit i (fun j hj => hDigit j (by omega))
    exact le_trans (by exact_mod_cast h.le) (hBound i hi)
  apply Meets.of_body he
  unfold selectorHighBlockOwnerBody
  light_set (0 : ℤ)
  refine Ends.pieceThen (T₁ := blocks*(tick+100)+15)
    (Ends.for (Q := Inv blocks) Inv blocks (tick+90) ?_ ?_ ?_ ?_ hBlocks ?_) ?_ ?_
  · refine ⟨0,0,?_⟩
    rw [update_frame_setLocal]
    change State.mk (frame [↑q,↑b,↑ctx,0,0]) μ =
      State.mk (frame [↑q,↑b,↑ctx,0,0,0,0]) μ
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 2).symm
  · intro i _ hi _ h
    obtain ⟨ret,addr,rfl⟩ := h
    obtain ⟨hQ,hB,hL,hR⟩ := hLoad i hi
    obtain ⟨hQW,hBW,hLW,hRW⟩ := hWords i hi
    have hA (j : ℕ) : ((ctx : ℤ)+4*i+j).toNat = ctx+4*i+j := by omega
    have hA0 : ((ctx : ℤ)+4*i).toNat = ctx+4*i := by omega
    have hA1 : ((ctx : ℤ)+4*i+1).toNat = ctx+4*i+1 := hA 1
    have hA2 : ((ctx : ℤ)+4*i+2).toNat = ctx+4*i+2 := hA 2
    have hA3 : ((ctx : ℤ)+4*i+3).toNat = ctx+4*i+3 := hA 3
    have hNext := hTotal (i+1) (by omega)
    have hNextEq : (total (i+1) : ℤ) = (total i : ℤ)*radix i+digit i := by
      simp [total,selectorHighBlockOwnerCode]
    have hMul : (total i : ℤ)*radix i ≤ lim.word := by omega
    have hMulNonneg : 0 ≤ (total i : ℤ)*radix i := by positivity
    light_set ((ctx : ℤ)+4*i) using args
    have hCall := hLocal i hi
    light_call hCall using args,hA0,hA1,hA2,hQ,hB,hL,Nat.cast_add with ret now hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.setTo (total (i+1)) ?_
      (by light_side [args,hA3,hR,hNextEq]) (by light_time)
    refine ⟨by simp [args,setLocal,hNextEq],digit i,(ctx : ℤ)+4*i,?_⟩
    simp [args, setLocal, update_frame_setLocal]
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    obtain ⟨ret,addr,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left blocks (show 1+(tick+90)+7 ≤ tick+100 by omega)
    omega
  · intro _ h
    obtain ⟨ret,addr,rfl⟩ := h
    have h := hTotal blocks le_rfl
    exact Ends.setTo (total blocks) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerTableFill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Evaluate the local owner for every base code at a fixed query code.
The evaluator receives [query code, base code, profile context]. -/
def selectorHighOwnerTableRowBody (pEval : ℕ) : Stmt :=
  .for 4 (v 0) (
    .call pEval [v 1,v 4,v 2] 5 ;;
    .store (v 3 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def selectorHighOwnerTableRowTime (width tick : ℕ) : ℕ := width*(tick+30)+20

theorem selectorHighOwnerTableRow_meets {lim : Limits} {P : Program}
    {d entry pEval width query ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (Stable : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighOwnerTableRowBody pEval))
    (hInit : Stable μ) (hDepth : d < lim.depth)
    (hDst : dst+width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ∀ i < width, |value i| ≤ lim.word)
    (hEval : ∀ i < width, ∀ mem, Stable mem →
      Meets lim P pEval (d+1) [query,i,ctx] mem tick
        (fun ret out => ret = value i ∧ out = mem))
    (hStable : ∀ i < width, ∀ mem, Stable mem →
      Stable (Function.update mem (dst+i) (value i))) :
    Meets lim P entry d [width,query,ctx,dst] μ (selectorHighOwnerTableRowTime width tick)
      (fun _ out => Stable out ∧ (∀ i < width, out (dst+i) = value i) ∧
        SameOutside μ out dst width) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value i ∧ Stable mem
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerTableRowBody selectorHighOwnerTableRowTime
  refine Ends.next (width*(tick+30)+10)
    (Ends.forScratch [5] inv width (tick+20) ⟨wrote_zero.symm,hInit⟩
      ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi h
    obtain ⟨hMem,hInv⟩ := h
    have hEval' := hEval i hi mem hInv
    have hw := hWord i hi
    light_call hEval' with ret mid hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [Nat.cast_add]) (by light_time)
    exact ⟨hMem ▸ wrote_succ (μ := μ) (dst := dst) (f := value) (j := i),hStable i hi _ hInv⟩
  · intro loc mem h
    obtain ⟨rfl,hInv⟩ := h
    exact Ends.setTo 0 ⟨hInv,fun i hi => wrote_done (μ := μ) (dst := dst) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) le_rfl⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left width (show 1+(tick+20)+7 ≤ tick+30 by omega)
    omega
  · omega

/-- Write the entire block table in the same row-major order as lookup. -/
def selectorHighOwnerTableFillBody (pRow : ℕ) : Stmt :=
  .for 3 (v 0) (
    .call pRow [v 0,v 3,v 1,v 2 +' (v 3 *' v 0)] 4) ;;
  .set 0 (k 0)

def selectorHighOwnerTableFillTime (width tick : ℕ) : ℕ :=
  width*(selectorHighOwnerTableRowTime width tick+25)+20

theorem selectorHighOwnerTableFill_meets {lim : Limits} {P : Program}
    {d entry pRow pEval width ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (Stable : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighOwnerTableFillBody pRow))
    (hRow : P[pRow]? = some (selectorHighOwnerTableRowBody pEval))
    (hInit : Stable μ) (hDepth : d+1 < lim.depth)
    (hDst : dst+width*width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word)
    (hWord : ∀ q < width, ∀ b < width, |value q b| ≤ lim.word)
    (hEval : ∀ q < width, ∀ b < width, ∀ mem, Stable mem →
      Meets lim P pEval (d+2) [q,b,ctx] mem tick
        (fun ret out => ret = value q b ∧ out = mem))
    (hStable : ∀ q < width, ∀ b < width, ∀ mem, Stable mem →
      Stable (Function.update mem (dst+q*width+b) (value q b))) :
    Meets lim P entry d [width,ctx,dst] μ (selectorHighOwnerTableFillTime width tick)
      (fun _ out => Stable out ∧
        (∀ q < width, ∀ b < width, out (dst+q*width+b) = value q b) ∧
        SameOutside μ out dst (width*width)) := by
  let inv (q : ℕ) (mem : ℕ → ℤ) := Stable mem ∧
    (∀ k < q, ∀ b < width, mem (dst+k*width+b) = value k b) ∧
    SameOutside μ mem dst (width*width)
  let rowTick := selectorHighOwnerTableRowTime width tick
  apply Meets.of_body he
  unfold selectorHighOwnerTableFillBody selectorHighOwnerTableFillTime
  change Ends lim P d _ _ (width*(rowTick+25)+20) _
  refine Ends.next (width*(rowTick+25)+10)
    (Ends.forScratch [4] inv width (rowTick+15) ⟨hInit,by simp,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · intro q loc mem hq h
    have hFit : dst+q*width+width ≤ lim.space := by
      have hm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at hm
      omega
    have hMulWord : (q : ℤ)*width ≤ lim.word := by
      have hm : ((q*width : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hm
    have hMul : 0 ≤ (q : ℤ)*width := by positivity
    have hCall := selectorHighOwnerTableRow_meets (d := d+1) (query := q) (ctx := ctx)
      (dst := dst+q*width) (value q) Stable hRow h.1 (by omega) hFit hSpace
      (hWord q hq) (fun b hb => hEval q hq b hb) (fun b hb => hStable q hq b hb)
    refine Ends.callTo hCall ?_ (by light_side [Nat.cast_mul,Nat.cast_add]) (by omega) (by light_time)
    rintro _ out ⟨hSt,hRowData,hKeep⟩
    refine ⟨hSt,?_,?_⟩
    · intro k hk b hb
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
      · exact hRowData b hb
      · have hm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hk')
        rw [Nat.succ_mul] at hm
        exact (hKeep _ (by unfold Outside; omega)).trans (h.2.1 k hk' b hb)
    · intro z hz
      have hm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at hm
      exact (hKeep _ (by unfold Outside at *; omega)).trans (h.2.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left width (show 1+(rowTick+15)+7 ≤ rowTick+25 by omega)
    omega
  · omega

/-- Local table construction has one evaluator call per five-letter
word pair, with the rest bounded by a fixed linear charge per cell. -/
theorem selectorHighOwnerTableFillTime_le (size tick : ℕ) :
    selectorHighOwnerTableFillTime (5^size) tick ≤ 25^size*(tick+75)+20 := by
  have hp : 1 ≤ (5 : ℕ)^size := Nat.succ_le_of_lt (by positivity)
  have hSquare : (5^size : ℕ)*(5^size) = 25^size := by rw [← mul_pow]; rfl
  unfold selectorHighOwnerTableFillTime selectorHighOwnerTableRowTime
  calc
    _ ≤ 5^size*(5^size*(tick+75))+20 := by
      gcongr
      have h := Nat.mul_le_mul_right 45 hp
      simp only [one_mul] at h
      simp only [Nat.mul_add]
      omega
    _ = _ := by rw [← Nat.mul_assoc,hSquare]

/-- Fill the precise representation consumed by the checked local owner
lookup. Eligibility evaluation is the sole callback. -/
theorem selectorHighOwnerTableFill_profile_meets {lim : Limits} {P : Program}
    {d entry pRow pEval size ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (profile : AlignedLocalOwnerProfile (Fin size))
    (Stable : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighOwnerTableFillBody pRow))
    (hRow : P[pRow]? = some (selectorHighOwnerTableRowBody pEval))
    (hInit : Stable μ) (hDepth : d+1 < lim.depth)
    (hDst : dst+(5^size)^2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ∀ q b : Fin (5^size),
      let word := (selectorHighOwnerWordEquiv size).symm
      (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ) ≤ lim.word)
    (hEval : ∀ q b : Fin (5^size), ∀ mem, Stable mem →
      Meets lim P pEval (d+2) [q.val,b.val,ctx] mem tick (fun ret out =>
        let word := (selectorHighOwnerWordEquiv size).symm
        ret = (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ) ∧
          out = mem))
    (hStable : ∀ q b : Fin (5^size), ∀ mem, Stable mem →
      let word := (selectorHighOwnerWordEquiv size).symm
      let value := (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ)
      Stable (Function.update mem (dst+q.val*5^size+b.val) value)) :
    Meets lim P entry d [(5^size : ℕ),ctx,dst] μ
      (selectorHighOwnerTableFillTime (5^size) tick) (fun _ out =>
        Stable out ∧
        (∀ q b : Fin (5^size),
          let word := (selectorHighOwnerWordEquiv size).symm
          out (dst+q.val*5^size+b.val) =
            (selectorHighOwnerReturnCode (profile.prepareOwner (word q) (word b)) : ℤ)) ∧
        SameOutside μ out dst ((5^size)^2)) := by
  let width := 5^size
  let word := (selectorHighOwnerWordEquiv size).symm
  let value (q b : ℕ) : ℤ :=
    if hq : q < width then
      if hb : b < width then
        selectorHighOwnerReturnCode (profile.prepareOwner (word ⟨q,hq⟩) (word ⟨b,hb⟩))
      else 0
    else 0
  have hWidth : (width : ℤ) ≤ lim.word := by
    have hp : 1 ≤ width := Nat.succ_le_of_lt (by dsimp [width]; positivity)
    have h := Nat.mul_le_mul_left width hp
    rw [Nat.mul_one,← pow_two] at h
    change dst+width^2 ≤ lim.space at hDst
    omega
  have hRun := selectorHighOwnerTableFill_meets (d := d) (pEval := pEval) (ctx := ctx)
    (width := width) (tick := tick) (dst := dst)
    value Stable he hRow hInit hDepth (by simpa [width,pow_two] using hDst) hSpace hWidth
    (fun q hq b hb => by
      simpa [value,hq,hb,word] using hWord ⟨q,hq⟩ ⟨b,hb⟩)
    (fun q hq b hb mem h => by
      simpa [value,hq,hb,word] using hEval ⟨q,hq⟩ ⟨b,hb⟩ mem h)
    (fun q hq b hb mem h => by
      simpa [value,hq,hb,word,width] using hStable ⟨q,hq⟩ ⟨b,hb⟩ mem h)
  refine hRun.mono le_rfl ?_
  intro _ out h
  refine ⟨h.1,?_,by simpa [width,pow_two] using h.2.2⟩
  intro q b
  simpa [value,q.isLt,b.isLt,word,width] using h.2.1 q.val q.isLt b.val b.isLt

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEval` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Test each candidate with a read-only callback, keeping the minimum
eligible code in a register. The sentinel denotes rejection. -/
def selectorHighOwnerScanBody (pTest : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pTest [v 2,v 3,v 4,v 5] 6 ;;
    .ite (v 6 <' v 1) (.set 1 (v 6)) .skip) ;;
  .set 0 (v 1)

def selectorHighOwnerScanTime (count tick : ℕ) : ℕ := count*(tick+40)+20

theorem selectorHighOwnerScan_meets {lim : Limits} {P : Program}
    {d entry pTest count query base ctx sentinel tick : ℕ} {μ : ℕ → ℤ} (value : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerScanBody pTest))
    (hDepth : d < lim.depth) (hCount : (count : ℤ) ≤ lim.word)
    (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hWord : ∀ i < count, value i ≤ sentinel)
    (hTest : ∀ i < count, Meets lim P pTest (d+1) [query,base,ctx,i] μ tick
      (fun ret out => ret = (value i : ℤ) ∧ out = μ)) :
    Meets lim P entry d [count,sentinel,query,base,ctx] μ (selectorHighOwnerScanTime count tick)
      (fun ret out => ret = (selectorHighOwnerPrefixMin value sentinel count : ℤ) ∧ out = μ) := by
  let best := selectorHighOwnerPrefixMin value sentinel
  let args (i : ℕ) (scratch : ℤ) : List ℤ := [count,best i,query,base,ctx,i,scratch]
  let I (i : ℕ) (σ : State) := ∃ scratch, σ = ⟨frame (args i scratch),μ⟩
  have hBest (i : ℕ) : best i ≤ sentinel := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change min (value i) (best i) ≤ sentinel
      exact (min_le_right _ _).trans ih
  apply Meets.of_body he
  unfold selectorHighOwnerScanBody selectorHighOwnerScanTime
  refine Ends.pieceThen (T₁ := count*(tick+40)+10)
    (Ends.for (Q := I count) I count (tick+30) ?_ ?_ ?_ ?_ hCount ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [update_frame_setLocal]
    change State.mk (frame (setLocal [↑count,↑sentinel,↑query,↑base,↑ctx] 5 0)) μ =
      State.mk (frame [↑count,↑sentinel,↑query,↑base,↑ctx,0,0]) μ
    rw [show setLocal ([↑count,↑sentinel,↑query,↑base,↑ctx] : List ℤ) 5 0 =
      [↑count,↑sentinel,↑query,↑base,↑ctx,0] by rfl]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 1).symm
  · intro i _ hi _ h
    obtain ⟨scratch,rfl⟩ := h
    have hLe := hWord i hi
    have hb := hBest i
    have hv : (value i : ℤ) ≤ lim.word := by omega
    have hCall := hTest i hi
    light_call hCall using args with ret mid hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hlt
      have hz : (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hlt
      have hEq : best (i+1) = value i := min_eq_left (by exact_mod_cast hz.le)
      refine Ends.setTo (value i : ℤ) ?_ (by light_side [args]) (by light_time)
      refine ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
    · intro hn
      have hz : ¬ (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hn
      have hEq : best (i+1) = best i := min_eq_right (by exact_mod_cast le_of_not_gt hz)
      refine Ends.skip ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    obtain ⟨scratch,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+30)+7 ≤ tick+40 by omega)
    omega
  · intro _ h
    obtain ⟨scratch,rfl⟩ := h
    have h := hBest count
    exact Ends.setTo (best count : ℤ) ⟨rfl,rfl⟩
      (by light_side [args]) (by light_time)
  · omega

/-- Minima of tested catalog codes agree with the finite catalog minimum.
The callback may reject candidates or produce repeated eligible codes. -/
theorem selectorHighOwnerScan_min_spec (value : ℕ → ℕ) (sentinel count : ℕ)
    (catalog : Finset ℕ)
    (hValid : ∀ i < count, value i = sentinel ∨ value i ∈ catalog)
    (hCover : ∀ x ∈ catalog, ∃ i < count, value i = x)
    (hBound : ∀ x ∈ catalog, x < sentinel) :
    if h : catalog.Nonempty then
      selectorHighOwnerPrefixMin value sentinel count = catalog.min' h
    else selectorHighOwnerPrefixMin value sentinel count = sentinel := by
  classical
  split
  · rename_i h
    let x := catalog.min' h
    have hx : x ∈ catalog := Finset.min'_mem _ _
    obtain ⟨i,hi,hval⟩ := hCover x hx
    have hLe := (selectorHighOwnerPrefixMin_le_value value sentinel count hi).trans_eq hval
    apply le_antisymm hLe
    rcases selectorHighOwnerPrefixMin_witness value sentinel count with hs | ⟨j,hj,he⟩
    · exact (hBound x hx).le.trans_eq hs.symm
    · rw [he]
      rcases hValid j hj with hh | hh
      · exact hh ▸ (hBound x hx).le
      · exact catalog.min'_le _ hh
  · rename_i hn
    rcases selectorHighOwnerPrefixMin_witness value sentinel count with hs | ⟨j,hj,he⟩
    · exact hs
    · rcases hValid j hj with hv | hv
      · exact he.trans hv
      · exact (hn ⟨_,hv⟩).elim

/-- The owner selector first minimizes sampled eligible masks. Label
search is then restricted to that mask, even if its eligible labels are empty. -/
def selectorHighOwnerEvalBody (pMask pLabel : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2] 3 ;;
  .ite (v 3 =' M (v 2)) (.set 0 (k 0)) (.call pLabel [v 0,v 1,v 2,v 3] 0)

theorem selectorHighOwnerEval_meets {lim : Limits} {P : Program}
    {d entry pMask pLabel q b ctx sentinel mask maskTick labelTick code : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerEvalBody pMask pLabel))
    (hDepth : d < lim.depth) (hCtx : ctx < lim.space)
    (hData : μ ctx = (sentinel : ℤ)) (hWord : (sentinel : ℤ) ≤ lim.word)
    (hMask : Meets lim P pMask (d+1) [q,b,ctx] μ maskTick
      (fun ret out => ret = (mask : ℤ) ∧ out = μ))
    (hLabel : mask ≠ sentinel → Meets lim P pLabel (d+1) [q,b,ctx,mask] μ labelTick
      (fun ret out => ret = (code : ℤ) ∧ out = μ)) :
    Meets lim P entry d [q,b,ctx] μ (maskTick+labelTick+30)
      (fun ret out => ret = (if mask = sentinel then 0 else (code : ℤ)) ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerEvalBody
  light_call hMask with ret mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  refine Ends.iteLast ?_ ?_ (by light_side [hData]) (by light_time)
  · intro h
    have hm : mask = sentinel := by
      simpa [Cond.Holds,Expr.val,hData] using h
    exact Ends.setTo 0 ⟨by simp [hm,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hm : mask ≠ sentinel := by
      simpa [Cond.Holds,Expr.val,hData] using h
    exact Ends.callTo (hLabel hm) (fun _ _ he => ⟨by simpa [hm] using he.1,he.2⟩)
      (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerMaskSite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def ownerMaskBit (b : Bool) : ℤ := if b then 1 else 0

/-- Compute the three eligibility indicators for one site. This makes
one fixed read-only callback for each point of the candidate mask scan. -/
def selectorHighOwnerMaskSiteBody : Stmt :=
  .set 0 (v 2 *' (k 1 -' v 0) +'
    k 2 *' (v 1 *' (k 1 -' v 2)) +'
    k 4 *' (v 2 *' (k 1 -' v 1)))

def selectorHighOwnerMaskSiteCode (query base owner : Bool) : ℤ :=
  ownerMaskBit (owner && !query) + 2*ownerMaskBit (base && !owner) +
    4*ownerMaskBit (owner && !base)

theorem selectorHighOwnerMaskSite_meets {lim : Limits} {P : Program}
    {d entry : ℕ} {μ : ℕ → ℤ} (q b o : Bool)
    (he : P[entry]? = some selectorHighOwnerMaskSiteBody)
    (hWord : 7 ≤ lim.word) :
    Meets lim P entry d [ownerMaskBit q,ownerMaskBit b,ownerMaskBit o] μ 25
      (fun ret out => ret = selectorHighOwnerMaskSiteCode q b o ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerMaskSiteBody
  cases q <;> cases b <;> cases o <;>
    refine Ends.setTo _ ⟨rfl,rfl⟩ ?_ (by light_time) <;>
    light_side [ownerMaskBit,selectorHighOwnerMaskSiteCode]

/-- Zero violations and the two prescribed edit totals are exactly the
three predicates tested by a mask candidate. -/
theorem selectorHighOwnerMaskSite_eligible {I : Type*} [Fintype I] [DecidableEq I]
    (q b o : Finset I) (remove add : ℕ) :
    AlignedOwnerMaskEligible q b o remove add ↔
      (Finset.univ.filter (fun i => i ∈ o ∧ i ∉ q)).card = 0 ∧
      (Finset.univ.filter (fun i => i ∈ b ∧ i ∉ o)).card = remove ∧
      (Finset.univ.filter (fun i => i ∈ o ∧ i ∉ b)).card = add := by
  have filter_eq (s t : Finset I) :
      Finset.univ.filter (fun i => i ∈ s ∧ i ∉ t) = s \ t := by
    ext i
    simp
  simp only [filter_eq,AlignedOwnerMaskEligible,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]

/-- Return 1 for a relabel at a query-private site, 2 for a relabel
at a query-ordinary site, or zero when the retained letters agree. -/
def selectorHighOwnerLabelSiteBody : Stmt :=
  .ite (v 1 =' k 0) (.set 0 (k 0))
    (.ite (v 2 =' k 0) (.set 0 (k 0))
      (.ite (v 1 =' v 2) (.set 0 (k 0))
        (.ite (v 0 =' k 0) (.set 0 (k 1)) (.set 0 (k 2)))))

theorem selectorHighOwnerLabelSite_meets {lim : Limits} {P : Program}
    {d entry : ℕ} {μ : ℕ → ℤ} {q b o : ℤ}
    (he : P[entry]? = some selectorHighOwnerLabelSiteBody)
    (hWord : 2 ≤ lim.word) :
    Meets lim P entry d [q,b,o] μ 40
      (fun ret out => ret = (if b = 0 ∨ o = 0 ∨ b = o then 0 else if q = 0 then 1 else 2) ∧
        out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerLabelSiteBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hb : b = 0 := by simpa [Cond.Holds,Expr.val] using h
    exact Ends.setTo 0 ⟨by simp [hb,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hb : b ≠ 0 := by simpa [Cond.Holds,Expr.val] using h
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have ho : o = 0 := by simpa [Cond.Holds,Expr.val] using h
      exact Ends.setTo 0 ⟨by simp [ho,setLocal],rfl⟩ (by light_side) (by light_time)
    · intro h
      have ho : o ≠ 0 := by simpa [Cond.Holds,Expr.val] using h
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        have hEq : b = o := by simpa [Cond.Holds,Expr.val] using h
        exact Ends.setTo 0 ⟨by simp [hEq,setLocal],rfl⟩ (by light_side) (by light_time)
      · intro h
        have hNe : b ≠ o := by simpa [Cond.Holds,Expr.val] using h
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro h
          have hq : q = 0 := by simpa [Cond.Holds,Expr.val] using h
          exact Ends.setTo 1 ⟨by simp [hb,ho,hNe,hq,setLocal],rfl⟩ (by light_side) (by light_time)
        · intro h
          have hq : q ≠ 0 := by simpa [Cond.Holds,Expr.val] using h
          exact Ends.setTo 2 ⟨by simp [hb,ho,hNe,hq,setLocal],rfl⟩ (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSiteFold` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read three decoded words in step and reduce their caller-chosen site scores. -/
def selectorHighOwnerSiteFoldBody (pSite : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 4 (v 0) (
    .call pSite [M (v 1 +' v 4),M (v 2 +' v 4),M (v 3 +' v 4)] 6 ;;
    .set 5 (v 5 +' v 6)) ;;
  .set 0 (v 5)

def selectorHighOwnerSiteFoldTime (size tick : ℕ) : ℕ := size*(tick+45)+30

theorem selectorHighOwnerSiteFold_meets {lim : Limits} {P : Program}
    {d entry pSite size q b o tick : ℕ} {μ : ℕ → ℤ}
    (query base owner score : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighOwnerSiteFoldBody pSite))
    (hDepth : d < lim.depth)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space) (hO : o+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : ∀ i < size, μ (q+i) = query i ∧ μ (b+i) = base i ∧ μ (o+i) = owner i)
    (hWord : ∀ i < size, |query i| ≤ lim.word ∧ |base i| ≤ lim.word ∧ |owner i| ≤ lim.word)
    (hSum : ∀ i ≤ size, |∑ k ∈ Finset.range i, score k| ≤ lim.word)
    (hSite : ∀ i < size, Meets lim P pSite (d+1) [query i,base i,owner i] μ tick
      (fun ret out => ret = score i ∧ out = μ)) :
    Meets lim P entry d [size,q,b,o] μ (selectorHighOwnerSiteFoldTime size tick)
      (fun ret out => ret = (∑ k ∈ Finset.range size, score k) ∧ out = μ) := by
  let total (i : ℕ) := ∑ k ∈ Finset.range i, score k
  let args (i : ℕ) (scratch : ℤ) : List ℤ := [size,q,b,o,i,total i,scratch]
  let Inv (i : ℕ) (σ : State) := ∃ scratch, σ = ⟨frame (args i scratch),μ⟩
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hNonneg : 0 ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerSiteFoldBody selectorHighOwnerSiteFoldTime
  light_set (0 : ℤ)
  refine Ends.pieceThen (T₁ := size*(tick+45)+10)
    (Ends.for (Q := Inv size) Inv size (tick+35) ?_ ?_ ?_ ?_ hSize ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [update_frame_setLocal]
    change State.mk (frame (setLocal (setLocal [↑size,↑q,↑b,↑o] 5 0) 4 0)) μ =
      State.mk (frame [↑size,↑q,↑b,↑o,0,total 0,0]) μ
    simp only [total,Finset.range_zero,Finset.sum_empty]
    change State.mk (frame [↑size,↑q,↑b,↑o,0,0]) μ =
      State.mk (frame [↑size,↑q,↑b,↑o,0,0,0]) μ
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 1).symm
  · intro j _ hj _ h
    obtain ⟨scratch,rfl⟩ := h
    obtain ⟨hQr,hBr,hOr⟩ := hLoad j hj
    obtain ⟨hq,hb,ho⟩ := hWord j hj
    have ha : ((q : ℤ)+j).toNat = q+j := by omega
    have hh : ((b : ℤ)+j).toNat = b+j := by omega
    have hc : ((o : ℤ)+j).toNat = o+j := by omega
    have call := hSite j hj
    light_call call using args,ha,hh,hc,hQr,hBr,hOr with ret mid hPost
    obtain ⟨rfl,rfl⟩ := hPost
    have hs : total (j+1) = total j + score j := Finset.sum_range_succ ..
    have hFit : |total j + score j| ≤ lim.word := by rw [← hs]; exact hSum _ (by omega)
    obtain ⟨hLo,hHi⟩ := abs_le.mp hFit
    refine Ends.setTo (total (j+1)) ?_ (by light_side [args,hs]) (by light_time)
    refine ⟨by simp [args,setLocal],score j,?_⟩
    simp [args,setLocal,update_frame_setLocal]
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    obtain ⟨scratch,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left size (show 1+(tick+35)+7 ≤ tick+45 by omega)
    omega
  · intro _ h
    obtain ⟨scratch,rfl⟩ := h
    have h := hSum size le_rfl
    exact Ends.setTo (total size) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCatalogDigit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Extract one packed catalog digit at an explicitly supplied place.
The only low-memory write is the caller's designated scratch cell. -/
def selectorHighOwnerCatalogDigitBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .call pDiv [v 7,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (M (v 6))

def selectorHighOwnerCatalogDigitTime (rank place radix bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank place bits+
    selectorNatDivmodTime (rank/place) radix bits+35

theorem selectorHighOwnerCatalogDigit_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rank place radix fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hd : d+1 < lim.depth)
    (hPlace : Emod.Pre lim place V fr) (hRadix : Emod.Pre lim radix V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hPlaceWord : (place : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hDisjoint : Outside powers bits tmp) :
    Meets lim P entry d [rank,place,radix,fr,powers,bits,tmp] μ
      (selectorHighOwnerCatalogDigitTime rank place radix bits) (fun ret out =>
        ret = ((rank/place%radix : ℕ) : ℤ) ∧
        out tmp = ((rank/place%radix : ℕ) : ℤ) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  have hS := hPlace.space
  have hW := hPlace.word
  have hF := hPlace.free
  have hR := hRadix.word
  have hQ := Nat.div_le_self rank place
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDigitBody selectorHighOwnerCatalogDigitTime
  have hFirst := selectorNatDivmod_meets (d := d+1) hDiv hm hq (by omega)
    hPlace hRank (hQ.trans_lt hBits) hPlaceWord hPow hRegion hTmp
  light_call hFirst with quo mid hPost
  obtain ⟨rfl,_,hKeep⟩ := hPost
  have hPow' : Seg mid powers (powList 2 bits) := by
    apply hPow.congr
    intro j hj
    rw [length_powList] at hj
    exact hKeep _ (by omega) (by unfold Outside at hDisjoint; omega)
  have hSecond := selectorNatDivmod_meets (d := d+1) hDiv hm hq (by omega)
    hRadix (hQ.trans hRank) ((Nat.div_le_self _ _).trans_lt (hQ.trans_lt hBits))
    hRadixWord hPow' hRegion hTmp
  light_call hSecond with quo out hPost
  obtain ⟨rfl,hDigit,hKeep'⟩ := hPost
  have hDigitFit := (Nat.mod_le (rank/place) radix).trans (hQ.trans hRank)
  refine Ends.setTo (((rank/place%radix : ℕ) : ℤ)) ?_ (by light_side [hDigit]) (by light_time)
  exact ⟨rfl,hDigit,fun i hi hne => (hKeep' i hi hne).trans (hKeep i hi hne)⟩

/-- Base-five catalog digits use the same place order as the native
word rank. In particular zero decodes to the private marker. -/
theorem selectorHighOwnerWordEquiv_digit (size : ℕ) (rank : Fin (5^size)) (i : Fin size) :
    let label : Fin 5 ≃ Option (Bool × Bool) :=
      (finSuccEquiv 4).trans (Equiv.optionCongr
        (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
    (label.symm ((selectorHighOwnerWordEquiv size).symm rank i)).val =
      rank.val/5^i.val%5 := by
  intro label
  change (label.symm (label (finFunctionFinEquiv.symm rank i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end APSPResearch

end

/-! ### merged from `SelectorHighAnchorKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The compressed key hides base labels precisely at the owner's private
sites. The base-private mask is retained independently. -/
def selectorHighVisibleLabelBody : Stmt :=
  .ite (v 1 =' k 0) (.set 0 (k 0)) .skip

theorem selectorHighVisibleLabel_meets {lim : Limits} {P : Program}
    {d entry : ℕ} {base owner : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighVisibleLabelBody)
    (hWord : 0 ≤ lim.word) :
    Meets lim P entry d [base,owner] μ 15
      (fun ret out => ret = (if owner = 0 then 0 else base) ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorHighVisibleLabelBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hz : owner = 0 := by simpa [Cond.Holds,Expr.val] using h
    exact Ends.setTo 0 ⟨by simp [hz,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hz : owner ≠ 0 := by simpa [Cond.Holds,Expr.val] using h
    exact Ends.skip ⟨by simp [hz],rfl⟩

/-- Zero is the private-site marker and ordinary labels occupy cells one
through four. -/
def selectorHighAnchorLetterCode : Option (Bool × Bool) → ℤ
  | none => 0
  | some p => ((finProdFinEquiv (finTwoEquiv.symm p.1,finTwoEquiv.symm p.2)).val : ℤ)+1

@[simp] theorem selectorHighAnchorLetterCode_eq_zero (x : Option (Bool × Bool)) :
    selectorHighAnchorLetterCode x = 0 ↔ x = none := by
  cases x with
  | none => simp [selectorHighAnchorLetterCode]
  | some p =>
    have h : 0 ≤ ((finProdFinEquiv (finTwoEquiv.symm p.1,finTwoEquiv.symm p.2)).val : ℤ) := by
      positivity
    simp [selectorHighAnchorLetterCode]
    omega

theorem selectorHighVisibleLabel_key {I : Type*} [Fintype I]
    (owner base : I → Option (Bool × Bool)) (i : I) :
    (if selectorHighAnchorLetterCode (owner i) = 0 then 0 else selectorHighAnchorLetterCode (base i)) =
      selectorHighAnchorLetterCode ((alignedOwnerCompressionKey owner base).2 i) := by
  by_cases h : owner i = none
  · simp [h,alignedOwnerCompressionKey,selectorHighAnchorLetterCode]
  · have hz : selectorHighAnchorLetterCode (owner i) ≠ 0 :=
      fun he => h ((selectorHighAnchorLetterCode_eq_zero _).mp he)
    rw [if_neg hz]
    simp [alignedOwnerCompressionKey,h]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCatalogDecode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one packed catalog word into a contiguous native row. Each
digit extraction writes directly to its final cell. -/
def selectorHighOwnerCatalogDecodeBody (pDigit : ℕ) : Stmt :=
  .for 8 (v 0) (
    .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7 +' v 8] 9) ;;
  .set 0 (k 0)

def selectorHighOwnerCatalogDecodeTime (size tick : ℕ) : ℕ := size*(tick+30)+20

def selectorHighOwnerCatalogDigitBudget (V bits : ℕ) : ℕ :=
  2*(43*(Nat.log 2 (V+1)+1)+34+exactQuotientTime bits+35)+35

theorem selectorHighOwnerCatalogDigitTime_le {rank place radix bits V : ℕ}
    (h : rank ≤ V) :
    selectorHighOwnerCatalogDigitTime rank place radix bits ≤
      selectorHighOwnerCatalogDigitBudget V bits := by
  unfold selectorHighOwnerCatalogDigitTime selectorHighOwnerCatalogDigitBudget
    selectorNatDivmodTime emodTime
  have hPlace := emodRounds_le (M := place) h
  have hRadix := emodRounds_le (M := radix) ((Nat.div_le_self rank place).trans h)
  omega

theorem selectorHighOwnerCatalogDecode_meets {lim : Limits} {P : Program}
    {d entry pDigit pDiv pMod pQuot size rank places radix fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hPlaces : ∀ i < size, Emod.Pre lim (radix^i) V fr)
    (hRadix : Emod.Pre lim radix V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hPlaceWord : ∀ i < size, ((radix^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+size ≤ fr) (hDst : dst+size ≤ fr)
    (hSepPowers : Apart dst size powers bits) (hSepPlaces : Apart dst size places size)
    (hData : ∀ i < size, μ (places+i) = ((radix^i : ℕ) : ℤ)) :
    Meets lim P entry d [size,rank,places,radix,fr,powers,bits,dst] μ
      (selectorHighOwnerCatalogDecodeTime size (selectorHighOwnerCatalogDigitBudget V bits))
      (fun _ out =>
        (∀ i < size, out (dst+i) = ((rank/radix^i%radix : ℕ) : ℤ)) ∧
        ∀ j < fr, Outside dst size j → out j = μ j) := by
  let tick := selectorHighOwnerCatalogDigitBudget V bits
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (dst+j) = ((rank/radix^j%radix : ℕ) : ℤ)) ∧
    ∀ j < fr, Outside dst size j → mem j = μ j
  have hSpace := hRadix.space
  have hScratch := hRadix.free
  have hSize : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDecodeBody selectorHighOwnerCatalogDecodeTime
  change Ends lim P d _ _ (size*(tick+30)+20) _
  refine Ends.next (size*(tick+30)+10)
    (Ends.forScratch [9] inv size (tick+20) ⟨by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    have hPlace := hPlaces i hi
    have hPlaceW := hPlace.word
    have hAddr : ((places : ℤ)+i).toNat = places+i := by omega
    have hRead := (h.2 (places+i) (by omega)
      (by unfold Apart Outside at *; omega)).trans (hData i hi)
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro j hj
      rw [length_powList] at hj
      exact h.2 _ (by omega) (by unfold Outside Apart at *; omega)
    have hTemp : Outside powers bits (dst+i) := by unfold Outside Apart at *; omega
    have hCall := (selectorHighOwnerCatalogDigit_meets (d := d+1) (tmp := dst+i)
      hDigit hDiv hm hq (by omega) hPlace hRadix hRank hBits
      (hPlaceWord i hi) hRadixWord hPow' hRegion (by omega) hTemp).mono
        (selectorHighOwnerCatalogDigitTime_le hRank) (fun _ _ hp => hp)
    refine Ends.callTo hCall ?_ (by light_side [hAddr,hRead,Nat.cast_add]) (by omega) (by light_time)
    rintro _ out ⟨_,hValue,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact hValue
      · exact (hFrame _ (by omega) (by omega)).trans (h.1 j hj')
    · intro z hz hout
      exact (hFrame _ hz (by unfold Outside at hout; omega)).trans (h.2 z hz hout)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left size (show 1+(tick+20)+7 ≤ tick+30 by omega)
    omega
  · omega

/-- Decode the complete rank catalog to fixed-width consecutive rows. -/
def selectorHighOwnerCatalogDecodeBatchBody (pRow : ℕ) : Stmt :=
  .for 9 (v 0) (
    .call pRow [v 1,M (v 2 +' v 9),v 3,v 4,v 5,v 6,v 7,v 8 +' v 9 *' v 1] 10) ;;
  .set 0 (k 0)

def selectorHighOwnerCatalogDecodeBatchTime (count size V bits : ℕ) : ℕ :=
  count*(selectorHighOwnerCatalogDecodeTime size (selectorHighOwnerCatalogDigitBudget V bits)+35)+20

theorem selectorHighOwnerCatalogDecodeBatch_meets {lim : Limits} {P : Program}
    {d entry pRow pDigit pDiv pMod pQuot count size src places radix fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerCatalogDecodeBatchBody pRow))
    (hRow : P[pRow]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hPlaces : ∀ i < size, Emod.Pre lim (radix^i) V fr)
    (hRadix : Emod.Pre lim radix V fr)
    (hRank : ∀ i < count, rank i ≤ V ∧ rank i < 2^bits)
    (hPlaceWord : ∀ i < size, ((radix^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+size ≤ fr) (hSrc : src+count ≤ fr)
    (hDst : dst+count*size ≤ fr)
    (hSepPowers : Apart dst (count*size) powers bits)
    (hSepPlaces : Apart dst (count*size) places size)
    (hSepRanks : Apart dst (count*size) src count)
    (hData : ∀ i < size, μ (places+i) = ((radix^i : ℕ) : ℤ))
    (hCodes : ∀ i < count, μ (src+i) = (rank i : ℤ)) :
    Meets lim P entry d [count,size,src,places,radix,fr,powers,bits,dst] μ
      (selectorHighOwnerCatalogDecodeBatchTime count size V bits) (fun _ out =>
        (∀ j < count, ∀ i < size, out (dst+j*size+i) = ((rank j/radix^i%radix : ℕ) : ℤ)) ∧
        ∀ i < fr, Outside dst (count*size) i → out i = μ i) := by
  let tick := selectorHighOwnerCatalogDecodeTime size (selectorHighOwnerCatalogDigitBudget V bits)
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < j, ∀ i < size, mem (dst+k*size+i) = ((rank k/radix^i%radix : ℕ) : ℤ)) ∧
    ∀ i < fr, Outside dst (count*size) i → mem i = μ i
  have hSpace := hRadix.space
  have hScratch := hRadix.free
  have hWord := hRadix.word
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDecodeBatchBody selectorHighOwnerCatalogDecodeBatchTime
  change Ends lim P d _ _ (count*(tick+35)+20) _
  refine Ends.next (count*(tick+35)+10)
    (Ends.forScratch [10] inv count (tick+25) ⟨by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    have hjSize := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hjSize
    have hFit : dst+j*size+size ≤ fr := by omega
    have hMul : (j : ℤ)*size ≤ lim.word := by
      have hm : ((j*size : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hm
    have hPos : 0 ≤ (j : ℤ)*size := by positivity
    have ha : ((src : ℤ)+j).toNat = src+j := by omega
    have hRead := (h.2 (src+j) (by omega)
      (by unfold Apart Outside at *; omega)).trans (hCodes j hj)
    obtain ⟨hR,hB⟩ := hRank j hj
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      exact h.2 _ (by omega) (by unfold Outside Apart at *; omega)
    have hSepP : Apart (dst+j*size) size powers bits := by unfold Apart at *; omega
    have hSepL : Apart (dst+j*size) size places size := by unfold Apart at *; omega
    have hPlaces' (i : ℕ) (hi : i < size) : mem (places+i) = ((radix^i : ℕ) : ℤ) :=
      (h.2 _ (by omega) (by unfold Outside Apart at *; omega)).trans (hData i hi)
    have hCall := selectorHighOwnerCatalogDecode_meets (d := d+1) (dst := dst+j*size)
      hRow hDigit hDiv hm hq (by omega) hPlaces hRadix hR hB hPlaceWord hRadixWord hPow'
      hRegion hPlacesFit hFit hSepP hSepL hPlaces'
    refine Ends.callTo hCall ?_ (by light_side [Nat.cast_mul,Nat.cast_add,ha,hRead])
      (by omega) ?_
    · rintro _ out ⟨hNew,hFrame⟩
      refine ⟨?_,?_⟩
      · intro k hk i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hPrev
        · exact hNew i hi
        · have hMulPrev := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hPrev)
          rw [Nat.succ_mul] at hMulPrev
          exact (hFrame _ (by omega) (by unfold Outside; omega)).trans (h.1 k hPrev i hi)
      · intro i hi ho
        exact (hFrame _ hi (by unfold Outside at *; omega)).trans (h.2 i hi ho)
    · light_time [tick]
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+25)+7 ≤ tick+35 by omega)
    omega
  · omega

/-- The base-five native row matches the letter convention of the
decoded-word quota checker. -/
theorem selectorHighOwnerCatalogDecode_letter (size : ℕ)
    (word : Fin size → Option (Bool × Bool)) (i : Fin size) :
    ((((selectorHighOwnerWordEquiv size) word).val/5^i.val%5 : ℕ) : ℤ) =
      selectorHighAnchorLetterCode (word i) := by
  let letter : Fin 5 ≃ Option (Bool × Bool) :=
    (finSuccEquiv 4).trans (Equiv.optionCongr
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
  have code (a : Option (Bool × Bool)) :
      ((letter.symm a).val : ℤ) = selectorHighAnchorLetterCode a := by
    change ((letter.symm a).val : ℤ) = _
    revert a
    decide
  have hd := selectorHighOwnerWordEquiv_digit size ((selectorHighOwnerWordEquiv size) word) i
  change (letter.symm ((selectorHighOwnerWordEquiv size).symm
    ((selectorHighOwnerWordEquiv size) word) i)).val = _ at hd
  rw [Equiv.symm_apply_apply] at hd
  rw [← hd,code]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerBinaryDecode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

theorem selectorAlignedWordRank_eq_native {A : Type*} {radix n : ℕ}
    (digit : A ≃ Fin radix) (w : Fin n → A) :
    alignedWordRank digit n w = finFunctionFinEquiv (fun i => digit (w i)) := by
  induction n with
  | zero =>
    exact @Subsingleton.elim _ ((finCongr (pow_zero radix)).subsingleton) _ _
  | succ n ih =>
    apply Fin.ext
    have hWord : (fun i => digit (w i)) =
      Fin.cons (digit (w 0)) (fun i => digit (w i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [hWord,selectorRadix_cons,← ih (fun i => w i.succ)]
    simp [alignedWordRank,finProdFinEquiv]
    exact Or.inl rfl


theorem selectorAlignedMaskCode_fin_eq (n : ℕ) (mask : Finset (Fin n)) :
    ((alignedMaskCode (I := Fin n)) mask).val =
      (finFunctionFinEquiv (fun i : Fin n => finTwoEquiv.symm (decide (i ∈ mask)))).val := by
  let ordered : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Equiv.subtypeUnivEquiv (p := fun i : Fin n => i ∈ (Finset.univ : Finset (Fin n)))
      (fun _ => Finset.mem_univ _)).symm.trans
      ((Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv)
  have hOrd (j : Fin (Fintype.card (Fin n))) : ordered.symm j = j.cast (Fintype.card_fin n) := by
    have hc : (Finset.univ : Finset (Fin n)).card = Fintype.card (Fin n) := Finset.card_univ
    have hEq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
      hc (f := fun j => j.cast (Fintype.card_fin n)) (fun _ => Finset.mem_univ _)
      (fun _ _ h => h)
    exact congrFun hEq.symm j
  change (alignedWordRank finTwoEquiv.symm _ (fun j => decide (ordered.symm j ∈ mask))).val = _
  rw [selectorAlignedWordRank_eq_native]
  simp_rw [hOrd]
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ (fun i => rfl)


theorem selectorAlignedMaskCode_digit (n : ℕ) (mask : Finset (Fin n)) (i : Fin n) :
    ((alignedMaskCode (I := Fin n)) mask).val/2^i.val%2 =
      if i ∈ mask then 1 else 0 := by
  rw [selectorAlignedMaskCode_fin_eq]
  let w (j : Fin n) := finTwoEquiv.symm (decide (j ∈ mask))
  have h : (finFunctionFinEquiv.symm (finFunctionFinEquiv w) i).val = (w i).val := by
    rw [Equiv.symm_apply_apply]
  change _ = if i ∈ mask then 1 else 0
  change (finFunctionFinEquiv w).val/2^i.val%2 = (w i).val at h
  rw [h]
  by_cases hi : i ∈ mask <;> simp [w,hi,finTwoEquiv]

/-- The native binary batch directly produces the private-bit columns
consumed by the mask quota checker, in the same canonical site order. -/
theorem selectorHighOwnerBinaryDecodeBatch_meets {lim : Limits} {P : Program}
    {d entry pRow pDigit pDiv pMod pQuot count size src places fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ} (mask : ℕ → Finset (Fin size))
    (he : P[entry]? = some (selectorHighOwnerCatalogDecodeBatchBody pRow))
    (hRow : P[pRow]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hPlaces : ∀ i < size, Emod.Pre lim (2^i) V fr)
    (hRadix : Emod.Pre lim 2 V fr)
    (hRank : ∀ i < count, let rank := ((alignedMaskCode (I := Fin size)) (mask i)).val
      rank ≤ V ∧ rank < 2^bits)
    (hPlaceWord : ∀ i < size, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+size ≤ fr) (hSrc : src+count ≤ fr)
    (hDst : dst+count*size ≤ fr)
    (hSepPowers : Apart dst (count*size) powers bits)
    (hSepPlaces : Apart dst (count*size) places size)
    (hSepRanks : Apart dst (count*size) src count)
    (hData : ∀ i < size, μ (places+i) = ((2^i : ℕ) : ℤ))
    (hCodes : ∀ i < count, μ (src+i) = (((alignedMaskCode (I := Fin size)) (mask i)).val : ℤ)) :
    Meets lim P entry d [count,size,src,places,2,fr,powers,bits,dst] μ
      (selectorHighOwnerCatalogDecodeBatchTime count size V bits) (fun _ out =>
        (∀ j < count, ∀ i : Fin size, out (dst+j*size+i.val) = if i ∈ mask j then 1 else 0) ∧
        ∀ i < fr, Outside dst (count*size) i → out i = μ i) := by
  have h := selectorHighOwnerCatalogDecodeBatch_meets (d := d)
    (fun j => ((alignedMaskCode (I := Fin size)) (mask j)).val)
    he hRow hDigit hDiv hm hq hDepth hPlaces hRadix hRank hPlaceWord hRadixWord
    hPow hRegion hPlacesFit hSrc hDst hSepPowers hSepPlaces hSepRanks hData hCodes
  refine h.mono le_rfl ?_
  intro _ out hOut
  refine ⟨?_,hOut.2⟩
  intro j hj i
  rw [hOut.1 j hj i.val i.isLt,selectorAlignedMaskCode_digit size (mask j) i]
  split <;> rfl

end APSPResearch

end

/-! ### merged from `SelectorHighZetaPackedKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Consume a least-significant-first native digit array and return its
positional rank. ABI `[length,radix,digits]`. -/
def selectorHighZetaPackDigitsBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 1) ;;
  .for 5 (v 0)
    (.set 3 (v 3 +' v 4 *' M (v 2 +' v 5)) ;;
     .set 4 (v 4 *' v 1)) ;;
  .set 0 (v 3)

theorem selectorHighZetaPackDigits_meets {lim : Limits} {P : Program}
    {d entry n radix src : ℕ} {μ : ℕ → ℤ}
    (digit : Fin n → Fin radix)
    (he : P[entry]? = some selectorHighZetaPackDigitsBody)
    (hSrc : src+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRadix : 0 < radix) (hRadixWord : (radix : ℤ) ≤ lim.word)
    (hOne : (1 : ℤ) ≤ lim.word) (hCap : ((radix^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : ∀ i : Fin n, μ (src+i.val) = ((digit i).val : ℤ)) :
    Meets lim P entry d [n,radix,src] μ (50*n+35)
      (fun ret out => ret = ((finFunctionFinEquiv digit).val : ℤ) ∧ out = μ) := by
  let vDigit (i : ℕ) := if hi : i < n then (digit ⟨i,hi⟩).val else 0
  let acc (j : ℕ) := ∑ i ∈ Finset.range j, radix^i*vDigit i
  have hStep (i : ℕ) : acc (i+1) = acc i+radix^i*vDigit i := Finset.sum_range_succ ..
  have hDigitBound (i : ℕ) : vDigit i < radix := by
    dsimp [vDigit]
    split
    · exact (digit _).isLt
    · exact hRadix
  have hAccBound (j : ℕ) : acc j < radix^j := by
    induction j with
    | zero => simp [acc]
    | succ i ih =>
      rw [hStep,pow_succ,Nat.mul_comm (radix^i) radix]
      have hm := Nat.mul_le_mul_left (radix^i) (Nat.succ_le_of_lt (hDigitBound i))
      rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.mul_comm (radix^i) radix] at hm
      omega
  have hRank : acc n = (finFunctionFinEquiv digit).val := by
    unfold acc
    rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp [vDigit,i.isLt,mul_comm])
  have hBound (i : ℕ) (hi : i ≤ n) : ((radix^i : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right hRadix hi)).trans hCap
  have hLength : (n : ℤ) ≤ lim.word := by omega
  let state (i : ℕ) : State := ⟨frame [n,radix,src,acc i,(radix^i : ℕ),i],μ⟩
  let Inv (i : ℕ) (σ : State) := σ = state i
  apply Meets.of_body he
  unfold selectorHighZetaPackDigitsBody
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  refine Ends.next (50*n+12)
    (Ends.for Inv n 40 ?_ ?_ ?_ ?_ hLength ?_) ?_
  · simp [Inv,state,acc,update_frame_setLocal,setLocal]
  · rintro i σ hi _ rfl
    have hPow := hBound i hi.le
    have hNextPow := hBound (i+1) (by omega)
    have hA : (acc i : ℤ) ≤ lim.word := by have := hAccBound i; omega
    have hA' : (acc (i+1) : ℤ) ≤ lim.word := by have := hAccBound (i+1); omega
    have hD : (vDigit i : ℤ) ≤ lim.word := by have := hDigitBound i; omega
    have hRead : μ (src+i) = (vDigit i : ℤ) := by simpa [vDigit,hi] using hDigits ⟨i,hi⟩
    have hAddr : ((src : ℤ)+i).toNat = src+i := by omega
    have hStepZ : (acc (i+1) : ℤ) = (acc i : ℤ)+((radix^i : ℕ) : ℤ)*(vDigit i : ℤ) := by
      rw [hStep,Nat.cast_add,Nat.cast_mul]
    have hPowZ : ((radix^(i+1) : ℕ) : ℤ) = ((radix^i : ℕ) : ℤ)*(radix : ℤ) := by
      rw [pow_succ,Nat.cast_mul]
    have hMul : ((radix^i : ℕ) : ℤ)*(vDigit i : ℤ) ≤ lim.word := by omega
    push_cast at hMul hStepZ hPowZ
    have hNextNonneg : 0 ≤ (radix : ℤ)^i*radix := by positivity
    have hNextMul : (radix : ℤ)^i*radix ≤ lim.word := by
      simpa only [Nat.cast_pow,pow_succ,Nat.cast_mul] using hNextPow
    light_set (acc (i+1) : ℤ) using state,hStepZ,hAddr,hRead
    refine Ends.setTo ((radix^(i+1) : ℕ) : ℤ) ?_
      (by light_side [state,hPowZ]) (by light_time)
    simp [Inv,state,update_frame_setLocal,setLocal]
  · rintro _ _ rfl
    have hRet : ((finFunctionFinEquiv digit).val : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (finFunctionFinEquiv digit).isLt.le).trans hCap
    exact Ends.setTo ((finFunctionFinEquiv digit).val : ℤ)
      ⟨rfl,rfl⟩ (by light_side [state,hRank]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Ordinary digits in precisely the order used by the capped base key. -/
def selectorHighOrdinaryDigits {I : Type*} [Fintype I] [LinearOrder I]
    (word : I → Option (Bool × Bool)) :
    Fin (Fintype.card I - (alignedBasePrivateSites word).card) → Fin 4 :=
  fun j => highZetaLabel.symm <|
    (word ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val).getD (false,false)

theorem selectorHighCappedKey_mask {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetKey sites cap word).1 = alignedMaskCode (alignedBasePrivateSites word.val) := rfl

theorem selectorHighCappedKey_labels {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetKey sites cap word).2.val =
      (finFunctionFinEquiv (selectorHighOrdinaryDigits word.val)).val := by
  let m := alignedBasePrivateSites word.val
  let labels (j : Fin (Fintype.card I - m.card)) : Bool × Bool :=
    (word.val ((alignedOrdinarySiteRank m).symm j).val).getD (false,false)
  have h := selectorAlignedWordRank_eq_native highZetaLabel.symm labels
  have hc : (alignedCappedBaseOffsetKey sites cap word).2.val =
      (alignedWordRank highZetaLabel.symm _ labels).val := by
    let valid := fun code : Fin (2^Fintype.card I) =>
      ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group
    let e : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
        Subtype valid := alignedMaskCode.subtypeEquiv (by intro mask; simp)
    let key := alignedCappedBaseKeyEquiv sites cap word
    let mapped := e key.1
    have heq : e.symm mapped = key.1 := e.symm_apply_apply _
    have hTransport {a b : {mask : Finset I // ∀ group,
        ((sites group).filter (· ∈ mask)).card ≤ cap group}}
        (hab : a = b) (f : {i : I // i ∉ a.val} → Bool × Bool) :
        (alignedLabelRank _ (fun j =>
          (hab ▸ f) ((alignedOrdinarySiteRank b.val).symm j))).val =
        (alignedLabelRank _ (fun j => f ((alignedOrdinarySiteRank a.val).symm j))).val := by
      subst b
      rfl
    let packed := alignedLabelRank _ (fun j =>
      (heq.symm ▸ key.2) ((alignedOrdinarySiteRank (e.symm mapped).val).symm j))
    let code := mapped.val
    have hs : 4^(Fintype.card I - (e.symm mapped).val.card) = alignedMaskBlockSize sites cap code := by
      exact (if_pos mapped.property).symm
    have hp : (alignedCappedBaseOffsetKey sites cap word).2 = Fin.cast hs packed := rfl
    rw [hp,Fin.val_cast]
    exact (hTransport heq.symm key.2).trans (by rfl)
  rw [hc,h]
  rfl

/-- ABI `[sites,ordinary,maskDigits,labelDigits,dst]`. Both ranks
are computed before the key record is stored. -/
def selectorHighZetaPackKeyBody (pPack : ℕ) : Stmt :=
  .call pPack [v 0,k 2,v 2] 5 ;;
  .call pPack [v 1,k 4,v 3] 6 ;;
  .store (v 4) (v 5) ;;
  .store (v 4 +' k 1) (v 6) ;;
  .set 0 (k 0)

theorem selectorHighCappedKeyPackedPair_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pPack maskSrc labelSrc dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaPackKeyBody pPack))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hMask : maskSrc+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hMaskDigits : ∀ i : Fin n, μ (maskSrc+i.val) = if word.val i = none then 1 else 0) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card
    let key := alignedCappedBaseOffsetKey sites cap word
    labelSrc+m ≤ lim.space → ((4^m : ℕ) : ℤ) ≤ lim.word →
    (∀ i : Fin m, μ (labelSrc+i.val) = ((selectorHighOrdinaryDigits word.val i).val : ℤ)) →
    Meets lim P entry d [n,m,maskSrc,labelSrc,dst] μ (50*n+50*m+135)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        SameOutside μ out dst 2) := by
  intro m key hLabels hLabelCap hLabelDigits
  let maskDigits (i : Fin n) := finTwoEquiv.symm (decide (i ∈ alignedBasePrivateSites word.val))
  have hMaskData (i : Fin n) : μ (maskSrc+i.val) = ((maskDigits i).val : ℤ) := by
    by_cases hi : word.val i = none
    · simpa [maskDigits,alignedBasePrivateSites,hi,finTwoEquiv] using hMaskDigits i
    · simpa [maskDigits,alignedBasePrivateSites,hi,finTwoEquiv] using hMaskDigits i
  have hMC : (2 : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hM := selectorHighZetaPackDigits_meets (d := d+1) maskDigits hp hMask hSpace (by decide)
    hMC hOne hMaskCap hMaskData
  have hL := selectorHighZetaPackDigits_meets (d := d+1) (selectorHighOrdinaryDigits word.val)
    hp hLabels hSpace (by decide) hSmall hOne hLabelCap hLabelDigits
  have hMKey : (finFunctionFinEquiv maskDigits).val = key.1.val := by
    change _ = (alignedCappedBaseOffsetKey sites cap word).1.val
    rw [selectorHighCappedKey_mask]
    exact (selectorAlignedMaskCode_fin_eq _ _).symm
  have hLKey : (finFunctionFinEquiv (selectorHighOrdinaryDigits word.val)).val = key.2.val :=
    (selectorHighCappedKey_labels sites cap word).symm
  have hMWord : (key.1.val : ℤ) ≤ lim.word := by
    rw [← hMKey]
    exact (Nat.cast_le.mpr (finFunctionFinEquiv maskDigits).isLt.le).trans hMaskCap
  have hLWord : (key.2.val : ℤ) ≤ lim.word := by
    rw [← hLKey]
    exact (Nat.cast_le.mpr (finFunctionFinEquiv _).isLt.le).trans hLabelCap
  have hLen : (m : ℤ) ≤ lim.word := by omega
  have hLen' : ((n-(alignedBasePrivateSites word.val).card : ℕ) : ℤ) ≤ lim.word := by
    simpa [m] using hLen
  apply Meets.of_body he
  unfold selectorHighZetaPackKeyBody
  light_call hM using hMKey with r mid hRet
  obtain ⟨rfl,rfl⟩ := hRet
  light_call hL using hLKey,m,Fintype.card_fin with r mid hRet
  obtain ⟨rfl,rfl⟩ := hRet
  light_store dst (key.1.val : ℤ) using hMKey
  light_store (dst+1) (key.2.val : ℤ) using hLKey
  refine Ends.setTo 0 ⟨rfl,?_,Function.update_self ..,?_⟩ (by light_side) (by light_time)
  · dsimp only
    rw [Function.update_of_ne (show dst ≠ dst+1 by omega),Function.update_self]
  · intro z hz
    have h1 : z ≠ dst+1 := by unfold Outside at hz; omega
    have h0 : z ≠ dst := by unfold Outside at hz; omega
    dsimp only
    rw [Function.update_of_ne h1,Function.update_of_ne h0]

/-- A zero decoded base-five digit supplies the exact private-mask bit. -/
theorem selectorHighPackedWord_maskDigit {n : ℕ}
    (word : Fin n → Option (Bool × Bool)) (i : Fin n) :
    let digit := (selectorHighOwnerWordEquiv n word).val / 5^i.val % 5
    (if digit = 0 then (1 : ℤ) else 0) = if word i = none then 1 else 0 := by
  intro digit
  have h := selectorHighOwnerCatalogDecode_letter n word i
  change (digit : ℤ) = selectorHighAnchorLetterCode (word i) at h
  cases hWord : word i with
  | none => simp [hWord,selectorHighAnchorLetterCode] at h ⊢; exact h
  | some label =>
    rcases label with ⟨a,b⟩
    cases a <;> cases b <;> simp [hWord,selectorHighAnchorLetterCode] at h ⊢ <;> omega

/-- The same decoded word supplies the ordinary base-four digits by dropping
private sites and subtracting one from each surviving base-five digit. -/
theorem selectorHighPackedWord_labelDigit {n : ℕ}
    (word : Fin n → Option (Bool × Bool))
    (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word).card)) :
    let i := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val
    let digit := (selectorHighOwnerWordEquiv n word).val / 5^i.val % 5
    (digit : ℤ)-1 = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
  intro i digit
  have h := selectorHighOwnerCatalogDecode_letter n word i
  change (digit : ℤ) = selectorHighAnchorLetterCode (word i) at h
  have hi : i ∉ alignedBasePrivateSites word :=
    ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).property
  have hNonempty : word i ≠ none := by
    intro hn
    exact hi (by simp [alignedBasePrivateSites,hn])
  cases hWord : word i with
  | none => exact (hNonempty hWord).elim
  | some label =>
    rcases label with ⟨a,b⟩
    rw [h]
    change selectorHighAnchorLetterCode (word i)-1 =
      ((highZetaLabel.symm ((word i).getD (false,false))).val : ℤ)
    rw [hWord]
    cases a <;> cases b <;> decide

theorem selectorHighOrdinarySite_strictMono {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) :
    StrictMono (fun j => ((alignedOrdinarySiteRank mask).symm j).val) := by
  intro a b hab
  exact ((maskᶜ).orderIsoOfFin (Finset.card_compl mask)).strictMono hab

/-- A left-to-right native compaction can use a running ordinary count
as its destination rank in the compressed ordinary-label array. -/
theorem selectorHighOrdinarySite_prefix {n : ℕ} (word : Fin n → Option (Bool × Bool))
    (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word).card)) :
    let site := fun k => ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm k).val
    (Finset.univ.filter (fun i => i < site j ∧ word i ≠ none)).card = j.val := by
  intro site
  let mask := alignedBasePrivateSites word
  have hMono : StrictMono site := selectorHighOrdinarySite_strictMono mask
  have hOutside (k) : word (site k) ≠ none := by
    intro h
    have he := ((alignedOrdinarySiteRank mask).symm k).property
    apply he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hCard : (Finset.univ.filter (fun i => i < site j ∧ word i ≠ none)).card =
      (Finset.univ.filter (fun k => k < j)).card := by
    symm
    refine Finset.card_bij (fun k _ => site k) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMono (Finset.mem_filter.mp hk).2,hOutside k⟩
    · intro a _ b _ hab
      exact hMono.injective hab
    · intro i hi
      obtain ⟨hLt,hWord⟩ := (Finset.mem_filter.mp hi).2
      have hMask : i ∉ mask := by simp [mask,alignedBasePrivateSites,hWord]
      let k := alignedOrdinarySiteRank mask ⟨i,hMask⟩
      have hSite : site k = i := by
        change ((alignedOrdinarySiteRank mask).symm (alignedOrdinarySiteRank mask ⟨i,hMask⟩)).val = i
        rw [Equiv.symm_apply_apply]
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMono.lt_iff_lt.mp (hSite ▸ hLt)⟩,hSite⟩
  rw [hCard]
  have hIio : Finset.univ.filter (fun k => k < j) = Finset.Iio j := by ext k; simp
  rw [hIio]
  exact Fin.card_Iio j

end APSPResearch

end

/-! ### merged from `SelectorHighZetaDigitCompact` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Number of ordinary letters preceding a site in the decoded word. -/
def selectorHighOrdinaryPrefix {n : ℕ} (word : Fin n → Option (Bool × Bool)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => i.val < k ∧ word i ≠ none)).card

theorem selectorHighOrdinaryPrefix_step {n : ℕ} (word : Fin n → Option (Bool × Bool))
    {k : ℕ} (hk : k < n) :
    selectorHighOrdinaryPrefix word (k+1) =
      selectorHighOrdinaryPrefix word k + if word ⟨k,hk⟩ = none then 0 else 1 := by
  classical
  unfold selectorHighOrdinaryPrefix
  let atK : Fin n := ⟨k,hk⟩
  by_cases hz : word atK = none
  · have hSet : (Finset.univ.filter (fun i : Fin n => i.val < k+1 ∧ word i ≠ none)) =
        Finset.univ.filter (fun i : Fin n => i.val < k ∧ word i ≠ none) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hi,hne⟩
        refine ⟨?_,hne⟩
        by_contra hn
        have he : i = atK := Fin.ext (by dsimp [atK]; omega)
        exact hne (he.symm ▸ hz)
      · exact fun h => ⟨by omega,h.2⟩
    rw [hSet]
    simp [atK] at hz
    simp [hz]
  · have hSet : (Finset.univ.filter (fun i : Fin n => i.val < k+1 ∧ word i ≠ none)) =
        insert atK (Finset.univ.filter (fun i : Fin n => i.val < k ∧ word i ≠ none)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hne⟩
        by_cases hlt : i.val < k
        · exact Or.inr ⟨hlt,hne⟩
        · exact Or.inl (Fin.ext (by dsimp [atK]; omega))
      · rintro (rfl | ⟨hi,hne⟩)
        · exact ⟨Nat.lt_succ_self _,hz⟩
        · exact ⟨by omega,hne⟩
    rw [hSet,Finset.card_insert_of_notMem (by simp [atK])]
    simp [atK] at hz
    simp [hz]

theorem selectorHighOrdinaryPrefix_le {n : ℕ} (word : Fin n → Option (Bool × Bool)) (k : ℕ) :
    selectorHighOrdinaryPrefix word k ≤ Fintype.card (Fin n) - (alignedBasePrivateSites word).card := by
  rw [← Finset.card_compl]
  apply Finset.card_le_card
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2.2
  simpa [alignedBasePrivateSites] using hn

theorem selectorHighOrdinaryPrefix_final {n : ℕ} (word : Fin n → Option (Bool × Bool)) :
    selectorHighOrdinaryPrefix word n = Fintype.card (Fin n) - (alignedBasePrivateSites word).card := by
  rw [← Finset.card_compl]
  unfold selectorHighOrdinaryPrefix
  congr 1
  ext i
  simp [alignedBasePrivateSites]

/-- ABI `[sites,decoded,mask,ordinary]`. A private site leaves the
ordinary cursor unchanged. Its temporary write is either overwritten
by the next ordinary site or lands in the extra scratch cell. -/
def selectorHighZetaDigitCompactBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0)
    (.set 6 (M (v 1 +' v 5)) ;;
     .ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)) ;;
     .store (v 2 +' v 5) (v 7) ;;
     .store (v 3 +' v 4) (v 6 -' k 1) ;;
     .set 4 (v 4 +' (k 1 -' v 7))) ;;
  .set 0 (v 4)

theorem selectorHighZetaDigitCompact_meets {n : ℕ}
    {lim : Limits} {P : Program} {d entry src mask digits : ℕ} {μ : ℕ → ℤ}
    (word : Fin n → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighZetaDigitCompactBody)
    (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (word i)) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word).card
    digits+m+1 ≤ lim.space →
    Apart mask n digits (m+1) → Apart mask n src n → Apart digits (m+1) src n →
    Meets lim P entry d [n,src,mask,digits] μ (65*n+25)
      (fun ret out => ret = (m : ℤ) ∧
        (∀ i : Fin n, out (mask+i.val) = if word i = none then 1 else 0) ∧
        (∀ j : Fin m, out (digits+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) ∧
        ∀ x, Outside mask n x → Outside digits (m+1) x → out x = μ x) := by
  intro m hDigits hSep hMaskSrc hDigitsSrc
  let beforeCount := selectorHighOrdinaryPrefix word
  let site (j : Fin m) := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val
  let flag (i : Fin n) : ℤ := if word i = none then 1 else 0
  let args : List ℤ := [n,src,mask,digits]
  let state (k : ℕ) (raw bit : ℤ) (mem : ℕ → ℤ) :=
    State.mk (frame (args ++ [(beforeCount k : ℤ),(k : ℤ),raw,bit])) mem
  let Inv (k : ℕ) (σ : State) := ∃ raw bit mem, σ = state k raw bit mem ∧
    (∀ i : Fin n, i.val < k → mem (mask+i.val) = flag i) ∧
    (∀ j : Fin m, (site j).val < k → mem (digits+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) ∧
    ∀ x, Outside mask n x → Outside digits (m+1) x → mem x = μ x
  have hPrefixMono : Monotone beforeCount := by
    intro i j hij
    apply Finset.card_le_card
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.trans_le hij,h.2⟩
  have hPrefix (j : ℕ) : beforeCount j ≤ m := selectorHighOrdinaryPrefix_le word j
  have hSitePrefix (j : Fin m) : beforeCount (site j).val = j.val := by
    simpa only [beforeCount,selectorHighOrdinaryPrefix,Fin.lt_def,site] using selectorHighOrdinarySite_prefix word j
  have hSiteNormal (j : Fin m) : word (site j) ≠ none := by
    intro hh
    have h := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).property
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hLabel (j : Fin m) :
      selectorHighAnchorLetterCode (word (site j))-1 = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
    rw [← selectorHighPackedWord_labelDigit word j]
    rw [selectorHighOwnerCatalogDecode_letter]
  have hCount : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaDigitCompactBody
  light_set (0 : ℤ)
  refine Ends.next (65*n+10) (Ends.for Inv n 54 ?_ ?_ ?_ ?_ hCount ?_) ?_
  · refine ⟨0,0,μ,?_,by intro i hi; omega,by intro j hj; omega,fun _ _ _ => rfl⟩
    simp [state,args,beforeCount,selectorHighOrdinaryPrefix,update_frame_setLocal,setLocal]
    exact (frame_append_zeros [↑n,↑src,↑mask,↑digits,0,0] 2).symm
  · rintro idx σ hk _ ⟨raw,bit,mem,rfl,hMaskPrev,hLabelsPrev,hFrame⟩
    let i : Fin n := ⟨idx,hk⟩
    let x := selectorHighAnchorLetterCode (word i)
    have hRawRead : mem (src+idx) = x :=
      (hFrame _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)).trans (hRaw i)
    have hRawAddr : ((src : ℤ)+idx).toNat = src+idx := by omega
    have hX : 0 ≤ x ∧ x ≤ 4 := by
      dsimp [x]
      cases hx : word i with
      | none => decide
      | some a =>
        rcases a with ⟨a,b⟩
        cases a <;> cases b <;> decide
    have hP := hPrefix idx
    have hP' := hPrefix (idx+1)
    have hNext : (beforeCount (idx+1) : ℤ) = (beforeCount idx : ℤ)+(1-flag i) := by
      have h := selectorHighOrdinaryPrefix_step word hk
      by_cases hi : word i = none <;> simpa [beforeCount,flag,i,hi] using congrArg (fun a : ℕ => (a : ℤ)) h
    have hFlag : 0 ≤ flag i ∧ flag i ≤ 1 := by dsimp [flag]; split <;> omega
    change Ends _ _ _ _ ⟨frame (args ++ [(beforeCount idx : ℤ),(idx : ℤ),raw,bit]),mem⟩ _ _
    light_set x using state,args,hRawRead,hRawAddr
    let mid := setLocal (args ++ [(beforeCount idx : ℤ),(idx : ℤ),raw,bit]) 6 x
    let post (σ' : State) := σ' = ⟨frame (setLocal mid 7 (flag i)),mem⟩
    refine Ends.next 10 ((show Ends _ _ _ (.ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)))
      _ 10 post from ?_).mono le_rfl ?_) (by light_time)
    · refine Ends.iteLast ?_ ?_ (by light_side [args,mid]) (by light_time)
      · intro hh
        have hZero : x = 0 := by simpa [Cond.Holds,Expr.val,mid,args,frame_setLocal] using hh
        have hNone : word i = none := (selectorHighAnchorLetterCode_eq_zero _).mp hZero
        exact Ends.setTo 1 (by simp [post,mid,flag,hNone]) (by light_side) (by light_time)
      · intro hh
        have hZero : x ≠ 0 := by simpa [Cond.Holds,Expr.val,mid,args,frame_setLocal] using hh
        have hNone : word i ≠ none := fun h => hZero ((selectorHighAnchorLetterCode_eq_zero _).mpr h)
        exact Ends.setTo 0 (by simp [post,mid,flag,hNone]) (by light_side) (by light_time)
    · rintro _ rfl
      light_store (mask+idx) (flag i) using args,mid
      light_store (digits+beforeCount idx) (x-1) using args,mid
      refine Ends.setTo (beforeCount (idx+1) : ℤ) ?_ (by light_side [args,mid,hNext]) (by light_time)
      dsimp only
      refine ⟨by simp [args,mid],x,flag i,Function.update (Function.update mem (mask+idx) (flag i)) (digits+beforeCount idx) (x-1),?_,?_,?_,?_⟩
      · simp [state,args,mid,setLocal,update_frame_setLocal]
      · intro j hj
        have hNe : mask+j.val ≠ digits+beforeCount idx := by unfold Apart at hSep; have := j.isLt; omega
        rw [Function.update_of_ne hNe]
        by_cases he : j = i
        · subst j
          exact Function.update_self ..
        · have hj' : j.val < idx := by
            have hne := Fin.val_ne_of_ne he
            change j.val ≠ idx at hne
            omega
          rw [Function.update_of_ne (by omega),hMaskPrev j hj']
      · intro j hj
        by_cases he : (site j).val = idx
        · have hSite : site j = i := Fin.ext he
          have hPj : beforeCount idx = j.val := he ▸ hSitePrefix j
          rw [← hPj,Function.update_self,← hLabel j,hSite]
        · have hLt : (site j).val < idx := by omega
          have hOrd := selectorHighOrdinaryPrefix_step word (site j).isLt
          have hOne : beforeCount ((site j).val+1) = j.val+1 := by
            simpa only [← hSitePrefix j,if_neg (hSiteNormal j)] using hOrd
          have hMon := hPrefixMono (show (site j).val+1 ≤ idx by omega)
          rw [hOne] at hMon
          have hNe : digits+j.val ≠ mask+idx := by unfold Apart at hSep; have := j.isLt; omega
          rw [Function.update_of_ne (by omega),Function.update_of_ne hNe,hLabelsPrev j hLt]
      · intro z hm hd
        have hNeM : z ≠ mask+idx := by unfold Outside at hm; omega
        have hNeD : z ≠ digits+beforeCount idx := by unfold Outside at hd; omega
        rw [Function.update_of_ne hNeD,Function.update_of_ne hNeM,hFrame z hm hd]
  · rintro _ _ ⟨raw,bit,mem,rfl,hm,hd,hf⟩
    have hDone : beforeCount n = m := selectorHighOrdinaryPrefix_final word
    exact Ends.setTo (m : ℤ) ⟨rfl,fun i => hm i i.isLt,fun j => hd j (site j).isLt,hf⟩
      (by light_side [state,args,hDone]) (by light_time)
  · rintro _ _ _ _ ⟨raw,bit,mem,rfl,_,_,_⟩
    light_side [state,args]
  · light_time
  · light_time

/-- ABI `[sites,decoded,maskScratch,labelScratch,dst]`. Scan the
decoded leaf once and write the canonical two-word capped key. -/
def selectorHighZetaCompactKeyBody (pCompact pKey : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3] 5 ;;
  .call pKey [v 0,v 5,v 2,v 3,v 4] 0

theorem selectorHighZetaCompactKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pCompact pKey pPack src mask digits dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaCompactKeyBody pCompact pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hKey : P[pKey]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+1 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (word.val i)) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card
    let key := alignedCappedBaseOffsetKey sites cap word
    ((4^m : ℕ) : ℤ) ≤ lim.word → digits+m+1 ≤ lim.space →
    Apart mask n digits (m+1) → Apart mask n src n → Apart digits (m+1) src n →
    Meets lim P entry d [n,src,mask,digits,dst] μ (165*n+180)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        ∀ x, Outside mask n x → Outside digits (m+1) x → Outside dst 2 x → out x = μ x) := by
  intro m key hLabelCap hDigits hSep hMaskSrc hDigitsSrc
  have hM : m ≤ n := by simp [m]
  have hmFit : (m : ℤ) ≤ lim.word := by omega
  have hCompact := selectorHighZetaDigitCompact_meets (d := d+1) word.val hc hSrc hMask hSpace hSmall
    hRaw hDigits hSep hMaskSrc hDigitsSrc
  apply Meets.of_body he
  unfold selectorHighZetaCompactKeyBody
  light_call hCompact with ret mid hResult
  obtain ⟨rfl,hBits,hLabels,hFrame⟩ := hResult
  have hRun := selectorHighCappedKeyPackedPair_meets (d := d+1) sites cap word hKey hPack
    hDepth hMask hDst hSpace hSmall hMaskCap hBits (by omega) hLabelCap hLabels
  refine Ends.callTo hRun ?_ (by light_side [m]) (by omega) (by light_time)
  rintro ret out ⟨hRet,hA,hB,hPres⟩
  exact ⟨hRet,hA,hB,fun x hx hy hz => (hPres x hz).trans (hFrame x hx hy)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighZetaChildKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,dst,coord,label]`.
Temporarily replace one decoded letter to build the child's key, then
restore that slot so the next child can reuse the same parent buffer. -/
def selectorHighZetaChildKeyBody (pKey : ℕ) : Stmt :=
  .set 7 (M (v 1 +' v 5)) ;;
  .store (v 1 +' v 5) (v 6 +' k 1) ;;
  .call pKey [v 0,v 1,v 2,v 3,v 4] 0 ;;
  .store (v 1 +' v 5) (v 7)

theorem selectorHighZetaChildKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pKey pCompact pPair pPack src mask digits dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n) (label : Fin 4)
    (he : P[entry]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+2 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hDstSrc : Apart dst 2 src n)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i)) :
    let child : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨Function.update parent.val coord (some (highZetaLabel label)),
        alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩
    let key := alignedCappedBaseOffsetKey sites cap child
    Meets lim P entry d [n,src,mask,digits,dst,coord.val,label.val] μ (165*n+230)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        (∀ i : Fin n, out (src+i.val) = μ (src+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside dst 2 x → out x = μ x) := by
  intro child key
  let old := selectorHighAnchorLetterCode (parent.val coord)
  let cell := src+coord.val
  let new : ℤ := (label.val : ℤ)+1
  let edited := Function.update μ cell new
  let m := Fintype.card (Fin n) - (alignedBasePrivateSites child.val).card
  have hOld : 0 ≤ old ∧ old ≤ 4 := by
    dsimp only [old]
    cases hp : parent.val coord with
    | none => decide
    | some w =>
      rcases w with ⟨a,b⟩
      cases a <;> cases b <;> decide
  have hCode : selectorHighAnchorLetterCode (some (highZetaLabel label)) = new := by
    revert label
    decide
  have hRawEdit (i : Fin n) : edited (src+i.val) = selectorHighAnchorLetterCode (child.val i) := by
    by_cases hi : i = coord
    · subst i
      simpa [edited,cell,child] using hCode.symm
    · have hNe : src+i.val ≠ cell := by
        unfold cell
        exact fun h => hi (Fin.ext (Nat.add_left_cancel h))
      simpa only [edited,Function.update_of_ne hNe,child,Function.update_of_ne hi] using hRaw i
  have hm : m ≤ n := by simp [m]
  have hp : ((4^m : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hm)).trans hLabelCap
  have hSep' : Apart mask n digits (m+1) := by unfold Apart at *; omega
  have hDigitsSrc' : Apart digits (m+1) src n := by unfold Apart at *; omega
  have hCell : cell < lim.space := by have := coord.isLt; omega
  have hCellZ : ((src : ℤ)+coord.val).toNat = cell := by dsimp [cell]; omega
  have hNewWord : new ≤ lim.word := by have := label.isLt; dsimp [new]; omega
  have hRead : μ cell = old := hRaw coord
  have hKeyRun := selectorHighZetaCompactKey_meets (d := d+1) sites cap child hKey hCompact
    hPair hPack hDepth hSrc hMask hDst hSpace hSmall hMaskCap hRawEdit hp (by omega)
    hSep' hMaskSrc hDigitsSrc'
  have hKey0 : dst ≠ cell := by unfold Apart at hDstSrc; have := coord.isLt; omega
  have hKey1 : dst+1 ≠ cell := by unfold Apart at hDstSrc; have := coord.isLt; omega
  apply Meets.of_body he
  unfold selectorHighZetaChildKeyBody
  light_set old using hRead,hCellZ,cell
  light_store cell new using cell,new
  light_call hKeyRun using edited with ret out hResult
  obtain ⟨rfl,hK0,hK1,hFrame⟩ := hResult
  refine Ends.storeTo cell old ?_ (by light_side [cell,Nat.cast_add]) (by light_time)
  dsimp only
  refine ⟨rfl,by rw [Function.update_of_ne hKey0,hK0],by rw [Function.update_of_ne hKey1,hK1],?_,?_⟩
  · intro i
    by_cases hi : i = coord
    · subst i
      exact (Function.update_self ..).trans hRead.symm
    · have hi' : i.val ≠ coord.val := Fin.val_ne_of_ne hi
      have hn : src+i.val ≠ cell := by dsimp [cell]; omega
      have hiLt := i.isLt
      rw [Function.update_of_ne hn,hFrame _ (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
      exact Function.update_of_ne hn new μ
  · intro x hm' hd hv
    by_cases hi : x = cell
    · subst x
      exact (Function.update_self ..).trans hRead.symm
    · rw [Function.update_of_ne hi,hFrame _ hm' (by unfold Outside at *; omega) hv]
      exact Function.update_of_ne hi new μ

end APSPResearch

end

/-! ### merged from `SelectorHighZetaChildKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,keys,coord]`. Emit
the four child keys in increasing label order, reusing one parent. -/
def selectorHighZetaChildKeysBody (pChild : ℕ) : Stmt :=
  .for 6 (k 4)
    (.call pChild [v 0,v 1,v 2,v 3,v 4 +' k 2 *' v 6,v 5,v 6] 7) ;;
  .set 0 (k 0)

theorem selectorHighZetaChildKeys_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChild pKey pCompact pPair pPack src mask digits keys : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+3 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word) (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hKeysSrc : Apart keys 8 src n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i)) :
    let key := fun label : Fin 4 => alignedCappedBaseOffsetKey sites cap
      ⟨Function.update parent.val coord (some (highZetaLabel label)),
        alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩
    Meets lim P entry d [n,src,mask,digits,keys,coord.val] μ (660*n+1100)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 4, out (keys+2*j.val) = ((key j).1.val : ℤ) ∧
          out (keys+2*j.val+1) = ((key j).2.val : ℤ)) ∧
        (∀ i : Fin n, out (src+i.val) = μ (src+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → out x = μ x) := by
  intro key
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin 4, j.val < k → mem (keys+2*j.val) = ((key j).1.val : ℤ) ∧
      mem (keys+2*j.val+1) = ((key j).2.val : ℤ)) ∧
    (∀ i : Fin n, mem (src+i.val) = μ (src+i.val)) ∧
    ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → mem x = μ x
  have hCoord := coord.isLt
  have hFour : (4 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaChildKeysBody
  refine Ends.next (660*n+1090)
    (Ends.forScratch [7] Inv 4 (165*n+260)
      ⟨by intro j hj; omega,fun _ => rfl,fun _ _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hFour ?_) ?_
  · intro k loc mem hk h
    let label : Fin 4 := ⟨k,hk⟩
    have hSrc' : Apart (keys+2*k) 2 src n := by unfold Apart at *; omega
    have hRun := selectorHighZetaChildKey_meets (d := d+1) sites cap parent coord label
      hChild hKey hCompact hPair hPack hDepth hSrc hMask (by omega) hSpace hFour hMaskCap hLabelCap
      hDigits hSep hMaskSrc hDigitsSrc hSrc' (fun i => (h.2.1 i).trans (hRaw i))
    refine Ends.callTo hRun ?_ (by light_side [label,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro ret out ⟨hRet,hCode,hPos,hKeepSrc,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,fun i => (hKeepSrc i).trans (h.2.1 i),?_⟩
    · intro j hj
      have hJ := j.isLt
      by_cases hEq : j = label
      · subst j
        exact ⟨hCode,hPos⟩
      · have hNe := Fin.val_ne_of_ne hEq
        change j.val ≠ k at hNe
        have hLt : j.val < k := by omega
        exact ⟨(hKeep _ (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside; omega)).trans (h.1 j hLt).1,
          (hKeep _ (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside; omega)).trans (h.1 j hLt).2⟩
    · intro x hm hd hK
      exact (hKeep x hm hd (by unfold Outside at *; omega)).trans (h.2.2 x hm hd hK)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorHighZetaLinksFromDigits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,keyScratch,coord,
zetaSource,parentRank,offsets,zero,links]`. Generate native keys and then
emit the five pointers for the current capped pass. -/
def selectorHighZetaLinksFromDigitsBody (pChildren pLinks : ℕ) : Stmt :=
  .call pChildren [v 0,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .ite (M (v 1 +' v 5) =' k 0) (.set 11 (k 1)) (.set 11 (k 0)) ;;
  .call pLinks [v 6,v 7,v 8,v 4,v 11,v 9,v 10] 0

open Classical in
theorem selectorHighZetaLinksFromDigits_meets {G : Type} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChildren pChild pKey pCompact pPair pPack pLinks pRank decoded mask digits keys
      src offsets zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+4 < lim.depth) (hDecoded : decoded+n ≤ lim.space)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+2^Fintype.card (Fin n) ≤ lim.space)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    (∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (bases row i)) →
    Meets lim P entry d [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,zeroCell,dst] μ
      (660*n+1500)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = μ (decoded+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro ranking bases fallback lookup hRaw
  let args : List ℤ := [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,zeroCell,dst]
  let digit := selectorHighAnchorLetterCode (bases row coord)
  let active : Bool := decide (bases row coord = none)
  have hCoord := coord.isLt
  have hRankBound := row.isLt
  have hDstOffset : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hOff)).trans hSpace
  have hDigit : 0 ≤ digit ∧ digit ≤ 4 := by
    dsimp only [digit]
    cases h : bases row coord with
    | none => decide
    | some p =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
  have hCell : ((decoded : ℤ)+coord.val).toNat = decoded+coord.val := by omega
  have hRun := selectorHighZetaChildKeys_meets (d := d+1) sites cap (ranking.symm row) coord
    hChildren hChild hKey hCompact hPair hPack hDepth hDecoded hMask hKeys hSpace hSmall
    hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hRaw
  apply Meets.of_body he
  unfold selectorHighZetaLinksFromDigitsBody
  change Ends lim P d _ ⟨frame args,μ⟩ _ _
  light_call hRun using args with ret mem hPost
  obtain ⟨rfl,hPairs,hKeepRaw,hKeep⟩ := hPost
  have hCurrent : mem (decoded+coord.val) = digit := (hKeepRaw coord).trans (hRaw coord)
  have hCurrentOff (code : Fin (2^Fintype.card (Fin n))) :
      mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
    have hi := code.isLt
    exact (hKeep _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
      (by unfold Outside Apart at *; omega)).trans (hOffsets code)
  have hRunLinks := selectorHighCappedZetaLinks_meets (d := d+1) sites cap coord row
    hLinks hRank (by omega) hDst hZero hSpace hSmall hKeys hDstKeys hOff hDstOff hSrc hCurrentOff
    (fun _ j => ⟨(hPairs j).1,by simpa only [Nat.add_assoc] using (hPairs j).2⟩)
  let mid := setLocal args 0 0
  let bit : ℤ := if active then 1 else 0
  let post (σ : State) := σ = ⟨frame (setLocal mid 11 bit),mem⟩
  refine Ends.next 20 ((show Ends _ _ _ (.ite (M (v 1 +' v 5) =' k 0)
    (.set 11 (k 1)) (.set 11 (k 0))) _ 20 post from ?_).mono le_rfl ?_) (by light_time)
  · refine Ends.iteLast ?_ ?_ (by light_side [args,hCell,hCurrent]) (by light_time)
    · intro hh
      have hZeroDigit : digit = 0 := by simpa [Cond.Holds,Expr.val,Op.eval,args,frame,setLocal,hCell,hCurrent] using hh
      have hNone := (selectorHighAnchorLetterCode_eq_zero _).mp hZeroDigit
      exact Ends.setTo 1 (by simp [post,mid,bit,active,hNone]) (by light_side) (by light_time)
    · intro hh
      have hNonzero : digit ≠ 0 := by simpa [Cond.Holds,Expr.val,Op.eval,args,frame,setLocal,hCell,hCurrent] using hh
      have hSome : bases row coord ≠ none := fun h => hNonzero ((selectorHighAnchorLetterCode_eq_zero _).mpr h)
      exact Ends.setTo 0 (by simp [post,mid,bit,active,hSome]) (by light_side) (by light_time)
  · rintro _ rfl
    have hBit : 0 ≤ bit ∧ bit ≤ 1 := by dsimp only [bit]; split <;> omega
    refine Ends.callTo hRunLinks ?_ (by light_side [mid,args,bit,active,bases,ranking]) (by omega) (by light_time)
    rintro ret out ⟨hRet,hOut,hPres⟩
    exact ⟨hRet,hOut,fun i => (hPres _ (by
      have := i.isLt
      unfold Outside Apart at *
      omega)).trans (hKeepRaw i),fun x hm hd hk ho => (hPres x ho).trans (hKeep x hm hd hk)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighZetaPackedLinks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,baseFive,places,free,powers,bits,decoded,maskScratch,
labelScratch,keyScratch,coord,zetaSource,parentRank,offsets,zero,links]`. -/
def selectorHighZetaPackedLinksBody (pDecode pLinks : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 2,k 5,v 3,v 4,v 5,v 6] 16 ;;
  .call pLinks [v 0,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

def selectorHighZetaPackedLinksTime (n V bits : ℕ) :=
  selectorHighOwnerCatalogDecodeTime n (selectorHighOwnerCatalogDigitBudget V bits)+660*n+1540

/-- Decode the actual base-five packed word and give the link routine
the authenticated digit lanes and its original protected data. -/
theorem selectorHighZetaPackedLinks_meets {n : ℕ} {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot pLinks places fr powers bits decoded mask digits keys
      coord src row offsets zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (word : Fin n → Option (Bool × Bool)) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighZetaPackedLinksBody pDecode pLinks))
    (hd : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hPlaces : ∀ i < n, Emod.Pre lim (5^i) V fr)
    (hRadix : Emod.Pre lim 5 V fr)
    (hRank : (selectorHighOwnerWordEquiv n word).val ≤ V)
    (hBits : (selectorHighOwnerWordEquiv n word).val < 2^bits)
    (hPlaceWord : ∀ i < n, ((5^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (5 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hSepPowers : Apart decoded n powers bits) (hSepPlaces : Apart decoded n places n)
    (hData : ∀ i < n, μ (places+i) = ((5^i : ℕ) : ℤ))
    (hLinkWord : ∀ x ∈ ([mask,digits,keys,coord,src,row,offsets,zeroCell,dst] : List ℕ),
      (x : ℤ) ≤ lim.word)
    (hLink : ∀ mem,
      (∀ i : Fin n, mem (decoded+i.val) = selectorHighAnchorLetterCode (word i)) →
      (∀ x < fr, Outside decoded n x → mem x = μ x) →
      Meets lim P pLinks (d+1) [n,decoded,mask,digits,keys,coord,src,row,offsets,zeroCell,dst]
        mem (660*n+1500) post) :
    Meets lim P entry d
      [n,(selectorHighOwnerWordEquiv n word).val,places,fr,powers,bits,decoded,mask,digits,keys,
        coord,src,row,offsets,zeroCell,dst] μ (selectorHighZetaPackedLinksTime n V bits) post := by
  have hDecode := selectorHighOwnerCatalogDecode_meets (d := d+1) hd hDigit hDiv hm hq hDepth
    hPlaces hRadix hRank hBits hPlaceWord hRadixWord hPow hRegion hPlacesFit hDecoded hSepPowers hSepPlaces hData
  have hSpace := hRadix.space
  have hFree := hRadix.free
  have hWord := hRadix.word
  have hM := hLinkWord mask (by simp)
  have hD := hLinkWord digits (by simp)
  have hK := hLinkWord keys (by simp)
  have hC := hLinkWord coord (by simp)
  have hS := hLinkWord src (by simp)
  have hR := hLinkWord row (by simp)
  have hO := hLinkWord offsets (by simp)
  have hZ := hLinkWord zeroCell (by simp)
  have hDst := hLinkWord dst (by simp)
  apply Meets.of_body he
  unfold selectorHighZetaPackedLinksBody selectorHighZetaPackedLinksTime
  light_call hDecode with ret mem hDecoded
  have hRaw (i : Fin n) : mem (decoded+i.val) = selectorHighAnchorLetterCode (word i) :=
    (hDecoded.1 i.val i.isLt).trans (selectorHighOwnerCatalogDecode_letter n word i)
  exact Ends.callTo (hLink mem hRaw hDecoded.2) (by simp) (by light_side) (by omega) (by light_time)

open Classical in
/-- One fully linked row from the canonical decoded-parent rank as a
base-five word. The link addresses are in capped-table order. -/
theorem selectorHighCappedPackedLinks_meets {G : Type} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot pLinkRow pChildren pChild pKey pCompact pPair pPack
      pLinks pRank places fr powers bits decoded mask digits keys src offsets zeroCell dst V : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaPackedLinksBody pDecode pLinkRow))
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hd : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth)
    (hPlaces : ∀ i < n, Emod.Pre lim (5^i) V fr)
    (hRadix : Emod.Pre lim 5 V fr)
    (hPlaceWord : ∀ i < n, ((5^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (5 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hSepPowers : Apart decoded n powers bits) (hSepPlaces : Apart decoded n places n)
    (hData : ∀ i < n, μ (places+i) = ((5^i : ℕ) : ℤ))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOffsetsFit : offsets+2^Fintype.card (Fin n) ≤ fr)
    (hDecodedOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let packed := (selectorHighOwnerWordEquiv n (bases row)).val
    packed ≤ V → packed < 2^bits →
    Meets lim P entry d [n,packed,places,fr,powers,bits,decoded,mask,digits,keys,coord.val,src,
      row.val,offsets,zeroCell,dst] μ (selectorHighZetaPackedLinksTime n V bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        ∀ x < fr, Outside decoded n x → Outside mask n x → Outside digits (n+1) x →
          Outside keys 8 x → Outside dst 5 x → out x = μ x) := by
  intro ranking bases fallback lookup packed hRankWord hBitsWord
  have hSpace := hRadix.space
  have hFree := hRadix.free
  have hOff : offsets+2^Fintype.card (Fin n) ≤ lim.space := by omega
  have hOffBase := (Nat.le_add_right ..).trans hOff
  have hCoord := coord.isLt
  have hRow := row.isLt
  refine selectorHighZetaPackedLinks_meets (bases row) _ he hd hDigit hDiv hm hq (by omega)
    hPlaces hRadix hRankWord hBitsWord hPlaceWord hRadixWord hPow hRegion hPlacesFit
    hDecoded hSepPowers hSepPlaces hData ?_ ?_
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro mem hRaw hKeep
    have hCurrentOff (code : Fin (2^Fintype.card (Fin n))) :
        mem (offsets+code.val) =
          ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      have hi := code.isLt
      exact (hKeep _ (by omega) (by unfold Outside Apart at *; omega)).trans (hOffsets code)
    refine (selectorHighZetaLinksFromDigits_meets sites cap coord row hLinkRow hChildren hChild
      hKey hCompact hPair hPack hLinks hRank hDepth (by omega) hMask hDigits hKeys hDst hZero hSpace
      hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys
      hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hSrc hCurrentOff hRaw).mono le_rfl ?_
    rintro ret out ⟨hRet,hLinksOut,hRawOut,hOutside⟩
    exact ⟨hRet,hLinksOut,fun x hx hDec hm' hd' hk hDest =>
      (hOutside x hm' hd' hk hDest).trans (hKeep x hx hDec)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighZetaBlockLocate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[rank,levels,blocks,offsets,powers,dst]`. Upper-bound search
skips empty mask blocks sharing the same offset. Store the mask code
and return the rank inside the selected block. -/
def selectorHighZetaBlockLocateBody (pLookup : ℕ) : Stmt :=
  .call pLookup [v 1,v 2 +' k 1,v 3,v 0 +' k 1,v 4] 6 ;;
  .set 6 (v 6 -' k 1) ;;
  .set 7 (M (v 3 +' v 6)) ;;
  .store (v 5) (v 6) ;;
  .set 0 (v 0 -' v 7)

theorem selectorHighZetaBlockLocate_meets {lim : Limits} {P : Program}
    {d entry pLookup pStep levels blocks offsets powers dst : ℕ} {μ : ℕ → ℤ}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j, size j))
    (he : P[entry]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+1 < lim.depth) (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space) (hDst : dst < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j, size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ)) :
    let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
    Meets lim P entry d [rank.val,levels,blocks,offsets,powers,dst] μ (70*levels+85)
      (fun ret out => ret = (key.2.val : ℤ) ∧ out dst = (key.1.val : ℤ) ∧
        ∀ x ≠ dst, out x = μ x) := by
  intro key
  let table := alignedBlockOffsets size
  let code := key.1
  let start := table.get code.castSucc
  have hInterval : start ≤ rank.val ∧ rank.val < table.get code.succ := by
    unfold start code key alignedBlockDecode
    dsimp only
    exact (alignedFindBlock ..).property
  have hLocal : key.2.val = rank.val-start := rfl
  have hMono : Monotone table.get := Fin.monotone_iff_le_succ.mpr (by
    intro i
    change (alignedBlockOffsets size).get i.castSucc ≤ (alignedBlockOffsets size).get i.succ
    rw [alignedBlockOffsets_succ]
    omega)
  have hCode := code.isLt
  have hRank := rank.isLt
  have hTarget : |(rank.val : ℤ)+1| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    omega
  have hSearch (j : ℕ) (hj : j < blocks+1) :
      |μ (offsets+j)| ≤ lim.word ∧
        (μ (offsets+j) < (rank.val : ℤ)+1 ↔ j < code.val+1) := by
    let i : Fin (blocks+1) := ⟨j,hj⟩
    have hGet := hCells i
    change μ (offsets+j) = (table.get i : ℤ) at hGet
    rw [hGet]
    constructor
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr (alignedBlockOffsets_le_total size i)).trans hSize
    · constructor
      · intro h
        by_contra hn
        have hNext : code.succ ≤ i := by
          change code.val+1 ≤ j
          omega
        have hHi := hMono hNext
        omega
      · intro h
        have hi : i ≤ code.castSucc := by
          change j ≤ code.val
          omega
        have hLo := hMono hi
        change table.get i ≤ start at hLo
        omega
  have hRun := selectorMaskLookup_meets (d := d+1) hl hs (by omega : code.val+1 ≤ blocks+1)
    hBits hLevels hFit hOffsets hPowers hPow hSearch hTarget hSpace hOne (by omega)
  have hCount : ((blocks+1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hCodeWord : (code.val : ℤ) ≤ lim.word := by omega
  have hAddr : ((offsets : ℤ)+code.val).toNat = offsets+code.val := by omega
  have hRead : μ (offsets+code.val) = (start : ℤ) := hCells code.castSucc
  have hStartWord : (start : ℤ) ≤ lim.word := by omega
  have hLocalWord : (key.2.val : ℤ) ≤ lim.word := by omega
  have hDifference : (key.2.val : ℤ) = (rank.val : ℤ)-start := by
    rw [hLocal,Nat.cast_sub hInterval.1]
  apply Meets.of_body he
  unfold selectorHighZetaBlockLocateBody
  light_call hRun with ret mem hReturn
  obtain ⟨rfl,rfl⟩ := hReturn
  light_set (code.val : ℤ) using Nat.cast_add
  light_set (start : ℤ) using hRead,hAddr
  light_store dst (code.val : ℤ)
  exact Ends.setTo (key.2.val : ℤ) ⟨rfl,Function.update_self ..,fun _ hne => Function.update_of_ne hne ..⟩
    (by light_side [hDifference]) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighZetaParentDigits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,maskDigits,labelDigits,decoded]`. Inverse of ordinary
digit compaction. Read a label only at an ordinary site. -/
def selectorHighZetaParentDigitsBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0)
    (.ite (M (v 1 +' v 5) =' k 1)
      (.store (v 3 +' v 5) (k 0))
      (.store (v 3 +' v 5) (M (v 2 +' v 4) +' k 1) ;;
       .set 4 (v 4 +' k 1))) ;;
  .set 0 (k 0)

theorem selectorHighZetaParentDigits_meets {n : ℕ} {lim : Limits} {P : Program}
    {d entry mask labels dst : ℕ} {μ : ℕ → ℤ}
    (word : Fin n → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighZetaParentDigitsBody)
    (hMask : mask+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hApartMask : Apart dst n mask n)
    (hMaskData : ∀ i : Fin n, μ (mask+i.val) = if word i = none then 1 else 0) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word).card
    labels+m ≤ lim.space → Apart dst n labels m →
    (∀ j : Fin m, μ (labels+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) →
    Meets lim P entry d [n,mask,labels,dst] μ (60*n+25)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin n, out (dst+i.val) = selectorHighAnchorLetterCode (word i)) ∧
        SameOutside μ out dst n) := by
  intro m hLabels hApartLabels hLabelsData
  let beforeCount := selectorHighOrdinaryPrefix word
  let raw (i : Fin n) := selectorHighAnchorLetterCode (word i)
  let state (j : ℕ) (mem : ℕ → ℤ) := State.mk (frame [n,mask,labels,dst,beforeCount j,j]) mem
  let Inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i : Fin n, i.val < j → mem (dst+i.val) = raw i) ∧ SameOutside μ mem dst n
  have hCount : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaParentDigitsBody
  light_set (0 : ℤ)
  refine Ends.next (60*n+10) (Ends.for Inv n 48 ?_ ?_ ?_ ?_ hCount ?_) ?_
  · refine ⟨μ,?_,by intro i hi; omega,SameOutside.refl⟩
    simp [state,beforeCount,selectorHighOrdinaryPrefix,update_frame_setLocal,setLocal]
  · rintro k σ hk _ ⟨mem,rfl,hPrev,hKeep⟩
    let i : Fin n := ⟨k,hk⟩
    have hMaskRead : mem (mask+k) = if word i = none then 1 else 0 :=
      (hKeep _ (by unfold Outside Apart at *; omega)).trans (hMaskData i)
    have hMaskAddr : ((mask : ℤ)+k).toNat = mask+k := by omega
    have hCur := selectorHighOrdinaryPrefix_le word k
    have hNext := selectorHighOrdinaryPrefix_le word (k+1)
    have hFrameStep : ∀ y : Fin n, y.val < k+1 →
        Function.update mem (dst+k) (raw i) (dst+y.val) = raw y := by
      intro y hy
      by_cases hEq : y = i
      · subst y
        exact Function.update_self ..
      · have hNe := Fin.val_ne_of_ne hEq
        change y.val ≠ k at hNe
        rw [Function.update_of_ne (by omega),hPrev y (by omega)]
    have hFrameOutside : SameOutside μ (Function.update mem (dst+k) (raw i)) dst n := by
      intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact hKeep z hz
    refine Ends.iteLast ?_ ?_ (by light_side [state,hMaskAddr,hMaskRead]) (by light_time)
    · intro hh
      have hPrivate : word i = none := by
        by_contra hSome
        have h : (0 : ℤ) = 1 := by
          simp [Cond.Holds,Expr.val,Op.eval,state,hMaskAddr,hMaskRead,hSome] at hh
        omega
      have hRaw0 : raw i = 0 := by simp [raw,hPrivate,selectorHighAnchorLetterCode]
      have hPos : beforeCount (k+1) = beforeCount k := by
        simpa [beforeCount,i,hPrivate] using selectorHighOrdinaryPrefix_step word hk
      refine Ends.storeTo (dst+k) 0 ?_ (by light_side [state]) (by light_time)
      refine ⟨rfl,Function.update mem (dst+k) 0,?_,?_,?_⟩
      · simp [state,hPos,update_frame_setLocal,setLocal]
      · simpa only [hRaw0] using hFrameStep
      · simpa only [hRaw0] using hFrameOutside
    · intro hh
      have hOrdinary : word i ≠ none := by
        intro hPrivate
        exact hh (by simp [Cond.Holds,Expr.val,Op.eval,state,hMaskAddr,hMaskRead,hPrivate])
      have hMem : i ∉ alignedBasePrivateSites word := by simp [alignedBasePrivateSites,hOrdinary]
      let j : Fin m := alignedOrdinarySiteRank (alignedBasePrivateSites word) ⟨i,hMem⟩
      have hSite : ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val = i := by
        simp [j]
      have hOrd : beforeCount k = j.val := by
        simpa only [hSite,Fin.lt_def,selectorHighOrdinaryPrefix,beforeCount,i] using
          selectorHighOrdinarySite_prefix word j
      have hPos : (beforeCount (k+1) : ℤ) = (beforeCount k : ℤ)+1 := by
        have hN := selectorHighOrdinaryPrefix_step word hk
        simpa [beforeCount,i,hOrdinary] using congrArg (fun x : ℕ => (x : ℤ)) hN
      have hRawValue : raw i = ((selectorHighOrdinaryDigits word j).val : ℤ)+1 := by
        have h := selectorHighPackedWord_labelDigit word j
        dsimp only at h
        rw [selectorHighOwnerCatalogDecode_letter,hSite] at h
        dsimp [raw]
        omega
      have hRead : mem (labels+beforeCount k) = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
        rw [hOrd,hKeep _ (by unfold Outside Apart at *; have := j.isLt; omega),hLabelsData j]
      have hAddr : ((labels : ℤ)+(beforeCount k : ℤ)).toNat = labels+beforeCount k := by omega
      have hj := j.isLt
      have hVal := (selectorHighOrdinaryDigits word j).isLt
      light_store (dst+k) (raw i) using state,hAddr,hRead,hRawValue
      refine Ends.setTo (beforeCount (k+1) : ℤ) ?_ (by light_side [state,hPos]) (by light_time)
      refine ⟨rfl,Function.update mem (dst+k) (raw i),?_,hFrameStep,hFrameOutside⟩
      simp [state,update_frame_setLocal,setLocal]
  · rintro _ _ ⟨mem,rfl,hPrev,hKeep⟩
    exact Ends.setTo 0 ⟨rfl,fun i => hPrev i i.isLt,hKeep⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorHighZetaDecodeKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,maskCode,labelRank,places₂,places₄,free,powers,bits,
maskDigits,labelDigits,decoded]`. Decode both positional tapes,
then interleave coordinates in the canonical ambient order. -/
def selectorHighZetaDecodeKeyBody (pDecode pMerge : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 3,k 2,v 5,v 6,v 7,v 8] 11 ;;
  .call pDecode [v 0,v 2,v 4,k 4,v 5,v 6,v 7,v 9] 11 ;;
  .call pMerge [v 0,v 8,v 9,v 10] 0

def selectorHighZetaDecodeKeyTime (n V bits : ℕ) : ℕ :=
  2*selectorHighOwnerCatalogDecodeTime n (selectorHighOwnerCatalogDigitBudget V bits)+60*n+75

theorem selectorHighZetaDecodeKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot pMerge p2 p4 fr powers bits mask labels dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hd : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hDepth : d+3 < lim.depth)
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr) (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskFit : mask+n ≤ fr) (hLabelsFit : labels+n ≤ fr) (hDstFit : dst+n ≤ fr)
    (hMaskPowers : Apart mask n powers bits) (hLabelsPowers : Apart labels n powers bits)
    (hMaskPlaces2 : Apart mask n p2 n) (hMaskPlaces4 : Apart mask n p4 n)
    (hLabelsPlaces4 : Apart labels n p4 n) (hLabelsMask : Apart labels n mask n)
    (hDstMask : Apart dst n mask n) (hDstLabels : Apart dst n labels n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ)) :
    let key := alignedCappedBaseOffsetKey sites cap word
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,mask,labels,dst] μ
      (selectorHighZetaDecodeKeyTime n V bits) (fun ret out => ret = 0 ∧
        (∀ i : Fin n, out (dst+i.val) = selectorHighAnchorLetterCode (word.val i)) ∧
        ∀ x < fr, Outside mask n x → Outside labels n x → Outside dst n x → out x = μ x) := by
  intro key hC hL hCB hLB
  have hRadix2Word : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    have h : 0 ≤ (2 : ℤ)^bits := by positivity
    omega
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hWord := hRadix4.word
  have hSmall : (4 : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℤ) ≤ 2^bits)).trans hRadixWord
  have hDecodeMask := selectorHighOwnerCatalogDecode_meets (d := d+1) hd hDigit hDiv hm hq hDepth
    hPlaces2 hRadix2 hC hCB hPlace2Word hRadix2Word hPow hRegion hPlaces2Fit hMaskFit
    hMaskPowers hMaskPlaces2 hData2
  have hLabelN : Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card ≤ n := by simp
  apply Meets.of_body he
  unfold selectorHighZetaDecodeKeyBody selectorHighZetaDecodeKeyTime
  light_call hDecodeMask with ret afterMask hMaskPost
  have hPow' : Seg afterMask powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hMaskPost.2 _ (by omega) (by unfold Outside Apart at *; omega))
  have hData4' (i : ℕ) (hi : i < n) : afterMask (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hMaskPost.2 _ (by omega) (by unfold Outside Apart at *; omega)).trans (hData4 i hi)
  have hDecodeLabels := selectorHighOwnerCatalogDecode_meets (d := d+1) hd hDigit hDiv hm hq hDepth
    hPlaces4 hRadix4 hL hLB hPlace4Word hRadixWord hPow' hRegion hPlaces4Fit hLabelsFit
    hLabelsPowers hLabelsPlaces4 hData4'
  light_call hDecodeLabels with ret mem hLabelPost
  have hRawMask (i : Fin n) : mem (mask+i.val) = if word.val i = none then 1 else 0 := by
    rw [hLabelPost.2 _ (by have := i.isLt; omega) (by have := i.isLt; unfold Outside Apart at *; omega),
      hMaskPost.1 i.val i.isLt]
    change ((((alignedCappedBaseOffsetKey sites cap word).1.val/2^i.val%2 : ℕ) : ℤ)) = _
    rw [selectorHighCappedKey_mask,selectorAlignedMaskCode_digit]
    simp [alignedBasePrivateSites]
  have hRawLabels (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card)) :
      mem (labels+j.val) = ((selectorHighOrdinaryDigits word.val j).val : ℤ) := by
    rw [hLabelPost.1 j.val (j.isLt.trans_le hLabelN)]
    change ((((alignedCappedBaseOffsetKey sites cap word).2.val/4^j.val%4 : ℕ) : ℤ)) = _
    rw [selectorHighCappedKey_labels]
    congr 1
    exact congrArg Fin.val (congrFun (Equiv.symm_apply_apply finFunctionFinEquiv
      (selectorHighOrdinaryDigits word.val)) j)
  have hRun := selectorHighZetaParentDigits_meets (d := d+1) word.val hMerge
    (by omega) (by omega) hSpace hSmall hDstMask hRawMask (by omega)
    (by unfold Apart at *; omega) hRawLabels
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hRaw,hKeep⟩
  exact ⟨hRet,hRaw,fun x hx hM hL hD =>
    (hKeep x hD).trans ((hLabelPost.2 x hx hL).trans (hMaskPost.2 x hx hM))⟩

end APSPResearch

end

/-! ### merged from `SelectorHighZetaRankedLinks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,rank,levels,blocks,offsets,powers,slot,places₂,places₄,
free,bits,maskTape,labelTape,decoded,maskScratch,labelScratch,keyScratch,
coord,zetaSource,zero,links]`. Chase the dense rank and emit its links. -/
def selectorHighZetaRankedLinksBody (pLocate pDecode pLinks : ℕ) : Stmt :=
  .call pLocate [v 1,v 2,v 3,v 4,v 5,v 6] 21 ;;
  .call pDecode [v 0,M (v 6),v 21,v 7,v 8,v 9,v 5,v 10,v 11,v 12,v 13] 21 ;;
  .call pLinks [v 0,v 13,v 14,v 15,v 16,v 17,v 18,v 1,v 4,v 19,v 20] 0

def selectorHighZetaRankedLinksTime (n levels V bits : ℕ) : ℕ :=
  70*levels+selectorHighZetaDecodeKeyTime n V bits+660*n+1670

theorem selectorHighZetaRankedLinks_meets {n : ℕ} {lim : Limits} {P : Program}
    {d entry pLocate pLookup pStep pDecode pLinks levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j, size j))
    (postDecode : (ℕ → ℤ) → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinks))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+2 < lim.depth) (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space) (hSlot : slot < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j, size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ))
    (hAddrWord : ∀ x ∈ ([n,p2,p4,fr,bits,maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst] : List ℕ),
      (x : ℤ) ≤ lim.word)
    (hDecode : let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
      Meets lim P pDecode (d+1) [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,maskTape,labelTape,decoded]
        (Function.update μ slot (key.1.val : ℤ)) (selectorHighZetaDecodeKeyTime n V bits)
        (fun _ out => postDecode out))
    (hLinks : ∀ mem, postDecode mem →
      Meets lim P pLinks (d+1) [n,decoded,mask,digits,keys,coord,src,rank.val,offsets,zeroCell,dst]
        mem (660*n+1520) post) :
    Meets lim P entry d [n,rank.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits) post := by
  let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
  have hLocate := selectorHighZetaBlockLocate_meets (d := d+1) size rank hl hLookup hs hDepth
    hOffsets hPowers hSlot hSpace hOne hBits hFit hLevels hSize hPow hCells
  have hN := hAddrWord n (by simp)
  have h2 := hAddrWord p2 (by simp)
  have h4 := hAddrWord p4 (by simp)
  have hF := hAddrWord fr (by simp)
  have hB := hAddrWord bits (by simp)
  have hMT := hAddrWord maskTape (by simp)
  have hLT := hAddrWord labelTape (by simp)
  have hDC := hAddrWord decoded (by simp)
  have hM := hAddrWord mask (by simp)
  have hD := hAddrWord digits (by simp)
  have hK := hAddrWord keys (by simp)
  have hC := hAddrWord coord (by simp)
  have hS := hAddrWord src (by simp)
  have hZ := hAddrWord zeroCell (by simp)
  have hDst := hAddrWord dst (by simp)
  have hRank := rank.isLt
  have hCode := key.1.isLt
  have hPos := key.2.isLt
  have hPosTotal : size key.1 ≤ ∑ i, size i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  apply Meets.of_body he
  unfold selectorHighZetaRankedLinksBody selectorHighZetaRankedLinksTime
  light_call hLocate with ret mem hRun
  obtain ⟨rfl,hWritten,hFrame⟩ := hRun
  have hMem : mem = Function.update μ slot (key.1.val : ℤ) := by
    funext x
    by_cases hx : x = slot
    · subst x
      rw [Function.update_self]
      exact hWritten
    · rw [Function.update_of_ne hx,hFrame x hx]
  have hDecode' : Meets lim P pDecode (d+1) [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,maskTape,labelTape,decoded]
        mem (selectorHighZetaDecodeKeyTime n V bits) (fun _ out => postDecode out) := hMem ▸ hDecode
  light_call hDecode' using hWritten,key with ret out hOut
  exact Ends.callTo (hLinks out hOut) (by simp) (by light_side) (by omega) (by light_time)

/-- The lower-bound decoder returns precisely the two-part key of the
canonical parent for a dense capped table index. -/
theorem selectorHighZetaRankedParentKey {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (rank : Fin (∑ j, alignedMaskBlockSize sites cap j)) :
    let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
    let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
    alignedCappedBaseOffsetKey sites cap (ranking.symm rank) = alignedBlockDecode offsets rfl rank := by
  intro offsets ranking
  change (alignedCappedBaseOffsetKey sites cap) ((alignedCappedBaseOffsetKey sites cap).symm
    (alignedBlockDecode offsets rfl rank)) = _
  exact Equiv.apply_symm_apply _ _

private theorem boundedAdd_ne_of_outside {base count offset x : ℕ}
    (hx : Outside base count x) (hi : offset < count) : base+offset ≠ x := by
  unfold Outside at hx
  omega

set_option maxHeartbeats 450000 in
open Classical in
/-- Native dense rank through key decoding and pointer production. No
decoded word or eight-word child key record is required on entry. -/
theorem selectorHighCappedRankedLinks_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+5 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let S : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,row.val,levels,S,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        ∀ x < fr, x ≠ slot → Outside maskTape n x → Outside labelTape n x → Outside decoded n x →
          Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro S ranking bases fallback lookup key hC hL hCB hLB
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  change offsets+(S+1) ≤ fr at hOff
  have hOffBase : offsets+S ≤ fr := by omega
  have hRank := row.isLt
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let updated := Function.update μ slot (key.1.val : ℤ)
  let ready (mem : ℕ → ℤ) : Prop :=
    (∀ i : Fin n, mem (decoded+i.val) = selectorHighAnchorLetterCode (bases row i)) ∧
    ∀ x < fr, Outside maskTape n x → Outside labelTape n x → Outside decoded n x → mem x = updated x
  refine selectorHighZetaRankedLinks_meets (alignedMaskBlockSize sites cap) row ready _ he hl hLookup hs
    (by omega) (by omega) hPowers hSlot hSpace (by omega) hBinary hFit hLevels (by omega)
    hPowSearch hOffsets ?_ ?_ ?_
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · dsimp only
    rw [← hKeyEq]
    have hPow' : Seg updated powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      have hNe : powers+i ≠ slot := boundedAdd_ne_of_outside hSlotPow hi
      exact Function.update_of_ne hNe (key.1.val : ℤ) μ)
    have hData2' (i : ℕ) (hi : i < n) : updated (p2+i) = ((2^i : ℕ) : ℤ) := by
      have hNe : p2+i ≠ slot := boundedAdd_ne_of_outside hSlotP2 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : updated (p4+i) = ((4^i : ℕ) : ℤ) := by
      have hNe : p4+i ≠ slot := boundedAdd_ne_of_outside hSlotP4 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData4 i hi)
    exact (selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd hDecode hDigit
      hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
      hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded
      hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask
      hDecodedLabels hData2' hData4' hC hL hCB hLB).mono le_rfl (fun _ _ h => h.2)
  · rintro mem ⟨hRaw,hKeep⟩
    have hOff' (code : Fin S) : mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      have hj := code.isLt
      rw [hKeep _ (by omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)]
      have hNe : offsets+code.val ≠ slot := boundedAdd_ne_of_outside hSlotOff hj
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hOffsets code.castSucc)
    refine (selectorHighZetaLinksFromDigits_meets sites cap coord row hLinkRow hChildren hChild
      hKey hCompact hPair hPack hLinks hRankLookup (by omega) (by omega) hMask hDigits hKeys
      hDst hZero hSpace hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hDstKeys hDstRaw (by omega) hDstOff hMaskOff hDigitsOff hKeysOff hSrc hOff'
      hRaw).mono (by omega) ?_
    rintro ret out ⟨hRet,hLinks',hRestore,hFrame⟩
    refine ⟨hRet,hLinks',fun x hx hs' hMT hLT hDec hM hL hK hDst' => ?_⟩
    rw [hFrame x hM hL hK hDst',hKeep x hx hMT hLT hDec]
    exact Function.update_of_ne hs' (key.1.val : ℤ) μ

end APSPResearch

end

/-! ### merged from `SelectorHighZetaRankedSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Call the ranked row worker in native ordinal order. Its second
argument is the current rank and its last argument is the row output.
ABI equals the ranked worker's ABI with row count in place of rank. -/
def selectorHighZetaRankedSweepBody (pRow : ℕ) : Stmt :=
  .for 21 (v 1) (.call pRow
    [v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20 +' k 5 *' v 21] 22) ;;
  .set 0 (k 0)

def selectorHighZetaRankedSweepArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src zeroCell dst : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
    maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst]

def selectorHighZetaRankedSweepTime (n count levels V bits : ℕ) :=
  count*(selectorHighZetaRankedLinksTime n levels V bits+52)+20

theorem selectorHighZetaRankedSweep_meets
    {lim : Limits} {P : Program}
    {d entry pRow n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (link : ℕ → Fin 5 → ℕ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighZetaRankedSweepBody pRow))
    (hDepth : d < lim.depth) (hDst : dst+5*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hArg : ∀ x ∈ selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src zeroCell dst, x ≤ lim.word)
    (hApart : ∀ x, scratch x → Outside dst (5*count) x)
    (hJob : ∀ k < count, ∀ mem,
      (∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighZetaRankedSweepArgs n k levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord src zeroCell (dst+5*k))
        mem (selectorHighZetaRankedLinksTime n levels V bits) (fun _ out =>
          (∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
          ∀ x, Outside (dst+5*k) 5 x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src zeroCell dst) μ
      (selectorHighZetaRankedSweepTime n count levels V bits) (fun ret out =>
        ret = 0 ∧ (∀ k < count, ∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
        ∀ x, Outside dst (5*count) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighZetaRankedLinksTime n levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < k, ∀ j : Fin 5, mem (dst+5*i+j.val) = (link i j : ℤ)) ∧
    ∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x
  have hCount : (count : ℤ) ≤ lim.word := by omega
  simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have := hArg n (by simp)
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg decoded (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  have := hArg coord (by simp)
  have := hArg src (by simp)
  have := hArg zeroCell (by simp)
  apply Meets.of_body he
  unfold selectorHighZetaRankedSweepBody selectorHighZetaRankedSweepArgs selectorHighZetaRankedSweepTime
  refine Ends.next (count*(tick+52)+10)
    (Ends.forScratch [22] Inv count (tick+42) ⟨by intro i hi; omega,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro k loc mem hk hPrev
    have hRun := hJob k hk mem hPrev.2
    refine Ends.callTo hRun ?_ (by light_side [selectorHighZetaRankedSweepArgs,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro ret out ⟨hOut,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,fun x hx hS => (hKeep x (by unfold Outside at *; omega) hS).trans (hPrev.2 x hx hS)⟩
    intro i hi j
    have hj := j.isLt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
    · exact hOut j
    · have hS : ¬ scratch (dst+5*i+j.val) := by
        intro hS
        have h := hApart _ hS
        unfold Outside at h
        omega
      exact (hKeep _ (by unfold Outside; omega) hS).trans (hPrev.1 i hi' j)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+(tick+42)+7 ≤ tick+52 by omega)
    omega
  · light_time [tick]

end APSPResearch

end

/-! ### merged from `SelectorHighCappedRankedSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem subApart {a width offset width' b w w' : ℕ}
    (h : Apart a width b w) (ha : offset+width' ≤ width) (hb : w' ≤ w) :
    Apart (a+offset) width' b w' := by
  unfold Apart at *
  omega

private theorem offsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 800000 in
open Classical in
/-- Every row is generated from its native dense ordinal. All passes can
reuse the same mask offsets, decoder tables and scratch. -/
theorem selectorHighCappedRankedLinkSweep_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin count => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside dst (5*count) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Outside dst (5*count) slot →
    Apart dst (5*count) powers bits → Apart dst (5*count) p2 n → Apart dst (5*count) p4 n →
    Apart dst (5*count) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart dst (5*count) powers levels →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src zeroCell dst) μ
      (selectorHighZetaRankedSweepTime n count levels V bits) (fun ret out =>
        ret = 0 ∧
        (∀ i : Fin count, ∀ j : Fin 5, out (dst+5*i.val+j.val) =
          (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ)) ∧
        ∀ x, Outside dst (5*count) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking bases fallback lookup scratch hScratch hScratchOff hSlot' hDstPow hDstP2 hDstP4
    hDstOffsets hScratchPow hScratchSearch hSearchFit hDstSearch hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change dst+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hCounts : (count : ℤ) ≤ lim.word := by omega
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let link (k : ℕ) (j : Fin 5) :=
    if hk : k < count then highZetaRankAddress bases lookup coord src zeroCell ⟨k,hk⟩ j else zeroCell
  refine (selectorHighZetaRankedSweep_meets link scratch he (by omega) (by omega) hSpace
    (by omega) ?_ hScratch ?_).mono le_rfl ?_
  · intro x hx
    change x ∈ ([n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] : List ℤ) at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
  · intro k hk mem hKeep
    let row : Fin count := ⟨k,hk⟩
    have hMul : 5*k+5 ≤ 5*count := by omega
    have hDstK : (dst+5*k)+5 ≤ lim.space := by omega
    have hKD : Apart (dst+5*k) 5 keys 8 := subApart hDstKeys hMul le_rfl
    have hRD : Apart (dst+5*k) 5 decoded n := subApart hDstRaw hMul le_rfl
    have hOD : Apart (dst+5*k) 5 offsets blocks := subApart hDstOff hMul le_rfl
    have hKeepPow (a len off : ℕ) (hFit : a+len ≤ fr) (hApart : Apart dst (5*count) a len)
        (hi : off < len) (hProtect : ¬ scratch (a+off)) : mem (a+off) = μ (a+off) :=
      hKeep _ (offsetOutside hApart hi) hProtect
    have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) := by
      have ht : powers+i < fr := by omega
      refine (hKeep _ (offsetOutside hDstSearch hi)
        (hScratchSearch _ ht (by unfold Outside; omega))).trans (hPowSearch i hi)
    have hCurrentOff (i : Fin (blocks+1)) :
        mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
      have hi := i.isLt
      have hNo : ¬ scratch (offsets+i.val) := by
        intro hh
        rcases hScratchOff _ hh with hOut | hF
        · unfold Outside at hOut
          omega
        · omega
      exact (hKeepPow offsets (blocks+1) i.val hOff hDstOffsets hi hNo).trans (hOffsets i)
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      exact hKeepPow powers bits i hRegion hDstPow hi
        (hScratchPow _ (by omega) (Or.inl (by unfold Outside; omega))))
    have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
      (hKeepPow p2 n i hPlaces2Fit hDstP2 hi
        (hScratchPow _ (by omega) (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
      (hKeepPow p4 n i hPlaces4Fit hDstP4 hi
        (hScratchPow _ (by omega) (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
    obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit row
    have hRun := selectorHighCappedRankedLinks_meets sites cap coord row hRow hl hLookup hs
      hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
      hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2
      hRadix4 hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits
      hKeys hDstK hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hKD hRD hOff hOD hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff hSrc hCurrentOff hC hL hCB hLB
    refine hRun.mono le_rfl ?_
    rintro ret out ⟨hRet,hLinks',hFrame⟩
    refine ⟨fun j => by simpa only [link,row,dif_pos hk,Nat.add_assoc] using hLinks' j,?_⟩
    intro x hOut hS
    have hx : x < fr := not_le.mp (fun h => hS (Or.inl h))
    have hsl : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
    have hmt : Outside maskTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inl h))))
    have hlt : Outside labelTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hdec : Outside decoded n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hm' : Outside mask n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hd' : Outside digits (n+1) x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    have hk' : Outside keys 8 x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    exact hFrame x hx hsl hmt hlt hdec hm' hd' hk' hOut
  · rintro ret out ⟨hRet,hLinks',hKeep⟩
    exact ⟨hRet,fun i j => by simpa only [link,dif_pos i.isLt] using hLinks' i.val i.isLt j,hKeep⟩

end APSPResearch

end

/-! ### merged from `SelectorHighZetaLinkSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Walk coordinates in reverse ambient order. ABI is the ranked sweep's
arguments with one coordinate omitted and the source/link origins retained. -/
def selectorHighZetaLinkScheduleBody (pSweep : ℕ) : Stmt :=
  .for 20 (v 0) (.call pSweep
    [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
      v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)] 21) ;;
  .set 0 (k 0)

def selectorHighZetaLinkScheduleArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena zeroCell links : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
    maskTape,labelTape,decoded,mask,digits,keys,arena,zeroCell,links]

def selectorHighZetaLinkScheduleTime (n count levels V bits : ℕ) : ℕ :=
  n*(selectorHighZetaRankedSweepTime n count levels V bits+65)+20

theorem selectorHighZetaLinkSchedule_meets
    {lim : Limits} {P : Program}
    {d entry pSweep n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ}
    (link : ℕ → ℕ → Fin 5 → ℕ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hDepth : d < lim.depth) (hLinks : links+5*count*n ≤ lim.space)
    (hArena : arena+count*n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : ((5*count : ℕ) : ℤ) ≤ lim.word)
    (hFive : (5 : ℤ) ≤ lim.word)
    (hArg : ∀ x ∈ selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links, x ≤ lim.word)
    (hApart : ∀ x, scratch x → Outside links (5*count*n) x)
    (hJob : ∀ k < n, ∀ mem,
      (∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x) →
      Meets lim P pSweep (d+1)
        (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys (n-1-k) (arena+count*k) zeroCell (links+5*count*k))
        mem (selectorHighZetaRankedSweepTime n count levels V bits) (fun _ out =>
          (∀ i < count, ∀ j : Fin 5, out (links+5*count*k+5*i+j.val) = (link k i j : ℤ)) ∧
          ∀ x, Outside (links+5*count*k) (5*count) x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links) μ
      (selectorHighZetaLinkScheduleTime n count levels V bits) (fun ret out =>
        ret = 0 ∧ (∀ k < n, ∀ i < count, ∀ j : Fin 5, out (links+5*count*k+5*i+j.val) = (link k i j : ℤ)) ∧
        ∀ x, Outside links (5*count*n) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighZetaRankedSweepTime n count levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ l < k, ∀ i < count, ∀ j : Fin 5, mem (links+5*count*l+5*i+j.val) = (link l i j : ℤ)) ∧
    ∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x
  have hN := hArg n (by simp [selectorHighZetaLinkScheduleArgs])
  have hCount := hArg count (by simp [selectorHighZetaLinkScheduleArgs])
  have hLevels := hArg levels (by simp [selectorHighZetaLinkScheduleArgs])
  have hBlocks := hArg blocks (by simp [selectorHighZetaLinkScheduleArgs])
  have hOff := hArg offsets (by simp [selectorHighZetaLinkScheduleArgs])
  have hPow := hArg powers (by simp [selectorHighZetaLinkScheduleArgs])
  have hSlot := hArg slot (by simp [selectorHighZetaLinkScheduleArgs])
  have hP2 := hArg p2 (by simp [selectorHighZetaLinkScheduleArgs])
  have hP4 := hArg p4 (by simp [selectorHighZetaLinkScheduleArgs])
  have hFr := hArg fr (by simp [selectorHighZetaLinkScheduleArgs])
  have hBits := hArg bits (by simp [selectorHighZetaLinkScheduleArgs])
  have hMT := hArg maskTape (by simp [selectorHighZetaLinkScheduleArgs])
  have hLT := hArg labelTape (by simp [selectorHighZetaLinkScheduleArgs])
  have hDec := hArg decoded (by simp [selectorHighZetaLinkScheduleArgs])
  have hMask := hArg mask (by simp [selectorHighZetaLinkScheduleArgs])
  have hDigits := hArg digits (by simp [selectorHighZetaLinkScheduleArgs])
  have hKeys := hArg keys (by simp [selectorHighZetaLinkScheduleArgs])
  have hZero := hArg zeroCell (by simp [selectorHighZetaLinkScheduleArgs])
  apply Meets.of_body he
  unfold selectorHighZetaLinkScheduleBody selectorHighZetaLinkScheduleArgs selectorHighZetaLinkScheduleTime
  refine Ends.next (n*(tick+65)+10)
    (Ends.forScratch [21] Inv n (tick+55) ⟨by intro i hi; omega,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro idx loc mem hi hPrev
    have hBoundA := Nat.mul_le_mul_left count (show idx ≤ n by omega)
    have hBoundL := Nat.mul_le_mul_left (5*count) (show idx+1 ≤ n by omega)
    rw [Nat.mul_succ] at hBoundL
    have hCoord : ((n-1-idx : ℕ) : ℤ) = (n : ℤ)-1-idx := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    have hSrc : ((arena+count*idx : ℕ) : ℤ) ≤ lim.word := by omega
    have hDst : ((links+5*count*idx : ℕ) : ℤ) ≤ lim.word := by omega
    have hLinkWord : (links : ℤ)+5*(count : ℤ)*idx ≤ lim.word := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hDst
    have hPackedNonneg : 0 ≤ (5 : ℤ)*count*idx := by positivity
    have hPacked : (5 : ℤ)*count*idx ≤ lim.word := by
      push_cast at hDst
      omega
    have hRun := hJob idx hi mem hPrev.2
    refine Ends.callTo hRun ?_
      (by light_side [selectorHighZetaRankedSweepArgs,hCoord,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro ret out ⟨hOut,hKeep⟩
    change Inv (idx+1) out
    refine ⟨?_,fun x hx hS => (hKeep x (by unfold Outside at *; omega) hS).trans (hPrev.2 x hx hS)⟩
    intro k hk i hi' j
    have hj := j.isLt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
    · exact hOut i hi' j
    · have hBefore := Nat.mul_le_mul_left (5*count) (Nat.succ_le_of_lt hk')
      have hK := Nat.mul_le_mul_left (5*count) (Nat.le_of_lt hk')
      rw [Nat.mul_succ] at hBefore
      have hS : ¬ scratch (links+5*count*k+5*i+j.val) := by
        intro hS
        have h := hApart _ hS
        unfold Outside at h
        omega
      exact (hKeep _ (by unfold Outside; omega) hS).trans (hPrev.1 k hk' i hi' j)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left n (show 1+(tick+55)+7 ≤ tick+65 by omega)
    omega
  · light_time [tick]

theorem selectorHighZetaLinkSchedule_coord {n k : ℕ} (hk : k < n) :
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    (schedule[k]'(by
      change k < (Finset.univ.sort : List (Fin n)).reverse.length
      rw [Fin.sort_univ,List.length_reverse,List.length_finRange]
      exact hk)).val = n-1-k := by
  intro schedule
  have hSort : (Finset.univ.sort : List (Fin n)) = List.finRange n := Fin.sort_univ n
  simp only [schedule,hSort,List.getElem_reverse,List.length_finRange,List.getElem_finRange,Fin.val_cast]

end APSPResearch

end

/-! ### merged from `OracleLightPackedDenseRequestLimits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Put request output immediately after a certified dense reservation.
The optional final remainder scratch also follows the request powers. -/
theorem oracleLightPackedDenseRequestSetup_of_limits
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+14 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hSourceAB : oracleLightDenseSpan ready x.ab ((x.n*x.n : ℕ) : ℤ))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let requestBase := cacheStart+2*(x.n*x.n)+x.n^13
    let bits := walshDenseUnitDivBits x.n
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    let right := requestBase+x.n*x.n
    let powers := right+x.n*x.n
    powers+bits+(Nat.log 2 (max x.U x.p+1)+2) ≤ lim.space →
    ∃ out t final, t ≤ oracleLightPackedDenseRequestSetupTime x hp good bits ∧
      OracleNativeInitializedExec lim (oracleLightPackedDenseRequestSetupProcedures ++ suffix) d
        oracleLightPackedDenseRequestSetupBody
        ⟨frame (oracleLightPackedDenseRequestSetupInputs x hp good cacheStart requestBase bits),μ⟩
        out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ (out.loc 0) out.mem ∧
      oracleLightDenseSpan final requestBase ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final right ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final powers bits ∧ Seg out.mem powers (powList 2 bits) ∧
      OracleRequestTablePrefix μ out.mem x.ab requestBase right x.p (oracleUnitSide x.p)
        x.n cacheStart (x.n*x.n) := by
  intro requestBase bits g right powers hReqRoom
  let localLim : Limits := ⟨lim.word,requestBase,lim.depth⟩
  have hLocalSpace : (localLim.space : ℤ) ≤ localLim.word :=
    (by exact_mod_cast hSpacePoly : (requestBase : ℤ) ≤ lim.space).trans hSpace
  have hLocal := oracleLightPhysicalTrial_limits (lim := localLim)
    (bc := cacheStart) (ac := cacheStart+x.n*x.n) (start := cacheStart+2*(x.n*x.n))
    hp good hGood hFit hn hs hsn hpN hLocalSpace le_rfl hWord
  have hSeparated : g.arena.free ≤ requestBase := hLocal.room
  have hRoomU : powers+bits+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by
    have hLog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (le_max_left x.U x.p) 1)
    omega
  have hRoomP : powers+bits+(Nat.log 2 (x.p+1)+2) ≤ lim.space := by
    have hLog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (le_max_right x.U x.p) 1)
    omega
  have hFirst : Emod.Pre lim x.p x.U (powers+bits) := ⟨hp,hSpace,hCachePre.word,hRoomU⟩
  have hSide := (oracleUnitSide_bounds hp).2.1
  have hSquare : 4 ≤ x.n^2 := Nat.pow_le_pow_left hn 2
  have hFourth : 16 ≤ x.n^4 := Nat.pow_le_pow_left hn 4
  have hCondWord : 4*x.p+4*oracleUnitSide x.p+16 ≤ x.n^28 := calc
    _ ≤ 12*x.n^2 := by omega
    _ ≤ x.n^2*x.n^4 := by
      rw [Nat.mul_comm 12]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = x.n^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hSecond : Emod.Pre lim (oracleUnitSide x.p) x.p (powers+bits) :=
    ⟨(oracleUnitSide_bounds hp).1,hSpace,
      (by exact_mod_cast hCondWord : (4*x.p + 4*oracleUnitSide x.p + 16 : ℤ) ≤
        ((x.n^28 : ℕ) : ℤ)).trans hWord,hRoomP⟩
  obtain ⟨hReqFit,hReqWord⟩ := oracleLightPackedDenseRequestGeometry hn hp hpN hWord
  exact oracleLightPackedDenseRequestSetup_initialized (suffix := suffix)
    μ hn hs hsn hp hpN good hGood hFit hDepth hSpace hSpacePoly hWord hPre hCachePre
    hFirst hSecond hReqFit hReqWord hSourceAB hSourceBC hSourceAC hSeparated

/-- The quadratic-logarithmic AB preparation and constant dispatch
overhead fit the same certified phase rate as dense encoding. -/
theorem oracleLightPackedDenseRequestSetupTime_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ),
      x.n = n → 0 < x.s → x.s ≤ x.n → x.p ≤ x.n^2 → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p →
      x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightPackedDenseRequestSetupTime x hp good (walshDenseUnitDivBits n) : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨Kd,hKd,hDense⟩ := oracleLightDenseSweepPackedPlannerTime_saved cutoff gapBits hcut hgap C A hC hA
  obtain ⟨Kr,hKr,hRequest⟩ := oracleLightPackedRequestTime_polynomial_weights C A hC hA
  refine ⟨Kd+Kr+24,by positivity,?_⟩
  filter_upwards [hDense,eventually_ge_atTop (1 : ℕ)] with n hDense hn
  intro x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool M k good hFit phase rate
  have hd := hDense x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool hFit
  subst n
  have hBits : walshDenseUnitDivBits x.n ≤ 3*(Nat.log 2 (x.n+1)+1) := by
    unfold walshDenseUnitDivBits
    calc
      _ ≤ Nat.log 2 (x.n+1)+1 :=
        Nat.succ_le_succ (Nat.log_mono_right (by omega : x.n ≤ x.n+1))
      _ ≤ _ := by omega
  have hr := hRequest x.n x.U x.p (walshDenseUnitDivBits x.n) hn hpn hBits hU
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hRateLe : (21/10 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hOne : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOne hRateLe) hKr)
  have hPower : 1 ≤ (x.n : ℝ)^rate := Real.one_le_rpow hOne (by linarith)
  unfold oracleLightPackedDenseRequestSetupTime
  push_cast
  nlinarith only [hd,hr',mul_le_mul_of_nonneg_left hPower (by norm_num : (0 : ℝ) ≤ 24)]

end APSPResearch

end

-- ported by pkg/scripts/port.py

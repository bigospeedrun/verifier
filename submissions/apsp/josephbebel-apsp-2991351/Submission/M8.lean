import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Submission.M4
import Submission.M5
import Submission.M7

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `IncidenceCertificate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Double-count surviving incidences across the prime pool. Exact witnesses
survive every trial, while each remaining nonzero gap survives at most the
multiplicity bound. -/
theorem trial_mass_bound {P W : Type*} (pool : Finset P) (witnesses : Finset W)
    (exactWitness : W → Bool) (survives : P → W → Bool) (multiplicity : ℕ)
    (hexact : ∀ w ∈ witnesses, exactWitness w = true →
      ∀ p ∈ pool, survives p w = true)
    (hfalse : ∀ w ∈ witnesses, exactWitness w = false →
      (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) ≤ multiplicity) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if survives p w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if exactWitness w then pool.card else multiplicity := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w hw
  cases h : exactWitness w
  · simpa [h] using hfalse w hw h
  · have eq : (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) = pool.card := by
      calc
        _ = ∑ _p ∈ pool, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [hexact w hw h p hp]
        _ = _ := by simp
    simp [eq]

/-- The minimum trial count is bounded by the exact witness count from below
and by the total possible false-witness contributions from above. -/
theorem minimumTrial_bounds {P : Type*} (pool : Finset P) (count : P → ℕ)
    (z falseMass multiplicity minimum : ℕ)
    (hmin : ∀ p ∈ pool, minimum ≤ count p)
    (attained : ∃ p ∈ pool, count p = minimum)
    (htrue : ∀ p ∈ pool, z ≤ count p)
    (htotal : (∑ p ∈ pool, count p) ≤ pool.card*z + multiplicity*falseMass) :
    z ≤ minimum ∧ pool.card * minimum ≤ pool.card*z + multiplicity*falseMass := by
  obtain ⟨p, hp, hval⟩ := attained
  constructor
  · simpa only [hval] using htrue p hp
  · have bound : pool.card * minimum ≤ ∑ p ∈ pool, count p := by
      simpa using (Finset.sum_le_sum hmin :
        (∑ _p ∈ pool, minimum) ≤ ∑ p ∈ pool, count p)
    exact bound.trans htotal

theorem falseCertificate_sound {z minimum : ℕ} (h : z ≤ minimum)
    (reject : minimum = 0) : z = 0 := by omega

theorem trueCertificate_sound {poolSize multiplicity z falseMass minimum : ℕ}
    (h : poolSize * minimum ≤ poolSize*z + multiplicity*falseMass)
    (accept : multiplicity*(z+falseMass) < poolSize*minimum) : 0 < z := by
  by_contra! hz
  have : z = 0 := by omega
  subst z
  simp at h accept
  omega

/-- An undecided incidence consumes at least one unit of the available
false-witness budget, even when it contains exact witnesses. -/
theorem undecided_charge {poolSize multiplicity z falseMass minimum : ℕ}
    (hpool : multiplicity ≤ poolSize) (htrue : z ≤ minimum)
    (hzero : 0 < minimum)
    (hdec : poolSize*minimum ≤ multiplicity*(z+falseMass)) :
    poolSize-multiplicity ≤ multiplicity*falseMass := by
  have hm : poolSize ≤ poolSize*minimum := by
    simpa using Nat.mul_le_mul_left poolSize (show 1 ≤ minimum by omega)
  have hz : poolSize*z ≤ poolSize*minimum := Nat.mul_le_mul_left _ htrue
  by_cases h : z = 0
  · subst z
    simp at hdec
    omega
  · have h₁ : poolSize-multiplicity ≤ (poolSize-multiplicity)*z := by
      simpa using Nat.mul_le_mul_left (poolSize-multiplicity) (show 1 ≤ z by omega)
    rw [Nat.sub_mul] at h₁
    rw [Nat.mul_add] at hdec
    omega

/-- The per-incidence charge sums to a bound on the entire survivor list. -/
theorem survivor_charge {I : Type*} (survivors : Finset I) (falseMass : I → ℕ)
    (poolSize multiplicity : ℕ)
    (charge : ∀ i ∈ survivors, poolSize-multiplicity ≤ multiplicity*falseMass i) :
    survivors.card * (poolSize-multiplicity) ≤ multiplicity * ∑ i ∈ survivors, falseMass i := by
  simpa [Finset.mul_sum] using (Finset.sum_le_sum charge :
    (∑ _i ∈ survivors, (poolSize-multiplicity)) ≤ ∑ i ∈ survivors, multiplicity*falseMass i)

/-- Iterating the average contraction over greedy prime rounds. -/
theorem primeRounds_contract (mass : ℕ → ℕ) (poolSize multiplicity : ℕ)
    (step : ∀ j, poolSize * mass (j+1) ≤ multiplicity * mass j) (r : ℕ) :
    poolSize^r * mass r ≤ multiplicity^r * mass 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = poolSize^r * (poolSize * mass (r+1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ poolSize^r * (multiplicity * mass r) := Nat.mul_le_mul_left _ (step r)
      _ = multiplicity * (poolSize^r * mass r) := by ac_rfl
      _ ≤ multiplicity * (multiplicity^r * mass 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

end APSPResearch

end

/-! ### merged from `PrimeMultiplicity` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- If a fixed round budget fits in half the original pool, removing used
primes leaves at least half the original pool. -/
theorem remainingPrimePool_half (pool used : Finset ℕ) (roundBudget : ℕ)
    (hused : used.card ≤ roundBudget) (hpool : 2*roundBudget ≤ pool.card) :
    pool.card ≤ 2*(pool \ used).card := by
  have hu : (pool ∩ used).card ≤ used.card :=
    Finset.card_le_card Finset.inter_subset_right
  have partition := Finset.card_sdiff_add_card_inter pool used
  omega

/-- Distinct candidate primes that divide a nonzero signed gap have product
at most the magnitude of that gap. -/
theorem gapPrimePower_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P : ℕ)
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) :
    P ^ pool.card ≤ gap.natAbs := by
  have hn : gap.natAbs ≠ 0 := by simpa using hg
  have subset : pool ⊆ gap.natAbs.primeFactors := by
    intro p hp
    exact (prime p hp).mem_primeFactors (Int.natCast_dvd.mp (divides p hp)) hn
  calc
    P ^ pool.card = ∏ _p ∈ pool, P := by simp
    _ ≤ ∏ p ∈ pool, p := Finset.prod_le_prod' large
    _ ≤ gap.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd _))

/-- The cutoff need only supply an upper bound on the gap and evidence that
the next power of the lower prime endpoint exceeds it. -/
theorem gapPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P U cutoff : ℕ)
    (hP : 0 < P) (bound : gap.natAbs ≤ U) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) : pool.card ≤ cutoff := by
  by_contra! h
  have power := Nat.pow_le_pow_right hP (show cutoff+1 ≤ pool.card by omega)
  have product := gapPrimePower_le gap hg pool P prime large divides
  exact (not_lt_of_ge (power.trans (product.trans bound))) next

/-- Filter the prime pool by the actual trial modulus. Divisibility by a
trial product implies divisibility by its candidate prime. -/
theorem trialPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ)
    (m P U cutoff : ℕ) (hP : 0 < P) (bound : gap.natAbs ≤ U)
    (next : U < P^(cutoff+1)) (prime : ∀ p ∈ pool, p.Prime)
    (large : ∀ p ∈ pool, P ≤ p) :
    (pool.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ cutoff := by
  apply gapPrimeCard_le gap hg _ P U cutoff hP bound next
  · intro p hp
    exact prime p (Finset.mem_filter.mp hp).1
  · intro p hp
    exact large p (Finset.mem_filter.mp hp).1
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rw [Nat.cast_mul] at h
    exact dvd_trans (dvd_mul_left (p : ℤ) (m : ℤ)) h

/-- Instantiate the trial double count with actual signed-gap divisibility
and the certified prime multiplicity cutoff. -/
theorem modularTrialMass_bound {W : Type*} (pool : Finset ℕ) (witnesses : Finset W)
    (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if ((m*p : ℕ) : ℤ) ∣ gap w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if gap w = 0 then pool.card else cutoff := by
  have hexact (w : W) (_ : w ∈ witnesses) (hw : decide (gap w = 0) = true)
      (p : ℕ) (_ : p ∈ pool) : decide (((m*p : ℕ) : ℤ) ∣ gap w) = true := by
    simp [of_decide_eq_true hw]
  have hfalse (w : W) (hw : w ∈ witnesses) (hn : decide (gap w = 0) = false) :
      (∑ p ∈ pool, if decide (((m*p : ℕ) : ℤ) ∣ gap w) then (1 : ℕ) else 0) ≤ cutoff := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, decide_eq_true_eq] using
      trialPrimeCard_le (gap w) (of_decide_eq_false hn) pool m P U cutoff hP (bound w hw) next prime large
  simpa only [decide_eq_true_eq] using
    trial_mass_bound pool witnesses (fun w => decide (gap w = 0))
      (fun p w => decide (((m*p : ℕ) : ℤ) ∣ gap w)) cutoff hexact hfalse

end APSPResearch

end

/-! ### merged from `StageContraction` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Each round may have a different number of remaining primes. A common
upper bound on the survival ratio still gives geometric decay. -/
theorem varyingPool_contract (mass pool : ℕ → ℕ) (cutoff rounds : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hpool : ∀ j < rounds, 0 < pool j)
    (ratio : ∀ j < rounds, (cutoff : ℝ) ≤ rate * pool j)
    (step : ∀ j < rounds, pool j * mass (j+1) ≤ cutoff * mass j) :
    (mass rounds : ℝ) ≤ rate^rounds * mass 0 := by
  have aux : ∀ r ≤ rounds, (mass r : ℝ) ≤ rate^r * mass 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have hj : r < rounds := by omega
      have poolR : (0 : ℝ) < pool r := by exact_mod_cast hpool r hj
      have stepR : (pool r : ℝ) * mass (r+1) ≤ cutoff * mass r := by
        exact_mod_cast step r hj
      have bound : (mass (r+1) : ℝ) ≤ rate * mass r := by
        apply le_of_mul_le_mul_left _ poolR
        calc
          _ ≤ (cutoff : ℝ) * mass r := stepR
          _ ≤ (rate * pool r) * mass r :=
            mul_le_mul_of_nonneg_right (ratio r hj) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ rate * mass r := bound
        _ ≤ rate * (rate^r * mass 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hrate
        _ = _ := by rw [pow_succ]; ring
  exact aux rounds le_rfl

/-- The final certification charge turns accumulated false-mass decay
into a halving bound on the undecided incidences. -/
theorem certificationDecay_halves
    (initialMass finalMass pool cutoff rounds active survivors blockSize : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2) (hpool : 0 < pool) (ratio : (cutoff : ℝ) ≤ rate * pool)
    (decay : (finalMass : ℝ) ≤ rate^rounds * initialMass)
    (initial : initialMass ≤ blockSize * active)
    (charged : survivors * (pool-cutoff) ≤ cutoff * finalMass)
    (enough : 4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1) :
    2 * survivors ≤ active := by
  have pm : (0 : ℝ) < pool := by exact_mod_cast hpool
  have cut : (cutoff : ℝ) ≤ rate * pool := ratio
  have twice : 2 * (cutoff : ℝ) ≤ pool := by
    linarith only [cut, mul_le_mul_of_nonneg_right hhalf pm.le]
  have cutoffLe : cutoff ≤ pool := by
    exact_mod_cast (show (cutoff : ℝ) ≤ (pool : ℝ) by linarith)
  have chargedR : (survivors : ℝ) * (pool - cutoff) ≤ cutoff * finalMass := by
    exact_mod_cast (show (survivors : ℝ) * ((pool - cutoff : ℕ) : ℝ) ≤
        (cutoff : ℝ) * finalMass by exact_mod_cast charged)
  have initialR : (initialMass : ℝ) ≤ blockSize * active := by exact_mod_cast initial
  have count : (survivors : ℝ) ≤ 2 * rate * finalMass := by
    apply le_of_mul_le_mul_right _ pm
    calc
      _ ≤ 2 * ((survivors : ℝ) * (pool - cutoff)) := by
        nlinarith only [mul_le_mul_of_nonneg_left twice (show 0 ≤ (survivors : ℝ) by positivity)]
      _ ≤ 2 * ((cutoff : ℝ) * finalMass) := by linarith only [chargedR]
      _ ≤ 2 * ((rate * pool) * finalMass) := by
        gcongr
      _ = _ := by ring
  have finish : 2 * (survivors : ℝ) ≤ active := calc
    _ ≤ 4 * rate * finalMass := by linarith only [count]
    _ ≤ 4 * rate * (rate^rounds * initialMass) :=
      mul_le_mul_of_nonneg_left decay (by positivity)
    _ ≤ 4 * rate * (rate^rounds * (blockSize * active)) := by
      gcongr
    _ = (4 * blockSize * rate^(rounds+1)) * active := by rw [pow_succ]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right enough (show 0 ≤ (active : ℝ) by positivity)
  exact_mod_cast finish

/-- The full stage has one final certification trial after the greedy rounds.
The conclusion also covers a zero cutoff or an empty active list. -/
theorem certificationStage_halves (mass pool : ℕ → ℕ)
    (cutoff rounds active survivors blockSize : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2)
    (hpool : ∀ j ≤ rounds, 0 < pool j)
    (ratio : ∀ j ≤ rounds, (cutoff : ℝ) ≤ rate * pool j)
    (step : ∀ j < rounds, pool j * mass (j+1) ≤ cutoff * mass j)
    (initial : mass 0 ≤ blockSize * active)
    (charged : survivors * (pool rounds - cutoff) ≤ cutoff * mass rounds)
    (enough : 4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1) :
    2 * survivors ≤ active := by
  have decay := varyingPool_contract mass pool cutoff rounds rate hrate
    (fun j h => hpool j h.le) (fun j h => ratio j h.le) step
  exact certificationDecay_halves (mass 0) (mass rounds) (pool rounds) cutoff rounds active
    survivors blockSize rate hrate hhalf (hpool rounds le_rfl) (ratio rounds le_rfl)
    decay initial charged enough

/-- Integer root selection supplies the power condition for a full stage. -/
theorem stageRoot_sufficient (blockSize rounds root : ℕ) (rate : ℝ)
    (hroot : 0 < root) (hrate : 0 ≤ rate) (hratio : rate * root ≤ 1)
    (hpower : 4 * blockSize ≤ root^(rounds+1)) :
    4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1 := by
  have hp : (4 : ℝ) * (blockSize : ℝ) ≤ (root : ℝ)^(rounds+1) := by
    exact_mod_cast hpower
  calc
    _ ≤ (root : ℝ)^(rounds+1) * rate^(rounds+1) :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hrate _)
    _ = (rate * root)^(rounds+1) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := pow_le_one₀ (by positivity) hratio

/-- Repeated halving empties the active list as soon as the corresponding
power of two strictly exceeds its initial size. -/
theorem halvingStages_empty (size : ℕ → ℕ) (stages : ℕ)
    (half : ∀ j < stages, 2 * size (j+1) ≤ size j)
    (budget : size 0 < 2^stages) : size stages = 0 := by
  have bound : ∀ j ≤ stages, 2^j * size j ≤ size 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half j (by omega))).trans (ih (by omega))
  by_contra! h
  have pos : 1 ≤ size stages := by omega
  have lower : 2^stages ≤ 2^stages * size stages := by
    simpa using Nat.mul_le_mul_left (2^stages) pos
  exact (not_lt_of_ge (lower.trans (bound stages le_rfl))) budget

theorem halvingStages_log_budget (size : ℕ → ℕ)
    (half : ∀ j < Nat.log 2 (size 0) + 1, 2 * size (j+1) ≤ size j) :
    size (Nat.log 2 (size 0) + 1) = 0 :=
  halvingStages_empty size _ half (Nat.lt_pow_succ_log_self (by decide) _)

end APSPResearch

end

/-! ### merged from `PrimeSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The least positive block size whose denominator power reaches the
numerator power. The subtraction implements ceiling using a floor root. -/
def rationalPowerBlockSize (n numerator denominator : ℕ) : ℕ :=
  Nat.nthRoot denominator (n^numerator - 1) + 1

theorem rationalPowerBlockSize_rounding (n numerator denominator : ℕ)
    (hn : 0 < n) (hd : 0 < denominator) :
    let s := rationalPowerBlockSize n numerator denominator
    (n : ℝ)^((numerator : ℝ)/denominator) ≤ s ∧
      (s : ℝ) < (n : ℝ)^((numerator : ℝ)/denominator) + 1 := by
  dsimp only
  let r := Nat.nthRoot denominator (n^numerator - 1)
  have hp : 0 < n^numerator := Nat.pow_pos hn
  have h₁ : n^numerator ≤ (r+1)^denominator := by
    have hh := Nat.lt_pow_nthRoot_add_one hd.ne' (n^numerator - 1)
    change n^numerator - 1 < (r+1)^denominator at hh
    omega
  have h₂ : r^denominator < n^numerator := by
    have hh := Nat.pow_nthRoot_le (n := denominator) (a := n^numerator - 1) (.inl hd.ne')
    change r^denominator ≤ n^numerator - 1 at hh
    omega
  let x := (n : ℝ)^((numerator : ℝ)/denominator)
  have hpow : x^denominator = (n : ℝ)^numerator := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
    exact Real.rpow_natCast _ _
  have hd' : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hx : 0 ≤ x := by positivity
  have up : x ≤ ((r+1 : ℕ) : ℝ) := by
    apply (Real.rpow_le_rpow_iff hx (by positivity) hd').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    exact_mod_cast h₁
  have low : (r : ℝ) < x := by
    apply (Real.rpow_lt_rpow_iff (by positivity) hx hd').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    exact_mod_cast h₂
  exact ⟨up, by simpa [rationalPowerBlockSize, r] using add_lt_add_right low 1⟩

theorem rationalPowerBlockSize_bounds (n numerator denominator : ℕ)
    (hn : 0 < n) (hd : 0 < denominator) (hnd : numerator ≤ denominator) :
    1 ≤ rationalPowerBlockSize n numerator denominator ∧
      rationalPowerBlockSize n numerator denominator ≤ n := by
  constructor
  · exact Nat.succ_pos _
  · apply Nat.le_of_lt_succ
    have hquot : (numerator : ℝ)/denominator ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast hd)).2
      simpa using (show (numerator : ℝ) ≤ denominator by exact_mod_cast hnd)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ)^((numerator : ℝ)/denominator) ≤ n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hquot
    exact_mod_cast (rationalPowerBlockSize_rounding n numerator denominator hn hd).2.trans_le
      (add_le_add_left hp 1)

/-- The dyadic interval starts at the first power of two meeting the
fixed cutoff, the gap bit-length guard, and the contraction scale. -/
def foldedPrimePoolStart (cutoff gapBits blockSize rounds : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (max cutoff (max (8*gapBits)
    (4*gapBits*rationalPowerBlockSize (4*blockSize) 1 rounds)))

theorem foldedPrimePoolStart_bounds (cutoff gapBits blockSize rounds : ℕ)
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds) :
    let root := rationalPowerBlockSize (4*blockSize) 1 rounds
    let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
    let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
    4*blockSize ≤ root^rounds ∧ guard ≤ P ∧ P < 2*guard := by
  dsimp only
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hguard : 1 < guard := lt_of_lt_of_le (by omega : 1 < cutoff) (le_max_left _ _)
  refine ⟨?_, Nat.le_pow_clog (by decide) guard, ?_⟩
  · change 4*blockSize ≤ root^rounds
    have h : 4*blockSize - 1 < root^rounds := by
      simpa [root, rationalPowerBlockSize] using
        Nat.lt_pow_nthRoot_add_one hrounds.ne' (4*blockSize-1)
    omega
  · change 2 ^ Nat.clog 2 guard < 2*guard
    have hpos : 0 < Nat.clog 2 guard := by
      exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using hguard)
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hguard
    have hs : Nat.clog 2 guard = Nat.clog 2 guard - 1 + 1 := by omega
    calc
      2 ^ Nat.clog 2 guard = 2 ^ (Nat.clog 2 guard - 1) * 2 :=
        (congrArg (fun j : ℕ => 2^j) hs).trans (pow_succ 2 _)
      _ < 2*guard := by
        rw [Nat.mul_comm 2 guard]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [Nat.pred_eq_sub_one] using hlt) (by decide)

/-- The pool interval length contributes only the exponent `b / rounds`
apart from the fixed cutoff and the gap bit length. -/
theorem foldedPrimePoolStart_le_scale (cutoff gapBits blockSize rounds n : ℕ) (b : ℝ)
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds)
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hsize : (blockSize : ℝ) ≤ 2 * (n : ℝ)^b) :
    (foldedPrimePoolStart cutoff gapBits blockSize rounds : ℝ) ≤
      2 * cutoff + 72 * gapBits * (n : ℝ)^(b/rounds) := by
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let scale := (n : ℝ)^(b/rounds)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0 : ℝ) < rounds := by exact_mod_cast hrounds
  have hr1 : (1 : ℝ) ≤ rounds := by exact_mod_cast hrounds
  have hη : 0 ≤ (1 : ℝ)/rounds := by positivity
  have hη1 : (1 : ℝ)/rounds ≤ 1 := (div_le_one hr).2 hr1
  have hscale : 1 ≤ scale := Real.one_le_rpow hn' (div_nonneg hb hr.le)
  have hroot := (rationalPowerBlockSize_rounding (4*blockSize) 1 rounds
    (by omega) hrounds).2
  simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hroot
  change (root : ℝ) < (4*(blockSize : ℝ))^((1 : ℝ)/rounds) + 1 at hroot
  have hbase : (4 : ℝ)*blockSize ≤ 8*(n : ℝ)^b := by linarith
  have hp := Real.rpow_le_rpow (by positivity) hbase hη
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), mul_one_div] at hp
  have h8 : (8 : ℝ)^((1 : ℝ)/rounds) ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hη1
  have hroot' : (root : ℝ) ≤ 9*scale := by
    have h := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ scale)
    change _ ≤ _ * scale at hp
    linarith only [hroot, hp, h, hscale]
  have hrounded := (foldedPrimePoolStart_bounds cutoff gapBits blockSize rounds
    hcutoff hblock hrounds).2.2.le
  change foldedPrimePoolStart cutoff gapBits blockSize rounds ≤
    2 * max cutoff (max (8*gapBits) (4*gapBits*root)) at hrounded
  have hg : (0 : ℝ) ≤ gapBits := by positivity
  have hmax : (max cutoff (max (8*gapBits) (4*gapBits*root)) : ℝ) ≤
      cutoff + 36*gapBits*scale := by
    refine max_le (le_add_of_nonneg_right (by positivity)) (max_le ?_ ?_)
    · have h := mul_le_mul_of_nonneg_left hscale hg
      linarith only [h, hg, Nat.cast_nonneg (α := ℝ) cutoff]
    · have h := mul_le_mul_of_nonneg_left hroot' hg
      nlinarith only [h, Nat.cast_nonneg (α := ℝ) cutoff]
  have hc : (foldedPrimePoolStart cutoff gapBits blockSize rounds : ℝ) ≤
      2 * (max cutoff (max (8*gapBits) (4*gapBits*root)) : ℝ) := by exact_mod_cast hrounded
  change _ ≤ 2 * cutoff + 72 * gapBits * scale
  linarith only [hc, hmax]

/-- The list produced by upstream `sieve_meets` at `2P-1` followed by
`poolFilter_meets` at threshold `P`, in the host's deterministic order. -/
def foldedPrimePoolList (P : ℕ) : List ℕ :=
  ((Nat.primesLE (2*P-1)).sort (· ≤ ·)).filter fun q => decide (P ≤ q)

theorem mem_foldedPrimePoolList {P p : ℕ} (hP : 0 < P) :
    p ∈ foldedPrimePoolList P ↔ p.Prime ∧ P ≤ p ∧ p < 2*P := by
  simp only [foldedPrimePoolList, List.mem_filter, Finset.mem_sort, Nat.mem_primesLE,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨hu, hp⟩, hl⟩ => ⟨hp, hl, by omega⟩,
    fun ⟨hp, hl, hu⟩ => ⟨⟨by omega, hp⟩, hl⟩⟩

/-- The verified sieve below `2P` and its list filter use at most this
many word-RAM steps. The constants are those of upstream `sieveTime`
and `tPoolFilter`, with room for scanning the full sieve output. -/
theorem foldedPrimeEnumerationWork_le (P : ℕ) :
    15 * (2*P-1) * (Nat.log 2 (2*P-1) + 5) + 35 + (30*(2*P) + 10) ≤
      30*P*(Nat.log 2 (2*P)+7) + 45 := by
  have hlog := Nat.log_mono_right (b := 2) (Nat.sub_le (2*P) 1)
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul_left 15 (Nat.sub_le (2*P) 1))
    (Nat.add_le_add_right hlog 5)
  calc
    _ ≤ 15*(2*P)*(Nat.log 2 (2*P)+5) + 35 + (30*(2*P)+10) :=
      Nat.add_le_add_right (Nat.add_le_add_right h 35) _
    _ = _ := by ring

/-- The imported dyadic density bound gives a fixed constant for the remaining
pool, provided the fixed number of used primes fits in half the original pool. -/
theorem remainingDyadicDensity :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : ℕ), 2 ≤ P → ∀ (pool used : Finset ℕ),
      (∀ p, Nat.Prime p → P ≤ p → p < 2*P → p ∈ pool) →
      2*used.card ≤ pool.card →
      c * ((P : ℝ) / Real.log P) ≤ ((pool \ used).card : ℝ) := by
  obtain ⟨c, hc, density⟩ := Nat.exists_forall_mul_div_log_le_card_primes
  refine ⟨c/2, by positivity, ?_⟩
  intro P hP pool used contains hsize
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlog₂ : Real.log (2*(P : ℝ)) ≤ 2*Real.log P := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp]
  have full := density (2*(P : ℝ)) (by linarith) pool (by
    intro p hprime hlo hhi
    apply contains p hprime
    · exact_mod_cast (show (P : ℝ) ≤ p by linarith)
    · exact_mod_cast hhi)
  have hratio : (P : ℝ)/Real.log P ≤ (2*(P : ℝ))/Real.log (2*(P : ℝ)) := by
    apply (div_le_div_iff₀ hlog (Real.log_pos (by linarith))).2
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ (show (0 : ℝ) ≤ P by positivity)]
  have rest : (pool.card : ℝ) ≤ 2*((pool \ used).card : ℝ) := by
    exact_mod_cast remainingPrimePool_half pool used used.card le_rfl hsize
  have main := (mul_le_mul_of_nonneg_left hratio hc.le).trans (full.trans rest)
  linarith

/-- A fixed cutoff makes the actual sieve pool large enough to remove
one prime per round while retaining at least half the pool. -/
theorem foldedPrimePool_cutoff (rounds : ℕ) :
    ∃ cutoff : ℕ, 2 ≤ cutoff ∧ ∀ P : ℕ, cutoff ≤ P →
      2*rounds+1 ≤ (foldedPrimePoolList P).toFinset.card := by
  obtain ⟨c, hc, density⟩ := remainingDyadicDensity
  let k : ℝ := (2*rounds+1 : ℕ)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (div_pos hc hk))
  refine ⟨max 2 ⌈T⌉₊, le_max_left _ _, ?_⟩
  intro P hP
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP2
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hTP : T ≤ (P : ℝ) := (Nat.le_ceil T).trans
    (by exact_mod_cast (le_max_right 2 ⌈T⌉₊).trans hP)
  have hz := hT (P : ℝ) hTP
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P)] at hz
  have hkle : k ≤ c * ((P : ℝ)/Real.log P) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog).2
    have hh := mul_le_mul_of_nonneg_left hz hk.le
    have he : k * (c/k) = c := by field_simp
    rwa [← mul_assoc, he] at hh
  have hden := density P hP2 (foldedPrimePoolList P).toFinset ∅
    (fun p prime hlo hhi => List.mem_toFinset.mpr
      ((mem_foldedPrimePoolList (P := P) (by omega)).mpr ⟨prime, hlo, hhi⟩)) (by simp)
  simp only [Finset.sdiff_empty] at hden
  have h := hkle.trans hden
  change (↑(2*rounds+1 : ℕ) : ℝ) ≤ _ at h
  exact_mod_cast h

/-- The cutoff's defining power inequality controls the survival probability
once the pool has the dyadic lower bound. -/
theorem primeSurvivalRatio (P U cutoff M : ℕ) (c : ℝ)
    (hP : 2 ≤ P) (hc : 0 < c)
    (power : P^cutoff ≤ U) (density : c * ((P : ℝ)/Real.log P) ≤ M) :
    (cutoff : ℝ)/M ≤ Real.log U/(c*P) := by
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have logpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hm : (0 : ℝ) < M := (mul_pos hc (div_pos (by positivity) logpos)).trans_le density
  have powerR : (P : ℝ)^cutoff ≤ (U : ℝ) := by exact_mod_cast power
  have cutoffLog := Real.log_le_log (by positivity : 0 < (P : ℝ)^cutoff) powerR
  rw [Real.log_pow] at cutoffLog
  have density' : c*P ≤ (M : ℝ)*Real.log P := by
    apply (div_le_iff₀ logpos).1
    simpa [mul_div_assoc] using density
  apply (div_le_div_iff₀ hm (mul_pos hc (by positivity))).2
  calc
    _ ≤ (cutoff : ℝ)*((M : ℝ)*Real.log P) :=
      mul_le_mul_of_nonneg_left density' (by positivity)
    _ = (M : ℝ)*((cutoff : ℝ)*Real.log P) := by ring
    _ ≤ (M : ℝ)*Real.log U := mul_le_mul_of_nonneg_left cutoffLog hm.le
    _ = _ := mul_comm _ _

/-- A dyadic pool with enough unused primes supplies both the per-gap trial
cutoff and its ratio bound with the computable cutoff `Nat.log P U`. -/
theorem dyadicTrialBounds :
    ∃ c : ℝ, 0 < c ∧ ∀ (P U : ℕ), 2 ≤ P → 0 < U →
      ∀ (pool used : Finset ℕ),
      (∀ p, Nat.Prime p → P ≤ p → p < 2*P → p ∈ pool) →
      (∀ p ∈ pool, p.Prime ∧ P ≤ p) →
      2*used.card ≤ pool.card →
      let remaining := pool \ used
      ((Nat.log P U : ℕ) : ℝ)/remaining.card ≤ Real.log U/(c*P) ∧
      ∀ (gap : ℤ) (m : ℕ), gap ≠ 0 → gap.natAbs ≤ U →
        (remaining.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ Nat.log P U := by
  obtain ⟨c, hc, density⟩ := remainingDyadicDensity
  refine ⟨c, hc, ?_⟩
  intro P U hP hU pool used contains hpool hsize
  constructor
  · exact primeSurvivalRatio P U _ _ c hP hc (Nat.pow_log_le_self P hU.ne')
      (density P hP pool used contains hsize)
  · intro gap m hg hb
    exact trialPrimeCard_le gap hg _ m P U _ (by omega) hb
      (Nat.lt_pow_succ_log_self (by omega) U)
      (fun p hp => (hpool p (Finset.mem_sdiff.mp hp).1).1)
      (fun p hp => (hpool p (Finset.mem_sdiff.mp hp).1).2)

/-- Supply the concrete remaining sieve pool to the trial classifier. A
fixed inflation of the gap bit length can absorb the density constant. -/
theorem foldedPrimePool_trialBounds (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, 2 ≤ cutoff ∧
      ∀ (U gapBits blockSize : ℕ), 0 < U →
        Real.log U ≤ 4*c*gapBits →
        ∀ used : Finset ℕ, used.card ≤ rounds →
        let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
        let root := rationalPowerBlockSize (4*blockSize) 1 rounds
        let remaining := (foldedPrimePoolList P).toFinset \ used
        remaining.Nonempty ∧
          ((Nat.log P U : ℕ) : ℝ)/remaining.card ≤ 1/(root : ℝ) ∧
          ∀ (gap : ℤ) (m : ℕ), gap ≠ 0 → gap.natAbs ≤ U →
            (remaining.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ Nat.log P U := by
  obtain ⟨c, hc, trial⟩ := dyadicTrialBounds
  obtain ⟨cutoff, hcutoff, cardLower⟩ := foldedPrimePool_cutoff rounds
  refine ⟨c, hc, cutoff, hcutoff, ?_⟩
  intro U gapBits blockSize hU hbits used hused
  dsimp only
  let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let pool := (foldedPrimePoolList P).toFinset
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hguard : guard ≤ P := Nat.le_pow_clog (by decide) guard
  have hCP := (le_max_left cutoff (max (8*gapBits) (4*gapBits*root))).trans hguard
  have hP : 2 ≤ P := hcutoff.trans hCP
  have hrootP : 4*gapBits*root ≤ P :=
    (le_max_right (8*gapBits) _).trans ((le_max_right cutoff _).trans hguard)
  have hcard : 2*rounds+1 ≤ pool.card := cardLower P hCP
  have hhalf : 2*used.card ≤ pool.card := by omega
  have hremain := remainingPrimePool_half pool used rounds hused (by omega)
  have hne : (pool \ used).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have mem (p : ℕ) : p ∈ pool ↔ p.Prime ∧ P ≤ p ∧ p < 2*P := by
    exact List.mem_toFinset.trans (mem_foldedPrimePoolList (by omega : 0 < P))
  obtain ⟨hprob, htrial⟩ := trial P U hP hU pool used
    (fun p hp hlo hhi => (mem p).2 ⟨hp,hlo,hhi⟩)
    (fun p hp => ⟨((mem p).1 hp).1, ((mem p).1 hp).2.1⟩) hhalf
  refine ⟨hne, hprob.trans ?_, htrial⟩
  have hr : (0 : ℝ) < root := by
    exact_mod_cast (Nat.succ_pos (Nat.nthRoot rounds ((4*blockSize)^1-1)))
  have hpr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  apply (div_le_div_iff₀ (mul_pos hc hpr) hr).2
  have hs : (4 : ℝ)*gapBits*root ≤ P := by exact_mod_cast hrootP
  calc
    _ ≤ (4*c*gapBits)*(root : ℝ) := mul_le_mul_of_nonneg_right hbits hr.le
    _ = c*(4*gapBits*root) := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hs hc.le

/-- The scheduled pool and integer root discharge the numerical premises
of stage halving. There are `greedy` selections and one certification
round, and the caller supplies the greedy and certification count invariants. -/
theorem foldedPrimeStage_halves (greedy : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, 2 ≤ cutoff ∧
      ∀ (U gapBits blockSize active survivors : ℕ), 0 < U → 0 < blockSize →
        Real.log U ≤ 4*c*gapBits →
        ∀ (used : ℕ → Finset ℕ) (mass : ℕ → ℕ),
        (∀ j ≤ greedy, (used j).card ≤ greedy) →
        let P := foldedPrimePoolStart cutoff gapBits blockSize (greedy+1)
        let count := fun j => ((foldedPrimePoolList P).toFinset \ used j).card
        let limit := Nat.log P U
        (∀ j < greedy, count j * mass (j+1) ≤ limit * mass j) →
        mass 0 ≤ blockSize * active →
        survivors * (count greedy - limit) ≤ limit * mass greedy →
        2*survivors ≤ active := by
  obtain ⟨c, hc, cutoff, hcutoff, trial⟩ := foldedPrimePool_trialBounds (greedy+1)
  refine ⟨c, hc, cutoff, hcutoff, ?_⟩
  intro U gapBits blockSize active survivors hU hb hbits used mass hused
  dsimp only
  let P := foldedPrimePoolStart cutoff gapBits blockSize (greedy+1)
  let count := fun j => ((foldedPrimePoolList P).toFinset \ used j).card
  let root := rationalPowerBlockSize (4*blockSize) 1 (greedy+1)
  let rate : ℝ := 1/(root : ℝ)
  intro step initial charge
  have hpower : 4*blockSize ≤ root^(greedy+1) :=
    (foldedPrimePoolStart_bounds cutoff gapBits blockSize (greedy+1)
      hcutoff hb (by omega)).1
  have hr : 2 ≤ root := by
    by_contra! h
    have hp := Nat.pow_le_pow_left (show root ≤ 1 by omega) (greedy+1)
    simp only [one_pow] at hp
    omega
  have hrr : (2 : ℝ) ≤ root := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < root := by positivity
  have hhalf : rate ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hrr
  have hr0 : 0 ≤ rate := by positivity
  have facts (j : ℕ) (hj : j ≤ greedy) : 0 < count j ∧
      (Nat.log P U : ℝ) ≤ rate * count j := by
    obtain ⟨hne, hratio, _⟩ := trial U gapBits blockSize hU hbits (used j)
      ((hused j hj).trans (Nat.le_succ greedy))
    have hm : 0 < count j := Finset.card_pos.mpr hne
    exact ⟨hm, (div_le_iff₀ (by exact_mod_cast hm)).mp hratio⟩
  have hrMul : rate * root ≤ 1 := by
    dsimp [rate]
    rw [div_mul_cancel₀ _ hrpos.ne']
  exact certificationStage_halves mass count (Nat.log P U) greedy active survivors blockSize rate
    hr0 hhalf (fun j hj => (facts j hj).1) (fun j hj => (facts j hj).2)
    step initial charge (stageRoot_sufficient blockSize greedy root rate (by omega) hr0 hrMul hpower)

/-- Numerical premises for the executable list-based stage. A sublist
reachable after at most `greedy` deletions is exactly the sieve pool
minus the primes missing from that sublist. -/
theorem foldedPrimeStage_listBounds (greedy : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, 2 ≤ cutoff ∧
      ∀ (U gapBits blockSize : ℕ), 0 < U → 0 < blockSize →
        Real.log U ≤ 4*c*gapBits →
        let P := foldedPrimePoolStart cutoff gapBits blockSize (greedy+1)
        let start := foldedPrimePoolList P
        let root := rationalPowerBlockSize (4*blockSize) 1 (greedy+1)
        let rate : ℝ := 1/(root : ℝ)
        greedy < start.length ∧ start.Nodup ∧ 0 ≤ rate ∧ rate ≤ 1/2 ∧
        4*(blockSize : ℝ)*rate^(greedy+1) ≤ 1 ∧
        ∀ pool : List ℕ, List.Sublist pool start → start.length ≤ pool.length+greedy →
          (Nat.log P U : ℝ) ≤ rate * pool.toFinset.card := by
  obtain ⟨c, hc, threshold, ht, trial⟩ := foldedPrimePool_trialBounds (greedy+1)
  refine ⟨c, hc, threshold, ht, ?_⟩
  intro U gapBits blockSize hU hb hbits
  dsimp only
  let P := foldedPrimePoolStart threshold gapBits blockSize (greedy+1)
  let start := foldedPrimePoolList P
  let root := rationalPowerBlockSize (4*blockSize) 1 (greedy+1)
  let rate : ℝ := 1/(root : ℝ)
  have hstart : start.Nodup := (Finset.sort_nodup _ _).filter _
  have hpow : 4*blockSize ≤ root^(greedy+1) :=
    (foldedPrimePoolStart_bounds threshold gapBits blockSize (greedy+1) ht hb (by omega)).1
  have hr2 : 2 ≤ root := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show root ≤ 1 by omega) (greedy+1)
    simp only [one_pow] at hh
    omega
  have hr2' : (2 : ℝ) ≤ root := by exact_mod_cast hr2
  have hrpos : (0 : ℝ) < root := by linarith
  have hr0 : 0 ≤ rate := by positivity
  have hhalf : rate ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr2'
  have hrMul : rate * root ≤ 1 := by dsimp [rate]; rw [div_mul_cancel₀ _ hrpos.ne']
  have room : greedy < start.length := by
    by_contra! h
    obtain ⟨hne, _, _⟩ := trial U gapBits blockSize hU hbits start.toFinset
      (by rw [List.toFinset_card_of_nodup hstart]; omega)
    exact (by simpa [P, start] using hne : False)
  refine ⟨room, hstart, hr0, hhalf,
    stageRoot_sufficient blockSize greedy root rate (by omega) hr0 hrMul hpow, ?_⟩
  intro pool hsub hlength
  change start.length ≤ pool.length+greedy at hlength
  have hpnd := hstart.sublist hsub
  have hsubset : pool.toFinset ⊆ start.toFinset := fun p hp =>
    List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hp))
  let used := start.toFinset \ pool.toFinset
  have hused : used.card ≤ greedy+1 := by
    dsimp [used]
    rw [Finset.card_sdiff_of_subset hsubset, List.toFinset_card_of_nodup hstart,
      List.toFinset_card_of_nodup hpnd]
    omega
  obtain ⟨hne, hratio, _⟩ := trial U gapBits blockSize hU hbits used hused
  change (start.toFinset \ used).Nonempty at hne
  change (Nat.log P U : ℝ)/(start.toFinset \ used).card ≤ rate at hratio
  have he : start.toFinset \ used = pool.toFinset := Finset.sdiff_sdiff_eq_self hsubset
  rw [he] at hne hratio
  exact (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hne)).mp hratio

end APSPResearch

end

/-! ### merged from `FoldedScheduleRates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Phase bounds for prime products used by the full-fold host. Each selected
prime is drawn from a single dyadic pool. The number of selected factors,
including a trial certification factor, determines the affine phase rate.
-/

namespace APSPResearch

/-- A selected list, or its extension by the trial prime, has the same
two-sided modulus bound. Repeated factors do not affect this bound. -/
theorem foldedPoolProduct_bounds {P : ℕ} (hP : 0 < P) (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList P) :
    P^factors.length ≤ factors.prod ∧ factors.prod ≤ (2*P)^factors.length := by
  induction factors with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨_,hp,hu⟩ := (mem_foldedPrimePoolList hP).mp (hpool p List.mem_cons_self)
    obtain ⟨hl,hr⟩ := ih (fun q hq => hpool q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    exact ⟨by simpa only [mul_comm] using Nat.mul_le_mul hp hl,
      by simpa only [mul_comm] using Nat.mul_le_mul hu.le hr⟩

/-- There are at most P candidates in [P, 2P), before the host deletes
any selected primes. -/
theorem foldedPrimePoolList_length_le {P : ℕ} (hP : 0 < P) :
    (foldedPrimePoolList P).length ≤ P := by
  have hnd : (foldedPrimePoolList P).Nodup := (Finset.sort_nodup _ _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc
    _ ≤ (Finset.Ico P (2*P)).card := Finset.card_le_card fun p hp => by
      obtain ⟨_,hl,hu⟩ := (mem_foldedPrimePoolList hP).mp (List.mem_toFinset.mp hp)
      exact Finset.mem_Ico.mpr ⟨hl,hu⟩
    _ = P := by simp; omega

theorem foldedPrimePoolStart_scale_lower {cutoff gapBits blockSize rounds n : ℕ} {b : ℝ}
    (hblock : 0 < blockSize) (hrounds : 0 < rounds) (hgap : 1 ≤ gapBits)
    (hn : 0 < n) (hsize : (n : ℝ)^b ≤ blockSize) :
    (n : ℝ)^(b / rounds) ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds := by
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hP : guard ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds :=
    Nat.le_pow_clog (by decide) guard
  have hbase : (n : ℝ)^b ≤ (4*blockSize : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) blockSize]
  have h1 : (0 : ℝ) ≤ 1/rounds := by positivity
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ)^b) hbase h1
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), mul_one_div] at hp
  have hroot := (rationalPowerBlockSize_rounding (4*blockSize) 1 rounds (by omega) hrounds).1
  have hr : root ≤ 4*gapBits*root := by
    calc
      root = 1*root := (one_mul _).symm
      _ ≤ 4*gapBits*root := Nat.mul_le_mul_right root (by omega)
  have hlast : root ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds :=
    ((hr.trans (le_max_right (8*gapBits) _)).trans (le_max_right cutoff _)).trans hP
  have hrootCast : (((4*blockSize : ℕ) : ℝ)^((1 : ℝ)/rounds)) ≤ (root : ℝ) := by simpa [root] using hroot
  exact hp.trans (hrootCast.trans (by exact_mod_cast hlast))

/-- Explicit affine phase bound for the actual prime product. Its polynomial
rate is b times the fraction of rounds so far. The upper prefactor isolates
the fixed cutoff and increasing gap bit length for the overhead ledger. -/
theorem foldedScheduledModulus_rate
    {cutoff gapBits blockSize rounds n : ℕ} {b : ℝ}
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds)
    (hgap : 1 ≤ gapBits) (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hlower : (n : ℝ)^b ≤ blockSize) (hupper : (blockSize : ℝ) ≤ 2*(n : ℝ)^b)
    (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits blockSize rounds)) :
    let phase := b * factors.length / rounds
    (n : ℝ)^phase ≤ factors.prod ∧
      (factors.prod : ℝ) ≤ (4*cutoff + 144*gapBits)^factors.length * (n : ℝ)^phase := by
  dsimp only
  let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
  let scale := (n : ℝ)^(b/rounds)
  have hP : 0 < P := by dsimp [P, foldedPrimePoolStart]; positivity
  have hscale : 1 ≤ scale :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hl := foldedPrimePoolStart_scale_lower hblock hrounds hgap (by omega : 0 < n) hlower
    (cutoff := cutoff)
  have hu := foldedPrimePoolStart_le_scale cutoff gapBits blockSize rounds n b
    hcutoff hblock hrounds hn hb hupper
  have hupper' : (2*P : ℕ) ≤ (4*cutoff + 144*gapBits : ℝ)*scale := by
    have hcs := mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 4*cutoff by positivity)
    push_cast
    change (P : ℝ) ≤ 2*cutoff + 72*gapBits*scale at hu
    nlinarith only [hu, hcs]
  have hp := foldedPoolProduct_bounds hP factors hpool
  have hphase : scale^factors.length = (n : ℝ)^(b * factors.length / rounds) := by
    dsimp [scale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1
    ring
  constructor
  · rw [← hphase]
    exact (pow_le_pow_left₀ (by positivity) hl _).trans (by exact_mod_cast hp.1)
  · rw [← hphase, ← mul_pow]
    exact (by exact_mod_cast hp.2 :
      (factors.prod : ℝ) ≤ ((2*P : ℕ) : ℝ)^factors.length).trans
      (pow_le_pow_left₀ (by positivity) hupper' _)


/-- A real affine trial ledger is bounded by its initial and final corners
at every discrete phase, even when its slope is negative. -/
theorem foldedPhase_affine_le_corners (start slope b : ℝ) {j rounds : ℕ}
    (hb : 0 ≤ b) (hr : 0 < rounds) (hj : j ≤ rounds) :
    start + slope*(b*j/rounds) ≤ max start (start+slope*b) := by
  have hr' : (0 : ℝ) < rounds := by exact_mod_cast hr
  have j0 : (0 : ℝ) ≤ j := by positivity
  have hphase0 : 0 ≤ b*j/rounds := by positivity
  have hphase1 : b*j/rounds ≤ b := by
    apply (div_le_iff₀ hr').mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hb
  by_cases hs : 0 ≤ slope
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hphase1 hs) start).trans (le_max_right ..)
  · have hmul : slope*(b*j/rounds) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hphase0
    exact (by linarith : start + slope*(b*j/rounds) ≤ start).trans (le_max_left ..)

/-- Exact constants from the 24-prefix full-fold witness. -/
def fullFoldWitnessBlock (n : ℕ) : ℕ :=
  rationalPowerBlockSize n 4460277595135337 100000000000000000

noncomputable def fullFoldWitnessBlockExponent : ℝ := (4460277595135337 : ℝ)/100000000000000000

def fullFoldWitnessPrimeRounds : ℕ := 1000000000000

/-- The final prime factor is reserved for certification. -/
def fullFoldWitnessGreedyRounds : ℕ := fullFoldWitnessPrimeRounds-1

theorem fullFoldWitnessBlock_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^fullFoldWitnessBlockExponent ≤ fullFoldWitnessBlock n ∧
      (fullFoldWitnessBlock n : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent ∧
      1 ≤ fullFoldWitnessBlock n ∧ fullFoldWitnessBlock n ≤ n := by
  have h := rationalPowerBlockSize_rounding n 4460277595135337 100000000000000000
    (by omega) (by decide)
  have hsize := rationalPowerBlockSize_bounds n 4460277595135337 100000000000000000
    (by omega) (by decide) (by decide)
  have hp : 1 ≤ (n : ℝ)^fullFoldWitnessBlockExponent :=
    Real.one_le_rpow (by exact_mod_cast hn) (by unfold fullFoldWitnessBlockExponent; positivity)
  unfold fullFoldWitnessBlock fullFoldWitnessBlockExponent at hp ⊢
  exact ⟨h.1, by linarith only [h.2, hp], hsize.1, hsize.2⟩

/-- The trial modulus and pool multiplicity at the exact certified block
exponent and prime-round count. The phase input includes the appended trial
factor, up to and including the final certification round. -/
theorem fullFoldWitnessSchedule_rate {n cutoff gapBits : ℕ}
    (hn : 1 ≤ n) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) :
    let P := foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
    let phase := fullFoldWitnessBlockExponent * factors.length / fullFoldWitnessPrimeRounds
    (n : ℝ)^phase ≤ factors.prod ∧
      (factors.prod : ℝ) ≤ (4*cutoff+144*gapBits)^factors.length * (n : ℝ)^phase ∧
      ((foldedPrimePoolList P).length : ℝ) ≤
        2*cutoff+72*gapBits * (n : ℝ)^(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  dsimp only
  obtain ⟨hl,hu,hpos,_⟩ := fullFoldWitnessBlock_bounds hn
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hr : 0 < fullFoldWitnessPrimeRounds := by decide
  obtain ⟨hp,hq⟩ := foldedScheduledModulus_rate hcutoff hpos hr hgap hn hb hl hu factors hpool
  refine ⟨hp,hq, ?_⟩
  let P := foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
  have hp0 : 0 < P := by
    unfold P foldedPrimePoolStart
    positivity
  have hcnt : ((foldedPrimePoolList P).length : ℝ) ≤ P := by
    exact_mod_cast foldedPrimePoolList_length_le hp0
  refine hcnt.trans ?_
  exact foldedPrimePoolStart_le_scale cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
    n fullFoldWitnessBlockExponent hcutoff hpos hr hn hb hu

end APSPResearch

end

/-! ### merged from `GreedyPrime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators List

/-- Choose the least candidate among those attaining the minimum total count. -/
def choosePrime (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) : ℕ :=
  let best := (pool.image score).min' (h.image score)
  let tied := pool.filter fun p => score p = best
  tied.min' (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩)

theorem choosePrime_spec (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) :
    choosePrime pool score h ∈ pool ∧
    ∀ p ∈ pool, score (choosePrime pool score h) ≤ score p := by
  have chosen := Finset.min'_mem _ (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩ :
    (pool.filter fun p => score p = (pool.image score).min' (h.image score)).Nonempty)
  have parsed := Finset.mem_filter.mp chosen
  refine ⟨parsed.1, ?_⟩
  intro p hp
  have eq : score (choosePrime pool score h) = _ := parsed.2
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem score hp)

theorem choosePrime_le_of_tie (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty)
    (p : ℕ) (hp : p ∈ pool) (tie : score p = score (choosePrime pool score h)) :
    choosePrime pool score h ≤ p := by
  let best := (pool.image score).min' (h.image score)
  obtain ⟨q, hq, hscore⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image score))
  have minimum : score (choosePrime pool score h) ≤ best := by
    have lower := (choosePrime_spec pool score h).2 q hq
    exact lower.trans_eq hscore
  have upper : best ≤ score (choosePrime pool score h) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem score (choosePrime_spec pool score h).1)
  exact Finset.min'_le (pool.filter fun x => score x = best) p
    (Finset.mem_filter.mpr ⟨hp, tie.trans (le_antisymm minimum upper)⟩)

/-- Each trial produces its payload and score together. Keep the payload
of the first minimum, so the modulus update can reuse the winning counts. -/
def bestPrimeTrial {A : Type*} (trial : ℕ → A × ℕ) :
    List ℕ → Option (ℕ × (A × ℕ))
  | [] => none
  | p :: rest =>
    let previous := bestPrimeTrial trial rest
    let current := trial p
    match previous with
    | none => some (p, current)
    | some best => if current.2 ≤ best.2.2 then some (p, current) else some best

theorem bestPrimeTrial_spec {A : Type*} (trial : ℕ → A × ℕ) (pool : List ℕ) :
    match bestPrimeTrial trial pool with
    | none => pool = []
    | some best => best.1 ∈ pool ∧ best.2 = trial best.1 ∧
        ∀ p ∈ pool, best.2.2 ≤ (trial p).2 := by
  induction pool with
  | nil => rfl
  | cons p rest ih =>
    cases ht : bestPrimeTrial trial rest with
    | none =>
      have he : rest = [] := by simpa only [ht] using ih
      subst rest
      simp [bestPrimeTrial]
    | some best =>
      rw [ht] at ih
      obtain ⟨hmem, hdata, hmin⟩ := ih
      simp only [bestPrimeTrial, ht]
      by_cases h : (trial p).2 ≤ best.2.2
      · simp only [if_pos h]
        refine ⟨List.mem_cons_self, trivial, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact h.trans (hmin _ hq)
      · simp only [if_neg h]
        refine ⟨List.mem_cons_of_mem _ hmem, hdata, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_of_not_ge h
        · exact hmin _ hq

/-- Score a stored modular-count payload on the active block-major cells. -/
def scoreTrialPayload (active : List ℕ) (payload : Array ℕ) : ℕ :=
  active.foldl (fun total index => total + payload[index]?.getD 0) 0

theorem scoreTrialPayload_eq_sum (active : List ℕ) (payload : Array ℕ) :
    scoreTrialPayload active payload = (active.map fun index => payload[index]?.getD 0).sum := by
  have h (initial : ℕ) :
      active.foldl (fun total index => total + payload[index]?.getD 0) initial =
        initial + (active.map fun index => payload[index]?.getD 0).sum := by
    induction active generalizing initial with
    | nil => simp
    | cons index rest ih => simp [ih, Nat.add_assoc]
  simpa [scoreTrialPayload] using h 0

/-- Every trial surviving a new modulus already survived the old modulus. -/
theorem trial_dvd_old {m p : ℕ} {gap : ℤ} (h : ((m*p : ℕ) : ℤ) ∣ gap) :
    (m : ℤ) ∣ gap := by
  rw [Nat.cast_mul] at h
  exact dvd_trans (dvd_mul_right (m : ℤ) (p : ℤ)) h

def falseWitnesses {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  witnesses.filter fun w => gap w ≠ 0 ∧ (m : ℤ) ∣ gap w

def totalWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  ∑ w ∈ witnesses, if (m : ℤ) ∣ gap w then (1 : ℕ) else 0

def exactWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) :=
  (witnesses.filter fun w => gap w = 0).card

/-- Summing exact count cells over a duplicate-free active list agrees
with counting witnesses tagged by their incidence index. -/
theorem scoreTrialPayload_eq_indexedWitnessCount {I W : Type*} [DecidableEq I] [DecidableEq W]
    (active : List I) (distinct : active.Nodup) (address : I → ℕ) (payload : Array ℕ)
    (witnesses : I → Finset W) (gap : I → W → ℤ) (modulus : ℕ)
    (correct : ∀ index ∈ active,
      payload[address index]?.getD 0 = totalWitnessCount (witnesses index) (gap index) modulus) :
    scoreTrialPayload (active.map address) payload =
      totalWitnessCount (active.toFinset.sigma witnesses) (fun p => gap p.1 p.2) modulus := by
  rw [scoreTrialPayload_eq_sum, List.map_map, totalWitnessCount, Finset.sum_sigma]
  have listToSet (indices : List I) (hn : indices.Nodup) (f : I → ℕ) :
      (indices.map f).sum = ∑ index ∈ indices.toFinset, f index := by
    induction indices with
    | nil => simp
    | cons index rest ih =>
      obtain ⟨hmem, ht⟩ := List.nodup_cons.mp hn
      simp [List.toFinset_cons, Finset.sum_insert, hmem, ih ht]
  rw [listToSet active distinct]
  apply Finset.sum_congr rfl
  intro index hi
  exact correct index (List.mem_toFinset.mp hi)

theorem scoreTrialPayload_eq_witnessCount {W : Type*} [DecidableEq W]
    (active : List ℕ) (distinct : active.Nodup) (payload : Array ℕ)
    (witnesses : ℕ → Finset W) (gap : ℕ → W → ℤ) (modulus : ℕ)
    (correct : ∀ index ∈ active,
      payload[index]?.getD 0 = totalWitnessCount (witnesses index) (gap index) modulus) :
    scoreTrialPayload active payload =
      totalWitnessCount (active.toFinset.sigma witnesses) (fun p => gap p.1 p.2) modulus :=
  by simpa only [List.map_id] using scoreTrialPayload_eq_indexedWitnessCount active distinct id payload witnesses gap modulus correct

theorem totalWitnessCount_split {W : Type*} (witnesses : Finset W)
    (gap : W → ℤ) (m : ℕ) :
    totalWitnessCount witnesses gap m =
      exactWitnessCount witnesses gap + (falseWitnesses witnesses gap m).card := by
  simp only [totalWitnessCount, exactWitnessCount, falseWitnesses,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : gap w = 0 <;> simp [h]

/-- At a trial product, the false count can be restricted to the old
nonzero survivors. -/
theorem trial_false_count {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m p : ℕ) :
    (falseWitnesses witnesses gap (m*p)).card =
      totalWitnessCount (falseWitnesses witnesses gap m) gap (m*p) := by
  let old := falseWitnesses witnesses gap m
  have eq : falseWitnesses witnesses gap (m*p) =
      old.filter (fun w => ((m*p : ℕ) : ℤ) ∣ gap w) := by
    ext w
    simp only [falseWitnesses, old, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hn, hd⟩
      exact ⟨⟨hw, hn, trial_dvd_old hd⟩, hd⟩
    · rintro ⟨⟨hw, hn, _⟩, hd⟩
      exact ⟨hw, hn, hd⟩
  simp only [eq, totalWitnessCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- A globally minimizing trial contracts the actual nonzero-gap mass.
The score uses total counts and can be evaluated without knowing the exact witnesses. -/
theorem minimizingPrime_contract {W : Type*} (pool : Finset ℕ)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (chosen : ℕ)
    (minimum : ∀ p ∈ pool,
      totalWitnessCount witnesses gap (m*chosen) ≤ totalWitnessCount witnesses gap (m*p)) :
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  let old := falseWitnesses witnesses gap m
  have sub : old ⊆ witnesses := fun _ hw => (Finset.mem_filter.mp hw).1
  have hz (w : W) (hw : w ∈ old) : gap w ≠ 0 := (Finset.mem_filter.mp hw).2.1
  have minimal (p : ℕ) (hp : p ∈ pool) :
      (falseWitnesses witnesses gap (m*chosen)).card ≤
        (falseWitnesses witnesses gap (m*p)).card := by
    have h := minimum p hp
    simp only [totalWitnessCount_split] at h
    omega
  have upper := modularTrialMass_bound pool old gap m P U cutoff hP next prime large
    (fun w hw => bound w (sub hw))
  change pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤ cutoff * old.card
  calc
    _ = ∑ _p ∈ pool, (falseWitnesses witnesses gap (m*chosen)).card := by simp
    _ ≤ ∑ p ∈ pool, (falseWitnesses witnesses gap (m*p)).card := Finset.sum_le_sum minimal
    _ = ∑ p ∈ pool, totalWitnessCount old gap (m*p) :=
      Finset.sum_congr rfl (fun p _ => trial_false_count witnesses gap m p)
    _ ≤ ∑ w ∈ old, if gap w = 0 then pool.card else cutoff := upper
    _ = ∑ _w ∈ old, cutoff := Finset.sum_congr rfl (fun w hw => by simp [hz w hw])
    _ = _ := by simp [Nat.mul_comm]

theorem greedyPrime_contract {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let chosen := choosePrime pool (fun p => totalWitnessCount witnesses gap (m*p)) hne
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  exact minimizingPrime_contract pool witnesses gap m P U cutoff hP next prime large bound _
    (choosePrime_spec pool (fun p => totalWitnessCount witnesses gap (m*p)) hne).2

/-- The executable trial selector has the contraction of a minimizing prime
and returns the corresponding stored payload to the host. -/
theorem bestPrimeTrial_contract {A W : Type*} (pool : List ℕ)
    (trial : ℕ → A × ℕ) (best : ℕ × (A × ℕ))
    (selected : bestPrimeTrial trial pool = some best)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (score : ∀ p ∈ pool, (trial p).2 = totalWitnessCount witnesses gap (m*p)) :
    best.1 ∈ pool ∧ best.2 = trial best.1 ∧
      pool.toFinset.card * (falseWitnesses witnesses gap (m*best.1)).card ≤
        cutoff * (falseWitnesses witnesses gap m).card := by
  have hs := bestPrimeTrial_spec trial pool
  rw [selected] at hs
  obtain ⟨hmem, htrial, hmin⟩ := hs
  refine ⟨hmem, htrial, minimizingPrime_contract pool.toFinset witnesses gap m P U cutoff
    hP next (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound best.1 ?_⟩
  intro p hp
  have hp' := List.mem_toFinset.mp hp
  rw [← score best.1 hmem, ← score p hp', ← htrial]
  exact hmin p hp'

/-- State shared by greedy rounds for one fixed active incidence list. -/
structure GreedyPayloadState where
  modulus : ℕ
  remaining : List ℕ
  payload : Array ℕ

/-- Advance the modulus and keep the payload from the winning trial. -/
def greedyPayloadStep (active : List ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Option (ℕ × GreedyPayloadState) :=
  (bestPrimeTrial (fun p =>
    let payload := read (state.modulus*p)
    (payload, scoreTrialPayload active payload)) state.remaining).map fun best =>
      (best.1, ⟨state.modulus*best.1, state.remaining.erase best.1, best.2.1⟩)

theorem greedyPayloadStep_spec (active : List ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) :
    match greedyPayloadStep active read state with
    | none => state.remaining = []
    | some (chosen, next) =>
      chosen ∈ state.remaining ∧ next.modulus = state.modulus*chosen ∧
      next.remaining = state.remaining.erase chosen ∧
      next.remaining.length + 1 = state.remaining.length ∧
      next.payload = read next.modulus ∧
      ∀ p ∈ state.remaining,
        scoreTrialPayload active next.payload ≤ scoreTrialPayload active (read (state.modulus*p)) := by
  let trial := fun p =>
    let payload := read (state.modulus*p)
    (payload, scoreTrialPayload active payload)
  have hs := bestPrimeTrial_spec trial state.remaining
  cases ht : bestPrimeTrial trial state.remaining with
  | none =>
    rw [ht] at hs
    dsimp only [trial] at ht
    simpa only [greedyPayloadStep, ht, Option.map_none] using hs
  | some best =>
    rw [ht] at hs
    dsimp only [trial] at ht
    obtain ⟨hmem, hdata, hmin⟩ := hs
    simp only [greedyPayloadStep, ht, Option.map_some]
    refine ⟨hmem, trivial, trivial, List.length_erase_add_one hmem, ?_, ?_⟩
    · exact congrArg Prod.fst hdata
    · intro p hp
      simpa only [hdata] using hmin p hp

/-- Run the scheduled greedy selections before the final certification scan. -/
def runGreedyPayloadRounds (active : List ℕ) (read : ℕ → Array ℕ) :
    ℕ → GreedyPayloadState → Option GreedyPayloadState
  | 0, state => some state
  | rounds+1, state =>
    (greedyPayloadStep active read state).bind fun (_, next) =>
      runGreedyPayloadRounds active read rounds next

theorem runGreedyPayloadRounds_spec (active : List ℕ) (read : ℕ → Array ℕ)
    (rounds : ℕ) (state : GreedyPayloadState) (limit : ℕ)
    (hroom : rounds < state.remaining.length)
    (hlimit : ∀ p ∈ state.remaining, p ≤ limit)
    (hdata : state.payload = read state.modulus) :
    ∃ final, runGreedyPayloadRounds active read rounds state = some final ∧
      final.remaining.length + rounds = state.remaining.length ∧
      final.remaining <+ state.remaining ∧
      final.payload = read final.modulus ∧
      state.modulus ∣ final.modulus ∧
      final.modulus ≤ state.modulus * limit^rounds := by
  induction rounds generalizing state with
  | zero => exact ⟨state, rfl, by simp, List.Sublist.refl _, hdata, dvd_rfl, by simp⟩
  | succ rounds ih =>
    have hs := greedyPayloadStep_spec active read state
    cases hstep : greedyPayloadStep active read state with
    | none =>
      rw [hstep] at hs
      simp [hs] at hroom
    | some output =>
      obtain ⟨p,next⟩ := output
      rw [hstep] at hs
      obtain ⟨hp, hmod, hremove, hlen, hnext, _⟩ := hs
      have hsub : next.remaining <+ state.remaining := hremove ▸ List.erase_sublist
      obtain ⟨final, hrun, hlength, hfinalSub, hfinalData, hdvd, hbound⟩ :=
        ih next (by omega) (fun q hq => hlimit q (hsub.subset hq)) hnext
      refine ⟨final, by simpa [runGreedyPayloadRounds, hstep] using hrun,
        by omega, hfinalSub.trans hsub, hfinalData, ?_, ?_⟩
      · exact (show state.modulus ∣ next.modulus by rw [hmod]; exact dvd_mul_right _ _).trans hdvd
      · calc
          final.modulus ≤ next.modulus * limit^rounds := hbound
          _ ≤ (state.modulus * limit) * limit^rounds := by
            rw [hmod]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hlimit p hp))
          _ = state.modulus * limit^(rounds+1) := by rw [pow_succ]; ac_rfl

/-- A successful executable update satisfies the same false-mass
inequality as the mathematical greedy selection. -/
theorem greedyPayloadStep_contract {W : Type*} (active : List ℕ) (read : ℕ → Array ℕ)
    (state final : GreedyPayloadState) (chosen : ℕ)
    (step : greedyPayloadStep active read state = some (chosen,final))
    (witnesses : Finset W) (gap : W → ℤ) (P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ state.remaining, p.Prime)
    (large : ∀ p ∈ state.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload active (read m) = totalWitnessCount witnesses gap m) :
    state.remaining.toFinset.card * (falseWitnesses witnesses gap final.modulus).card ≤
      cutoff * (falseWitnesses witnesses gap state.modulus).card := by
  have hs := greedyPayloadStep_spec active read state
  rw [step] at hs
  obtain ⟨_, hmod, _, _, hdata, hmin⟩ := hs
  rw [hmod]
  apply minimizingPrime_contract state.remaining.toFinset witnesses gap state.modulus P U cutoff
    hP next (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound chosen
  intro p hp
  have h := hmin p (List.mem_toFinset.mp hp)
  rwa [hdata, score, score, hmod] at h

/-- Iterate the contraction along the actual executable round states.
The ratio hypothesis is needed only for sublists reachable within the
round budget. -/
theorem runGreedyPayloadRounds_contract {W : Type*} (active : List ℕ) (read : ℕ → Array ℕ)
    (rounds : ℕ) (start final : GreedyPayloadState)
    (run : runGreedyPayloadRounds active read rounds start = some final)
    (witnesses : Finset W) (gap : W → ℤ) (P U cutoff : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ start.remaining, p.Prime) (large : ∀ p ∈ start.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload active (read m) = totalWitnessCount witnesses gap m)
    (ratio : ∀ pool : List ℕ, pool <+ start.remaining →
      start.remaining.length ≤ pool.length + rounds →
      (cutoff : ℝ) ≤ rate * pool.toFinset.card) :
    ((falseWitnesses witnesses gap final.modulus).card : ℝ) ≤
      rate^rounds * (falseWitnesses witnesses gap start.modulus).card := by
  induction rounds generalizing start with
  | zero =>
    have he : start = final := Option.some.inj run
    subst final
    simp
  | succ rounds ih =>
    cases hs : greedyPayloadStep active read start with
    | none => simp [runGreedyPayloadRounds, hs] at run
    | some result =>
      obtain ⟨p,state⟩ := result
      have tailRun : runGreedyPayloadRounds active read rounds state = some final := by
        simpa [runGreedyPayloadRounds, hs] using run
      have hspec := greedyPayloadStep_spec active read start
      rw [hs] at hspec
      obtain ⟨hp, _, hremove, hlen, _, _⟩ := hspec
      have hsub : state.remaining <+ start.remaining := hremove ▸ List.erase_sublist
      have htail := ih state tailRun
        (fun q hq => prime q (hsub.subset hq)) (fun q hq => large q (hsub.subset hq))
        (fun pool hp hlength => ratio pool (hp.trans hsub) (by omega))
      have step := greedyPayloadStep_contract active read start state p hs witnesses gap
        P U cutoff hP next prime large bound score
      have hpool : (0 : ℝ) < start.remaining.toFinset.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨p, List.mem_toFinset.mpr hp⟩
      have hstep : ((falseWitnesses witnesses gap state.modulus).card : ℝ) ≤
          rate * (falseWitnesses witnesses gap start.modulus).card := by
        apply le_of_mul_le_mul_left _ hpool
        calc
          _ ≤ (cutoff : ℝ) * (falseWitnesses witnesses gap start.modulus).card := by exact_mod_cast step
          _ ≤ (rate * start.remaining.toFinset.card) *
              (falseWitnesses witnesses gap start.modulus).card :=
            mul_le_mul_of_nonneg_right (ratio _ (List.Sublist.refl _) (by omega)) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ rate^rounds * (falseWitnesses witnesses gap state.modulus).card := htail
        _ ≤ rate^rounds * (rate * (falseWitnesses witnesses gap start.modulus).card) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hrate _)
        _ = _ := by rw [pow_succ]; ring

end APSPResearch

end

/-! ### merged from `EqualityStages` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

inductive Certificate where
  | yes
  | no
  | undecided
  deriving DecidableEq

def classifyTrial (pool cutoff minimum count : ℕ) : Certificate :=
  if minimum = 0 then .no
  else if cutoff * count < pool * minimum then .yes
  else .undecided

theorem classifyTrial_yes {pool cutoff minimum z f : ℕ}
    (bound : pool*minimum ≤ pool*z + cutoff*f)
    (h : classifyTrial pool cutoff minimum (z+f) = .yes) : 0 < z := by
  unfold classifyTrial at h
  split at h
  · contradiction
  · split at h
    next accept => exact trueCertificate_sound bound accept
    next => contradiction

theorem classifyTrial_no {pool cutoff minimum z f : ℕ}
    (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .no) : z = 0 := by
  unfold classifyTrial at h
  split at h
  next reject => exact falseCertificate_sound bound reject
  next => split at h <;> contradiction

theorem classifyTrial_charge {pool cutoff minimum z f : ℕ}
    (hcut : cutoff ≤ pool) (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .undecided) :
    pool-cutoff ≤ cutoff*f := by
  unfold classifyTrial at h
  split at h
  · contradiction
  next nonzero =>
    split at h
    · contradiction
    next undecided =>
      exact undecided_charge hcut bound (Nat.pos_of_ne_zero nonzero) (Nat.le_of_not_gt undecided)

structure EqualityState (I P : Type*) where
  active : Finset I
  marked : Finset P

namespace EqualityState

variable {I P : Type*} [DecidableEq P]

def next (pair : I → P) (classify : I → Certificate) (s : EqualityState I P) :
    EqualityState I P :=
  let marked := s.marked ∪ (s.active.filter fun i => classify i = .yes).image pair
  ⟨s.active.filter fun i => classify i = .undecided ∧ pair i ∉ marked, marked⟩

def Invariant (initial : Finset I) (pair : I → P) (z : I → ℕ)
    (s : EqualityState I P) : Prop :=
  s.active ⊆ initial ∧
  (∀ p ∈ s.marked, ∃ i ∈ initial, pair i = p ∧ 0 < z i) ∧
  (∀ i ∈ initial, 0 < z i → pair i ∈ s.marked ∨ i ∈ s.active)

omit [DecidableEq P] in
theorem initial_invariant (initial : Finset I) (pair : I → P) (z : I → ℕ) :
    Invariant initial pair z ⟨initial, ∅⟩ := by
  simp [Invariant]
  exact fun _ hi _ => hi

theorem next_invariant {initial : Finset I} {pair : I → P} {z : I → ℕ}
    {s : EqualityState I P} {classify : I → Certificate}
    (h : Invariant initial pair z s)
    (yes : ∀ i ∈ s.active, classify i = .yes → 0 < z i)
    (no : ∀ i ∈ s.active, classify i = .no → z i = 0) :
    Invariant initial pair z (next pair classify s) := by
  obtain ⟨sub, sound, complete⟩ := h
  refine ⟨fun i hi => sub (Finset.mem_filter.mp hi).1, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with old | newMarked
    · exact sound p old
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp newMarked
      have mem := Finset.mem_filter.mp hi
      exact ⟨i, sub mem.1, rfl, yes i mem.1 mem.2⟩
  · intro i hi hz
    rcases complete i hi hz with old | active
    · exact Or.inl (Finset.mem_union_left _ old)
    · by_cases marked : pair i ∈ (next pair classify s).marked
      · exact Or.inl marked
      · right
        apply Finset.mem_filter.mpr
        refine ⟨active, ?_, marked⟩
        cases state : classify i
        · exact (marked (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨active, state⟩, rfl⟩))).elim
        · exact ((Nat.ne_of_gt hz) (no i active state)).elim
        · rfl

omit [DecidableEq P] in
theorem answer_exact {initial : Finset I} {pair : I → P} {z : I → ℕ}
    {s : EqualityState I P} (h : Invariant initial pair z s) (empty : s.active = ∅) (p : P) :
    p ∈ s.marked ↔ ∃ i ∈ initial, pair i = p ∧ 0 < z i := by
  refine ⟨h.2.1 p, ?_⟩
  rintro ⟨i, hi, rfl, hz⟩
  simpa [empty] using h.2.2 i hi hz

def run (pair : I → P) (trial : ℕ → EqualityState I P → I → Certificate)
    (initial : Finset I) : ℕ → EqualityState I P
  | 0 => ⟨initial, ∅⟩
  | j+1 => let s := run pair trial initial j; next pair (trial j s) s

/-- The actual transition can only retain undecided incidences. Their
charges are bounded by the false mass of the original active list. -/
theorem next_charge (s : EqualityState I P) (pair : I → P)
    (pool cutoff : ℕ) (minimum z f : I → ℕ) (hcut : cutoff ≤ pool)
    (bounds : ∀ i ∈ s.active, z i ≤ minimum i) :
    let t := next pair (fun i => classifyTrial pool cutoff (minimum i) (z i + f i)) s
    t.active.card * (pool-cutoff) ≤ cutoff * ∑ i ∈ s.active, f i := by
  dsimp only
  set t := next pair (fun i => classifyTrial pool cutoff (minimum i) (z i + f i)) s
  have sub : t.active ⊆ s.active := fun _ hi => (Finset.mem_filter.mp hi).1
  have h := survivor_charge t.active f pool cutoff (fun i hi =>
    classifyTrial_charge hcut (bounds i (sub hi)) (Finset.mem_filter.mp hi).2.1)
  exact h.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _)))

/-- Any implementation supplying sound stage certificates and the per-stage
halving bound yields all exact answers after the logarithmic stage budget. -/
theorem run_exact (initial : Finset I) (pair : I → P) (z : I → ℕ)
    (trial : ℕ → EqualityState I P → I → Certificate)
    (yes : ∀ j i, i ∈ (run pair trial initial j).active →
      trial j (run pair trial initial j) i = .yes → 0 < z i)
    (no : ∀ j i, i ∈ (run pair trial initial j).active →
      trial j (run pair trial initial j) i = .no → z i = 0)
    (half : ∀ j < Nat.log 2 initial.card + 1,
      2*(run pair trial initial (j+1)).active.card ≤ (run pair trial initial j).active.card)
    (p : P) :
    p ∈ (run pair trial initial (Nat.log 2 initial.card + 1)).marked ↔
      ∃ i ∈ initial, pair i = p ∧ 0 < z i := by
  have inv : ∀ j, Invariant initial pair z (run pair trial initial j) := by
    intro j
    induction j with
    | zero => exact initial_invariant initial pair z
    | succ j ih => exact next_invariant ih (yes j) (no j)
  have empty := halvingStages_log_budget (fun j => (run pair trial initial j).active.card) half
  exact answer_exact (inv _) (Finset.card_eq_zero.mp empty) p

/-- In a single concrete update, the modular trial bounds preserve correctness
and the stage contraction supplies the list-size bound. -/
theorem classifiedNext (initial : Finset I) (pair : I → P)
    (s : EqualityState I P) (minimum z f : I → ℕ)
    (mass pool : ℕ → ℕ) (cutoff rounds blockSize : ℕ) (rate : ℝ)
    (inv : Invariant initial pair z s)
    (lower : ∀ i ∈ s.active, z i ≤ minimum i)
    (upper : ∀ i ∈ s.active,
      pool rounds * minimum i ≤ pool rounds*z i + cutoff*f i)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2)
    (hpool : ∀ j ≤ rounds, 0 < pool j)
    (ratio : ∀ j ≤ rounds, (cutoff : ℝ) ≤ rate * pool j)
    (step : ∀ j < rounds, pool j * mass (j+1) ≤ cutoff * mass j)
    (first : mass 0 ≤ blockSize * s.active.card)
    (last : (∑ i ∈ s.active, f i) = mass rounds)
    (enough : 4*(blockSize : ℝ)*rate^(rounds+1) ≤ 1) :
    let t := next pair (fun i => classifyTrial (pool rounds) cutoff (minimum i) (z i + f i)) s
    Invariant initial pair z t ∧ 2*t.active.card ≤ s.active.card := by
  dsimp only
  refine ⟨next_invariant inv (fun i hi => classifyTrial_yes (upper i hi))
    (fun i hi => classifyTrial_no (lower i hi)), ?_⟩
  have hp : (0 : ℝ) ≤ pool rounds := by positivity
  have hcut : cutoff ≤ pool rounds := by
    exact_mod_cast (show (cutoff : ℝ) ≤ pool rounds by
      linarith only [ratio rounds le_rfl, mul_le_mul_of_nonneg_right hhalf hp, hp])
  have charge := next_charge s pair (pool rounds) cutoff minimum z f hcut lower
  dsimp only at charge
  rw [last] at charge
  exact certificationStage_halves mass pool cutoff rounds _ _ blockSize rate
    hrate hhalf hpool ratio step first charge enough

end EqualityState
end APSPResearch

end

/-! ### merged from `FinalTrial` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- The final certificate uses the smallest modular count over the unused primes. -/
def trialMinimum {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) : ℕ :=
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  score (choosePrime pool score hne)

/-- Scan one whole oracle payload per unused prime, keeping a vector
of pointwise minima. The initial vector can use the block-size cap. -/
def scanTrialMinima {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) : Vector ℕ cells :=
  trials.foldl (fun minima p =>
    let counts := read p
    Vector.ofFn fun i => min (minima.get i) (counts.get i)) initial

private theorem scanTrialMinima_get {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) (i : Fin cells) :
    (scanTrialMinima trials read initial).get i =
      trials.foldl (fun m p => min m ((read p).get i)) (initial.get i) := by
  induction trials generalizing initial with
  | nil => rfl
  | cons p rest ih =>
    unfold scanTrialMinima
    simp only [List.foldl_cons]
    rw [← scanTrialMinima, ih]
    have h : (Vector.ofFn fun j => min (initial.get j) ((read p).get j)).get i =
        min (initial.get i) ((read p).get i) := by
      change (Vector.ofFn fun j => min (initial.get j) ((read p).get j))[i.val] = _
      simp
    rw [h]

theorem scanTrialMinima_correct {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i) :
    (scanTrialMinima trials read initial).get i =
      trialMinimum trials.toFinset hne witnesses gap m := by
  rw [scanTrialMinima_get]
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let best := choosePrime trials.toFinset score hne
  have hb := choosePrime_spec trials.toFinset score hne
  have inList : best ∈ trials := List.mem_toFinset.mp hb.1
  have foldSpec (l : List ℕ) (a : ℕ) :
      let result := l.foldl (fun v p => min v ((read p).get i)) a
      result ≤ a ∧ (∀ p ∈ l, result ≤ (read p).get i) ∧
        (score best ≤ a → (∀ p ∈ l, score best ≤ (read p).get i) → score best ≤ result) := by
    induction l generalizing a with
    | nil => simp
    | cons p rest ih =>
      dsimp only
      rw [List.foldl_cons]
      obtain ⟨h₁,h₂,h₃⟩ := ih (min a ((read p).get i))
      refine ⟨h₁.trans (min_le_left _ _), ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h₁.trans (min_le_right _ _)
        · exact h₂ _ hq
      · intro ha hall
        exact h₃ (le_min ha (hall _ List.mem_cons_self))
          (fun q hq => hall q (List.mem_cons_of_mem _ hq))
  obtain ⟨_, upper, lower⟩ := foldSpec trials (initial.get i)
  change _ = score best
  apply le_antisymm
  · exact (upper best inList).trans_eq (correct best inList)
  · apply lower cap
    intro p hp
    rw [correct p hp]
    exact hb.2 p (List.mem_toFinset.mpr hp)

/-- The prime cutoff and actual modular counts discharge both count
hypotheses needed by the equality state transition. -/
theorem trialMinimum_bounds {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let mu := trialMinimum pool hne witnesses gap m
    exactWitnessCount witnesses gap ≤ mu ∧
      pool.card * mu ≤ pool.card * exactWitnessCount witnesses gap +
        cutoff * (falseWitnesses witnesses gap m).card := by
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let p := choosePrime pool score hne
  change exactWitnessCount witnesses gap ≤ score p ∧
    pool.card * score p ≤ pool.card * exactWitnessCount witnesses gap +
      cutoff * (falseWitnesses witnesses gap m).card
  have eq : score p = exactWitnessCount witnesses gap +
      (falseWitnesses witnesses gap (m*p)).card :=
    totalWitnessCount_split witnesses gap _
  have contraction := greedyPrime_contract pool hne witnesses gap m P U cutoff
    hP next prime large bound
  change pool.card * (falseWitnesses witnesses gap (m*p)).card ≤ _ at contraction
  rw [eq, Nat.mul_add]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left contraction _⟩

/-- A computable classifier stated entirely in terms of modular counts. -/
def certifyIncidence {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m cutoff : ℕ) : Certificate :=
  classifyTrial pool.card cutoff (trialMinimum pool hne witnesses gap m)
    (totalWitnessCount witnesses gap m)

theorem certifyIncidence_sound {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let c := certifyIncidence pool hne witnesses gap m cutoff
    (c = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (c = .no → exactWitnessCount witnesses gap = 0) := by
  obtain ⟨lower, upper⟩ := trialMinimum_bounds pool hne witnesses gap m P U cutoff
    hP next prime large bound
  dsimp [certifyIncidence]
  rw [totalWitnessCount_split]
  exact ⟨classifyTrial_yes upper, classifyTrial_no lower⟩

/-- Use the streamed minima and the stored winning payload to classify
one cell. The caller can reuse the same two vectors for all active cells. -/
theorem scannedTrialClassification {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial previous : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i)
    (old : previous.get i = totalWitnessCount witnesses gap m)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ trials.toFinset.card)
    (prime : ∀ p ∈ trials.toFinset, p.Prime) (large : ∀ p ∈ trials.toFinset, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let certificate := classifyTrial trials.toFinset.card cutoff
      ((scanTrialMinima trials read initial).get i) (previous.get i)
    (certificate = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (certificate = .no → exactWitnessCount witnesses gap = 0) ∧
      (certificate = .undecided →
        trials.toFinset.card-cutoff ≤ cutoff*(falseWitnesses witnesses gap m).card) := by
  dsimp only
  rw [scanTrialMinima_correct trials hne read initial i witnesses gap m correct cap,
    old, totalWitnessCount_split]
  obtain ⟨hlower, hupper⟩ := trialMinimum_bounds trials.toFinset hne witnesses gap m P U cutoff
    hP next prime large bound
  exact ⟨classifyTrial_yes hupper, classifyTrial_no hlower, classifyTrial_charge hcut hlower⟩

/-- Run the certification scan against the winning modulus and its saved
payload. The remaining prime list is duplicate-free when drawn from the sieve. -/
def certifyGreedyPayload (cells cap cutoff : ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Vector Certificate cells :=
  let minima := scanTrialMinima state.remaining
    (fun p => Vector.ofFn fun i => (read (state.modulus*p))[i.val]?.getD 0)
    (Vector.replicate cells cap)
  Vector.ofFn fun i => classifyTrial state.remaining.length cutoff
    (minima.get i) (state.payload[i.val]?.getD 0)

theorem certifyGreedyPayload_sound {W : Type*} (cells cap cutoff : ℕ)
    (read : ℕ → Array ℕ) (state : GreedyPayloadState) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (P U : ℕ)
    (hne : state.remaining.toFinset.Nonempty) (distinct : state.remaining.Nodup)
    (stored : state.payload = read state.modulus)
    (correct : ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount witnesses gap m)
    (hcap : witnesses.card ≤ cap)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ p ∈ state.remaining, p.Prime) (large : ∀ p ∈ state.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let c := (certifyGreedyPayload cells cap cutoff read state).get i
    (c = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (c = .no → exactWitnessCount witnesses gap = 0) ∧
      (c = .undecided →
        state.remaining.length-cutoff ≤ cutoff*(falseWitnesses witnesses gap state.modulus).card) := by
  let asVector := fun a : Array ℕ => Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0
  have get (a : Array ℕ) : (asVector a).get i = a[i.val]?.getD 0 := by
    change (Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0)[i.val] = _
    simp
  have hlength : state.remaining.toFinset.card = state.remaining.length :=
    List.toFinset_card_of_nodup distinct
  have hlimit (m : ℕ) : totalWitnessCount witnesses gap m ≤ witnesses.card := by
    unfold totalWitnessCount
    rw [← Finset.card_filter]
    exact Finset.card_filter_le _ _
  have hi : (Vector.replicate cells cap).get i = cap := by
    change (Vector.replicate cells cap)[i.val] = _
    simp
  have h := scannedTrialClassification state.remaining hne
    (fun p => asVector (read (state.modulus*p))) (Vector.replicate cells cap)
    (asVector state.payload) i witnesses gap state.modulus P U cutoff
    (fun p _ => (get _).trans (correct _))
    (by rw [hi]; exact (hlimit _).trans hcap)
    (by rw [get, stored, correct]) hP next (by rwa [hlength])
    (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound
  have hget :
      (certifyGreedyPayload cells cap cutoff read state).get i =
        classifyTrial state.remaining.length cutoff
          ((scanTrialMinima state.remaining (fun p => asVector (read (state.modulus*p)))
            (Vector.replicate cells cap)).get i) (state.payload[i.val]?.getD 0) := by
    change (certifyGreedyPayload cells cap cutoff read state)[i.val] = _
    simp [certifyGreedyPayload, asVector]
  simpa only [hget, hlength, get] using h

/-- One stage consumes the greedy rounds' saved state directly. -/
def runGreedyCertification (cells cap cutoff rounds : ℕ) (active : List ℕ)
    (read : ℕ → Array ℕ) (start : GreedyPayloadState) : Option (Vector Certificate cells) :=
  (runGreedyPayloadRounds active read rounds start).map (certifyGreedyPayload cells cap cutoff read)

theorem runGreedyCertification_sound {W : Type*} (cells cap cutoff rounds : ℕ)
    (active : List ℕ) (read : ℕ → Array ℕ) (start : GreedyPayloadState)
    (i : Fin cells) (witnesses : Finset W) (gap : W → ℤ) (P U : ℕ)
    (hroom : rounds < start.remaining.length)
    (hsize : cutoff + rounds ≤ start.remaining.length)
    (distinct : start.remaining.Nodup) (stored : start.payload = read start.modulus)
    (correct : ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount witnesses gap m)
    (hcap : witnesses.card ≤ cap) (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ start.remaining, p.Prime)
    (large : ∀ p ∈ start.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    ∃ output, runGreedyCertification cells cap cutoff rounds active read start = some output ∧
      (output.get i = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (output.get i = .no → exactWitnessCount witnesses gap = 0) := by
  obtain ⟨final, hrun, hlen, hsub, hdata, _, _⟩ :=
    runGreedyPayloadRounds_spec active read rounds start start.remaining.sum hroom
      (fun p hp => List.le_sum_of_mem hp) stored
  have hne : final.remaining.toFinset.Nonempty := by
    cases h : final.remaining with
    | nil =>
      simp only [h, List.length_nil, zero_add] at hlen
      omega
    | cons p rest =>
      refine ⟨p, List.mem_toFinset.mpr ?_⟩
      exact List.mem_cons_self
  have h := certifyGreedyPayload_sound cells cap cutoff read final i witnesses gap P U
    hne (distinct.sublist hsub) hdata correct hcap hP next (by omega)
    (fun p hp => prime p (hsub.subset hp)) (fun p hp => large p (hsub.subset hp)) bound
  exact ⟨_, by simp [runGreedyCertification, hrun], h.1, h.2.1⟩

/-- The tagged false mass used by the greedy loop is the sum of the
individual incidence masses charged by final certification. -/
theorem taggedFalseWitnesses_card {I W : Type*} [DecidableEq W]
    (active : Finset I) (witnesses : I → Finset W) (gap : I → W → ℤ) (m : ℕ) :
    (falseWitnesses (active.sigma witnesses) (fun p => gap p.1 p.2) m).card =
      ∑ i ∈ active, (falseWitnesses (witnesses i) (gap i) m).card := by
  simp only [falseWitnesses, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_sigma]

/-- When its greedy rounds reduce the tagged false mass, the executable
certification scan leaves at most half the active incidences undecided. -/
theorem certifyGreedyPayload_halves {W : Type*} [DecidableEq W]
    (cells cap cutoff rounds : ℕ) (read : ℕ → Array ℕ)
    (start final : GreedyPayloadState) (active : Finset (Fin cells))
    (activeList : List ℕ) (run : runGreedyPayloadRounds activeList read rounds start = some final)
    (witnesses : Fin cells → Finset W) (gap : Fin cells → W → ℤ)
    (P U : ℕ) (rate : ℝ) (hP : 0 < P) (next : U < P^(cutoff+1))
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2)
    (prime : ∀ p ∈ start.remaining, p.Prime) (large : ∀ p ∈ start.remaining, P ≤ p)
    (bound : ∀ i ∈ active, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload activeList (read m) =
      totalWitnessCount (active.sigma witnesses) (fun p => gap p.1 p.2) m)
    (correct : ∀ i ∈ active, ∀ m,
      (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m)
    (hcap : ∀ i ∈ active, (witnesses i).card ≤ cap)
    (hroom : rounds < start.remaining.length)
    (distinct : start.remaining.Nodup) (stored : start.payload = read start.modulus)
    (ratio : ∀ pool : List ℕ, List.Sublist pool start.remaining →
      start.remaining.length ≤ pool.length + rounds →
      (cutoff : ℝ) ≤ rate * pool.toFinset.card)
    (enough : 4*(cap : ℝ)*rate^(rounds+1) ≤ 1) :
    let certificates := certifyGreedyPayload cells cap cutoff read final
    2 * (active.filter fun i => certificates.get i = .undecided).card ≤ active.card := by
  obtain ⟨result, hrun, hlen, hsub, hdata, _, _⟩ :=
    runGreedyPayloadRounds_spec activeList read rounds start start.remaining.sum hroom
      (fun p hp => List.le_sum_of_mem hp) stored
  have he : result = final := Option.some.inj (hrun.symm.trans run)
  subst result
  dsimp only
  let mass := fun m => (falseWitnesses (active.sigma witnesses) (fun p => gap p.1 p.2) m).card
  let survivors := active.filter fun i => (certifyGreedyPayload cells cap cutoff read final).get i =
    .undecided
  have hdecay : (mass final.modulus : ℝ) ≤ rate^rounds * mass start.modulus :=
    runGreedyPayloadRounds_contract activeList read rounds start final run (active.sigma witnesses)
      (fun p => gap p.1 p.2) P U cutoff rate hrate hP next prime large
      (fun w hw => bound w.1 (Finset.mem_sigma.mp hw).1 w.2 (Finset.mem_sigma.mp hw).2) score ratio
  have hlen' : final.remaining.toFinset.card = final.remaining.length :=
    List.toFinset_card_of_nodup (distinct.sublist hsub)
  have hpos : 0 < final.remaining.toFinset.card := by omega
  have hr := ratio _ hsub (by omega)
  have hcut : cutoff ≤ final.remaining.length := by
    rw [hlen'] at hr
    have h := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ final.remaining.length by positivity)
    exact_mod_cast (show (cutoff : ℝ) ≤ final.remaining.length by linarith)
  have hcharge : survivors.card * (final.remaining.length-cutoff) ≤ cutoff * mass final.modulus := by
    rw [show mass final.modulus = ∑ i ∈ active,
      (falseWitnesses (witnesses i) (gap i) final.modulus).card from taggedFalseWitnesses_card ..]
    have hc := survivor_charge survivors
      (fun i => (falseWitnesses (witnesses i) (gap i) final.modulus).card)
      final.remaining.length cutoff (fun i hi => by
        have ha := (Finset.mem_filter.mp hi).1
        exact (certifyGreedyPayload_sound cells cap cutoff read final i (witnesses i) (gap i) P U
          (Finset.card_pos.mp hpos) (distinct.sublist hsub) hdata (correct i ha) (hcap i ha)
          hP next hcut (fun p hp => prime p (hsub.subset hp))
          (fun p hp => large p (hsub.subset hp)) (bound i ha)).2.2 (Finset.mem_filter.mp hi).2)
    exact hc.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hinit : mass start.modulus ≤ cap*active.card := by
    rw [show mass start.modulus = ∑ i ∈ active,
      (falseWitnesses (witnesses i) (gap i) start.modulus).card from taggedFalseWitnesses_card ..]
    calc
      _ ≤ ∑ _i ∈ active, cap := Finset.sum_le_sum (fun i hi =>
        (Finset.card_filter_le _ _).trans (hcap i hi))
      _ = _ := by simp [Nat.mul_comm]
  exact certificationDecay_halves (mass start.modulus) (mass final.modulus)
    final.remaining.length cutoff rounds active.card survivors.card cap rate hrate hhalf
    (by omega) (by simpa only [hlen'] using hr) hdecay hinit hcharge enough

/-- Initialize the executable stage at modulus one using the verified
sieve interval and the computable per-gap trial cutoff. -/
def scheduledGreedyCertification {cells : ℕ} (threshold U gapBits cap rounds : ℕ)
    (active : Finset (Fin cells)) (read : ℕ → Array ℕ) : Option (Vector Certificate cells) :=
  let P := foldedPrimePoolStart threshold gapBits cap (rounds+1)
  runGreedyCertification cells cap (Nat.log P U) rounds ((active.sort (· ≤ ·)).map Fin.val) read
    ⟨1, foldedPrimePoolList P, read 1⟩

theorem scheduledGreedyCertification_spec {W : Type*} [DecidableEq W] (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
      ∀ {cells : ℕ} (U gapBits cap : ℕ) (hU : 0 < U) (hcap : 0 < cap),
        Real.log U ≤ 4*c*gapBits →
        ∀ (active : Finset (Fin cells)) (read : ℕ → Array ℕ)
          (witnesses : Fin cells → Finset W) (gap : Fin cells → W → ℤ),
        (∀ i ∈ active, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ U) →
        (∀ m, scoreTrialPayload ((active.sort (· ≤ ·)).map Fin.val) (read m) =
          totalWitnessCount (active.sigma witnesses) (fun p => gap p.1 p.2) m) →
        (∀ i ∈ active, ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m) →
        (∀ i ∈ active, (witnesses i).card ≤ cap) →
        ∃ output, scheduledGreedyCertification threshold U gapBits cap rounds active read = some output ∧
          2 * (active.filter fun i => output.get i = .undecided).card ≤ active.card ∧
          ∀ i ∈ active, (output.get i = .yes → 0 < exactWitnessCount (witnesses i) (gap i)) ∧
            (output.get i = .no → exactWitnessCount (witnesses i) (gap i) = 0) := by
  obtain ⟨c, hc, threshold, ht, schedule⟩ := foldedPrimeStage_listBounds rounds
  refine ⟨c, hc, threshold, ht, ?_⟩
  intro cells U gapBits cap hU hcap hbits active read witnesses gap bound score correct capBound
  let P := foldedPrimePoolStart threshold gapBits cap (rounds+1)
  let start : GreedyPayloadState := ⟨1, foldedPrimePoolList P, read 1⟩
  let indices := (active.sort (· ≤ ·)).map Fin.val
  let cutoff := Nat.log P U
  let rate : ℝ := 1/(rationalPowerBlockSize (4*cap) 1 (rounds+1) : ℝ)
  obtain ⟨hroom, distinct, hr, hhalf, enough, ratio⟩ := schedule U gapBits cap hU hcap hbits
  have hP : 0 < P := by unfold P foldedPrimePoolStart; positivity
  change rounds < start.remaining.length at hroom
  have hPt : threshold ≤ P :=
    (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)
  have next : U < P^(cutoff+1) := Nat.lt_pow_succ_log_self (by omega) U
  have prim (p : ℕ) (hp : p ∈ start.remaining) := (mem_foldedPrimePoolList hP).1 hp
  obtain ⟨final, run, hlen, hsub, hdata, _, _⟩ :=
    runGreedyPayloadRounds_spec indices read rounds start (2*P) hroom
      (fun p hp => (prim p hp).2.2.le) rfl
  let output := certifyGreedyPayload cells cap cutoff read final
  refine ⟨output, ?_, ?_, ?_⟩
  · change runGreedyCertification cells cap cutoff rounds indices read start = some output
    simp [runGreedyCertification, run, output]
  · exact certifyGreedyPayload_halves cells cap cutoff rounds read start final active indices run
      witnesses gap P U rate hP next hr hhalf (fun p hp => (prim p hp).1)
      (fun p hp => (prim p hp).2.1) bound score correct capBound hroom distinct rfl ratio enough
  · intro i hi
    have hnd := distinct.sublist hsub
    have hlen' : final.remaining.toFinset.card = final.remaining.length :=
      List.toFinset_card_of_nodup hnd
    have hpos : 0 < final.remaining.toFinset.card := by omega
    have hratio : (cutoff : ℝ) ≤ rate * final.remaining.toFinset.card :=
      ratio _ hsub (show start.remaining.length ≤ final.remaining.length+rounds by omega)
    have hlimit : cutoff ≤ final.remaining.length := by
      rw [hlen'] at hratio
      have h := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ final.remaining.length by positivity)
      exact_mod_cast (show (cutoff : ℝ) ≤ final.remaining.length by linarith)
    have h := certifyGreedyPayload_sound cells cap cutoff read final i (witnesses i) (gap i)
      P U (Finset.card_pos.mp hpos) hnd hdata (correct i hi) (capBound i hi) hP next hlimit
      (fun p hp => (prim p (hsub.subset hp)).1)
      (fun p hp => (prim p (hsub.subset hp)).2.1) (bound i hi)
    exact ⟨h.1, h.2.1⟩

/-- Execute one shared certification scan at each stage before updating
the active incidences and marked pairs. -/
def runScheduledEquality {cells : ℕ} {Pair : Type*} [DecidableEq Pair]
    (threshold U gapBits cap rounds : ℕ) (pair : Fin cells → Pair)
    (read : ℕ → Array ℕ) (initial : Finset (Fin cells)) :
    ℕ → EqualityState (Fin cells) Pair
  | 0 => ⟨initial, ∅⟩
  | stages+1 =>
    let state := runScheduledEquality threshold U gapBits cap rounds pair read initial stages
    match scheduledGreedyCertification threshold U gapBits cap rounds state.active read with
    | none => state
    | some output => state.next pair output.get

theorem runScheduledEquality_exact {W Pair : Type*} [DecidableEq W] [DecidableEq Pair]
    (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
    ∀ {cells : ℕ} (U gapBits cap : ℕ), 0 < U → 0 < cap → Real.log U ≤ 4*c*gapBits →
      ∀ (pair : Fin cells → Pair) (read : ℕ → Array ℕ) (initial : Finset (Fin cells))
        (witnesses : Fin cells → Finset W) (gap : Fin cells → W → ℤ),
      (∀ i ∈ initial, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ U) →
      (∀ active ⊆ initial, ∀ m, scoreTrialPayload ((active.sort (· ≤ ·)).map Fin.val) (read m) =
        totalWitnessCount (active.sigma witnesses) (fun p => gap p.1 p.2) m) →
      (∀ i ∈ initial, ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m) →
      (∀ i ∈ initial, (witnesses i).card ≤ cap) →
      ∀ p, p ∈ (runScheduledEquality threshold U gapBits cap rounds pair read initial
        (Nat.log 2 initial.card+1)).marked ↔
          ∃ i ∈ initial, pair i = p ∧ 0 < exactWitnessCount (witnesses i) (gap i) := by
  obtain ⟨c, hc, threshold, ht, stageSpec⟩ := scheduledGreedyCertification_spec (W := W) rounds
  refine ⟨c, hc, threshold, ht, ?_⟩
  intro cells U gapBits cap hU hcap hbits pair read initial witnesses gap bound score correct capBound p
  let run := runScheduledEquality threshold U gapBits cap rounds pair read initial
  let z := fun i => exactWitnessCount (witnesses i) (gap i)
  have transition (j : ℕ) (inv : (run j).Invariant initial pair z) :
      (run (j+1)).Invariant initial pair z ∧ 2*(run (j+1)).active.card ≤ (run j).active.card := by
    obtain ⟨output, hstage, hhalf, hsound⟩ := stageSpec U gapBits cap hU hcap hbits
      (run j).active read witnesses gap
      (fun i hi => bound i (inv.1 hi)) (score _ inv.1)
      (fun i hi => correct i (inv.1 hi)) (fun i hi => capBound i (inv.1 hi))
    have heq : run (j+1) = (run j).next pair output.get := by
      change (match scheduledGreedyCertification threshold U gapBits cap rounds (run j).active read with
        | none => run j
        | some result => (run j).next pair result.get) = _
      rw [hstage]
    rw [heq]
    refine ⟨EqualityState.next_invariant inv (fun i hi => (hsound i hi).1)
      (fun i hi => (hsound i hi).2), ?_⟩
    apply le_trans _ hhalf
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ha, ho, _⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ha,ho⟩
  have inv (j : ℕ) : (run j).Invariant initial pair z := by
    induction j with
    | zero => exact EqualityState.initial_invariant initial pair z
    | succ j ih => exact (transition j ih).1
  have hempty := halvingStages_log_budget (fun j => (run j).active.card)
    (fun j _ => (transition j (inv j)).2)
  exact EqualityState.answer_exact (inv _) (Finset.card_eq_zero.mp hempty) p

end APSPResearch

end

/-! ### merged from `GoodLocators` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators Matrix

/-- Completion probability for independent binary columns in a square restriction. -/
noncomputable def binaryBasisProbability (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (1/2 : ℝ)^(i+1))

private theorem binaryBasis_tail (n : ℕ) :
    3/4 + (1/4 : ℝ)*(1/2)^n ≤ ∏ i ∈ Finset.range n, (1 - (1/2 : ℝ)^(i+3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    have hp' : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht : 0 ≤ 1-(1/2 : ℝ)^(n+3) := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Finset.prod_range_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih ht)
    rw [pow_succ (1/2 : ℝ), pow_add (1/2 : ℝ) n 3]
    norm_num
    nlinarith only [hp,hp',mul_nonneg hp (sub_nonneg.mpr hp')]

/-- The uniform lower bound used for each of the two binary restrictions. -/
theorem binaryBasisProbability_lower (n : ℕ) : (9/32 : ℝ) ≤ binaryBasisProbability n := by
  rcases n with _ | _ | n
  · norm_num [binaryBasisProbability]
  · norm_num [binaryBasisProbability, Finset.prod_range_succ]
  · unfold binaryBasisProbability
    rw [show n+1+1 = 2+n by omega, Finset.prod_range_add]
    have htail := binaryBasis_tail n
    simp only [Nat.add_comm 2] at *
    rw [show (∏ i ∈ Finset.range 2, (1-(1/2 : ℝ)^(i+1))) = 3/8 by
      norm_num [Finset.prod_range_succ]]
    simp only [show ∀ i : ℕ, i + 2 + 1 = i + 3 by omega]
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    linarith only [htail,hp]

/-- The exact fraction of square binary matrices that are invertible. -/
theorem binaryMatrix_invertible_fraction (n : ℕ) :
    (Nat.card (Matrix (Fin n) (Fin n) (ZMod 2))ˣ : ℝ) / ((2 : ℝ)^n)^n = binaryBasisProbability n := by
  rw [Matrix.card_GL_field, ZMod.card, Nat.cast_prod]
  have hden : (∏ _i : Fin n, (2 : ℝ)^n) = ((2 : ℝ)^n)^n := by simp
  rw [← hden, ← Finset.prod_div_distrib]
  unfold binaryBasisProbability
  rw [← Fin.prod_univ_eq_prod_range]
  apply Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin n))
  intro i
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by positivity : (2 : ℝ)^n ≠ 0)]
  congr 1
  have hrev : n = i.val + ((Fin.revPerm i).val+1) := by
    change n = i.val + (i.rev.val + 1)
    rw [Fin.val_rev]
    omega
  have hp : (2 : ℝ)^n = (2 : ℝ)^i.val * (2 : ℝ)^((Fin.revPerm i).val+1) :=
    (congrArg (fun t : ℕ => (2 : ℝ)^t) hrev).trans (pow_add _ _ _)
  rw [div_pow, one_pow, hp, div_mul_cancel_left₀ (by positivity : (2 : ℝ)^i.val ≠ 0)]
  rw [one_div]

/-- Finite double counting selects a candidate attaining at least the
per-locator lower fraction. -/
theorem goodLocators_average {U L : Type*} [Fintype U] [Nonempty U]
    (locators : Finset L) (good : U → L → Bool) (fraction : ℝ)
    (cover : ∀ locator ∈ locators,
      fraction * Fintype.card U ≤ ∑ u : U, if good u locator then (1 : ℝ) else 0) :
    ∃ u : U, fraction * locators.card ≤ (locators.filter (fun l => good u l)).card := by
  classical
  let score (u : U) := ∑ l ∈ locators, if good u l then (1 : ℝ) else 0
  obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty score
  have hcover := Finset.sum_le_sum cover
  rw [Finset.sum_comm] at hcover
  have hupper : (∑ v : U, score v) ≤ ∑ _v : U, score u := Finset.sum_le_sum fun v hv =>
    (Finset.le_sup' score hv).trans_eq he
  have hsum : fraction * locators.card * Fintype.card U ≤ score u * Fintype.card U := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcover hupper
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcover.trans hupper
  have hpos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  refine ⟨u, ?_⟩
  have hs : score u = ((locators.filter (fun l => good u l)).card : ℝ) := by
    simp [score, Finset.sum_boole]
  rw [← hs]
  exact (mul_le_mul_iff_left₀ hpos).mp hsum

/-- Independent families of restrictions retain the product of their two
per-locator density bounds. -/
theorem twoGoodLocators_average {U V L : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] (locators : Finset L) (goodU : U → L → Bool) (goodV : V → L → Bool)
    (coverU : ∀ l ∈ locators, (9/32 : ℝ)*Fintype.card U ≤
      ∑ u : U, if goodU u l then (1 : ℝ) else 0)
    (coverV : ∀ l ∈ locators, (9/32 : ℝ)*Fintype.card V ≤
      ∑ v : V, if goodV v l then (1 : ℝ) else 0) :
    ∃ u v, (81/1024 : ℝ)*locators.card ≤
      (locators.filter fun l => goodU u l && goodV v l).card := by
  have hcover (l : L) (hl : l ∈ locators) :
      (81/1024 : ℝ)*Fintype.card (U × V) ≤
        ∑ uv : U × V, if goodU uv.1 l && goodV uv.2 l then (1 : ℝ) else 0 := by
    have he (u : U) (v : V) :
        (if goodU u l && goodV v l then (1 : ℝ) else 0) =
          (if goodU u l then 1 else 0)*(if goodV v l then 1 else 0) := by
      cases goodU u l <;> cases goodV v l <;> simp
    rw [Fintype.sum_prod_type]
    simp only [he, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.card_prod, Nat.cast_mul]
    calc
      _ = ((9/32 : ℝ)*Fintype.card U)*((9/32 : ℝ)*Fintype.card V) := by ring
      _ ≤ _ := mul_le_mul (coverU l hl) (coverV l hl) (by positivity) (by positivity)
  obtain ⟨⟨u,v⟩,huv⟩ := goodLocators_average locators
    (fun uv : U × V => fun l => goodU uv.1 l && goodV uv.2 l) _ hcover
  exact ⟨u,v,huv⟩

/-- Splitting columns into a selected square and a free complement. -/
def binaryColumnSplit {C D : Type*} {n : ℕ} (e : Fin n ⊕ D ≃ C) :
    Matrix (Fin n) C (ZMod 2) ≃
      Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) D (ZMod 2) where
  toFun M := ⟨fun i j => M i (e (.inl j)), fun i j => M i (e (.inr j))⟩
  invFun p := fun i j => Sum.elim (p.1 i) (p.2 i) (e.symm j)
  left_inv M := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective j
    cases a <;> simp
  right_inv p := by
    apply Prod.ext <;> ext i j <;> simp

noncomputable def goodRestriction {C D : Type*} {n : ℕ} (e : Fin n ⊕ D ≃ C)
    (M : Matrix (Fin n) C (ZMod 2)) : Bool := by
  classical
  exact decide (IsUnit (binaryColumnSplit e M).1)

/-- Split the encoder's matrix-vector product into the retained coordinates
and the contribution of the fixed complementary coordinates. -/
theorem binaryColumnSplit_mulVec {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (x : Fin n → ZMod 2) (y : D → ZMod 2) :
    M *ᵥ (Sum.elim x y ∘ e.symm) =
      (binaryColumnSplit e M).1 *ᵥ x + (binaryColumnSplit e M).2 *ᵥ y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.add_apply]
  calc
    _ = ∑ j : Fin n ⊕ D, M i (e j) * Sum.elim x y j :=
      Fintype.sum_equiv e.symm _ _ (fun j => by rw [e.apply_symm_apply])
    _ = _ := Fintype.sum_sum_type _

/-- For fixed complementary coordinates, a good restriction gives a bijection
from retained bits to encoder addresses. -/
theorem goodRestriction_address_bijective {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) :
    Function.Bijective (fun x : Fin n → ZMod 2 => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
  classical
  rw [goodRestriction, decide_eq_true_eq] at h
  obtain ⟨u, hu⟩ := h
  let offset := (binaryColumnSplit e M).2 *ᵥ y
  let g := fun z => (↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (z - offset)
  have hf (x : Fin n → ZMod 2) : M *ᵥ (Sum.elim x y ∘ e.symm) = ↑u *ᵥ x + offset := by
    rw [binaryColumnSplit_mulVec, hu]
  have hleft : Function.LeftInverse g (fun x => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
    intro x
    simp only [hf]
    simp [g, Matrix.mulVec_mulVec]
  have hright : Function.RightInverse g (fun x => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
    intro z
    simp only [hf]
    simp [g, Matrix.mulVec_mulVec]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Applying a block-diagonal encoder computes each local address independently. -/
theorem blockBinaryAddress_apply {I : Type*} [Fintype I] [DecidableEq I]
    {R C : I → Type*} [∀ i, Fintype (C i)]
    (blocks : ∀ i, Matrix (R i) (C i) (ZMod 2))
    (x : (Σ i, C i) → ZMod 2) (i : I) (j : R i) :
    (Matrix.blockDiagonal' blocks *ᵥ x) ⟨i, j⟩ =
      (blocks i *ᵥ fun c => x ⟨i, c⟩) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k _ hk
    exact Finset.sum_eq_zero fun c _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · simp

/-- Invertibility of the local restricted blocks implies invertibility of
their assembled square block. -/
theorem blockBinaryRestriction_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (blocks : ∀ i, Matrix (R i) (R i) (ZMod 2)) (h : ∀ i, IsUnit (blocks i)) :
    IsUnit (Matrix.blockDiagonal' blocks) := by
  classical
  have hu : IsUnit blocks := by
    let u := fun i => (h i).unit
    exact ⟨(MulEquiv.piUnits).symm u, funext fun i => (h i).unit_spec⟩
  exact hu.map (Matrix.blockDiagonal'RingHom R (ZMod 2))

/-- Retaining columns in the assembled matrix is the same as retaining
columns locally before assembly. -/
theorem blockBinaryRestriction_submatrix {I : Type*} [DecidableEq I]
    {R C : I → Type*} (blocks : ∀ i, Matrix (R i) (C i) (ZMod 2))
    (selected : ∀ i, R i → C i) :
    (Matrix.blockDiagonal' blocks).submatrix id (fun p : Σ i, R i => ⟨p.1, selected p.1 p.2⟩) =
      Matrix.blockDiagonal' (fun i => (blocks i).submatrix id (selected i)) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases h : i = j
  · subst j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.blockDiagonal'_apply_eq]
  · simp only [Matrix.submatrix_apply, id_eq, Matrix.blockDiagonal'_apply_ne _ _ _ h]

private theorem binarySquare_good_count (n : ℕ) :
    (∑ M : Matrix (Fin n) (Fin n) (ZMod 2), if IsUnit M then (1 : ℝ) else 0) =
      (Nat.card (Matrix (Fin n) (Fin n) (ZMod 2))ˣ : ℝ) := by
  classical
  let e : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ ≃ {M : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit M} :=
    { toFun := fun u => ⟨u,u.isUnit⟩
      invFun := fun u => u.2.unit
      left_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit)
      right_inv := fun u => Subtype.ext (IsUnit.unit_spec u.2) }
  have hc := Nat.card_congr e
  rw [← hc.symm, Nat.card_eq_fintype_card]
  simp [Finset.sum_boole, Fintype.card_subtype]

theorem goodRestriction_fraction {C D : Type*} [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) :
    (9/32 : ℝ)*Fintype.card (Matrix (Fin n) C (ZMod 2)) ≤
      ∑ M : Matrix (Fin n) C (ZMod 2), if goodRestriction e M then (1 : ℝ) else 0 := by
  classical
  let S := Matrix (Fin n) (Fin n) (ZMod 2)
  let R := Matrix (Fin n) D (ZMod 2)
  let split := binaryColumnSplit e
  have hc : Fintype.card (Matrix (Fin n) C (ZMod 2)) = Fintype.card S * Fintype.card R :=
    (Fintype.card_congr split).trans (Fintype.card_prod _ _)
  have hmat : (Fintype.card S : ℝ) = ((2 : ℝ)^n)^n := by
    simp [S, Matrix, ZMod.card]
  have hs : (9/32 : ℝ)*Fintype.card S ≤ (Nat.card Sˣ : ℝ) := by
    rw [hmat]
    have hp : (0 : ℝ) < ((2 : ℝ)^n)^n := by positivity
    exact (le_div_iff₀ hp).mp (by rw [binaryMatrix_invertible_fraction n]; exact binaryBasisProbability_lower n)
  have hsum : (∑ M : Matrix (Fin n) C (ZMod 2), if goodRestriction e M then (1 : ℝ) else 0) =
      ∑ p : S × R, if IsUnit p.1 then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv split
    intro M
    simp [goodRestriction,split]
  rw [hsum, Fintype.sum_prod_type, hc, Nat.cast_mul, ← mul_assoc]
  calc
    _ ≤ (Nat.card Sˣ : ℝ) * Fintype.card R := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [← binarySquare_good_count n, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro M _
      by_cases h : IsUnit M <;> simp [h]

/-- A single pair of binary maps is good on at least the certified fraction
of any finite family of selected sets with fixed selected and complement sizes. -/
theorem binary_good_locators {C L : Type*} [Fintype C] [DecidableEq C]
    (m k : ℕ) (locators : Finset L) (columns : L → (Fin m ⊕ Fin k ≃ C)) :
    ∃ (Γ : Matrix (Fin m) C (ZMod 2)) (Ξ : Matrix (Fin k) C (ZMod 2)),
      (81/1024 : ℝ)*locators.card ≤ (locators.filter fun l =>
        goodRestriction (columns l) Γ && goodRestriction ((Equiv.sumComm _ _).trans (columns l)) Ξ).card :=
  twoGoodLocators_average locators
    (fun Γ l => goodRestriction (columns l) Γ)
    (fun Ξ l => goodRestriction ((Equiv.sumComm _ _).trans (columns l)) Ξ)
    (fun l _ => goodRestriction_fraction (columns l))
    (fun l _ => goodRestriction_fraction ((Equiv.sumComm _ _).trans (columns l)))

/-- Reindex a locator and its complement as the two column blocks. -/
noncomputable def locatorColumns (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m}) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  classical
  let t : Finset (Fin (m+k)) := s.valᶜ
  have ht : t.card = k := by simp [t, Finset.card_compl, s.property]
  let a : Fin m ≃ (s.val : Type) := Fintype.equivOfCardEq (by simp [s.property])
  let b : Fin k ≃ (t : Type) := Fintype.equivOfCardEq (by simp [ht])
  let e : (t : Type) ≃ ((s.val : Set (Fin (m+k)))ᶜ : Set (Fin (m+k))) :=
    Equiv.subtypeEquivRight (by intro x; simp [t])
  exact (Equiv.sumCongr a (b.trans e)).trans (Equiv.Set.sumCompl (s.val : Set (Fin (m+k))))

theorem locatorColumns_selected (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m})
    (j : Fin m) : locatorColumns m k s (.inl j) ∈ s.val := by
  unfold locatorColumns
  simp only [Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inl]
  exact Subtype.property _

theorem locatorColumns_complement (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m})
    (j : Fin k) : locatorColumns m k s (.inr j) ∉ s.val := by
  unfold locatorColumns
  simp only [Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inr]
  exact Subtype.property (p := fun x : Fin (m+k) => x ∈ ((s.val : Set (Fin (m+k)))ᶜ)) _

theorem all_binary_good_locators (m k : ℕ) :
    ∃ (Γ : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (m+k)) (ZMod 2)),
      let good := (Finset.univ : Finset {s : Finset (Fin (m+k)) // s.card = m}).filter fun s =>
        goodRestriction (locatorColumns m k s) Γ &&
          goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) Ξ
      (81/1024 : ℝ)*(Nat.choose (m+k) m : ℝ) ≤ good.card ∧ good.card ≤ Nat.choose (m+k) m := by
  obtain ⟨Γ,Ξ,h⟩ := binary_good_locators m k Finset.univ (locatorColumns m k)
  refine ⟨Γ,Ξ,?_,?_⟩
  · simpa only [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin] using h
  · simpa only [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin] using
      (Finset.card_filter_le (s := (Finset.univ : Finset {s : Finset (Fin (m+k)) // s.card = m}))
        (p := fun s => goodRestriction (locatorColumns m k s) Γ &&
          goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) Ξ))

/-- Choose the first maximizing column, evaluating the supplied score once
per candidate in the list. -/
def bestColumn {V S : Type*} [LinearOrder S] (candidates : List V) (fallback : V) (score : V → S) : V :=
  (((candidates.map fun v => (v,score v)).argmax Prod.snd).map Prod.fst).getD fallback

theorem bestColumn_spec {V S : Type*} [LinearOrder S]
    (candidates : List V) (fallback : V) (score : V → S)
    (hne : candidates ≠ []) :
    bestColumn candidates fallback score ∈ candidates ∧
    ∀ v ∈ candidates, score v ≤ score (bestColumn candidates fallback score) := by
  let entries := candidates.map fun v => (v,score v)
  cases hbest : entries.argmax Prod.snd with
  | none =>
    have he := List.argmax_eq_none.mp hbest
    exact (hne (List.map_eq_nil_iff.mp he)).elim
  | some c =>
    have hc : c ∈ entries.argmax Prod.snd := by rw [hbest]; rfl
    obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.argmax_mem hc)
    have hval : bestColumn candidates fallback score = v := by
      change ((entries.argmax Prod.snd).map Prod.fst).getD fallback = v
      rw [hbest, ← he]
      rfl
    refine ⟨hval ▸ hv, fun z hz => ?_⟩
    have hle := List.le_of_mem_argmax (List.mem_map_of_mem hz) hc
    rw [hval]
    simpa only [← he] using hle

private theorem argmax_cached {V S : Type*} [LinearOrder S] (score : V → S) (xs : List V) :
    (xs.map (fun v => (v, score v))).argmax Prod.snd =
      (xs.argmax score).map (fun v => (v, score v)) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.map_cons, List.argmax_cons, ih]
    cases xs.argmax score
    · rfl
    · rename_i w
      by_cases hw : score v < score w <;> simp [hw]

theorem bestColumn_congr_order {V S T : Type*} [LinearOrder S] [LinearOrder T]
    (candidates : List V) (fallback : V) (f : V → S) (g : V → T)
    (h : ∀ a b, f a < f b ↔ g a < g b) :
    bestColumn candidates fallback f = bestColumn candidates fallback g := by
  have he : candidates.argmax f = candidates.argmax g := by
    induction candidates with
    | nil => rfl
    | cons v xs ih =>
      rw [List.argmax_cons, List.argmax_cons, ih]
      cases xs.argmax g <;> simp [h]
  unfold bestColumn
  rw [argmax_cached f candidates, argmax_cached g candidates, he]
  cases candidates.argmax g <;> rfl

/-- The reference conditional average for a finite uniform column alphabet.
Assigned columns are stored in reverse order so that adding a column is a cons. -/
def columnExpectation {V : Type*} [Fintype V] (terminal : List V → ℚ) : ℕ → List V → ℚ
  | 0, assigned => terminal assigned
  | n+1, assigned => (∑ v : V, columnExpectation terminal n (v :: assigned))/Fintype.card V

/-- The recursive average is the uniform average over all ordered completions. -/
theorem columnExpectation_sum {V : Type*} [Fintype V] [Nonempty V]
    (terminal : List V → ℚ) (n : ℕ) (assigned : List V) :
    columnExpectation terminal n assigned =
      (∑ completion : Fin n → V, terminal ((List.ofFn completion).reverse ++ assigned)) /
        (Fintype.card V : ℚ)^n := by
  induction n generalizing assigned with
  | zero => simp [columnExpectation]
  | succ n ih =>
    simp only [columnExpectation, ih, ← Finset.sum_div, div_div, pow_succ]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : V × (Fin n → V) =>
      terminal ((List.ofFn p.2).reverse ++ p.1 :: assigned))]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => V))
    intro p
    rcases p with ⟨v, rest⟩
    change terminal ((List.ofFn rest).reverse ++ v :: assigned) =
      terminal ((List.ofFn (Fin.cons v rest)).reverse ++ assigned)
    rw [List.ofFn_succ]
    simp

/-- For a success indicator, the conditional average is the fraction of
completions satisfying the terminal predicate. -/
theorem columnExpectation_success {V : Type*} [Fintype V] [Nonempty V]
    (success : List V → Bool) (n : ℕ) (assigned : List V) :
    columnExpectation (fun columns => if success columns then 1 else 0) n assigned =
      ((Finset.univ.filter fun completion : Fin n → V =>
        success ((List.ofFn completion).reverse ++ assigned)).card : ℚ) /
        (Fintype.card V : ℚ)^n := by
  rw [columnExpectation_sum, ← Finset.sum_filter]
  simp

section IndependentCompletions

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V]

/-- The number of possible next columns that extend a fixed independent family. -/
theorem independentNext_card {a : ℕ} (assigned : Fin a → V)
    (hi : LinearIndependent K assigned) :
    Nat.card {v : V // LinearIndependent K (Fin.cons v assigned)} =
      Fintype.card K ^ Module.finrank K V - Fintype.card K ^ a := by
  classical
  let span := Submodule.span K (Set.range assigned)
  let e : {v : V // LinearIndependent K (Fin.cons v assigned)} ≃
      (spanᶜ : Set V) :=
    Equiv.subtypeEquivRight fun v => by
      rw [linearIndependent_finCons]
      exact ⟨And.right, fun hv => ⟨hi, hv⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_compl_set,
    Module.card_eq_pow_finrank (K := K) (V := V)]
  congr 1
  have hs := Module.card_eq_pow_finrank (K := K) (V := span)
  rw [show Module.finrank K span = a by simp [span, finrank_span_eq_card hi]] at hs
  rw [← hs]
  exact Fintype.card_congr (Equiv.refl _)

/-- Count all ordered continuations that leave the extended family independent. -/
noncomputable def independentCompletionCount (K : Type*) [DivisionRing K] [Module K V] :
    (k : ℕ) → {a : ℕ} → (Fin a → V) → ℕ
  | 0, _, assigned => by
    classical
    exact if LinearIndependent K assigned then 1 else 0
  | k+1, _, assigned => ∑ v : V, independentCompletionCount K k (Fin.cons v assigned)

open Classical in
theorem independentCompletionCount_eq (k : ℕ) {a : ℕ} (assigned : Fin a → V) :
    independentCompletionCount K k assigned =
      if LinearIndependent K assigned then
        ∏ i ∈ Finset.range k, (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (a+i))
      else 0 := by
  classical
  induction k generalizing a with
  | zero => simp [independentCompletionCount]
  | succ k ih =>
    simp only [independentCompletionCount, ih]
    by_cases hi : LinearIndependent K assigned
    · rw [if_pos hi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.prod_range_succ']
      have hc := independentNext_card assigned hi
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      rw [hc, Nat.add_zero, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      congr 2
      omega
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro v _
      exact if_neg (fun h => hi (linearIndependent_finCons.mp h).1)

-- (pkg/port: omit dropped; merged imports make the Fintype K instance referenced)
open Classical in
theorem columnExpectation_independent (k : ℕ) {a : ℕ} (assigned : Fin a → V) :
    columnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) k (List.ofFn assigned) =
      (independentCompletionCount K k assigned : ℚ) / (Fintype.card V : ℚ)^k := by
  classical
  induction k generalizing a with
  | zero =>
    have h : LinearIndependent K (List.ofFn assigned).get ↔ LinearIndependent K assigned := by
      rw [show (List.ofFn assigned).get = assigned ∘ Fin.cast List.length_ofFn by
        funext i; exact List.get_ofFn assigned i]
      exact linearIndependent_equiv (Fin.castOrderIso List.length_ofFn).toEquiv
    by_cases hi : LinearIndependent K assigned <;> simp [columnExpectation,
      independentCompletionCount, h, hi]
  | succ k ih =>
    simp only [columnExpectation, independentCompletionCount, Nat.cast_sum, pow_succ, ← div_div]
    apply congrArg (fun x : ℚ => x / Fintype.card V)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using ih (Fin.cons v assigned)

end IndependentCompletions

section Pivot

variable {K R : Type*} [Field K]

/-- Eliminate one coordinate using a pivot column whose entry there is one. -/
def eliminatePivot (pivot : R → K) (row : R) : (R → K) →ₗ[K] (R → K) where
  toFun v := v - v row • pivot
  map_add' u v := by
    ext i
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a v := by
    ext i
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem linearIndependent_eliminatePivot {n : ℕ} (pivot : R → K) (row : R)
    (hp : pivot row = 1) (cols : Fin n → R → K) :
    LinearIndependent K (Fin.cons pivot cols) ↔
      LinearIndependent K (eliminatePivot pivot row ∘ cols) := by
  let E := eliminatePivot pivot row
  have hE (v : R → K) : E v = v - v row • pivot := rfl
  have hzero : E pivot = 0 := by simp [hE, hp]
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    let s := ∑ j, g j • cols j
    have hs : E s = 0 := by simpa [s, map_sum, Function.comp_def] using hg
    let f : Fin (n+1) → R → K := Fin.cons pivot cols
    let c : Fin (n+1) → K := Fin.cons (-s row) g
    have hrel : ∑ j, c j • f j = 0 := by
      rw [Fin.sum_univ_succ]
      change (-s row) • pivot + s = 0
      rw [hE, sub_eq_zero] at hs
      rw [neg_smul, ← hs, neg_add_cancel]
    exact h _ hrel i.succ
  · intro h g hg i
    rw [Fin.sum_univ_succ] at hg
    change g 0 • pivot + ∑ j, g j.succ • cols j = 0 at hg
    have hg' := congrArg E hg
    simp only [map_add, map_smul, map_sum, hzero, smul_zero, zero_add, map_zero] at hg'
    have hz (j : Fin n) : g j.succ = 0 := h (fun j => g j.succ) hg' j
    refine Fin.cases ?_ hz i
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
    have := congrFun hg row
    simpa [hp] using this

end Pivot

/-- Solve a binary column system by eliminating the pivot coordinate from the
remaining columns and right-hand side, then back-substituting. -/
def binarySolve {d : ℕ} : (n : ℕ) → (Fin n → Fin d → ZMod 2) →
    (Fin d → ZMod 2) → Option (Fin n → ZMod 2)
  | 0, _, _ => some 0
  | n+1, cols, rhs => do
    let pivot := cols 0
    let row ← (List.finRange d).find? (fun i => pivot i == 1)
    let reduced := Vector.ofFn (fun j : Fin n => Vector.ofFn (eliminatePivot pivot row (cols j.succ)))
    let target := Vector.ofFn (eliminatePivot pivot row rhs)
    let tail ← binarySolve n (fun j => (reduced.get j).get) target.get
    return Fin.cons (rhs row - ∑ j : Fin n, tail j * cols j.succ row) tail

/-- Count a full row scan, each materialized elimination entry, and the
terms of the back-substitution dot product. -/
def binarySolveWithWork {d : ℕ} : (n : ℕ) → (Fin n → Fin d → ZMod 2) →
    (Fin d → ZMod 2) → Option (Fin n → ZMod 2) × ℕ
  | 0, _, _ => (some 0, 0)
  | n+1, cols, rhs =>
    let pivot := cols 0
    match (List.finRange d).find? (fun i => pivot i == 1) with
    | none => (none, d)
    | some row =>
      let reduced := Vector.ofFn (fun j : Fin n => Vector.ofFn (eliminatePivot pivot row (cols j.succ)))
      let target := Vector.ofFn (eliminatePivot pivot row rhs)
      let solved := binarySolveWithWork n (fun j => (reduced.get j).get) target.get
      (solved.1.map fun tail => Fin.cons (rhs row - ∑ j : Fin n, tail j * cols j.succ row) tail,
        solved.2 + d + d*(n+1) + (n+1))

theorem binarySolveWithWork_spec {d : ℕ} (n : ℕ) (cols : Fin n → Fin d → ZMod 2)
    (rhs : Fin d → ZMod 2) :
    (binarySolveWithWork n cols rhs).1 = binarySolve n cols rhs ∧
    (binarySolveWithWork n cols rhs).2 ≤ (d+1)*(n+1)^2 := by
  induction n generalizing rhs with
  | zero => simp [binarySolveWithWork, binarySolve]
  | succ n ih =>
    cases hp : (List.finRange d).find? (fun i => cols 0 i == 1) with
    | none =>
      simp only [binarySolveWithWork, binarySolve, hp, Bind.bind, Option.bind, true_and]
      calc
        d ≤ (d+1)*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (pow_pos (Nat.succ_pos (n+1)) 2)
    | some row =>
      simp only [binarySolveWithWork, binarySolve, hp, Bind.bind, Option.bind]
      refine ⟨?_, ?_⟩
      · rw [← (ih _ _).1]
        cases (binarySolveWithWork n _ _).1 <;> rfl
      · calc
          _ ≤ (d+1)*(n+1)^2 + (d + d*(n+1) + (n+1)) := by
            simpa only [Nat.add_assoc] using
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (ih _ _).2 d)
                (d*(n+1))) (n+1)
          _ ≤ (d+1)*(n+1)^2 + (d+1)*(n+2) := by
            apply Nat.add_le_add_left
            nlinarith
          _ ≤ _ := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by nlinarith)

theorem binarySolve_mulVec {d n : ℕ} (cols : Fin n → Fin d → ZMod 2)
    (hi : LinearIndependent (ZMod 2) cols) (x : Fin n → ZMod 2) :
    binarySolve n cols (∑ j, x j • cols j) = some x := by
  induction n with
  | zero =>
    rw [binarySolve]
    exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    cases hpick : (List.finRange d).find? (fun i => cols 0 i == 1) with
    | none =>
      exfalso
      apply hi.ne_zero 0
      funext i
      have hne : cols 0 i ≠ 1 := by
        simpa using List.find?_eq_none.mp hpick i (by simp)
      generalize cols 0 i = z at hne ⊢
      fin_cases z
      · rfl
      · exact (hne rfl).elim
    | some row =>
      have hb := List.find?_some (p := fun i => cols 0 i == 1) hpick
      have hp : cols 0 row = 1 := beq_iff_eq.mp hb
      let E := eliminatePivot (cols 0) row
      have hE : E (cols 0) = 0 := by
        change cols 0 - cols 0 row • cols 0 = 0
        simp [hp]
      have ht : LinearIndependent (ZMod 2) (E ∘ Fin.tail cols) := by
        apply (linearIndependent_eliminatePivot (cols 0) row hp _).mp
        rwa [Fin.cons_self_tail]
      have hsum : E (∑ j, x j • cols j) = ∑ j : Fin n, x j.succ • E (cols j.succ) := by
        rw [map_sum, Fin.sum_univ_succ, map_smul, hE, smul_zero, zero_add]
        simp only [map_smul]
      change E (∑ j, x j • cols j) = ∑ j : Fin n, Fin.tail x j • (E ∘ Fin.tail cols) j at hsum
      rw [binarySolve, hpick]
      have hmat {t : ℕ} {A : Type} (v : Fin t → A) : (Vector.ofFn v).get = v := by
        funext j
        simp [Vector.get]
        rfl
      simp only [Bind.bind, Option.bind]
      have hreduce : (fun j : Fin n =>
          ((Vector.ofFn fun u : Fin n => Vector.ofFn (E (cols u.succ))).get j).get) =
          E ∘ Fin.tail cols := by
        funext j
        rw [hmat, hmat]
        rfl
      rw [hreduce, hmat]
      change (do
        let tail ← binarySolve n (E ∘ Fin.tail cols) (E (∑ j, x j • cols j))
        return Fin.cons ((∑ j, x j • cols j) row - ∑ j : Fin n, tail j * cols j.succ row) tail) = some x
      rw [hsum, ih _ ht (Fin.tail x)]
      simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq]
      rw [← Fin.cons_self_tail x]
      congr 1
      simp [Fin.sum_univ_succ, Finset.sum_apply, hp, Fin.tail]

/-- Invert the address after subtracting the fixed complementary contribution. -/
def decodeBinaryAddress {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) : Option (Fin n → ZMod 2) :=
  let blocks := binaryColumnSplit e M
  binarySolve n blocks.1.col (address - blocks.2 *ᵥ y)

theorem decodeBinaryAddress_correct {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (x : Fin n → ZMod 2) :
    decodeBinaryAddress e M y (M *ᵥ (Sum.elim x y ∘ e.symm)) = some x := by
  rw [goodRestriction, decide_eq_true_eq, ← Matrix.linearIndependent_cols_iff_isUnit] at h
  dsimp only [decodeBinaryAddress]
  rw [binaryColumnSplit_mulVec, add_sub_cancel_right]
  convert binarySolve_mulVec _ h x using 2
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Count the nonzero coordinates of a binary vector. -/
def binaryWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

/-- The executable translation test decodes the shifted address and checks
the weight of the retained coordinates. -/
def binaryTranslationGood {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) (cap : ℕ)
    (shift : Fin n → ZMod 2) : Bool :=
  ((decodeBinaryAddress e M y (address + shift)).map fun x => decide (binaryWeight x ≤ cap)).getD false

theorem binaryTranslationGood_iff {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) (cap : ℕ) (shift : Fin n → ZMod 2) :
    binaryTranslationGood e M y address cap shift = true ↔
      ∃ x, decodeBinaryAddress e M y (address + shift) = some x ∧ binaryWeight x ≤ cap := by
  unfold binaryTranslationGood
  cases decodeBinaryAddress e M y (address + shift) <;> simp

/-- For every good block and fixed address, valid translations are in
bijection with the decoded vectors satisfying the test. -/
theorem binaryDecodedTranslation_card {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (address : Fin n → ZMod 2) (accept : (Fin n → ZMod 2) → Bool) :
    (Finset.univ.filter (fun shift => ((decodeBinaryAddress e M y (address + shift)).map accept).getD false = true)).card =
      (Finset.univ.filter fun x : Fin n → ZMod 2 => accept x = true).card := by
  classical
  let encode := fun x : Fin n → ZMod 2 => M *ᵥ (Sum.elim x y ∘ e.symm)
  let translate := (Equiv.ofBijective encode (goodRestriction_address_bijective e M h y)).trans
    (Equiv.subRight address)
  have htest (x : Fin n → ZMod 2) :
      ((decodeBinaryAddress e M y (address + translate x)).map accept).getD false = true ↔
        accept x = true := by
    change ((decodeBinaryAddress e M y (address + (encode x - address))).map
      accept).getD false = true ↔ _
    rw [show address + (encode x - address) = encode x by abel]
    simp [encode, decodeBinaryAddress_correct e M h y x]
  let restricted := Equiv.subtypeEquiv (p := fun x => accept x = true)
    (q := fun shift => ((decodeBinaryAddress e M y (address + shift)).map accept).getD false = true)
    translate (fun x => (htest x).symm)
  have hc := Fintype.card_congr restricted
  simpa only [Fintype.card_subtype] using hc.symm

/-- For every good block and fixed address, valid translations are in
bijection with the binary vectors in the weight cap. -/
theorem binaryTranslationGood_card {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (address : Fin n → ZMod 2) (cap : ℕ) :
    (Finset.univ.filter (fun shift => binaryTranslationGood e M y address cap shift = true)).card =
      (Finset.univ.filter fun x : Fin n → ZMod 2 => binaryWeight x ≤ cap).card := by
  unfold binaryTranslationGood
  rw [binaryDecodedTranslation_card e M h y address]
  congr 1
  ext x
  simp

/-- Select the first translation covering the largest number of remaining requests. -/
def bestTranslation {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (requests : Finset Q) : T :=
  bestColumn candidates fallback fun t => (requests.filter fun q => accept q t = true).card

theorem bestTranslation_covers_fraction {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (requests : Finset Q) (volume : ℕ)
    (hvolume : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    let t := bestTranslation candidates fallback accept requests
    volume * requests.card ≤ Fintype.card T * (requests.filter fun q => accept q t = true).card := by
  let score (t : T) := (requests.filter fun q => accept q t = true).card
  let chosen := bestTranslation candidates fallback accept requests
  have hne : candidates ≠ [] := fun h => by simpa [h] using complete fallback
  have hmax := (bestColumn_spec candidates fallback score hne).2
  calc
    _ = ∑ _q ∈ requests, volume := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ requests, (Finset.univ.filter fun t => accept q t = true).card :=
      Finset.sum_le_sum hvolume
    _ = ∑ t : T, score t := by
      simp only [score, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _t : T, score chosen := Finset.sum_le_sum fun t _ => hmax t (complete t)
    _ = _ := by simp [score, chosen]

def translationResidual {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (requests : Finset Q) : Finset Q :=
  let selected := bestTranslation candidates fallback accept requests
  requests.filter fun q => !(accept q selected)

theorem translationResidual_contraction {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (requests : Finset Q) (volume : ℕ)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    Fintype.card T * (translationResidual candidates fallback accept requests).card ≤
      (Fintype.card T - volume) * requests.card := by
  let t := bestTranslation candidates fallback accept requests
  have hscore := bestTranslation_covers_fraction candidates fallback complete accept requests volume hvol
  have hpart := Finset.card_filter_add_card_filter_not (s := requests) (p := fun q => accept q t = true)
  have hres : (requests.filter fun q => ¬accept q t = true) =
      translationResidual candidates fallback accept requests := by
    apply Finset.filter_congr
    intro q _
    change (¬accept q t = true) ↔ (!accept q t) = true
    cases accept q t <;> decide
  rw [hres] at hpart
  have he := congrArg (Fintype.card T * ·) hpart
  rw [Nat.mul_add] at he
  rw [Nat.sub_mul]
  dsimp only at hscore
  change volume * requests.card ≤ Fintype.card T * (requests.filter fun q => accept q t = true).card at hscore
  omega

/-- Greedily build a translation list, stopping early when no request remains. -/
def translationCover {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) : ℕ → Finset Q → List T
  | 0, _ => []
  | rounds+1, requests =>
    if requests.card = 0 then []
    else
      let t := bestTranslation candidates fallback accept requests
      t :: translationCover candidates fallback accept rounds
        (requests.filter fun q => !(accept q t))

theorem translationCover_length_le {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (rounds : ℕ) (requests : Finset Q) :
    (translationCover candidates fallback accept rounds requests).length ≤ rounds := by
  induction rounds generalizing requests with
  | zero => rfl
  | succ rounds ih =>
    rw [translationCover]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem translationCover_nodup_and_useful {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q) (hv : 0 < volume)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    let shifts := translationCover candidates fallback accept rounds requests
    shifts.Nodup ∧ ∀ t ∈ shifts, ∃ q ∈ requests, accept q t = true := by
  induction rounds generalizing requests with
  | zero => simp [translationCover]
  | succ rounds ih =>
    dsimp only
    rw [translationCover]
    split
    · simp
    · rename_i hn
      let t := bestTranslation candidates fallback accept requests
      let residual := translationResidual candidates fallback accept requests
      have hsub (q : Q) (hq : q ∈ residual) : q ∈ requests := (Finset.mem_filter.mp hq).1
      have ⟨hnd, huse⟩ := ih residual (fun q hq => hvol q (hsub q hq))
      have hscore := bestTranslation_covers_fraction candidates fallback complete accept requests volume hvol
      have hp : 0 < (requests.filter fun q => accept q t = true).card := by
        by_contra! hz
        have he : (requests.filter fun q => accept q t = true).card = 0 := by omega
        change volume * requests.card ≤ Fintype.card T * (requests.filter fun q => accept q t = true).card at hscore
        rw [he, Nat.mul_zero] at hscore
        exact (Nat.not_le_of_gt (Nat.mul_pos hv (Nat.pos_of_ne_zero hn))) hscore
      change (t :: translationCover candidates fallback accept rounds residual).Nodup ∧
        ∀ w ∈ t :: translationCover candidates fallback accept rounds residual, ∃ q ∈ requests, accept q w = true
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨q, hq, hgood⟩ := huse t hm
        have ha : (!accept q t) = true := (Finset.mem_filter.mp hq).2
        simp [hgood] at ha
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨q, hq⟩ := Finset.card_pos.mp hp
          exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
        · obtain ⟨q, hq, hg⟩ := huse w hw
          exact ⟨q, hsub q hq, hg⟩

theorem translationCover_length_le_alphabet {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q) (hv : 0 < volume)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    (translationCover candidates fallback accept rounds requests).length ≤ Fintype.card T := by
  classical
  let shifts := translationCover candidates fallback accept rounds requests
  have hnd := (translationCover_nodup_and_useful candidates fallback complete accept volume rounds requests hv hvol).1
  calc
    shifts.length = shifts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card T := Finset.card_le_univ _

/-- Count the acceptance tests in the candidate scans and residual filter. -/
def translationCoverTests {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) : ℕ → Finset Q → ℕ
  | 0, _ => 0
  | rounds+1, requests =>
    if requests.card = 0 then 0
    else
      (candidates.length+1)*requests.card +
        translationCoverTests candidates fallback accept rounds
          (translationResidual candidates fallback accept requests)

/-- Charge the candidate scans and the selected candidate's residual
filter using the cost of each particular acceptance test. -/
def translationCoverWork {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (cost : Q → T → ℕ) : ℕ → Finset Q → ℕ
  | 0, _ => 0
  | rounds+1, requests =>
    if requests.card = 0 then 0
    else
      (∑ q ∈ requests, ((candidates.map (cost q)).sum +
        cost q (bestTranslation candidates fallback accept requests))) +
        translationCoverWork candidates fallback accept cost rounds
          (translationResidual candidates fallback accept requests)

theorem translationCoverWork_le {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (cost : Q → T → ℕ) (bound rounds : ℕ)
    (requests : Finset Q) (hcost : ∀ q ∈ requests, ∀ t, cost q t ≤ bound) :
    translationCoverWork candidates fallback accept cost rounds requests ≤
      translationCoverTests candidates fallback accept rounds requests * bound := by
  induction rounds generalizing requests with
  | zero => simp [translationCoverWork, translationCoverTests]
  | succ rounds ih =>
    rw [translationCoverWork, translationCoverTests]
    split
    · simp
    · rw [Nat.add_mul]
      apply Nat.add_le_add
      · calc
          _ ≤ ∑ _q ∈ requests, (candidates.length+1)*bound := by
            apply Finset.sum_le_sum
            intro q hq
            rw [Nat.add_mul, Nat.one_mul]
            apply Nat.add_le_add _ (hcost q hq _)
            have hlist (ts : List T) : (ts.map (cost q)).sum ≤ ts.length * bound := by
              induction ts with
              | nil => simp
              | cons t ts ihList =>
                simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
                  Nat.one_mul, Nat.add_comm] using Nat.add_le_add (hcost q hq t) ihList
            exact hlist candidates
          _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]
      · exact ih _ (fun q hq => hcost q (Finset.mem_filter.mp hq).1)

theorem translationCoverTests_le {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (rounds : ℕ) (requests : Finset Q) :
    translationCoverTests candidates fallback accept rounds requests ≤
      (candidates.length+1)*requests.card*
        (translationCover candidates fallback accept rounds requests).length := by
  induction rounds generalizing requests with
  | zero => simp [translationCoverTests, translationCover]
  | succ rounds ih =>
    rw [translationCoverTests, translationCover]
    split
    · simp
    · let residual := translationResidual candidates fallback accept requests
      have hcard : residual.card ≤ requests.card := Finset.card_filter_le _ _
      change (candidates.length+1)*requests.card +
        translationCoverTests candidates fallback accept rounds residual ≤
        (candidates.length+1)*requests.card *
          ((translationCover candidates fallback accept rounds residual).length+1)
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using
        Nat.add_le_add_left ((ih residual).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard))) ((candidates.length+1)*requests.card)

theorem translationCoverTests_le_alphabet {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q) (hv : 0 < volume)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    translationCoverTests candidates fallback accept rounds requests ≤
      (candidates.length+1)*requests.card*Fintype.card T :=
  (translationCoverTests_le candidates fallback accept rounds requests).trans
    (Nat.mul_le_mul_left _ (translationCover_length_le_alphabet candidates fallback complete
      accept volume rounds requests hv hvol))

theorem translationCover_or_residual {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (rounds : ℕ) (requests : Finset Q) (q : Q) (hq : q ∈ requests) :
    (∃ t ∈ translationCover candidates fallback accept rounds requests, accept q t = true) ∨
      q ∈ (translationResidual candidates fallback accept)^[rounds] requests := by
  induction rounds generalizing requests with
  | zero => exact Or.inr hq
  | succ rounds ih =>
    have hn : requests.card ≠ 0 := (Finset.card_pos.mpr ⟨q, hq⟩).ne'
    rw [translationCover, if_neg hn, Function.iterate_succ_apply]
    let t := bestTranslation candidates fallback accept requests
    by_cases h : accept q t = true
    · exact Or.inl ⟨t, List.mem_cons_self, h⟩
    · have hres : q ∈ translationResidual candidates fallback accept requests :=
        Finset.mem_filter.mpr ⟨hq, by simpa using h⟩
      rcases ih _ hres with ⟨v, hv, ha⟩ | hr
      · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv, ha⟩
      · exact Or.inr hr

theorem translationResidual_iterate_le {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    let ratio := ((Fintype.card T - volume : ℕ) : ℚ) / Fintype.card T
    (((translationResidual candidates fallback accept)^[rounds] requests).card : ℚ) ≤
      ratio^rounds * requests.card := by
  let _ : Nonempty T := ⟨fallback⟩
  let ratio := ((Fintype.card T - volume : ℕ) : ℚ) / Fintype.card T
  have ha : (0 : ℚ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hr : 0 ≤ ratio := by positivity
  induction rounds generalizing requests with
  | zero => simp
  | succ rounds ih =>
    let residual := translationResidual candidates fallback accept requests
    have hs : ∀ q ∈ residual, volume ≤ (Finset.univ.filter fun t => accept q t = true).card :=
      fun q hq => hvol q (Finset.mem_filter.mp hq).1
    have hstep : (residual.card : ℚ) ≤ ratio * requests.card := by
      unfold ratio
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ha).mpr
      rw [mul_comm (residual.card : ℚ)]
      exact_mod_cast translationResidual_contraction candidates fallback complete accept requests volume hvol
    rw [Function.iterate_succ_apply]
    calc
      _ ≤ ratio^rounds * residual.card := ih _ hs
      _ ≤ ratio^rounds * (ratio * requests.card) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hr _)
      _ = _ := by rw [← mul_assoc, ← pow_succ]

theorem translationCover_complete {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card)
    (hrounds : (((Fintype.card T - volume : ℕ) : ℚ) / Fintype.card T)^rounds * requests.card < 1)
    (q : Q) (hq : q ∈ requests) :
    ∃ t ∈ translationCover candidates fallback accept rounds requests, accept q t = true := by
  rcases translationCover_or_residual candidates fallback accept rounds requests q hq with h | h
  · exact h
  · have hlt := (translationResidual_iterate_le candidates fallback complete accept volume rounds requests hvol).trans_lt hrounds
    have hpos := Finset.card_pos.mpr ⟨q, h⟩
    have hn : ((translationResidual candidates fallback accept)^[rounds] requests).card < 1 := by
      exact_mod_cast hlt
    omega

/-- Use one halving period for each bit of the initial request count. -/
def translationCoverRounds (alphabet volume requestBits : ℕ) : ℕ :=
  (alphabet / volume + 1) * requestBits

theorem translationCoverRounds_suffice (alphabet volume requestBits count : ℕ)
    (hv : 0 < volume) (hva : volume ≤ alphabet) (hc : count < 2^requestBits) :
    (((alphabet-volume : ℕ) : ℚ) / alphabet)^
      (translationCoverRounds alphabet volume requestBits) * count < 1 := by
  let b := alphabet / volume + 1
  let x : ℚ := volume / (alphabet : ℚ)
  have ha : (0 : ℚ) < alphabet := by exact_mod_cast hv.trans_le hva
  have hx : 0 ≤ x := by positivity
  have hxle : x ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast hva)
  have hperiod : alphabet ≤ b*volume := by
    have hmod := Nat.mod_lt alphabet hv
    have hdiv := Nat.mod_add_div alphabet volume
    dsimp [b]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (alphabet / volume)]
    omega
  have hbx : 1 ≤ (b : ℚ)*x := by
    unfold x
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ha).mpr
    rw [one_mul]
    exact_mod_cast hperiod
  have hb : (2 : ℚ) ≤ (1+x)^b :=
    (by linarith only [hbx] : (2 : ℚ) ≤ 1+(b : ℚ)*x).trans
      (one_add_mul_le_pow (by linarith only [hx]) b)
  have hprod : (1+x)*(1-x) ≤ 1 := by nlinarith only [sq_nonneg x]
  have hhalf : (1-x)^b ≤ 1/2 := by
    have hnonneg : 0 ≤ 1-x := sub_nonneg.mpr hxle
    have hprodPow := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 1+x) hnonneg) hprod b
    rw [mul_pow, one_pow] at hprodPow
    have htwo := (mul_le_mul_of_nonneg_right hb (pow_nonneg hnonneg b)).trans hprodPow
    linarith only [htwo]
  have hratio : (((alphabet-volume : ℕ) : ℚ) / alphabet) = 1-x := by
    rw [Nat.cast_sub hva, sub_div, div_self ha.ne']
  have hcount : (count : ℚ) < (2 : ℚ)^requestBits := by exact_mod_cast hc
  rw [hratio, translationCoverRounds, pow_mul]
  change ((1-x)^b)^requestBits * count < 1
  calc
    _ ≤ (1/2 : ℚ)^requestBits * count :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hxle) _) hhalf _) (by positivity)
    _ < (1/2 : ℚ)^requestBits * (2 : ℚ)^requestBits :=
      mul_lt_mul_of_pos_left hcount (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Recover the complete input vector from an address and the fixed coordinates. -/
def decodeBinaryFiber {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) : Option (C → ZMod 2) :=
  (decodeBinaryAddress e M y address).map fun x => Sum.elim x y ∘ e.symm

/-- Every address has exactly one full input vector in the specified fiber,
and the executable decoder returns that vector. -/
theorem decodeBinaryFiber_spec {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (address : Fin n → ZMod 2) :
    ∃ v : C → ZMod 2, decodeBinaryFiber e M y address = some v ∧
      M *ᵥ v = address ∧ (∀ j, v (e (.inr j)) = y j) ∧
      ∀ w : C → ZMod 2, M *ᵥ w = address → (∀ j, w (e (.inr j)) = y j) → w = v := by
  have hbij := goodRestriction_address_bijective e M h y
  obtain ⟨x, hx⟩ := hbij.surjective address
  let v := Sum.elim x y ∘ e.symm
  refine ⟨v, ?_, hx, ?_, ?_⟩
  · rw [← hx, decodeBinaryFiber, decodeBinaryAddress_correct e M h y x]
    rfl
  · intro j
    simp [v]
  · intro w hw hwfixed
    let z := fun j : Fin n => w (e (.inl j))
    have hz : Sum.elim z y ∘ e.symm = w := by
      funext j
      obtain ⟨j, rfl⟩ := e.surjective j
      cases j with
      | inl j => simp [z]
      | inr j => simpa using (hwfixed j).symm
    have hzx : z = x := hbij.injective (by simpa only [hz, hx] using hw)
    rw [← hz, hzx]

/-- Pack binary coordinates into an array index, with the first coordinate
as the most significant bit. -/
def binaryAddressIndex : (n : ℕ) → (Fin n → ZMod 2) ≃ Fin (2^n)
  | 0 => by
    change (Fin 0 → ZMod 2) ≃ Fin 1
    exact Equiv.ofUnique _ _
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) (binaryAddressIndex n)).trans
        (finProdFinEquiv.trans (Fin.castOrderIso (by rw [pow_succ, Nat.mul_comm])).toEquiv))

/-- Decode an array index directly into the unique full binary vector in its fiber. -/
def decodeBinaryFiberIndex {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (index : Fin (2^n)) : Option (C → ZMod 2) :=
  decodeBinaryFiber e M y ((binaryAddressIndex n).symm index)

theorem decodeBinaryFiberIndex_spec {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (index : Fin (2^n)) :
    ∃ v : C → ZMod 2, decodeBinaryFiberIndex e M y index = some v ∧
      binaryAddressIndex n (M *ᵥ v) = index ∧ (∀ j, v (e (.inr j)) = y j) ∧
      ∀ w : C → ZMod 2, binaryAddressIndex n (M *ᵥ w) = index →
        (∀ j, w (e (.inr j)) = y j) → w = v := by
  obtain ⟨v, hd, hv, hy, huniq⟩ :=
    decodeBinaryFiber_spec e M h y ((binaryAddressIndex n).symm index)
  refine ⟨v, hd, ?_, hy, ?_⟩
  · rw [hv, Equiv.apply_symm_apply]
  · intro w hw
    exact huniq w ((binaryAddressIndex n).eq_symm_apply.mpr hw)

private def binaryEliminateColumns {d : ℕ} (pivot : Fin d → ZMod 2) (row : Fin d)
    (cols : List (Fin d → ZMod 2)) : List (Fin d → ZMod 2) :=
  cols.map fun col =>
    let entries := Vector.ofFn (eliminatePivot pivot row col)
    entries.get

/-- Binary Gaussian elimination, materializing each updated column before
the next pivot search. -/
def binaryIndependent {d : ℕ} : List (Fin d → ZMod 2) → Bool
  | [] => true
  | pivot :: cols =>
    match (List.finRange d).find? (fun row => pivot row == 1) with
    | none => false
    | some row => binaryIndependent (binaryEliminateColumns pivot row cols)
termination_by cols => cols.length
decreasing_by simp [binaryEliminateColumns]

theorem binaryIndependent_correct {d : ℕ} (cols : List (Fin d → ZMod 2)) :
    binaryIndependent cols = true ↔ LinearIndependent (ZMod 2) cols.get := by
  cases cols with
  | nil =>
    simp [binaryIndependent]
  | cons pivot cols =>
    have hget : (pivot :: cols).get =
        (Fin.cons pivot cols.get : Fin (cols.length+1) → Fin d → ZMod 2) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [binaryIndependent, hget]
    split
    · rename_i hnone
      have hp : pivot = 0 := by
        funext i
        have h := List.find?_eq_none.mp hnone i (by simp)
        have hne : pivot i ≠ 1 := by simpa using h
        generalize pivot i = z at hne ⊢
        fin_cases z
        · rfl
        · exact (hne rfl).elim
      subst pivot
      simp [linearIndependent_finCons]
    · rename_i row hrow
      have hb := List.find?_some (p := fun row => pivot row == 1) hrow
      have hp : pivot row = 1 := beq_iff_eq.mp hb
      rw [binaryIndependent_correct, linearIndependent_eliminatePivot pivot row hp,
        binaryEliminateColumns]
      rw [show (cols.map (fun col => (Vector.ofFn (eliminatePivot pivot row col)).get)).get =
        (eliminatePivot pivot row ∘ cols.get) ∘ Fin.cast (List.length_map _) by
          funext i j
          simp [List.get_eq_getElem, Vector.get]
          rfl]
      exact linearIndependent_equiv (Fin.castOrderIso (List.length_map _)).toEquiv
termination_by cols.length
decreasing_by simp [binaryEliminateColumns]

/-- Instrument elimination with an upper count of pivot probes and entries
written. A pivot search can inspect at most all rows. -/
def binaryIndependentWithWork {d : ℕ} : List (Fin d → ZMod 2) → Bool × ℕ
  | [] => (true, 0)
  | pivot :: cols =>
    match (List.finRange d).find? (fun row => pivot row == 1) with
    | none => (false, d)
    | some row =>
      let result := binaryIndependentWithWork (binaryEliminateColumns pivot row cols)
      (result.1, result.2 + d*(cols.length+1))
termination_by cols => cols.length
decreasing_by simp [binaryEliminateColumns]

theorem binaryIndependentWithWork_spec {d : ℕ} (cols : List (Fin d → ZMod 2)) :
    (binaryIndependentWithWork cols).1 = binaryIndependent cols ∧
    (binaryIndependentWithWork cols).2 ≤ d*cols.length^2 := by
  cases cols with
  | nil => simp [binaryIndependentWithWork, binaryIndependent]
  | cons pivot cols =>
    rw [binaryIndependentWithWork, binaryIndependent]
    split
    · simp only [List.length_cons, true_and]
      have h : 1 ≤ (cols.length+1)^2 := pow_pos (Nat.succ_pos _) _
      simpa using Nat.mul_le_mul_left d h
    · rename_i row _
      obtain ⟨hb, hw⟩ := binaryIndependentWithWork_spec (binaryEliminateColumns pivot row cols)
      simp only [binaryEliminateColumns, List.length_map] at hw
      refine ⟨hb, (Nat.add_le_add_right hw _).trans ?_⟩
      rw [← Nat.mul_add, List.length_cons]
      exact Nat.mul_le_mul_left d (by nlinarith)
termination_by cols.length
decreasing_by simp [binaryEliminateColumns]

/-- Form the square restriction matrix from a list of retained columns. -/
def binaryRestrictionMatrix {d : ℕ} (cols : List (Fin d → ZMod 2))
    (h : cols.length = d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => cols.get (Fin.cast h.symm j) i

theorem binaryRestrictionMatrix_isUnit {d : ℕ} (cols : List (Fin d → ZMod 2))
    (h : cols.length = d) :
    IsUnit (binaryRestrictionMatrix cols h) ↔ LinearIndependent (ZMod 2) cols.get := by
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  exact linearIndependent_equiv (Fin.castOrderIso h.symm).toEquiv

/-- The indexed encoder can enumerate the same retained columns in any order. -/
theorem goodRestriction_iff_retainedColumns {C D : Type*} {d : ℕ}
    (e : Fin d ⊕ D ≃ C) (M : Matrix (Fin d) C (ZMod 2))
    (cols : List (Fin d → ZMod 2)) (order : Fin d ≃ Fin cols.length)
    (hmatch : ∀ j : Fin d, M.col (e (.inl j)) = cols.get (order j)) :
    goodRestriction e M = true ↔ LinearIndependent (ZMod 2) cols.get := by
  rw [goodRestriction, decide_eq_true_eq, ← Matrix.linearIndependent_cols_iff_isUnit]
  have hcols : ((binaryColumnSplit e M).1).col = cols.get ∘ order := funext hmatch
  rw [hcols]
  exact linearIndependent_equiv order

/-- The retained indices in the order used by the selector's accumulated lists. -/
def retainedIndices {n : ℕ} (s : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter fun j => decide (j ∈ s)).reverse

@[simp] theorem mem_retainedIndices {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    j ∈ retainedIndices s ↔ j ∈ s := by
  simp [retainedIndices]

theorem retainedIndices_nodup {n : ℕ} (s : Finset (Fin n)) :
    (retainedIndices s).Nodup := by
  unfold retainedIndices
  exact List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)

private def retainedIndexEquiv {n : ℕ} (s : Finset (Fin n)) :
    Fin (retainedIndices s).length ≃ (s : Type) :=
  (List.Nodup.getEquiv (retainedIndices s) (retainedIndices_nodup s)).trans
    (Equiv.subtypeEquivRight (mem_retainedIndices s))

theorem retainedIndices_length {n : ℕ} (s : Finset (Fin n)) :
    (retainedIndices s).length = s.card := by
  simpa using Fintype.card_congr (retainedIndexEquiv s)

/-- Reading the retained indices from the full matrix gives the same test as
the encoder's indexed square block. -/
theorem goodRestriction_iff_retainedIndices {n d : ℕ} {D : Type*}
    (s : Finset (Fin n)) (e : Fin d ⊕ D ≃ Fin n)
    (hin : ∀ j, e (.inl j) ∈ s) (hout : ∀ j, e (.inr j) ∉ s)
    (M : Matrix (Fin d) (Fin n) (ZMod 2)) :
    goodRestriction e M = true ↔
      LinearIndependent (ZMod 2) ((retainedIndices s).map M.col).get := by
  classical
  let selected : Fin d ≃ (s : Type) :=
    Equiv.ofBijective (fun j => ⟨e (.inl j), hin j⟩) ⟨
      fun a b h => Sum.inl.inj (e.injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨j, hj⟩ := e.surjective x.val
        cases j with
        | inl j => exact ⟨j, Subtype.ext hj⟩
        | inr j => exact (hout j (hj ▸ x.property)).elim⟩
  let order := (selected.trans (retainedIndexEquiv s).symm).trans
    (Fin.castOrderIso (List.length_map M.col).symm).toEquiv
  apply goodRestriction_iff_retainedColumns e M _ order
  intro j
  have hindex := congrArg Subtype.val ((retainedIndexEquiv s).apply_symm_apply (selected j))
  change (retainedIndices s).get ((retainedIndexEquiv s).symm (selected j)) = e (.inl j) at hindex
  rw [← hindex]
  simp [order, List.get_eq_getElem]

/-- Uniform continuations of the two coordinate lists are independent. -/
theorem columnExpectation_prod {U V : Type*} [Fintype U] [Fintype V]
    (left : List U → ℚ) (right : List V → ℚ)
    (k : ℕ) (assigned : List (U × V)) :
    columnExpectation (fun cols => left (cols.map Prod.fst) * right (cols.map Prod.snd))
      k assigned =
      columnExpectation left k (assigned.map Prod.fst) *
        columnExpectation right k (assigned.map Prod.snd) := by
  induction k generalizing assigned with
  | zero => rfl
  | succ k ih =>
    simp only [columnExpectation, ih, List.map_cons, Fintype.card_prod, Nat.cast_mul]
    rw [div_mul_div_comm, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Sample one ambient column per mask entry and retain only selected columns. -/
def maskedColumnExpectation {V : Type*} [Fintype V] (terminal : List V → ℚ) :
    List Bool → List V → ℚ
  | [], assigned => terminal assigned
  | selected :: mask, assigned =>
    (∑ v : V, maskedColumnExpectation terminal mask (if selected then v :: assigned else assigned)) /
      Fintype.card V

theorem maskedColumnExpectation_eq {V : Type*} [Fintype V] [Nonempty V]
    (terminal : List V → ℚ) (mask : List Bool) (assigned : List V) :
    maskedColumnExpectation terminal mask assigned =
      columnExpectation terminal (mask.count true) assigned := by
  have hcard : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    cases selected
    · simp [maskedColumnExpectation, ih, hcard]
    · simp [maskedColumnExpectation, columnExpectation, ih]

open Classical in
theorem maskedColumnExpectation_independent {K V : Type*}
    [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (mask : List Bool) (assigned : List V) :
    maskedColumnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) mask assigned =
      (if LinearIndependent K assigned.get then
        (↑(∏ i ∈ Finset.range (mask.count true),
          (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (assigned.length+i))) : ℚ)
        else 0) / (Fintype.card V : ℚ)^(mask.count true) := by
  rw [maskedColumnExpectation_eq]
  conv_lhs => rw [← List.ofFn_get assigned, columnExpectation_independent]
  rw [independentCompletionCount_eq]
  split <;> simp_all

/-- Sample both coordinates at every position, applying the two locator masks
to their respective coordinate lists. -/
def pairedColumnExpectation {U V : Type*} [Fintype U] [Fintype V]
    (terminal : List U → List V → ℚ) :
    List (Bool × Bool) → List U → List V → ℚ
  | [], lhs, rhs => terminal lhs rhs
  | selected :: mask, lhs, rhs =>
    (∑ v : U × V, pairedColumnExpectation terminal mask
      (if selected.1 then v.1 :: lhs else lhs) (if selected.2 then v.2 :: rhs else rhs)) /
      Fintype.card (U × V)

theorem pairedColumnExpectation_mul {U V : Type*} [Fintype U] [Fintype V]
    (left : List U → ℚ) (right : List V → ℚ) (mask : List (Bool × Bool))
    (lhs : List U) (rhs : List V) :
    pairedColumnExpectation (fun l r => left l * right r) mask lhs rhs =
      maskedColumnExpectation left (mask.map Prod.fst) lhs *
        maskedColumnExpectation right (mask.map Prod.snd) rhs := by
  induction mask generalizing lhs rhs with
  | nil => rfl
  | cons selected mask ih =>
    simp only [pairedColumnExpectation, ih, List.map_cons, maskedColumnExpectation,
      Fintype.card_prod, Nat.cast_mul]
    rw [div_mul_div_comm, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Number of independent completions after testing the assigned columns. -/
def independentScoreNumerator (q dimension assigned remaining : ℕ) (independent : Bool) : ℕ :=
  if independent then ∏ i ∈ Finset.range remaining, (q^dimension - q^(assigned+i)) else 0

/-- Arithmetic part of the score after testing independence of the assigned columns. -/
def independentScore (q dimension alphabet assigned remaining : ℕ) (independent : Bool) : ℚ :=
  (independentScoreNumerator q dimension assigned remaining independent : ℚ) / (alphabet : ℚ)^remaining

theorem independentScoreNumerator_le (q dimension assigned remaining : ℕ) (independent : Bool) :
    independentScoreNumerator q dimension assigned remaining independent ≤ q^(dimension*remaining) := by
  rw [pow_mul]
  unfold independentScoreNumerator
  split
  · calc
      _ ≤ ∏ _i ∈ Finset.range remaining, q^dimension :=
        Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
      _ = _ := by simp
  · exact Nat.zero_le _

open Classical in
theorem independentScore_correct {K V : Type*}
    [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (mask : List Bool) (assigned : List V) (independent : Bool)
    (h : independent = true ↔ LinearIndependent K assigned.get) :
    independentScore (Fintype.card K) (Module.finrank K V) (Fintype.card V)
      assigned.length (mask.count true) independent =
    maskedColumnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) mask assigned := by
  rw [maskedColumnExpectation_independent]
  simp [independentScore, independentScoreNumerator, h]

theorem independentScore_binary_product (m k a b r s E : ℕ) (left right : Bool)
    (hE : m*r+k*s ≤ E) :
    independentScore 2 m (2^m) a r left * independentScore 2 k (2^k) b s right =
      (↑(independentScoreNumerator 2 m a r left * independentScoreNumerator 2 k b s right *
        2^(E-(m*r+k*s))) : ℚ) / 2^E := by
  simp only [independentScore, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, div_mul_div_comm,
    ← pow_mul, ← pow_add]
  conv_rhs => rw [← Nat.add_sub_of_le hE, pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

section LocatorFamily

variable {I U V : Type*} [Fintype U] [Fintype V]

/-- A single ambient column updates all locators, according to their masks
at the current position. -/
def extendLocatorFamily (selected : I → Bool × Bool) (v : U × V)
    (assigned : I → List U × List V) (i : I) : List U × List V :=
  ((if (selected i).1 then v.1 :: (assigned i).1 else (assigned i).1),
    (if (selected i).2 then v.2 :: (assigned i).2 else (assigned i).2))

def locatorFamilyExpectation (family : Finset I) (terminal : List U → List V → ℚ)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) : ℚ :=
  ∑ i ∈ family, pairedColumnExpectation terminal (mask.map fun m => m i)
    (assigned i).1 (assigned i).2

theorem locatorFamilyExpectation_step (family : Finset I)
    (terminal : List U → List V → ℚ) (selected : I → Bool × Bool)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyExpectation family terminal (selected :: mask) assigned =
      (∑ v : U × V, locatorFamilyExpectation family terminal mask
        (extendLocatorFamily selected v assigned)) / Fintype.card (U × V) := by
  simp only [locatorFamilyExpectation, List.map_cons, pairedColumnExpectation,
    extendLocatorFamily, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Greedy column selection for a family of locator masks with a supplied scorer. -/
def chooseLocatorColumns {S : Type*} [LinearOrder S] (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S) :
    List (I → Bool × Bool) → (I → List U × List V) → List (U × V) × (I → List U × List V)
  | [], assigned => ([], assigned)
  | selected :: mask, assigned =>
    let v := bestColumn candidates fallback (fun v => score mask (extendLocatorFamily selected v assigned))
    let result := chooseLocatorColumns candidates fallback score mask (extendLocatorFamily selected v assigned)
    (v :: result.1, result.2)

/-- Log the number of evaluated scores at each round, using the same cached
scores for choosing the next column. -/
def chooseLocatorColumnsWithTrace {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S) :
    List (I → Bool × Bool) → (I → List U × List V) →
      (List (U × V) × (I → List U × List V)) × List ℕ
  | [], assigned => (([], assigned), [])
  | selected :: mask, assigned =>
    let entries := candidates.map fun v => (v, score mask (extendLocatorFamily selected v assigned))
    let v := ((entries.argmax Prod.snd).map Prod.fst).getD fallback
    let result := chooseLocatorColumnsWithTrace candidates fallback score mask
      (extendLocatorFamily selected v assigned)
    ((v :: result.1.1, result.1.2), entries.length :: result.2)

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumnsWithTrace_spec {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    chooseLocatorColumnsWithTrace candidates fallback score mask assigned =
      (chooseLocatorColumns candidates fallback score mask assigned,
        List.replicate mask.length candidates.length) := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    simp only [chooseLocatorColumnsWithTrace, chooseLocatorColumns, bestColumn, ih,
      List.length_map, List.length_cons, List.replicate_succ]

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumnsWithTrace_sum {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumnsWithTrace candidates fallback score mask assigned).2.sum =
      mask.length * candidates.length := by
  rw [chooseLocatorColumnsWithTrace_spec]
  simp [List.sum_replicate]

/-- Read the selected columns in chronological order into the two restrictions
for each locator. The stored restriction lists have reverse chronological order. -/
def replayLocatorColumns {I U V : Type*} (mask : List (I → Bool × Bool))
    (columns : List (U × V)) (assigned : I → List U × List V) :
    I → List U × List V :=
  (mask.zip columns).foldl (fun state (selected, v) => extendLocatorFamily selected v state) assigned

omit [Fintype U] [Fintype V] in
theorem replayLocatorColumns_filterMap (mask : List (I → Bool × Bool))
    (columns : List (U × V)) (assigned : I → List U × List V) (i : I) :
    replayLocatorColumns mask columns assigned i =
      (((mask.zip columns).filterMap (fun (f, v) => if (f i).1 then some v.1 else none)).reverse ++
        (assigned i).1,
       ((mask.zip columns).filterMap (fun (f, v) => if (f i).2 then some v.2 else none)).reverse ++
        (assigned i).2) := by
  induction mask generalizing columns assigned with
  | nil => rfl
  | cons selected mask ih =>
    cases columns with
    | nil => simp [replayLocatorColumns]
    | cons v columns =>
      change replayLocatorColumns mask columns (extendLocatorFamily selected v assigned) i = _
      rw [ih]
      cases hl : (selected i).1 <;> cases hr : (selected i).2 <;>
        simp [extendLocatorFamily, hl, hr]

omit [Fintype U] [Fintype V] in
theorem replayLocatorColumns_indexed {J : Type*} (indices : List J)
    (selected : J → I → Bool × Bool) (column : J → U × V)
    (assigned : I → List U × List V) (i : I) :
    replayLocatorColumns (indices.map selected) (indices.map column) assigned i =
      ((((indices.filter fun j => (selected j i).1).reverse).map fun j => (column j).1) ++
        (assigned i).1,
       (((indices.filter fun j => (selected j i).2).reverse).map fun j => (column j).2) ++
        (assigned i).2) := by
  induction indices generalizing assigned with
  | nil => rfl
  | cons j indices ih =>
    change replayLocatorColumns (indices.map selected) (indices.map column)
      (extendLocatorFamily (selected j) (column j) assigned) i = _
    rw [ih]
    cases hl : (selected j i).1 <;> cases hr : (selected j i).2 <;>
      simp [extendLocatorFamily, hl, hr]

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumns_length {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumns candidates fallback score mask assigned).1.length = mask.length := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih => simp [chooseLocatorColumns, ih]

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumns_replay {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumns candidates fallback score mask assigned).2 =
      replayLocatorColumns mask (chooseLocatorColumns candidates fallback score mask assigned).1 assigned := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    simpa only [chooseLocatorColumns, replayLocatorColumns, List.zip_cons_cons, List.foldl_cons]
      using ih (extendLocatorFamily selected
        (bestColumn candidates fallback (fun v => score mask (extendLocatorFamily selected v assigned)))
        assigned)

omit [Fintype U] [Fintype V] in
theorem replayLocatorColumns_lengths (mask : List (I → Bool × Bool))
    (columns : List (U × V)) (assigned : I → List U × List V)
    (h : columns.length = mask.length) (i : I) :
    let result := replayLocatorColumns mask columns assigned i
    result.1.length = (assigned i).1.length + (mask.map fun f => (f i).1).count true ∧
    result.2.length = (assigned i).2.length + (mask.map fun f => (f i).2).count true := by
  induction mask generalizing columns assigned with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h
    simp [replayLocatorColumns]
  | cons selected mask ih =>
    cases columns with
    | nil => simp at h
    | cons v columns =>
      have hlen : columns.length = mask.length := by simpa using h
      have hnext := ih columns (extendLocatorFamily selected v assigned) hlen
      simp only [replayLocatorColumns, List.zip_cons_cons, List.foldl_cons, List.map_cons]
      rcases hnext with ⟨hl, hr⟩
      unfold replayLocatorColumns at hl hr
      rw [hl, hr]
      cases hl' : (selected i).1 <;> cases hr' : (selected i).2 <;>
        simp [extendLocatorFamily, hl', hr'] <;> omega

theorem chooseLocatorColumns_preserves (family : Finset I) (terminal : List U → List V → ℚ)
    (candidates : List (U × V)) (fallback : U × V) (complete : ∀ v, v ∈ candidates)
    (score : List (I → Bool × Bool) → (I → List U × List V) → ℚ)
    (correct : ∀ mask assigned, score mask assigned = locatorFamilyExpectation family terminal mask assigned)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyExpectation family terminal mask assigned ≤
      ∑ i ∈ family, terminal
        ((chooseLocatorColumns candidates fallback score mask assigned).2 i).1
        ((chooseLocatorColumns candidates fallback score mask assigned).2 i).2 := by
  let _ : Nonempty (U × V) := ⟨fallback⟩
  have hcard : (0 : ℚ) < Fintype.card (U × V) := by exact_mod_cast Fintype.card_pos
  have hne : candidates ≠ [] := fun he => by simpa [he] using complete fallback
  induction mask generalizing assigned with
  | nil => simp [locatorFamilyExpectation, pairedColumnExpectation, chooseLocatorColumns]
  | cons selected mask ih =>
    let value (v : U × V) := score mask (extendLocatorFamily selected v assigned)
    let column := bestColumn candidates fallback value
    have hmax := (bestColumn_spec candidates fallback value hne).2
    rw [locatorFamilyExpectation_step]
    refine le_trans ?_ (ih (extendLocatorFamily selected column assigned))
    simp only [← correct]
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ _v : U × V, value column := Finset.sum_le_sum fun v _ => hmax v (complete v)
      _ = _ := by simp [value, mul_comm]

/-- Sum the factored completion scores, using one independence test per side
of each locator. -/
def locatorFamilyScore (family : Finset I) (q leftDim rightDim : ℕ)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) : ℚ :=
  ∑ i ∈ family,
    independentScore q leftDim (Fintype.card U) (assigned i).1.length
      ((mask.map fun m => (m i).1).count true) (leftTest (assigned i).1) *
    independentScore q rightDim (Fintype.card V) (assigned i).2.length
      ((mask.map fun m => (m i).2).count true) (rightTest (assigned i).2)

variable {K : Type*} [DivisionRing K] [Fintype K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

open Classical in
theorem locatorFamilyScore_correct (family : Finset I)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (leftCorrect : ∀ cols, leftTest cols = true ↔ LinearIndependent K cols.get)
    (rightCorrect : ∀ cols, rightTest cols = true ↔ LinearIndependent K cols.get)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyScore family (Fintype.card K) (Module.finrank K U) (Module.finrank K V)
      leftTest rightTest mask assigned =
    locatorFamilyExpectation family (fun l r =>
      (if LinearIndependent K l.get then 1 else 0) *
      (if LinearIndependent K r.get then 1 else 0)) mask assigned := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pairedColumnExpectation_mul, List.map_map, List.map_map]
  rw [independentScore_correct _ _ _ (leftCorrect _),
      independentScore_correct _ _ _ (rightCorrect _)]
  rfl

open Classical in
theorem chooseLocatorColumns_goodCount (family : Finset I)
    (candidates : List (U × V)) (fallback : U × V) (complete : ∀ v, v ∈ candidates)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (leftCorrect : ∀ cols, leftTest cols = true ↔ LinearIndependent K cols.get)
    (rightCorrect : ∀ cols, rightTest cols = true ↔ LinearIndependent K cols.get)
    (q leftDim rightDim : ℕ) (hq : q = Fintype.card K)
    (hl : leftDim = Module.finrank K U) (hr : rightDim = Module.finrank K V)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    let score := locatorFamilyScore family q leftDim rightDim leftTest rightTest
    let final := (chooseLocatorColumns candidates fallback score mask assigned).2
    score mask assigned ≤ ((family.filter fun i =>
      LinearIndependent K (final i).1.get ∧ LinearIndependent K (final i).2.get).card : ℚ) := by
  subst q leftDim rightDim
  dsimp only
  rw [locatorFamilyScore_correct family leftTest rightTest leftCorrect rightCorrect]
  refine (chooseLocatorColumns_preserves family _ candidates fallback complete _
    (locatorFamilyScore_correct family leftTest rightTest leftCorrect rightCorrect)
    mask assigned).trans_eq ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

end LocatorFamily

/-- Integer score for comparing candidates at the same selection round. -/
def binaryLocatorFamilyNumerator {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) : ℕ :=
  ∑ i ∈ family,
    let r := (mask.map fun f => (f i).1).count true
    let s := (mask.map fun f => (f i).2).count true
    (independentScoreNumerator 2 m (assigned i).1.length r (binaryIndependent (assigned i).1) *
      independentScoreNumerator 2 k (assigned i).2.length s (binaryIndependent (assigned i).2)) <<<
      ((m+k)*mask.length-(m*r+k*s))

/-- An upper count for the two elimination tests in each locator contribution. -/
def binaryLocatorFamilyEliminationWork {I : Type*} {m k : ℕ} (family : Finset I)
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) : ℕ :=
  ∑ i ∈ family, ((binaryIndependentWithWork (assigned i).1).2 +
    (binaryIndependentWithWork (assigned i).2).2)

theorem binaryLocatorFamilyEliminationWork_le {I : Type*} {m k : ℕ} (family : Finset I)
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (h : ∀ i ∈ family, (assigned i).1.length ≤ m ∧ (assigned i).2.length ≤ k) :
    binaryLocatorFamilyEliminationWork family assigned ≤ family.card * (m^3+k^3) := by
  unfold binaryLocatorFamilyEliminationWork
  calc
    _ ≤ ∑ _i ∈ family, (m^3+k^3) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hl, hr⟩ := h i hi
      have hleft := (binaryIndependentWithWork_spec (assigned i).1).2
      have hright := (binaryIndependentWithWork_spec (assigned i).2).2
      refine Nat.add_le_add (hleft.trans ?_) (hright.trans ?_)
      · rw [show m^3 = m*m^2 by ring]
        exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left hl 2)
      · rw [show k^3 = k*k^2 by ring]
        exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left hr 2)
    _ = _ := by simp

/-- Committing a column transfers one selected position from the remaining
mask to the assigned list, preserving the total size on each side. -/
theorem extendLocatorFamily_totalLengths {I U V : Type*} (selected : I → Bool × Bool)
    (v : U × V) (mask : List (I → Bool × Bool)) (assigned : I → List U × List V)
    (i : I) :
    let next := extendLocatorFamily selected v assigned i
    next.1.length + ((mask.map fun f => (f i).1).count true) =
      (assigned i).1.length + (((selected :: mask).map fun f => (f i).1).count true) ∧
    next.2.length + ((mask.map fun f => (f i).2).count true) =
      (assigned i).2.length + (((selected :: mask).map fun f => (f i).2).count true) := by
  cases hl : (selected i).1 <;> cases hr : (selected i).2 <;>
    simp [extendLocatorFamily, hl, hr] <;> omega

theorem binaryLocatorFamilyEliminationWork_candidate_le {I : Type*} {m k : ℕ}
    (family : Finset I) (selected : I → Bool × Bool) (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (candidate : (Fin m → ZMod 2) × (Fin k → ZMod 2))
    (h : ∀ i ∈ family,
      (assigned i).1.length + (((selected :: mask).map fun f => (f i).1).count true) = m ∧
      (assigned i).2.length + (((selected :: mask).map fun f => (f i).2).count true) = k) :
    binaryLocatorFamilyEliminationWork family (extendLocatorFamily selected candidate assigned) ≤
      family.card * (m^3+k^3) := by
  apply binaryLocatorFamilyEliminationWork_le
  intro i hi
  have ⟨hl, hr⟩ := extendLocatorFamily_totalLengths selected candidate mask assigned i
  obtain ⟨hm, hk⟩ := h i hi
  omega

/-- Charge both elimination tests for each candidate, then continue with
the column chosen by the integer scorer. -/
def binaryLocatorEliminationWork {I : Type*} {m k : ℕ} (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2))) :
    List (I → Bool × Bool) → (I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) → ℕ
  | [], _ => 0
  | selected :: mask, assigned =>
    let extend := fun v => extendLocatorFamily selected v assigned
    let v := bestColumn candidates (0, 0) (fun c => binaryLocatorFamilyNumerator m k family mask (extend c))
    binaryLocatorEliminationWork family candidates mask (extend v) +
      (candidates.map fun c => binaryLocatorFamilyEliminationWork family (extend c)).sum

theorem binaryLocatorEliminationWork_le {I : Type*} {m k : ℕ} (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (h : ∀ i ∈ family,
      (assigned i).1.length + ((mask.map fun f => (f i).1).count true) = m ∧
      (assigned i).2.length + ((mask.map fun f => (f i).2).count true) = k) :
    binaryLocatorEliminationWork family candidates mask assigned ≤
      mask.length * (candidates.length * (family.card * (m^3+k^3))) := by
  induction mask generalizing assigned with
  | nil => simp [binaryLocatorEliminationWork]
  | cons selected mask ih =>
    let extend := fun v => extendLocatorFamily selected v assigned
    let best := bestColumn candidates (0, 0)
      (fun c => binaryLocatorFamilyNumerator m k family mask (extend c))
    let cost := fun c => binaryLocatorFamilyEliminationWork family (extend c)
    let B := family.card * (m^3+k^3)
    have hc (c) : cost c ≤ B :=
      binaryLocatorFamilyEliminationWork_candidate_le family selected mask assigned c h
    have hround (cs : List ((Fin m → ZMod 2) × (Fin k → ZMod 2))) : (cs.map cost).sum ≤ cs.length * B := by
      induction cs with
      | nil => simp
      | cons c cs hs =>
        simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
          Nat.add_comm] using Nat.add_le_add (hc c) hs
    have hi := ih (extend best) (by
      intro i hi
      exact (extendLocatorFamily_totalLengths selected best mask assigned i).imp
        (fun hl => hl.trans (h i hi).1) (fun hr => hr.trans (h i hi).2))
    change binaryLocatorEliminationWork family candidates mask (extend best) +
      (candidates.map cost).sum ≤ (mask.length+1) * (candidates.length * B)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hi (hround candidates)

/-- All candidates at a round share a dyadic denominator, with a bounded numerator. -/
theorem binaryLocatorFamilyScore_dyadic {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    let E := (m+k)*mask.length
    let numerator := binaryLocatorFamilyNumerator m k family mask assigned
    numerator ≤ family.card * 2^E ∧
      locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask assigned =
        (numerator : ℚ) / 2^E := by
  simp only [binaryLocatorFamilyNumerator, Nat.shiftLeft_eq]
  let E := (m+k)*mask.length
  let r (i : I) := ((mask.map fun f => (f i).1).count true)
  let s (i : I) := ((mask.map fun f => (f i).2).count true)
  let a (i : I) := independentScoreNumerator 2 m (assigned i).1.length (r i) (binaryIndependent (assigned i).1)
  let b (i : I) := independentScoreNumerator 2 k (assigned i).2.length (s i) (binaryIndependent (assigned i).2)
  let num (i : I) := a i * b i * 2^(E-(m*r i+k*s i))
  have hE (i : I) : m*r i+k*s i ≤ E := by
    have hleft : r i ≤ mask.length := by simpa [r] using List.count_le_length (a := true) (l := mask.map fun f => (f i).1)
    have hright : s i ≤ mask.length := by simpa [s] using List.count_le_length (a := true) (l := mask.map fun f => (f i).2)
    unfold E
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hleft) (Nat.mul_le_mul_left _ hright)
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ family, num i) ≤ family.card * 2^E
    calc
      _ ≤ ∑ _i ∈ family, 2^E := by
        apply Finset.sum_le_sum
        intro i _
        have ha : a i ≤ 2^(m*r i) := independentScoreNumerator_le _ _ _ _ _
        have hb : b i ≤ 2^(k*s i) := independentScoreNumerator_le _ _ _ _ _
        calc
          num i ≤ (2^(m*r i)*2^(k*s i))*2^(E-(m*r i+k*s i)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
          _ = 2^E := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le (hE i)]
      _ = _ := by simp [E]
  · change locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask assigned =
      (↑(∑ i ∈ family, num i) : ℚ) / 2^E
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact independentScore_binary_product m k _ _ (r i) (s i) E _ _ (hE i)

theorem binaryLocatorFamilyNumerator_le_iff {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (a b : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    binaryLocatorFamilyNumerator m k family mask a ≤ binaryLocatorFamilyNumerator m k family mask b ↔
      locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask a ≤
        locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask b := by
  rw [(binaryLocatorFamilyScore_dyadic m k family mask a).2,
    (binaryLocatorFamilyScore_dyadic m k family mask b).2,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem chooseLocatorColumns_binaryNumerator {I : Type*} (m k : ℕ) (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    chooseLocatorColumns candidates (0, 0) (binaryLocatorFamilyNumerator m k family) mask assigned =
      chooseLocatorColumns candidates (0, 0)
        (locatorFamilyScore family 2 m k binaryIndependent binaryIndependent) mask assigned := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    have hbest := bestColumn_congr_order candidates (0, 0)
      (fun v => binaryLocatorFamilyNumerator m k family mask (extendLocatorFamily selected v assigned))
      (fun v => locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask
        (extendLocatorFamily selected v assigned)) (by
        intro a b
        simpa only [not_le] using
          (binaryLocatorFamilyNumerator_le_iff m k family mask
            (extendLocatorFamily selected b assigned) (extendLocatorFamily selected a assigned)).not)
    simp only [chooseLocatorColumns, hbest, ih]

/-- Every ambient position contributes to the left restriction or its complement. -/
def binaryLocatorMasks {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) :
    List (I → Bool × Bool) :=
  (List.finRange n).map fun j i => (decide (j ∈ subset i), decide (j ∈ (subset i)ᶜ))

theorem binaryLocatorMasks_counts {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) (i : I) :
    ((binaryLocatorMasks subset).map fun f => (f i).1).count true = (subset i).card ∧
    ((binaryLocatorMasks subset).map fun f => (f i).2).count true = ((subset i)ᶜ).card := by
  constructor
  · simpa [binaryLocatorMasks, List.count, List.countP_eq_length_filter, retainedIndices,
      List.filter_map, Function.comp_def] using retainedIndices_length (subset i)
  · simpa [binaryLocatorMasks, List.count, List.countP_eq_length_filter, retainedIndices,
      List.filter_map, Function.comp_def] using retainedIndices_length (subset i)ᶜ

theorem binaryLocatorMasks_replay {I : Type*} {m k n : ℕ}
    (subset : I → Finset (Fin n)) (Γ : Matrix (Fin m) (Fin n) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin n) (ZMod 2)) (i : I) :
    replayLocatorColumns (binaryLocatorMasks subset)
      (List.ofFn fun j => (Γ.col j, Ξ.col j)) (fun _ => ([], [])) i =
      ((retainedIndices (subset i)).map Γ.col, (retainedIndices (subset i)ᶜ).map Ξ.col) := by
  rw [List.ofFn_eq_map]
  simp [binaryLocatorMasks, replayLocatorColumns_indexed, retainedIndices]

private theorem binaryInitialScore_lower (d : ℕ) :
    (9/32 : ℚ) ≤ independentScore 2 d (2^d) 0 d true := by
  have hcard : Nat.card (Matrix (Fin d) (Fin d) (ZMod 2))ˣ =
      ∏ i ∈ Finset.range d, (2^d - 2^i) := by
    rw [Matrix.card_GL_field, ZMod.card]
    exact Fin.prod_univ_eq_prod_range (fun i => 2^d - 2^i) d
  have hprob := binaryBasisProbability_lower d
  rw [← binaryMatrix_invertible_fraction, hcard] at hprob
  apply Rat.cast_le (K := ℝ) |>.mp
  change ((9/32 : ℚ) : ℝ) ≤ _
  push_cast
  exact (show (9/32 : ℝ) ≤ (independentScore 2 d (2^d) 0 d true : ℝ) by
    simpa [independentScore, independentScoreNumerator] using hprob)

open Classical in
theorem binaryLocatorColumns_goodCount {I : Type*} (m k : ℕ) (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (complete : ∀ v, v ∈ candidates) (mask : List (I → Bool × Bool))
    (leftCount : ∀ i ∈ family, (mask.map fun f => (f i).1).count true = m)
    (rightCount : ∀ i ∈ family, (mask.map fun f => (f i).2).count true = k) :
    let score := locatorFamilyScore family 2 m k (binaryIndependent (d := m)) (binaryIndependent (d := k))
    let final := (chooseLocatorColumns candidates (0, 0) score mask (fun _ => ([], []))).2
    (81/1024 : ℚ) * family.card ≤ ((family.filter fun i =>
      LinearIndependent (ZMod 2) (final i).1.get ∧
      LinearIndependent (ZMod 2) (final i).2.get).card : ℚ) := by
  dsimp only
  have hgreedy := chooseLocatorColumns_goodCount family candidates (0, 0) complete
    binaryIndependent binaryIndependent binaryIndependent_correct binaryIndependent_correct
    2 m k (by simp) (by simp [Module.finrank_fintype_fun_eq_card])
    (by simp [Module.finrank_fintype_fun_eq_card])
    mask (fun _ => ([], []))
  dsimp only at hgreedy
  refine le_trans ?_ hgreedy
  unfold locatorFamilyScore
  calc
    (81/1024 : ℚ) * family.card = ∑ _i ∈ family, (81/1024 : ℚ) := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [leftCount i hi, rightCount i hi, List.length_nil, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, binaryIndependent]
      have hm := binaryInitialScore_lower m
      have hk := binaryInitialScore_lower k
      have h := mul_le_mul hm hk (by norm_num) (by linarith)
      norm_num at h ⊢
      exact h

private abbrev BinaryLocator (m k : ℕ) :=
  {s : Finset (Fin (m+k)) // s.card = m}

/-- The concrete encoder orders the selected positions and their complement
by the same reverse enumeration used by the selector. -/
def binaryLocatorIndex (m k : ℕ) (s : BinaryLocator m k) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  have hl : (retainedIndices s.val).length = m := (retainedIndices_length _).trans s.property
  have hr : (retainedIndices s.valᶜ).length = k := (retainedIndices_length _).trans (by
    simp [Finset.card_compl, s.property])
  let left := (Fin.castOrderIso hl.symm).toEquiv.trans (retainedIndexEquiv s.val)
  let right := (Fin.castOrderIso hr.symm).toEquiv.trans (retainedIndexEquiv s.valᶜ)
  let complement : (s.valᶜ : Finset (Fin (m+k))) ≃ {j : Fin (m+k) // j ∉ s.val} :=
    Equiv.subtypeEquivRight (fun j => Finset.mem_compl)
  exact (Equiv.sumCongr left (right.trans complement)).trans (Equiv.sumCompl (· ∈ s.val))

theorem binaryLocatorIndex_left (m k : ℕ) (s : BinaryLocator m k) (j : Fin m) :
    binaryLocatorIndex m k s (.inl j) ∈ s.val := by
  exact Subtype.property (p := fun j : Fin (m+k) => j ∈ s.val) _

theorem binaryLocatorIndex_right (m k : ℕ) (s : BinaryLocator m k) (j : Fin k) :
    binaryLocatorIndex m k s (.inr j) ∉ s.val := by
  exact Subtype.property (p := fun j : Fin (m+k) => j ∉ s.val) _

theorem binaryLocatorFamily_card_le (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    family.card ≤ 2^(m+k) := by
  have h := Fintype.card_le_of_injective
    (fun s : family => s.val.val) (Subtype.val_injective.comp Subtype.val_injective)
  simpa using h

theorem binaryLocatorFamilyNumerator_fits (m k : ℕ) (family : Finset (BinaryLocator m k))
    (mask : List (BinaryLocator m k → Bool × Bool))
    (assigned : BinaryLocator m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (hmask : mask.length ≤ m+k) :
    binaryLocatorFamilyNumerator m k family mask assigned < 2^((m+k)^2+(m+k)+1) := by
  have h := (binaryLocatorFamilyScore_dyadic m k family mask assigned).1
  have hexp : (m+k)*mask.length ≤ (m+k)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ hmask
  calc
    _ ≤ family.card * 2^((m+k)*mask.length) := h
    _ ≤ 2^(m+k) * 2^((m+k)^2) :=
      Nat.mul_le_mul (binaryLocatorFamily_card_le m k family) (Nat.pow_le_pow_right (by decide) hexp)
    _ = 2^((m+k)^2+(m+k)) := by rw [← pow_add, Nat.add_comm]
    _ < _ := by
      rw [pow_succ (2 : ℕ) ((m+k)^2+(m+k))]
      have := Nat.two_pow_pos ((m+k)^2+(m+k))
      omega

/-- Assemble the greedy output columns into the two rectangular encoder matrices. -/
def chooseBinaryLocatorMatrices (m k : ℕ) (family : Finset (BinaryLocator m k))
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2))) :
    Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2) :=
  let mask := binaryLocatorMasks (fun s : BinaryLocator m k => s.val)
  let score := binaryLocatorFamilyNumerator m k family
  let chosen := (chooseLocatorColumns candidates (0, 0) score mask (fun _ => ([], []))).1
  have hlen : chosen.length = m+k := by
    rw [chooseLocatorColumns_length]
    simp [mask, binaryLocatorMasks]
  let get := fun j : Fin (m+k) => chosen.get (Fin.cast hlen.symm j)
  (fun i j => (get j).1 i, fun i j => (get j).2 i)

open Classical in
theorem chooseBinaryLocatorMatrices_goodCount (m k : ℕ) (family : Finset (BinaryLocator m k))
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (complete : ∀ v, v ∈ candidates) :
    let matrices := chooseBinaryLocatorMatrices m k family candidates
    (81/1024 : ℚ) * family.card ≤ ((family.filter fun s =>
      goodRestriction (locatorColumns m k s) matrices.1 &&
        goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2).card : ℚ) := by
  let mask := binaryLocatorMasks (fun s : BinaryLocator m k => s.val)
  let score := locatorFamilyScore family 2 m k (binaryIndependent (d := m)) (binaryIndependent (d := k))
  let initial : BinaryLocator m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2) :=
    fun _ => ([], [])
  let result := chooseLocatorColumns candidates (0, 0) score mask initial
  let matrices := chooseBinaryLocatorMatrices m k family candidates
  have hchosen : List.ofFn (fun j => (matrices.1.col j, matrices.2.col j)) = result.1 := by
    let chosen := (chooseLocatorColumns candidates (0, 0)
      (binaryLocatorFamilyNumerator m k family) mask initial).1
    have hlen : chosen.length = m+k := by
      change (chooseLocatorColumns candidates (0, 0)
        (binaryLocatorFamilyNumerator m k family) mask initial).1.length = m+k
      rw [chooseLocatorColumns_length]
      simp [mask, binaryLocatorMasks]
    have hpair : List.ofFn (fun j => (matrices.1.col j, matrices.2.col j)) = chosen := by
      change List.ofFn (fun j : Fin (m+k) => chosen.get (Fin.cast hlen.symm j)) = chosen
      apply List.ext_get
      · simpa using hlen.symm
      · intro i hi hj
        rw [List.get_ofFn]
        rfl
    exact hpair.trans (congrArg Prod.fst
      (chooseLocatorColumns_binaryNumerator m k family candidates mask initial))
  have hdensity := binaryLocatorColumns_goodCount m k family candidates complete mask
    (fun s _ => (binaryLocatorMasks_counts Subtype.val s).1.trans s.property)
    (fun s _ => (binaryLocatorMasks_counts Subtype.val s).2.trans (by
      simp [Finset.card_compl, s.property]))
  refine hdensity.trans_eq ?_
  congr 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro s _
  have hstate : result.2 s =
      ((retainedIndices s.val).map matrices.1.col,
        (retainedIndices s.valᶜ).map matrices.2.col) := by
    change (chooseLocatorColumns candidates (0, 0) score mask initial).2 s = _
    rw [chooseLocatorColumns_replay]
    change replayLocatorColumns mask result.1 initial s = _
    rw [← hchosen]
    exact binaryLocatorMasks_replay Subtype.val matrices.1 matrices.2 s
  change (LinearIndependent (ZMod 2) (result.2 s).1.get ∧
    LinearIndependent (ZMod 2) (result.2 s).2.get) ↔ _
  rw [hstate]
  simp only [Bool.and_eq_true]
  rw [goodRestriction_iff_retainedIndices s.val _ (locatorColumns_selected m k s)
    (locatorColumns_complement m k s)]
  rw [goodRestriction_iff_retainedIndices s.valᶜ _]
  · intro j
    simpa using locatorColumns_complement m k s j
  · intro j
    simpa using locatorColumns_selected m k s j

/-- Enumerate binary column vectors by their leading coordinate. -/
def binaryColumnCandidates : (d : ℕ) → List (Fin d → ZMod 2)
  | 0 => [0]
  | d+1 =>
    let tail := binaryColumnCandidates d
    (tail.map (Fin.cons 0)) ++ (tail.map (Fin.cons 1))

theorem binaryColumnCandidates_length (d : ℕ) :
    (binaryColumnCandidates d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [binaryColumnCandidates, List.length_append, List.length_map, ih, pow_succ]
    omega

theorem mem_binaryColumnCandidates (d : ℕ) (v : Fin d → ZMod 2) :
    v ∈ binaryColumnCandidates d := by
  induction d with
  | zero =>
    simp only [binaryColumnCandidates, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ d ih =>
    have htail := ih (Fin.tail v)
    have hbit : v 0 = 0 ∨ v 0 = 1 := by
      generalize v 0 = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [← Fin.cons_self_tail v]
    rcases hbit with h | h <;> rw [h]
    · exact List.mem_append_left _ (List.mem_map_of_mem htail)
    · exact List.mem_append_right _ (List.mem_map_of_mem htail)

/-- Select only the left matrix, with a singleton alphabet and empty mask
on the unused side. -/
def singleBinaryLocatorColumns {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) :
    List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) ×
      (I → List (Fin d → ZMod 2) × List (Fin 0 → ZMod 2)) :=
  chooseLocatorColumns ((binaryColumnCandidates d).map fun v => (v, 0)) (0, 0)
    (binaryLocatorFamilyNumerator d 0 family)
    (mask.map fun m i => (m i, false)) (fun _ => ([], []))

open Classical in
theorem singleBinaryLocatorColumns_goodCount {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) (hsize : ∀ i ∈ family, (mask.map fun m => m i).count true = d) :
    let result := singleBinaryLocatorColumns d family mask
    (9/32 : ℚ)*family.card ≤ ((family.filter fun i =>
      LinearIndependent (ZMod 2) (result.2 i).1.get).card : ℚ) := by
  let candidates : List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) :=
    (binaryColumnCandidates d).map fun v => (v, 0)
  let paired := mask.map fun m i => (m i, false)
  have hcomplete (v : (Fin d → ZMod 2) × (Fin 0 → ZMod 2)) : v ∈ candidates := by
    exact List.mem_map.mpr ⟨v.1, mem_binaryColumnCandidates d v.1,
      Prod.ext rfl (Subsingleton.elim _ _)⟩
  have h := chooseLocatorColumns_goodCount family candidates (0, 0) hcomplete
    binaryIndependent binaryIndependent binaryIndependent_correct binaryIndependent_correct
    2 d 0 (by simp) (by simp [Module.finrank_fintype_fun_eq_card])
    (by simp [Module.finrank_fintype_fun_eq_card]) paired (fun _ => ([], []))
  dsimp only at h
  have hstart : (9/32 : ℚ)*family.card ≤
      locatorFamilyScore family 2 d 0 (binaryIndependent (d := d)) (binaryIndependent (d := 0)) paired
        (fun _ => ([], [])) := by
    unfold locatorFamilyScore
    rw [show (9/32 : ℚ)*family.card = ∑ _i ∈ family, (9/32 : ℚ) by simp [mul_comm]]
    apply Finset.sum_le_sum
    intro i hi
    simp only [paired, List.map_map, Function.comp_def, hsize i hi, List.length_nil,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, binaryIndependent]
    have hz : (mask.map fun _ => false).count true = 0 := by simp [List.count_replicate]
    rw [hz]
    simpa [independentScore, independentScoreNumerator] using binaryInitialScore_lower d
  have he := chooseLocatorColumns_binaryNumerator d 0 family candidates paired (fun _ => ([], []))
  change (9/32 : ℚ)*family.card ≤ ((family.filter fun i =>
    LinearIndependent (ZMod 2)
      ((chooseLocatorColumns candidates (0, 0) (binaryLocatorFamilyNumerator d 0 family)
        paired (fun _ => ([], []))).2 i).1.get).card : ℚ)
  rw [he]
  refine (hstart.trans h).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm, hl, _⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm, hl⟩

theorem singleBinaryLocatorColumns_length {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) :
    (singleBinaryLocatorColumns d family mask).1.length = mask.length := by
  unfold singleBinaryLocatorColumns
  rw [chooseLocatorColumns_length, List.length_map]

theorem singleBinaryLocatorScoreEvaluations {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) :
    (chooseLocatorColumnsWithTrace ((binaryColumnCandidates d).map fun v =>
      (v, (0 : Fin 0 → ZMod 2))) (0, 0) (binaryLocatorFamilyNumerator d 0 family)
      (mask.map fun f i => (f i, false)) (fun _ => ([], []))).2.sum =
      mask.length * 2^d := by
  rw [chooseLocatorColumnsWithTrace_sum, List.length_map, List.length_map, binaryColumnCandidates_length]

/-- Charge the elimination work of a single pass with a singleton unused factor. -/
def singleBinaryLocatorEliminationWork {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) : ℕ :=
  binaryLocatorEliminationWork family ((binaryColumnCandidates d).map fun v =>
    (v, (0 : Fin 0 → ZMod 2))) (mask.map fun f i => (f i, false)) (fun _ => ([], []))

theorem singleBinaryLocatorEliminationWork_le {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) (hsize : ∀ i ∈ family, (mask.map fun f => f i).count true = d) :
    singleBinaryLocatorEliminationWork d family mask ≤ mask.length * (2^d * (family.card*d^3)) := by
  unfold singleBinaryLocatorEliminationWork
  have h := binaryLocatorEliminationWork_le family ((binaryColumnCandidates d).map fun v =>
    (v, (0 : Fin 0 → ZMod 2))) (mask.map fun f i => (f i, false)) (fun _ => ([], [])) (by
    intro i hi
    simp [List.map_map, Function.comp_def, hsize i hi, List.count_replicate])
  simpa [binaryColumnCandidates_length] using h

private def singleBinaryMask {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) :
    List (I → Bool) :=
  (List.finRange n).map fun j i => decide (j ∈ subset i)

def singleBinaryLocatorMatrix {I : Type*} {n : ℕ} (d : ℕ) (family : Finset I)
    (subset : I → Finset (Fin n)) : Matrix (Fin d) (Fin n) (ZMod 2) :=
  let cols := (singleBinaryLocatorColumns d family (singleBinaryMask subset)).1
  have hlen : cols.length = n := by rw [singleBinaryLocatorColumns_length]; simp [singleBinaryMask]
  fun i j => (cols.get (Fin.cast hlen.symm j)).1 i

open Classical in
theorem singleBinaryLocatorMatrix_goodCount {I : Type*} {n : ℕ} (d : ℕ) (family : Finset I)
    (subset : I → Finset (Fin n)) (hsize : ∀ i ∈ family, (subset i).card = d) :
    let M := singleBinaryLocatorMatrix d family subset
    (9/32 : ℚ)*family.card ≤ ((family.filter fun i => LinearIndependent (ZMod 2)
      ((retainedIndices (subset i)).map M.col).get).card : ℚ) := by
  let mask := singleBinaryMask subset
  let res := singleBinaryLocatorColumns d family mask
  let M := singleBinaryLocatorMatrix d family subset
  have hlen : res.1.length = n := (singleBinaryLocatorColumns_length d family mask).trans (by
    simp [mask, singleBinaryMask])
  let col := fun j : Fin n => res.1.get (Fin.cast hlen.symm j)
  have hcols : List.ofFn col = res.1 := by
    apply List.ext_get
    · simpa using hlen.symm
    · intro i hi hj
      rw [List.get_ofFn]
      rfl
  have hstate (i : I) : (res.2 i).1 = (retainedIndices (subset i)).map M.col := by
    have hreplay : res.2 = replayLocatorColumns (mask.map fun f i => (f i, false)) res.1
        (fun _ => ([], [])) := by
      unfold res singleBinaryLocatorColumns
      exact chooseLocatorColumns_replay _ _ _ _ _
    rw [hreplay, ← hcols, List.ofFn_eq_map]
    simp only [mask, singleBinaryMask, List.map_map]
    rw [replayLocatorColumns_indexed]
    simp [retainedIndices]
    intro j _
    rfl
  have hdensity := singleBinaryLocatorColumns_goodCount d family mask (fun i hi => by
    simpa only [binaryLocatorMasks, mask, singleBinaryMask, List.map_map, Function.comp_def, Prod.fst]
      using (binaryLocatorMasks_counts subset i).1.trans (hsize i hi))
  dsimp only at hdensity ⊢
  refine hdensity.trans_eq ?_
  apply congrArg (fun s : Finset I => (s.card : ℚ))
  apply Finset.filter_congr
  intro i _
  exact Eq.to_iff (congrArg (fun xs : List (Fin d → ZMod 2) =>
    LinearIndependent (ZMod 2) xs.get) (hstate i))

/-- Size of the binary Hamming ball used for the translation radius. -/
def binaryBallVolume (n cap : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n → ZMod 2 => binaryWeight v ≤ cap).card

/-- Binary vectors are represented uniquely by their support sets. -/
def binarySupportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun j => x j ≠ 0
  invFun s j := if j ∈ s then 1 else 0
  left_inv x := by
    funext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x j = z
    fin_cases z
    · change (if (0 : ZMod 2) ≠ 0 then 1 else 0) = (0 : ZMod 2)
      simp
    · change (if (1 : ZMod 2) ≠ 0 then 1 else 0) = (1 : ZMod 2)
      simp
  right_inv s := by
    ext j
    by_cases h : j ∈ s <;> simp [h]

theorem binaryBallVolume_eq_sum_choose (n cap : ℕ) :
    binaryBallVolume n cap = ∑ j ∈ Finset.range (cap+1), n.choose j := by
  let sets := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ cap)
  have hm : ((Finset.univ.filter fun v => binaryWeight v ≤ cap).map
      (binarySupportEquiv n).toEmbedding) = sets := by
    ext s
    obtain ⟨v,rfl⟩ := (binarySupportEquiv n).surjective s
    simp [sets, binaryWeight, binarySupportEquiv]
  have hcard : binaryBallVolume n cap = sets.card := by
    rw [← hm, Finset.card_map]
    rfl
  rw [hcard, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (cap+1)) (fun s hs => by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (sets.filter fun s => s.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp [sets, Finset.mem_powersetCard, and_iff_right_of_imp (fun h : s.card = j => h ▸ hle)]
  rw [he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem binaryBallVolume_pos (n cap : ℕ) : 0 < binaryBallVolume n cap := by
  apply Finset.card_pos.mpr
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [binaryWeight]

theorem binaryBallVolume_le (n cap : ℕ) : binaryBallVolume n cap ≤ 2^n := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n → ZMod 2)))
    (p := fun v => binaryWeight v ≤ cap)
  simpa only [binaryBallVolume, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] using h

/-- The radius layer alone gives the entropy lower bound needed for the
number of translations. -/
theorem binaryBallVolume_log_lower (n cap : ℕ) (hcap : cap ≤ n) :
    selectionEntropy n cap - Real.log ((n : ℝ)+1) ≤ Real.log (binaryBallVolume n cap) := by
  have hchoose : n.choose cap ≤ binaryBallVolume n cap := by
    rw [binaryBallVolume_eq_sum_choose]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (n.choose j))
      (Finset.mem_range.mpr (Nat.lt_succ_self cap))
  have hpos : 0 < (n.choose cap : ℝ) := by exact_mod_cast Nat.choose_pos hcap
  exact (log_choose_entropy_bounds n cap hcap).1.trans
    (Real.log_le_log hpos (by exact_mod_cast hchoose))

/-- Below half weight, the largest binomial coefficient controls the
whole ball up to its number of shells. -/
theorem binaryBallVolume_entropy_upper (n cap : ℕ) (hcap : cap ≤ n / 2) :
    (binaryBallVolume n cap : ℝ) ≤ ((cap : ℝ)+1) * Real.exp (selectionEntropy n cap) := by
  rw [binaryBallVolume_eq_sum_choose]
  have hmono (c : ℕ) (hc : c ≤ n / 2) (j : ℕ) (hj : j ≤ c) :
      n.choose j ≤ n.choose c := by
    induction c with
    | zero => rw [Nat.eq_zero_of_le_zero hj]
    | succ c ih =>
      by_cases he : j = c+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hsum : (∑ j ∈ Finset.range (cap+1), n.choose j) ≤ (cap+1)*n.choose cap := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (cap+1), n.choose cap :=
        Finset.sum_le_sum fun j hj => hmono cap hcap j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp
  have hchoose : (n.choose cap : ℝ) ≤
      Real.exp (selectionEntropy n cap) := by
    have hpos : (0 : ℝ) < n.choose cap := by exact_mod_cast Nat.choose_pos (by omega)
    have hel := (log_choose_entropy_bounds n cap (by omega)).2
    simpa only [Real.exp_log hpos, selectionEntropy] using Real.exp_le_exp.mpr hel
  exact (by exact_mod_cast hsum :
    ((∑ j ∈ Finset.range (cap+1), n.choose j : ℕ) : ℝ) ≤
      ((cap : ℝ)+1) * n.choose cap).trans (mul_le_mul_of_nonneg_left hchoose (by positivity))

/-- The alphabet-to-ball ratio costs the complementary entropy, up to the
factor (n+1) from the finite binomial lower bound. -/
theorem binaryTranslationRatio_log_upper (n cap : ℕ) (hcap : cap ≤ n) :
    Real.log ((2 : ℝ)^n / binaryBallVolume n cap) ≤
      n * Real.log 2 - selectionEntropy n cap + Real.log ((n : ℝ)+1) := by
  have hv : 0 < (binaryBallVolume n cap : ℝ) := by exact_mod_cast binaryBallVolume_pos n cap
  rw [Real.log_div (by positivity) hv.ne', Real.log_pow]
  linarith only [binaryBallVolume_log_lower n cap hcap]

theorem binaryTranslationRatio_upper (n cap : ℕ) (hcap : cap ≤ n) :
    (2 : ℝ)^n / binaryBallVolume n cap ≤
      ((n : ℝ)+1) * Real.exp (n * Real.log 2 - selectionEntropy n cap) := by
  have hv : 0 < (binaryBallVolume n cap : ℝ) := by exact_mod_cast binaryBallVolume_pos n cap
  have h := Real.exp_le_exp.mpr (binaryTranslationRatio_log_upper n cap hcap)
  rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log (by positivity), mul_comm] at h
  exact h

/-- Construct the shared binary translation list for all requests of one shape. -/
def binaryTranslationCover {Q : Type*} (n cap requestBits : ℕ) (requests : Finset Q)
    (accept : Q → (Fin n → ZMod 2) → Bool) : List (Fin n → ZMod 2) :=
  translationCover (binaryColumnCandidates n) 0 accept
    (translationCoverRounds (2^n) (binaryBallVolume n cap) requestBits) requests

theorem binaryTranslationCover_complete {Q C D : Type*} [Fintype C] [Fintype D]
    (n cap requestBits : ℕ) (requests : Finset Q) (hsize : requests.card < 2^requestBits)
    (e : Q → (Fin n ⊕ D ≃ C)) (M : Q → Matrix (Fin n) C (ZMod 2))
    (fixed : Q → D → ZMod 2) (address : Q → Fin n → ZMod 2)
    (hgood : ∀ q ∈ requests, goodRestriction (e q) (M q) = true)
    (q : Q) (hq : q ∈ requests) :
    let accept := fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap
    ∃ shift ∈ binaryTranslationCover n cap requestBits requests accept, accept q shift = true := by
  let accept := fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap
  apply translationCover_complete (binaryColumnCandidates n) 0 (mem_binaryColumnCandidates n)
    accept (binaryBallVolume n cap) _ requests _ _ q hq
  · intro j hj
    exact (binaryTranslationGood_card (e j) (M j) (hgood j hj) (fixed j) (address j) cap).ge
  · have h := translationCoverRounds_suffice (2^n) (binaryBallVolume n cap) requestBits requests.card
      (binaryBallVolume_pos n cap) (binaryBallVolume_le n cap) hsize
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using h

theorem binaryTranslationCover_length_le {Q : Type*} (n cap requestBits : ℕ)
    (requests : Finset Q) (accept : Q → (Fin n → ZMod 2) → Bool) :
    (binaryTranslationCover n cap requestBits requests accept).length ≤
      translationCoverRounds (2^n) (binaryBallVolume n cap) requestBits :=
  translationCover_length_le _ _ _ _ _

/-- Assign each request to one shift in the shared list, breaking ties by position. -/
def routeTranslation {T Q : Type*} (shifts : List T) (accept : Q → T → Bool) (q : Q) :
    Option ℕ :=
  shifts.findIdx? (accept q)

/-- Evaluate the first accepted shift and accumulate the work of the
tests actually performed, including those that fail. -/
def routeTranslationWithWork {T : Type*} (test : T → Bool × ℕ) : List T → Option ℕ × ℕ
  | [] => (none, 0)
  | t :: ts =>
    let tested := test t
    if tested.1 then (some 0, tested.2)
    else
      let next := routeTranslationWithWork test ts
      (next.1.map (· + 1), tested.2 + next.2)

theorem routeTranslationWithWork_spec {T : Type*} (test : T → Bool × ℕ) (shifts : List T)
    (bound : ℕ) (hbound : ∀ t ∈ shifts, (test t).2 ≤ bound) :
    (routeTranslationWithWork test shifts).1 = shifts.findIdx? (fun t => (test t).1) ∧
      (routeTranslationWithWork test shifts).2 ≤ shifts.length * bound := by
  induction shifts with
  | nil => simp [routeTranslationWithWork]
  | cons t ts ih =>
    obtain ⟨hresult, hwork⟩ := ih (fun u hu => hbound u (List.mem_cons_of_mem t hu))
    have ht := hbound t List.mem_cons_self
    rw [routeTranslationWithWork, List.findIdx?_cons]
    dsimp only
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> simp only [hresult, true_and]
    · omega
    · omega

/-- Reading only the assigned pair of translation positions preserves each
middle contribution when the translated products are summed. -/
theorem sum_routedTranslationPair {T U Q R : Type*} [AddCommMonoid R]
    (left : List T) (right : List U) (acceptL : Q → T → Bool) (acceptR : Q → U → Bool)
    (requests : Finset Q) (value : Q → R)
    (hL : ∀ q ∈ requests, ∃ t ∈ left, acceptL q t = true)
    (hR : ∀ q ∈ requests, ∃ t ∈ right, acceptR q t = true) :
    (∑ i : Fin left.length, ∑ j : Fin right.length, ∑ q ∈ requests,
      if routeTranslation left acceptL q = some i.val ∧ routeTranslation right acceptR q = some j.val
      then value q else 0) = ∑ q ∈ requests, value q := by
  classical
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin right.length))) (t := requests)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hl := List.findIdx?_eq_some_of_exists (by
    obtain ⟨t, ht, ha⟩ := hL q hq
    exact ⟨t, ht, ha⟩ : ∃ t, t ∈ left ∧ acceptL q t)
  have hr := List.findIdx?_eq_some_of_exists (by
    obtain ⟨t, ht, ha⟩ := hR q hq
    exact ⟨t, ht, ha⟩ : ∃ t, t ∈ right ∧ acceptR q t)
  let i₀ : Fin left.length := ⟨_, (List.findIdx?_eq_some_iff_findIdx_eq.mp hl).1⟩
  let j₀ : Fin right.length := ⟨_, (List.findIdx?_eq_some_iff_findIdx_eq.mp hr).1⟩
  change (∑ i : Fin left.length, ∑ j : Fin right.length,
    if routeTranslation left acceptL q = some i.val ∧ routeTranslation right acceptR q = some j.val
    then value q else 0) = value q
  simp only [routeTranslation, hl, hr, Option.some.injEq]
  change (∑ i : Fin left.length, ∑ j : Fin right.length,
    if i₀.val = i.val ∧ j₀.val = j.val then value q else 0) = value q
  simp [Fin.val_inj, ite_and]

theorem binaryTranslationCover_route {Q C D : Type*} [Fintype C] [Fintype D]
    (n cap requestBits : ℕ) (requests : Finset Q) (hsize : requests.card < 2^requestBits)
    (e : Q → (Fin n ⊕ D ≃ C)) (M : Q → Matrix (Fin n) C (ZMod 2))
    (fixed : Q → D → ZMod 2) (address : Q → Fin n → ZMod 2)
    (hgood : ∀ q ∈ requests, goodRestriction (e q) (M q) = true)
    (q : Q) (hq : q ∈ requests) :
    let accept := fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap
    let shifts := binaryTranslationCover n cap requestBits requests accept
    ∃ j : Fin shifts.length, routeTranslation shifts accept q = some j.val ∧
      accept q (shifts.get j) = true ∧ ∀ i : Fin shifts.length, i < j → accept q (shifts.get i) = false := by
  let accept := fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap
  let shifts := binaryTranslationCover n cap requestBits requests accept
  obtain ⟨shift, hm, ha⟩ := binaryTranslationCover_complete n cap requestBits requests hsize e M
    fixed address hgood q hq
  have hfind : shifts.findIdx? (accept q) = some (shifts.findIdx (accept q)) :=
    List.findIdx?_eq_some_of_exists ⟨shift, hm, ha⟩
  obtain ⟨hlt, htrue, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  refine ⟨⟨_, hlt⟩, hfind, htrue, ?_⟩
  intro i hi
  exact Bool.eq_false_iff.mpr (hfirst i.val hi)

theorem binaryTranslationCoverTests_le {Q C D : Type*} [Fintype C] [Fintype D]
    (n cap rounds : ℕ) (requests : Finset Q)
    (e : Q → (Fin n ⊕ D ≃ C)) (M : Q → Matrix (Fin n) C (ZMod 2))
    (fixed : Q → D → ZMod 2) (address : Q → Fin n → ZMod 2)
    (hgood : ∀ q ∈ requests, goodRestriction (e q) (M q) = true) :
    translationCoverTests (binaryColumnCandidates n) 0
      (fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap) rounds requests ≤
        (2^n+1)*requests.card*2^n := by
  have h := translationCoverTests_le_alphabet (binaryColumnCandidates n) 0
    (mem_binaryColumnCandidates n)
    (fun q => binaryTranslationGood (e q) (M q) (fixed q) (address q) cap)
    (binaryBallVolume n cap) rounds requests (binaryBallVolume_pos n cap)
    (fun q hq => (binaryTranslationGood_card (e q) (M q) (hgood q hq) (fixed q) (address q) cap).ge)
  simpa only [binaryColumnCandidates_length, Fintype.card_fun, Fintype.card_fin, ZMod.card] using h

/-- The complete ambient alphabet for the two encoder matrices. -/
def binaryColumnPairCandidates (m k : ℕ) :
    List ((Fin m → ZMod 2) × (Fin k → ZMod 2)) :=
  (binaryColumnCandidates m).product (binaryColumnCandidates k)

theorem binaryColumnPairCandidates_length (m k : ℕ) :
    (binaryColumnPairCandidates m k).length = 2^(m+k) := by
  calc
    _ = (binaryColumnCandidates m).length * (binaryColumnCandidates k).length :=
      List.length_product _ _
    _ = _ := by rw [binaryColumnCandidates_length, binaryColumnCandidates_length, pow_add]

theorem mem_binaryColumnPairCandidates (m k : ℕ) (v : (Fin m → ZMod 2) × (Fin k → ZMod 2)) :
    v ∈ binaryColumnPairCandidates m k :=
  List.mem_product.mpr ⟨mem_binaryColumnCandidates m v.1, mem_binaryColumnCandidates k v.2⟩

theorem binaryLocatorScoreEvaluations (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    (chooseLocatorColumnsWithTrace (binaryColumnPairCandidates m k) (0, 0)
      (binaryLocatorFamilyNumerator m k family)
      (binaryLocatorMasks fun s : BinaryLocator m k => s.val)
      (fun _ => ([], []))).2.sum = (m+k)*2^(m+k) := by
  rw [chooseLocatorColumnsWithTrace_sum, binaryColumnPairCandidates_length]
  simp [binaryLocatorMasks]

theorem jointBinaryLocatorEliminationWork_le (m k : ℕ)
    (family : Finset (BinaryLocator m k)) :
    binaryLocatorEliminationWork family (binaryColumnPairCandidates m k)
      (binaryLocatorMasks fun s : BinaryLocator m k => s.val) (fun _ => ([], [])) ≤
      (m+k) * (2^(m+k) * (family.card * (m^3+k^3))) := by
  have h := binaryLocatorEliminationWork_le family (binaryColumnPairCandidates m k)
    (binaryLocatorMasks fun s : BinaryLocator m k => s.val) (fun _ => ([], [])) (by
      intro i _
      have ⟨hl, hr⟩ := binaryLocatorMasks_counts Subtype.val i
      simp only [List.length_nil, Nat.zero_add]
      exact ⟨hl.trans i.property, hr.trans (by simp [Finset.card_compl, i.property])⟩)
  rw [binaryColumnPairCandidates_length] at h
  exact h.trans_eq (by simp [binaryLocatorMasks])

/-- Select the left encoder, then select the right encoder on the locators
retained by the left pass. -/
def deterministicBinaryLocatorMatrices (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2) :=
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  let right := singleBinaryLocatorMatrix k survivors (fun s => s.valᶜ)
  (left, right)

open Classical in
theorem deterministicBinaryLocatorMatrices_goodCount (m k : ℕ)
    (family : Finset (BinaryLocator m k)) :
    let matrices := deterministicBinaryLocatorMatrices m k family
    (81/1024 : ℚ) * family.card ≤ ((family.filter fun s =>
      goodRestriction (locatorColumns m k s) matrices.1 &&
        goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2).card : ℚ) := by
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  let right := singleBinaryLocatorMatrix k survivors (fun s => s.valᶜ)
  let good := survivors.filter fun s => LinearIndependent (ZMod 2)
    ((retainedIndices s.valᶜ).map right.col).get
  have hleft : (9/32 : ℚ)*family.card ≤ survivors.card := by
    simpa only [survivors, binaryIndependent_correct] using
      singleBinaryLocatorMatrix_goodCount m family Subtype.val (fun s _ => s.property)
  have hright : (9/32 : ℚ)*survivors.card ≤ good.card :=
    singleBinaryLocatorMatrix_goodCount k survivors (fun s => s.valᶜ) (fun s _ => by
      simp [Finset.card_compl, s.property])
  have hdensity : (81/1024 : ℚ)*family.card ≤ good.card := by
    calc
      _ = (9/32 : ℚ)*((9/32 : ℚ)*family.card) := by ring
      _ ≤ (9/32 : ℚ)*survivors.card := mul_le_mul_of_nonneg_left hleft (by norm_num)
      _ ≤ _ := hright
  refine hdensity.trans_eq ?_
  apply congrArg (fun s : Finset (BinaryLocator m k) => (s.card : ℚ))
  change good = family.filter (fun s =>
    (goodRestriction (locatorColumns m k s) left &&
      goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) right) = true)
  unfold good survivors
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro s _
  simp only [Bool.and_eq_true, binaryIndependent_correct]
  rw [goodRestriction_iff_retainedIndices s.val _ (locatorColumns_selected m k s)
    (locatorColumns_complement m k s)]
  rw [goodRestriction_iff_retainedIndices s.valᶜ _]
  · intro j
    simpa using locatorColumns_complement m k s j
  · intro j
    simpa using locatorColumns_selected m k s j

def twoPassBinaryLocatorEliminationWork (m k : ℕ) (family : Finset (BinaryLocator m k)) : ℕ :=
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  singleBinaryLocatorEliminationWork m family (singleBinaryMask Subtype.val) +
    singleBinaryLocatorEliminationWork k survivors (singleBinaryMask fun s => s.valᶜ)

theorem twoPassBinaryLocatorEliminationWork_le (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    twoPassBinaryLocatorEliminationWork m k family ≤
      family.card * ((m+k)*(2^m*m^3 + 2^k*k^3)) := by
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  have hcount {n : ℕ} (subset : BinaryLocator m k → Finset (Fin n)) (s) :
      ((singleBinaryMask subset).map fun f => f s).count true = (subset s).card := by
    simpa only [singleBinaryMask, binaryLocatorMasks, List.map_map, Function.comp_def, Prod.fst]
      using (binaryLocatorMasks_counts subset s).1
  have hl := singleBinaryLocatorEliminationWork_le m family (singleBinaryMask Subtype.val)
    (fun s _ => (hcount Subtype.val s).trans s.property)
  have hr := singleBinaryLocatorEliminationWork_le k survivors (singleBinaryMask fun s => s.valᶜ)
    (fun s _ => (hcount (fun s => s.valᶜ) s).trans (by simp [Finset.card_compl, s.property]))
  simp only [singleBinaryMask, List.length_map, List.length_finRange] at hl hr
  have hsub : survivors.card ≤ family.card := Finset.card_filter_le _ _
  have hr' := hr.trans (Nat.mul_le_mul_left (m+k)
    (Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul_right (k^3) hsub)))
  calc
    _ ≤ (m+k)*(2^m*(family.card*m^3)) + (m+k)*(2^k*(family.card*k^3)) := Nat.add_le_add hl hr'
    _ = _ := by ring

abbrev BinaryLocatorMatrixPair (m k : ℕ) :=
  Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2)

def binaryLocatorGood {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) : Bool :=
  binaryIndependent ((retainedIndices s.val).map matrices.1.col) &&
    binaryIndependent ((retainedIndices s.valᶜ).map matrices.2.col)

theorem binaryLocatorGood_iff_index {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val) :
    binaryLocatorGood matrices s = true ↔
    (goodRestriction e matrices.1 &&
      goodRestriction ((Equiv.sumComm _ _).trans e) matrices.2) = true := by
  simp only [binaryLocatorGood, Bool.and_eq_true, binaryIndependent_correct]
  rw [goodRestriction_iff_retainedIndices s.val _ hl hr]
  rw [goodRestriction_iff_retainedIndices s.valᶜ _]
  · intro j
    simpa using hr j
  · intro j
    simpa using hl j

theorem binaryLocatorGood_iff {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) : binaryLocatorGood matrices s = true ↔
    (goodRestriction (locatorColumns m k s) matrices.1 &&
      goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2) = true :=
  binaryLocatorGood_iff_index matrices s _ (locatorColumns_selected m k s)
    (locatorColumns_complement m k s)

/-- Keep only the locators whose two retained lists do not both pass elimination. -/
def binaryLocatorResidual (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    Finset (BinaryLocator m k) :=
  family.filter fun s => !binaryLocatorGood (deterministicBinaryLocatorMatrices m k family) s

theorem binaryLocatorResidual_card (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    ((binaryLocatorResidual m k family).card : ℚ) ≤ (943/1024 : ℚ)*family.card := by
  classical
  let matrices := deterministicBinaryLocatorMatrices m k family
  let good := binaryLocatorGood matrices
  have hgood := deterministicBinaryLocatorMatrices_goodCount m k family
  change (81/1024 : ℚ)*family.card ≤ ((family.filter fun s =>
    (goodRestriction (locatorColumns m k s) matrices.1 &&
      goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2) = true).card : ℚ) at hgood
  have hf := Finset.filter_congr (s := family) (fun s _ => binaryLocatorGood_iff matrices s)
  rw [← hf] at hgood
  have hsum := Finset.card_filter_add_card_filter_not (s := family) (p := fun s => good s = true)
  have hres : (family.filter fun s => ¬good s = true) = binaryLocatorResidual m k family := by
    apply Finset.filter_congr
    intro s _
    change (¬good s = true) ↔ (!good s) = true
    cases good s <;> decide
  rw [hres] at hsum
  have hsum' : ((family.filter fun s => good s = true).card : ℚ) +
      (binaryLocatorResidual m k family).card = family.card := by exact_mod_cast hsum
  linarith

theorem binaryLocatorResidual_iterate_card (m k rounds : ℕ) (family : Finset (BinaryLocator m k)) :
    (((binaryLocatorResidual m k)^[rounds] family).card : ℚ) ≤
      (943/1024 : ℚ)^rounds * family.card := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ (943/1024 : ℚ) * (((binaryLocatorResidual m k)^[rounds] family).card : ℚ) :=
        binaryLocatorResidual_card m k _
      _ ≤ (943/1024 : ℚ) * ((943/1024 : ℚ)^rounds * family.card) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem binaryLocatorResidual_empty (m k r : ℕ) (family : Finset (BinaryLocator m k))
    (hr : family.card < 2^r) :
    (binaryLocatorResidual m k)^[16*r] family = ∅ := by
  have hsmall : (943/1024 : ℚ)^16 ≤ 1/2 := by norm_num
  have hpow : (943/1024 : ℚ)^(16*r) ≤ (1/2 : ℚ)^r := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hsmall _
  have hcard : (family.card : ℚ) < (2 : ℚ)^r := by exact_mod_cast hr
  have hlt : ((((binaryLocatorResidual m k)^[16*r] family).card : ℕ) : ℚ) < 1 := calc
    _ ≤ (943/1024 : ℚ)^(16*r) * family.card := binaryLocatorResidual_iterate_card m k _ _
    _ ≤ (1/2 : ℚ)^r * family.card := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ < (1/2 : ℚ)^r * 2^r := mul_lt_mul_of_pos_left hcard (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
  apply Finset.card_eq_zero.mp
  have hn : ((binaryLocatorResidual m k)^[16*r] family).card < 1 := by exact_mod_cast hlt
  omega

/-- Build the matrix pairs for the covering rounds. Each pair is reused to
compute the family passed to the next round. -/
def binaryLocatorCover (m k : ℕ) :
    ℕ → Finset (BinaryLocator m k) → List (BinaryLocatorMatrixPair m k)
  | 0, _ => []
  | rounds+1, family =>
    let matrices := deterministicBinaryLocatorMatrices m k family
    let residual := family.filter fun s => !binaryLocatorGood matrices s
    matrices :: binaryLocatorCover m k rounds residual

theorem binaryLocatorCover_length (m k rounds : ℕ) (family : Finset (BinaryLocator m k)) :
    (binaryLocatorCover m k rounds family).length = rounds := by
  induction rounds generalizing family with
  | zero => rfl
  | succ rounds ih => simp [binaryLocatorCover, ih]

theorem binaryLocatorCover_or_residual (m k rounds : ℕ) (family : Finset (BinaryLocator m k))
    (s : BinaryLocator m k) (hs : s ∈ family) :
    (∃ pair ∈ binaryLocatorCover m k rounds family, binaryLocatorGood pair s = true) ∨
      s ∈ (binaryLocatorResidual m k)^[rounds] family := by
  induction rounds generalizing family with
  | zero => exact Or.inr hs
  | succ rounds ih =>
    let matrices := deterministicBinaryLocatorMatrices m k family
    by_cases hgood : binaryLocatorGood matrices s = true
    · exact Or.inl ⟨matrices, List.mem_cons_self, hgood⟩
    · have hres : s ∈ binaryLocatorResidual m k family := by
        exact Finset.mem_filter.mpr ⟨hs, by simpa using hgood⟩
      rw [Function.iterate_succ_apply]
      rcases ih _ hres with ⟨pair, hp, hg⟩ | hl
      · exact Or.inl ⟨pair, List.mem_cons_of_mem _ hp, hg⟩
      · exact Or.inr hl

theorem binaryLocatorCover_covers (m k r : ℕ) (family : Finset (BinaryLocator m k))
    (hr : family.card < 2^r) (s : BinaryLocator m k) (hs : s ∈ family) :
    ∃ pair ∈ binaryLocatorCover m k (16*r) family,
      (goodRestriction (locatorColumns m k s) pair.1 &&
        goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) pair.2) = true := by
  rcases binaryLocatorCover_or_residual m k (16*r) family s hs with ⟨pair, hp, hg⟩ | h
  · exact ⟨pair, hp, (binaryLocatorGood_iff pair s).mp hg⟩
  · rw [binaryLocatorResidual_empty m k r family hr] at h
    exact (Finset.notMem_empty _ h).elim

theorem binaryLocatorCover_reversibleAddresses (m k r : ℕ)
    (family : Finset (BinaryLocator m k)) (hr : family.card < 2^r)
    (s : BinaryLocator m k) (hs : s ∈ family) :
    ∃ pair ∈ binaryLocatorCover m k (16*r) family,
      let e := locatorColumns m k s
      let e' := (Equiv.sumComm _ _).trans e
      (∀ y : Fin k → ZMod 2, Function.Bijective
        (fun x : Fin m → ZMod 2 => pair.1 *ᵥ (Sum.elim x y ∘ e.symm))) ∧
      (∀ y : Fin m → ZMod 2, Function.Bijective
        (fun x : Fin k → ZMod 2 => pair.2 *ᵥ (Sum.elim x y ∘ e'.symm))) := by
  obtain ⟨pair, hp, hg⟩ := binaryLocatorCover_covers m k r family hr s hs
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hl, hr⟩ := hg
  exact ⟨pair, hp, goodRestriction_address_bijective _ _ hl,
    goodRestriction_address_bijective _ _ hr⟩

/-- Pick the first usable encoder pair for a locator. -/
def routeBinaryLocator {m k : ℕ} (pairs : List (BinaryLocatorMatrixPair m k))
    (s : BinaryLocator m k) : Option (BinaryLocatorMatrixPair m k) :=
  pairs.find? (fun pair => binaryLocatorGood pair s)

theorem routeBinaryLocator_decodes {m k : ℕ} (pairs : List (BinaryLocatorMatrixPair m k))
    (s : BinaryLocator m k) (pair : BinaryLocatorMatrixPair m k)
    (h : routeBinaryLocator pairs s = some pair) :
    let e := binaryLocatorIndex m k s
    let e' := (Equiv.sumComm _ _).trans e
    (∀ (x : Fin m → ZMod 2) (y : Fin k → ZMod 2),
      decodeBinaryAddress e pair.1 y (pair.1 *ᵥ (Sum.elim x y ∘ e.symm)) = some x) ∧
    (∀ (x : Fin k → ZMod 2) (y : Fin m → ZMod 2),
      decodeBinaryAddress e' pair.2 y (pair.2 *ᵥ (Sum.elim x y ∘ e'.symm)) = some x) := by
  have hg := (binaryLocatorGood_iff_index pair s _ (binaryLocatorIndex_left m k s)
    (binaryLocatorIndex_right m k s)).mp
    (List.find?_some (p := fun p => binaryLocatorGood p s) h)
  simp only [Bool.and_eq_true] at hg
  exact ⟨fun x y => decodeBinaryAddress_correct _ _ hg.1 y x,
    fun x y => decodeBinaryAddress_correct _ _ hg.2 y x⟩

theorem routeBinaryLocator_cover {m k r : ℕ} (family : Finset (BinaryLocator m k))
    (hr : family.card < 2^r) (s : BinaryLocator m k) (hs : s ∈ family) :
    ∃ pair, routeBinaryLocator (binaryLocatorCover m k (16*r) family) s = some pair := by
  obtain ⟨pair, hp, hg⟩ := binaryLocatorCover_covers m k r family hr s hs
  have hb := (binaryLocatorGood_iff pair s).mpr hg
  cases he : routeBinaryLocator (binaryLocatorCover m k (16*r) family) s with
  | some p => exact ⟨p, rfl⟩
  | none => exact (List.find?_eq_none.mp he pair hp hb).elim

/-- A complete cover with a round count determined by the ambient dimension. -/
def completeBinaryLocatorCover (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    List (BinaryLocatorMatrixPair m k) :=
  binaryLocatorCover m k (16*(m+k+1)) family

theorem completeBinaryLocatorCover_routes (m k : ℕ) (family : Finset (BinaryLocator m k))
    (s : BinaryLocator m k) (hs : s ∈ family) :
    ∃ pair, routeBinaryLocator (completeBinaryLocatorCover m k family) s = some pair := by
  apply routeBinaryLocator_cover family _ s hs
  exact (binaryLocatorFamily_card_le m k family).trans_lt
    (by rw [pow_succ]; have := Nat.two_pow_pos (m+k); omega)

/-- Record the route as a position in the precomputed cover. -/
def routeBinaryLocatorIndex {m k : ℕ} (pairs : List (BinaryLocatorMatrixPair m k))
    (s : BinaryLocator m k) : Option ℕ :=
  pairs.findIdx? fun pair => binaryLocatorGood pair s

theorem completeBinaryLocatorCover_routeIndex (m k : ℕ) (family : Finset (BinaryLocator m k))
    (s : BinaryLocator m k) (hs : s ∈ family) :
    let pairs := completeBinaryLocatorCover m k family
    ∃ j : Fin pairs.length, routeBinaryLocatorIndex pairs s = some j.val ∧
      binaryLocatorGood (pairs.get j) s = true := by
  let pairs := completeBinaryLocatorCover m k family
  obtain ⟨pair, hpair⟩ := completeBinaryLocatorCover_routes m k family s hs
  have hg := List.find?_some (p := fun pair => binaryLocatorGood pair s) hpair
  have hm := List.mem_of_find?_eq_some hpair
  have hidx : pairs.findIdx? (fun pair => binaryLocatorGood pair s) =
      some (pairs.findIdx fun pair => binaryLocatorGood pair s) :=
    List.findIdx?_eq_some_of_exists ⟨pair, hm, hg⟩
  obtain ⟨hlt, hgood, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  exact ⟨⟨_, hlt⟩, hidx, hgood⟩

/-- A block route stores one local cover index per block. -/
abbrev BinaryBlockRoute {I : Type*} (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i))) :=
  ∀ i, Fin (completeBinaryLocatorCover (m i) (k i) (families i)).length

theorem binaryBlockRoute_card {I : Type*} [Fintype I] [DecidableEq I] (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i))) :
    Fintype.card (BinaryBlockRoute m k families) = ∏ i, 16*(m i+k i+1) := by
  unfold BinaryBlockRoute
  rw [Fintype.card_pi]
  simp [completeBinaryLocatorCover, binaryLocatorCover_length]

theorem binaryBlockRoute_card_le {I : Type*} [Fintype I] [DecidableEq I] (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i))) (B : ℕ)
    (hB : ∀ i, m i+k i ≤ B) :
    Fintype.card (BinaryBlockRoute m k families) ≤ (16*(B+1))^Fintype.card I := by
  rw [binaryBlockRoute_card]
  calc
    _ ≤ ∏ _i : I, 16*(B+1) :=
      Finset.prod_le_prod' fun i _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (hB i) _)
    _ = _ := by simp

theorem binaryBlockRoute_exists {I : Type*} (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (h : ∀ i, sites i ∈ families i) :
    ∃ route : BinaryBlockRoute m k families, ∀ i,
      let pairs := completeBinaryLocatorCover (m i) (k i) (families i)
      routeBinaryLocatorIndex pairs (sites i) = some (route i).val ∧
        binaryLocatorGood (pairs.get (route i)) (sites i) = true := by
  choose route hroute using fun i =>
    completeBinaryLocatorCover_routeIndex (m i) (k i) (families i) (sites i) (h i)
  exact ⟨route, hroute⟩

/-- Pick a local pair from each precomputed cover. Outside the covered family,
the missing local pair is represented by a zero block. -/
def routedBinaryBlocks {I : Type*} (m k : I → ℕ)
    (covers : ∀ i, List (BinaryLocatorMatrixPair (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (i : I) :
    BinaryLocatorMatrixPair (m i) (k i) :=
  (routeBinaryLocator (covers i) (sites i)).getD (0, 0)

theorem routedBinaryBlocks_goodRestriction {I : Type*} (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (h : ∀ i, sites i ∈ families i) (i : I) :
    let pair := routedBinaryBlocks m k (fun j => completeBinaryLocatorCover (m j) (k j) (families j)) sites i
    let e := binaryLocatorIndex (m i) (k i) (sites i)
    goodRestriction e pair.1 = true ∧
      goodRestriction ((Equiv.sumComm _ _).trans e) pair.2 = true := by
  obtain ⟨pair, hp⟩ := completeBinaryLocatorCover_routes (m i) (k i) (families i) (sites i) (h i)
  have hg := (binaryLocatorGood_iff_index pair (sites i) _
    (binaryLocatorIndex_left _ _ (sites i)) (binaryLocatorIndex_right _ _ (sites i))).mp
    (List.find?_some (p := fun pair => binaryLocatorGood pair (sites i)) hp)
  simpa [routedBinaryBlocks, hp, Bool.and_eq_true] using hg

/-- Assemble the square restrictions of the routed local pairs. Each
side is invertible when all local sites belong to their covered families. -/
theorem routedBinaryBlocks_restrictions_isUnit {I : Type*} [Fintype I] [DecidableEq I] (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (h : ∀ i, sites i ∈ families i) :
    let pairs := routedBinaryBlocks m k (fun j => completeBinaryLocatorCover (m j) (k j) (families j)) sites
    let e := fun i => binaryLocatorIndex (m i) (k i) (sites i)
    IsUnit (Matrix.blockDiagonal' fun i => (binaryColumnSplit (e i) (pairs i).1).1) ∧
      IsUnit (Matrix.blockDiagonal' fun i =>
        (binaryColumnSplit ((Equiv.sumComm _ _).trans (e i)) (pairs i).2).1) := by
  dsimp only
  constructor <;> apply blockBinaryRestriction_isUnit <;> intro i
  · exact of_decide_eq_true (routedBinaryBlocks_goodRestriction m k families sites h i).1
  · exact of_decide_eq_true (routedBinaryBlocks_goodRestriction m k families sites h i).2

theorem routedBinaryBlocks_global_isUnit {I : Type*} [Fintype I] [DecidableEq I] (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (h : ∀ i, sites i ∈ families i) :
    let pairs := routedBinaryBlocks m k (fun j => completeBinaryLocatorCover (m j) (k j) (families j)) sites
    let e := fun i => binaryLocatorIndex (m i) (k i) (sites i)
    IsUnit ((Matrix.blockDiagonal' fun i => (pairs i).1).submatrix id
      (fun p : Σ i, Fin (m i) => ⟨p.1, e p.1 (.inl p.2)⟩)) ∧
    IsUnit ((Matrix.blockDiagonal' fun i => (pairs i).2).submatrix id
      (fun p : Σ i, Fin (k i) => ⟨p.1, e p.1 (.inr p.2)⟩)) := by
  dsimp only
  let pairs := routedBinaryBlocks m k (fun j => completeBinaryLocatorCover (m j) (k j) (families j)) sites
  let e := fun i => binaryLocatorIndex (m i) (k i) (sites i)
  have hunit := routedBinaryBlocks_restrictions_isUnit m k families sites h
  constructor
  · exact (blockBinaryRestriction_submatrix (fun i => (pairs i).1)
      (fun i (j : Fin (m i)) => e i (.inl j))).symm ▸ hunit.1
  · exact (blockBinaryRestriction_submatrix (fun i => (pairs i).2)
      (fun i (j : Fin (k i)) => e i (.inr j))).symm ▸ hunit.2

/-- Total locator incidences across the families processed by the cover. -/
def binaryLocatorCoverVolume (m k : ℕ) : ℕ → Finset (BinaryLocator m k) → ℕ
  | 0, _ => 0
  | rounds+1, family =>
    family.card + binaryLocatorCoverVolume m k rounds (binaryLocatorResidual m k family)

theorem binaryLocatorCoverVolume_le (m k rounds : ℕ) (family : Finset (BinaryLocator m k)) :
    81 * binaryLocatorCoverVolume m k rounds family ≤ 1024 * family.card := by
  induction rounds generalizing family with
  | zero => simp [binaryLocatorCoverVolume]
  | succ rounds ih =>
    have hc := binaryLocatorResidual_card m k family
    have hnext : 1024 * (binaryLocatorResidual m k family).card ≤ 943 * family.card := by
      have hq : (1024 : ℚ) * (binaryLocatorResidual m k family).card ≤ 943 * family.card := by
        linarith
      exact_mod_cast hq
    have hrec := (ih (binaryLocatorResidual m k family)).trans hnext
    simp only [binaryLocatorCoverVolume, Nat.mul_add]
    omega

/-- Sum the two-pass elimination charge over the residual families of the cover. -/
def binaryLocatorCoverEliminationWork (m k : ℕ) : ℕ → Finset (BinaryLocator m k) → ℕ
  | 0, _ => 0
  | rounds+1, family =>
    twoPassBinaryLocatorEliminationWork m k family +
      binaryLocatorCoverEliminationWork m k rounds (binaryLocatorResidual m k family)

theorem binaryLocatorCoverEliminationWork_le (m k rounds : ℕ) (family : Finset (BinaryLocator m k)) :
    81 * binaryLocatorCoverEliminationWork m k rounds family ≤
      1024 * family.card * ((m+k)*(2^m*m^3 + 2^k*k^3)) := by
  let perLocator := (m+k)*(2^m*m^3 + 2^k*k^3)
  have hwork : ∀ rounds family, binaryLocatorCoverEliminationWork m k rounds family ≤
      binaryLocatorCoverVolume m k rounds family * perLocator := by
    intro rounds family
    induction rounds generalizing family with
    | zero => simp [binaryLocatorCoverEliminationWork, binaryLocatorCoverVolume]
    | succ rounds ih =>
      simp only [binaryLocatorCoverEliminationWork, binaryLocatorCoverVolume, Nat.add_mul]
      exact Nat.add_le_add (twoPassBinaryLocatorEliminationWork_le m k family)
        (ih (binaryLocatorResidual m k family))
  calc
    _ ≤ 81 * (binaryLocatorCoverVolume m k rounds family * perLocator) :=
      Nat.mul_le_mul_left _ (hwork rounds family)
    _ = (81 * binaryLocatorCoverVolume m k rounds family) * perLocator := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (binaryLocatorCoverVolume_le m k rounds family)

/-- Add to the assigned columns one column at a time using an exact score evaluator. -/
def chooseColumns {V : Type*} (candidates : List V) (fallback : V)
    (potential : ℕ → List V → ℚ) : ℕ → List V → List V
  | 0, assigned => assigned
  | n+1, assigned =>
    let v := bestColumn candidates fallback (fun v => potential n (v :: assigned))
    chooseColumns candidates fallback potential n (v :: assigned)

theorem chooseColumns_length {V : Type*} (candidates : List V) (fallback : V)
    (potential : ℕ → List V → ℚ) (n : ℕ) (assigned : List V) :
    (chooseColumns candidates fallback potential n assigned).length = assigned.length+n := by
  induction n generalizing assigned with
  | zero => simp [chooseColumns]
  | succ n ih => simp only [chooseColumns, ih, List.length_cons]; omega

/-- A greedy extension preserves the conditional lower bound. A rank-based
evaluator can be used in place of enumerating all completions. -/
theorem chooseColumns_preserves {V : Type*} [Fintype V] (candidates : List V) (fallback : V)
    (complete : ∀ v, v ∈ candidates) (potential : ℕ → List V → ℚ)
    (step : ∀ n assigned, potential (n+1) assigned ≤
      (∑ v : V, potential n (v :: assigned))/Fintype.card V) (n : ℕ) (assigned : List V) :
    potential n assigned ≤ potential 0 (chooseColumns candidates fallback potential n assigned) := by
  let _ : Nonempty V := ⟨fallback⟩
  have hcard : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hne : candidates ≠ [] := fun he => by simpa [he] using complete fallback
  induction n generalizing assigned with
  | zero => rfl
  | succ n ih =>
    let score (v : V) := potential n (v :: assigned)
    let column := bestColumn candidates fallback score
    have hmax := (bestColumn_spec candidates fallback score hne).2
    have hmean : (∑ v : V, score v)/Fintype.card V ≤ score column := by
      apply (div_le_iff₀ hcard).mpr
      calc
        _ ≤ ∑ _v : V, score column := Finset.sum_le_sum fun v _ => hmax v (complete v)
        _ = _ := by simp [mul_comm]
    exact (step n assigned).trans (hmean.trans (ih (column :: assigned)))

theorem chooseColumns_expectation {V : Type*} [Fintype V] (candidates : List V) (fallback : V)
    (complete : ∀ v, v ∈ candidates) (terminal : List V → ℚ) (n : ℕ) (assigned : List V) :
    columnExpectation terminal n assigned ≤
      terminal (chooseColumns candidates fallback (columnExpectation terminal) n assigned) :=
  chooseColumns_preserves candidates fallback complete (columnExpectation terminal) (fun _ _ => le_rfl) n assigned

end APSP.PriceCertificate

end

-- ported by pkg/scripts/port.py

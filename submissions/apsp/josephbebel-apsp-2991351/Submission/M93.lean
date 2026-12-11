import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M6
import Submission.M85
import Submission.M86
import Submission.M87
import Submission.M88
import Submission.M89
import Submission.M90

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_C6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C6: the pass charge

`frontierH2_C6_charge_done` discharges `frontierH2_C6_charge` (stated in `FrontierH2_C5`) for every
choice of the C5 constants `pairC K W N g`.

On charged parameter lists `[n,U,s,p]`, `walshHostTrialModulus_bounds` (with `ε = 10^-14`) gives
`n^phase ≤ p ≤ n^(phase+ε)` and `p ≤ n`, so the list is eventually `h2Regular` (the `g` term
vanishes) and `phase ≤ h2Phase ≤ phase+ε`. Both saved exponents are affine in the phase with
slope at most `2` (`c6_startup_slope`, `c6_read_slope`), so the envelope costs at most
`n^(e(phase)+1/(4·10^12)+2ε)`. The width term is `⌈n/s⌉n²·runs ≤ 2n^(3-b₀)·25(ℓ+1)` with
`3-b₀ ≤ e_read` (`savedHighSparseRowsExponent_le_read`). The `(ℓ+1)³` polylog factor costs
`n^(3ε)`. Total slack used: `1/(4·10^12)+5·10^-14 < 1/(2·10^12)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem c6_startup_slope (x y : ℝ) (hxy : x ≤ y) :
    savedHighProductPerTrialStartupExponent y ≤ savedHighProductPerTrialStartupExponent x+2*(y-x) := by
  have h := (PriceTreeReplay.replayBudgets_spec (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num)
    (by norm_num)).1
  simp only [savedHighProductPerTrialStartupExponent, savedFullFoldPhaseSavings, List.get_eq_getElem,
    List.getElem_cons_succ, List.getElem_cons_zero]
  set st := (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) : ℝ) with hst
  set g := PriceTreeReplay.realPrimeGain (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ)
  have hd : (0 : ℝ) ≤ (3-((299135195/10^8 : ℚ) : ℝ)+3/10^10)/(2*((4460277595135337/10^17 : ℚ) : ℝ))+
      ((savedBudgetDecrease : ℚ) : ℝ) := by norm_num [savedBudgetDecrease]
  have hsg : st ≤ g := by push_cast at h hd ⊢; linarith
  nlinarith

theorem c6_read_slope (x y : ℝ) (hxy : x ≤ y) :
    savedHighSparsePerTrialReadExponent y ≤ savedHighSparsePerTrialReadExponent x+2*(y-x) := by
  simp only [savedHighSparsePerTrialReadExponent, savedFullFoldPhaseSavings, List.get_eq_getElem,
    List.getElem_cons_succ, List.getElem_cons_zero]
  have hr : (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ) : ℝ) ≤ 1 := by
    norm_num [PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  nlinarith

theorem c6_four_pow_clog_le (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) ≤ 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have h2 : 1 ≤ Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : m = 1 := by omega
    subst this
    simp

theorem c6_natLog_succ_le_rpow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ (2/ε+1)*(n : ℝ)^ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2*Real.log n := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ)*Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (1 : ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hl := Real.log_le_rpow_div hn0.le hε
  have hone : (1 : ℝ) ≤ (n : ℝ)^ε := Real.one_le_rpow hnR hε.le
  have : 2*Real.log n ≤ (2/ε)*(n : ℝ)^ε := by
    calc 2*Real.log n ≤ 2*((n : ℝ)^ε/ε) := by linarith
      _ = _ := by ring
  nlinarith

/-- The pass clock, in naturals: everything is `(ℓ+1)³` times a linear form in the clock and the
block count. -/
theorem c6_nat_bound (pairC K W ℓ E Q M : ℕ) (hM : M ≤ ℓ+1) :
    pairC*(ℓ+1)^2*(K*(E+1)+(K*(E+1)*(43*(W*(ℓ+2)+1)+143+4*1083)+4)+
        (30*(Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1))+30)+200) ≤
      pairC*(ℓ+1)^3*(K*(E+1)*(86*W+4519)+750*Q+234) := by
  have hc : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ ≤ 11*M := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 25*(ℓ+1) := by omega
  have hwid : Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1) ≤ Q*(25*(ℓ+1)) :=
    Nat.mul_le_mul_left _ hruns
  generalize Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1) = wid at hwid
  generalize K*(E+1) = T
  have hW : W*(ℓ+2) ≤ 2*W*(ℓ+1) := by nlinarith
  have hin : T+(T*(43*(W*(ℓ+2)+1)+143+4*1083)+4)+(30*wid+30)+200 ≤
      (ℓ+1)*(T*(86*W+4519)+750*Q+234) := by
    have h1 : T*(43*(W*(ℓ+2)+1)+143+4*1083) ≤ T*(86*W*(ℓ+1)+4518) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : T*(86*W*(ℓ+1)+4518)+T ≤ (ℓ+1)*(T*(86*W+4519)) := by
      have : 4519 ≤ 4519*(ℓ+1) := by nlinarith
      have : T*4519 ≤ T*(4519*(ℓ+1)) := Nat.mul_le_mul_left _ this
      nlinarith
    have h3 : 30*wid ≤ (ℓ+1)*(750*Q) := by nlinarith
    have h4 : 234 ≤ (ℓ+1)*234 := by nlinarith
    nlinarith
  calc _ ≤ pairC*(ℓ+1)^2*((ℓ+1)*(T*(86*W+4519)+750*Q+234)) := Nat.mul_le_mul_left _ hin
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem frontierH2_C6_charge_done : type_of% @APSPResearch.Frontier.frontierH2_C6_charge := by
  intro pairC K W N g threshold inflation degree hT hI
  let ε : ℝ := 1/10^14
  let A : ℝ := 2/ε+1
  let C2 : ℝ := (3+(degree : ℝ)*A)*((K : ℝ)*(86*(W : ℝ)+4519))+1734
  let K' : ℝ := (pairC : ℝ)*A^3*C2
  have hA : 0 ≤ A := by positivity
  have hK' : 0 ≤ K' := by positivity
  have hHost := walshHostTrialModulus_bounds threshold inflation degree hT hI (ε := ε)
    (by norm_num [ε]) (by norm_num [ε])
  refine ⟨K',hK',?_⟩
  filter_upwards [hHost,eventually_ge_atTop (max N 2)] with n hHost hn
  intro U hU hD s floor factors hLen hPool hRun phase
  obtain ⟨hlo,hhi,hpn⟩ := hHost U hU hD factors hLen hPool
  have hn1 : 1 ≤ n := le_trans (by omega) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hphase : 0 ≤ phase := by
    change 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    unfold fullFoldWitnessBlockExponent; positivity
  have hphaseB : phase ≤ fullFoldWitnessBlockExponent := by
    change fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ) ≤ _
    calc _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hLen)
            (by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
      _ = _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  set p := factors.prod with hpdef
  have hp1 : 1 ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ)^phase := Real.one_le_rpow hnR hphase
    exact_mod_cast h1.trans hlo
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  -- regularity
  have hReg : h2Regular N [n,U,s,p] := by
    refine ⟨hNn,?_,hp2,?_⟩
    · exact (rfl : s = s)
    change (p : ℝ) ≤ (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)
    refine hhi.trans (Real.rpow_le_rpow_of_exponent_le hnR ?_)
    norm_num [ε] at hphaseB ⊢; linarith
  -- the real phase
  have hφlo : phase ≤ h2Phase [n,U,s,p] :=
    (Real.le_logb_iff_rpow_le hn1R hp0).mpr hlo
  have hφhi : h2Phase [n,U,s,p] ≤ phase+ε :=
    (Real.logb_le_iff_le_rpow hn1R hp0).mpr hhi
  set φ := h2Phase [n,U,s,p] with hφdef
  let es := savedHighProductPerTrialStartupExponent phase
  let er := savedHighSparsePerTrialReadExponent phase
  let η : ℝ := 1/(2*10^12)
  let Ys := (n : ℝ)^(es+η)
  let Yr := (n : ℝ)^(er+η)
  have hrows := savedHighSparseRowsExponent_le_read phase hphase
  have hbpos : (0 : ℝ) ≤ 3-fullFoldWitnessBlockExponent := by
    unfold fullFoldWitnessBlockExponent; norm_num
  -- the residue term
  have hUterm : (h2EnvU [n,U,s,p] : ℝ) ≤ (degree : ℝ)*A*(n : ℝ)^(er+(η-3/10^14)) := by
    have hdeg : 1 ≤ degree := by
      rcases Nat.eq_zero_or_pos degree with h | h
      · subst h; simp at hD; omega
      · exact h
    have hlog : Nat.log 2 (U+1)+1 ≤ (Nat.log 2 n+1)*degree := by
      have h1 : U+1 ≤ n^degree := by omega
      have h2 : n^degree < 2^((Nat.log 2 n+1)*degree) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n) (by omega)
      have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h2)
      omega
    have hlogR : ((Nat.log 2 (U+1) : ℕ) : ℝ)+1 ≤ (degree : ℝ)*(A*(n : ℝ)^ε) := by
      have h1 : ((Nat.log 2 (U+1) : ℕ) : ℝ)+1 ≤ (((Nat.log 2 n : ℕ) : ℝ)+1)*(degree : ℝ) := by
        exact_mod_cast hlog
      have h2 : ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε :=
        c6_natLog_succ_le_rpow hn1 (show (0 : ℝ) < ε by norm_num [ε])
      have h3 : (0 : ℝ) ≤ degree := by positivity
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      linarith
    have hpow : (n : ℝ)^(2 : ℝ)*(n : ℝ)^ε ≤ (n : ℝ)^(er+(η-3/10^14)) := by
      rw [← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [er,η,ε]; norm_num [fullFoldWitnessBlockExponent] at hrows ⊢; linarith
    have hU' : (h2EnvU [n,U,s,p] : ℝ) = (n : ℝ)^(2 : ℝ)*(((Nat.log 2 (U+1) : ℕ) : ℝ)+1) := by
      rw [Real.rpow_two]
      simp only [h2EnvU, parN, parU]
      push_cast
      simp
    rw [hU']
    have hn2R : (0 : ℝ) ≤ (n : ℝ)^(2 : ℝ) := by positivity
    calc (n : ℝ)^(2 : ℝ)*(((Nat.log 2 (U+1) : ℕ) : ℝ)+1) ≤ (n : ℝ)^(2 : ℝ)*((degree : ℝ)*(A*(n : ℝ)^ε)) :=
          mul_le_mul_of_nonneg_left hlogR hn2R
      _ = (degree : ℝ)*A*((n : ℝ)^(2 : ℝ)*(n : ℝ)^ε) := by ring
      _ ≤ (degree : ℝ)*A*(n : ℝ)^(er+(η-3/10^14)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the envelope
  have hEnv : (h2Env [n,U,s,p] : ℝ) ≤ (n : ℝ)^(es+(η-3/10^14))+(1+(degree : ℝ)*A)*(n : ℝ)^(er+(η-3/10^14))+1 := by
    have hs' := c6_startup_slope phase φ hφlo
    have hr' := c6_read_slope phase φ hφlo
    have h1 : (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) ≤
        (n : ℝ)^(es+(η-3/10^14)) := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [es,η,h2EnvSlack]; norm_num [ε] at hφhi ⊢; linarith
    have h2 : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤
        (n : ℝ)^(er+(η-3/10^14)) := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [er,η,h2EnvSlack]; norm_num [ε] at hφhi ⊢; linarith
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) by positivity)
    have hpN : parN [n,U,s,p] = n := rfl
    unfold h2Env
    rw [← hφdef, hpN]
    push_cast
    linarith [hUterm]
  -- the block count
  have hQ : (((n+s-1)/s*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(er+(η-3/10^14)) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; ring
    rw [he]
    have h' := Real.rpow_le_rpow_of_exponent_le hnR
      (show 3-fullFoldWitnessBlockExponent ≤ er+(η-3/10^14) by
        simp only [er,η]; norm_num at hrows ⊢; linarith)
    linarith
  have hY1 : (1 : ℝ) ≤ (n : ℝ)^(er+(η-3/10^14)) := by
    apply Real.one_le_rpow hnR
    simp only [er,η]; norm_num at hrows hbpos ⊢; linarith
  -- the mid bound
  let ℓ := Nat.log 2 n
  have hMl : h2Mid [n,U,s,p] ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural-number shape
  have hshape := c6_nat_bound pairC K W ℓ (h2Env [n,U,s,p]) ((n+s-1)/s*(n*n)) (h2Mid [n,U,s,p]) hMl
  have hclock : h2Clock K N g [n,U,s,p] = K*(h2Env [n,U,s,p]+1) := by
    simp only [h2Clock, hReg, ↓reduceIte, add_zero]
  have hsum : (∑ b ∈ Finset.range (pairC*(Nat.log 2 (parN [n,U,s,p])+1)^2),
      (h2Clock K N g [n,U,s,p]+h2RunTime (h2WMax W [n,U,s,p]) (h2Clock K N g [n,U,s,p])+
        h2BackTime (h2WidthMax [n,U,s,p])+200)) ≤
      pairC*(ℓ+1)^3*(K*(h2Env [n,U,s,p]+1)*(86*W+4519)+750*((n+s-1)/s*(n*n))+234) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hclock]
    exact hshape
  -- to the reals
  have hL : ((ℓ : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 (by norm_num [ε])
  have hL3 : (((ℓ : ℕ) : ℝ)+1)^3 ≤ A^3*(n : ℝ)^(3/10^14 : ℝ) := by
    calc (((ℓ : ℕ) : ℝ)+1)^3 ≤ (A*(n : ℝ)^ε)^3 := pow_le_pow_left₀ (by positivity) hL 3
      _ = A^3*(n : ℝ)^(3/10^14 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)^ε), ← Real.rpow_mul hn0.le]
        norm_num [ε]
  generalize h2Env [n,U,s,p] = En at hsum hEnv
  generalize (n+s-1)/s*(n*n) = Qn at hsum hQ
  have hcast := (Nat.cast_le (α := ℝ)).mpr hsum
  refine hcast.trans ?_
  push_cast
  set E : ℝ := (En : ℝ)
  set Q : ℝ := (Qn : ℝ)
  set Zs := (n : ℝ)^(es+(η-3/10^14))
  set Zr := (n : ℝ)^(er+(η-3/10^14))
  have hZs : 0 ≤ Zs := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hbr : (K : ℝ)*(E+1)*(86*(W : ℝ)+4519)+750*Q+234 ≤ C2*(Zs+Zr) := by
    have hKc : (0 : ℝ) ≤ (K : ℝ)*(86*(W : ℝ)+4519) := by positivity
    have hdA : (0 : ℝ) ≤ (degree : ℝ)*A := by positivity
    have hE1 : E+1 ≤ Zs+(3+(degree : ℝ)*A)*Zr := by nlinarith
    have h1 : (K : ℝ)*(E+1)*(86*(W : ℝ)+4519) ≤
        (K : ℝ)*(86*(W : ℝ)+4519)*(Zs+(3+(degree : ℝ)*A)*Zr) := by
      have := mul_le_mul_of_nonneg_left hE1 hKc
      linarith
    have h2 : 0 ≤ (2+(degree : ℝ)*A)*((K : ℝ)*(86*(W : ℝ)+4519))*Zs := by positivity
    simp only [C2]
    nlinarith
  have hsplit : (n : ℝ)^(3/10^14 : ℝ)*Zs = Ys ∧ (n : ℝ)^(3/10^14 : ℝ)*Zr = Yr := by
    constructor <;>
    · rw [← Real.rpow_add hn0]; congr 1; ring
  have hStart : 0 ≤ K'*Ys := by positivity
  have hLpos : (0 : ℝ) ≤ (((ℓ : ℕ) : ℝ)+1)^3 := by positivity
  calc (pairC : ℝ)*(((ℓ : ℕ) : ℝ)+1)^3*((K : ℝ)*(E+1)*(86*(W : ℝ)+4519)+750*Q+234) ≤
      (pairC : ℝ)*(A^3*(n : ℝ)^(3/10^14 : ℝ))*(C2*(Zs+Zr)) := by gcongr
    _ = K'*((n : ℝ)^(3/10^14 : ℝ)*Zs)+K'*((n : ℝ)^(3/10^14 : ℝ)*Zr) := by simp only [K']; ring
    _ = K'*Ys+K'*Yr := by rw [hsplit.1,hsplit.2]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2_C6_charge_done

end

/-! ### merged from `FrontierL2_Prep_Small` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: the small parts

Discharged here: `frontierL2P_crop` (B2), `frontierL2P_cyclicSplit` (B2), `frontierL2P_packed` (B1),
`frontierL2P_charge`
(B4-ledger) and `frontierL2P_transfer` (B1). `frontierL2B_prep_viaSmall` composes them, so it
depends on one remaining sorry, `frontierL2P_build`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## P-crop -/

theorem l2_card_le_sum_inter {L : ℕ} {Region : Type*} [DecidableEq Region]
    (regions : Finset Region) (sites : Region → Finset (Fin L))
    (hCover : ∀ i : Fin L, ∃ r ∈ regions, i ∈ sites r) (S : Finset (Fin L)) :
    S.card ≤ ∑ r ∈ regions, (S ∩ sites r).card := by
  have hsub : S ⊆ regions.biUnion (fun r => S ∩ sites r) := by
    intro i hi
    obtain ⟨r,hr,hir⟩ := hCover i
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_inter.mpr ⟨hi,hir⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem frontierL2P_crop_done : type_of% @frontierL2P_crop := by
  intro R _ L Region _ regions sites capN capO cN cO _hDisj hCover hN hO operand
  funext word
  unfold highWalshCrop walshRegionalCrop
  by_cases h : ∀ r ∈ regions, (alignedNormalRare word.1 ∩ sites r).card ≤ capN r ∧
      (alignedOppositeRare word.2 ∩ sites r).card ≤ capO r
  · have h1 : (alignedNormalRare word.1).card ≤ cN :=
      (l2_card_le_sum_inter regions sites hCover _).trans
        ((Finset.sum_le_sum fun r hr => (h r hr).1).trans hN)
    have h2 : (alignedOppositeRare word.2).card ≤ cO :=
      (l2_card_le_sum_inter regions sites hCover _).trans
        ((Finset.sum_le_sum fun r hr => (h r hr).2).trans hO)
    simp [h1,h2]
  · simp [h]


/-! ## P-cyclicSplit -/

theorem frontierL2P_cyclicSplit_done : type_of% @frontierL2P_cyclicSplit := by
  intro M k W _ hW Region _ regions sites capL capR hDisj hCover hL hR left right QL QR normalL normalR
    signsL signsR side channel
  have hCropL := frontierL2P_crop_done regions sites capL capR (M/2) (M/2) hDisj hCover hL hR left
  have hCropR := frontierL2P_crop_done regions sites capR capL (M/2) (M/2) hDisj hCover hR hL right
  cases side
  · have hRead := selectorLowCyclicCroppedChannel_read hW false (M/2)
      (walshRegionalCrop regions sites capL capR left)
      (binaryLocatorIndex M k QL) (binaryLocatorIndex M k QR) channel
      (Sum.elim (fun j => (normalL j,signsL j)) (fun j => (normalR j,signsR j)))
    rw [hCropL] at hRead
    dsimp only at hRead ⊢
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hRead,lowRunChannelRoot_contract]
    rfl
  · have hRead := selectorLowCyclicCroppedChannel_read hW true (M/2)
      (walshRegionalCrop regions sites capR capL right)
      (binaryLocatorIndex M k QR) (binaryLocatorIndex M k QL) channel
      (Sum.elim (fun j => (normalR j,signsR j)) (fun j => (normalL j,signsL j)))
    rw [hCropR] at hRead
    dsimp only at hRead ⊢
    simp only [↓reduceIte]
    rw [hRead,lowRunChannelRoot_contract]
    rfl

/-! ## P-packed -/

theorem frontierL2P_packed_done : type_of% @frontierL2P_packed := by
  intro pairC x _ hp plan hGood
  have hAct (j : ℕ) : l2Active x hp plan j ≤ selectorLowFullFoldCutoff (mid x hp) := by
    unfold l2Active; omega
  have hSum : l2Packed x hp plan ≤ 2*(l2Jobs x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
    unfold l2Packed selectorLowRaggedPrefix
    have := Finset.sum_le_sum (s := Finset.range (l2Jobs x hp plan)) (fun j _ => hAct j)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
    omega
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  have hCopies : l2Copies x hp plan ≤ lowChannelCount (mid x hp)*(pairC*(Nat.log 2 x.n+1)^2) := by
    unfold l2Copies selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    exact Nat.mul_le_mul_left _ hT
  refine hSum.trans ?_
  change 2*(slabWidth x hp*l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) ≤
    2*(slabWidth x hp*(lowChannelCount (mid x hp)*(pairC*(Nat.log 2 x.n+1)^2)))*
      selectorLowFullFoldCutoff (mid x hp)
  have := Nat.mul_le_mul_left (slabWidth x hp) hCopies
  have := Nat.mul_le_mul_right (selectorLowFullFoldCutoff (mid x hp)) this
  nlinarith

/-! ## P-charge -/

theorem l2WidthMax_le_env (pairC : ℕ) (pars : List ℕ) :
    h2BackTime (l2WidthMax pairC pars) ≤ lowEnvelope (1620*(pairC+1)+34) pars := by
  set M := h2Mid pars
  set u := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)
  set L := Nat.log 2 (parN pars)+M+1
  set chan := lowChannelCount M
  have hL : 1 ≤ L := by omega
  have hchan : 1 ≤ chan := lowChannelCount_pos M
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (Nat.log 2 (parN pars)+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hEnv : lowEnvelope (1620*(pairC+1)+34) pars =
      (1620*(pairC+1)+34)*((u+1)*(L^(1620*(pairC+1)+34)*chan)) := rfl
  rw [hEnv]
  unfold h2BackTime
  have hpow : L^4 ≤ L^(1620*(pairC+1)+34) := Nat.pow_le_pow_right hL (by omega)
  have h1 : u*(L^4*chan) ≤ (u+1)*(L^(1620*(pairC+1)+34)*chan) := by gcongr; omega
  have h2 : 1 ≤ (u+1)*(L^(1620*(pairC+1)+34)*chan) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos hL) hchan)
  nlinarith

theorem frontierL2P_charge_done : type_of% @frontierL2P_charge := by
  intro pairC K W N g
  have hC6 := frontierH2_C6_charge_done 1 K W N g
  refine (hC6.add (frontierL2_envelopeCharge_done (1620*(pairC+1)+34))).mono (fun pars => ?_)
  have hB := l2WidthMax_le_env pairC pars
  have hS : h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
    h2BackTime (h2WidthMax pars)+200 ≤ ∑ b ∈ Finset.range (1*(Nat.log 2 (parN pars)+1)^2),
      (h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
        h2BackTime (h2WidthMax pars)+200) := by
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  show _ ≤ _
  omega

/-! ## P-transfer -/

theorem l2RaggedValue_target (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) {j : ℕ} (hj : j < l2Jobs x hp plan) (side : Bool) {i : ℕ}
    (hi : i < l2Active x hp plan j) :
    l2RaggedValue x hp hn source plan (selectorLowRaggedTarget (l2Active x hp plan) j side i) =
      l2Read x hp hn source plan j side i := by
  classical
  set A := l2Active x hp plan
  set T := selectorLowRaggedTarget A
  set Rd := l2Read x hp hn source plan
  have key : ∀ j' ∈ Finset.range (l2Jobs x hp plan), ∀ side' : Bool, ∀ i' ∈ Finset.range (A j'),
      (if T j' side' i' = T j side i then Rd j' side' i' else 0) =
        if j' = j ∧ side' = side ∧ i' = i then Rd j side i else 0 := by
    intro j' _ side' i' hi'
    by_cases heq : T j' side' i' = T j side i
    · obtain ⟨rfl,rfl,rfl⟩ := selectorLowRaggedTarget_inj A (Finset.mem_range.mp hi') hi heq
      simp
    · simp only [heq,↓reduceIte]
      rw [eq_comm,ite_eq_right_iff]
      rintro ⟨rfl,rfl,rfl⟩
      exact (heq rfl).elim
  unfold l2RaggedValue
  rw [Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun side' _ =>
    Finset.sum_congr rfl fun i' hi' => key j' hj' side' i' hi']
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [Fintype.sum_eq_single side]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · simp
      · intro i' _ hne; simp [hne]
    · intro side' hne; simp [hne]
  · intro j' _ hne; simp [hne]

theorem frontierL2P_transfer_done : type_of% @frontierL2P_transfer := by
  intro x _ hp hn source plan lim mem live hdr ragged lengths rec h mem' live' hLive hAgree hVal
  obtain ⟨h1,h2,h3,h4,h5,hSeg,hHdrLive,hRagLive,hLenLive,hLen,hHdrRec,hLenRec,hApH,hApL⟩ := h
  have hSame (z : ℕ) (hz : z < rec) (hout : Apart ragged (l2Packed x hp plan) z 1) : mem' z = mem z :=
    hAgree z hz (by rcases hout with h | h <;> omega)
  refine ⟨h1,h2,h3,h4,h5,?_,fun i a b => hLive (hHdrLive i a b),fun i a b => hLive (hRagLive i a b),
    fun i a b => hLive (hLenLive i a b),?_,?_⟩
  · intro i hi
    have hi7 : i < 7 := by simpa [oracleLightLowWorkspaceHeader] using hi
    rw [hSame (hdr+i) (by omega) (by rcases hApH with h | h <;> [left; right] <;> omega)]
    exact hSeg i hi
  · intro j hj
    have hj' : j < l2Jobs x hp plan := hj
    rw [hSame (lengths+j) (by omega) (by rcases hApL with h | h <;> [left; right] <;> omega)]
    exact hLen j hj
  · intro j hj side i hi
    have hj' : j < l2Jobs x hp plan := hj
    have hi' : i < l2Active x hp plan j := hi
    have hlt : selectorLowRaggedTarget (l2Active x hp plan) j side i < l2Packed x hp plan :=
      (selectorLowRaggedTarget_lt_end _ j side hi').trans_le
        (selectorLowRaggedPrefix_mono _ (show j+1 ≤ l2Jobs x hp plan by exact hj'))
    show mem' (ragged+selectorLowRaggedTarget (l2Active x hp plan) j side i) =
      l2Read x hp hn source plan j side i
    rw [hVal _ hlt,l2RaggedValue_target x hp hn source plan hj' side hi']

/-! ## Composition with the discharged parts -/

theorem L2BBuilt.ready' {pairC : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps : ℕ} (hGood : PlanGood x hp plan pairC)
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps) :
    L2BReady x hp hn source plan lim mem live stop rec wMax steps
      (l2WidthMax pairC (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hdr,ragged,lengths,hStopHdr,hStopRag,hRagRec,hSeg,hRecLive,hZero,hLay,hTiles⟩ := h
  have hRagLive : oracleLightDenseSpan live ragged (l2Packed x hp plan) := hLay.2.2.2.2.2.2.2.1
  exact ⟨hdr,ragged,lengths,l2Packed x hp plan,l2RaggedValue x hp hn source plan,hStopHdr,hStopRag,
    hRagRec,frontierL2P_packed_done pairC x hp plan hGood,hSeg,hRecLive,hZero,hRagLive,
    frontierL2P_transfer_done hLay,hTiles.tileReady⟩

/-- (glue) The builder gives the preparation, with the discharged charge, packed and transfer. -/
def L2BBuilder.toPrep' {ps : PlanStage} (B : L2BBuilder ps) : L2BPrep ps where
  lib := B.lib
  entry := B.entry
  time := h2Clock B.K B.N B.g
  wMax := h2WMax B.W
  steps := h2Clock B.K B.N B.g
  widthMax := l2WidthMax ps.pairC
  need := B.need
  need_poly := B.need_poly
  charge := frontierL2P_charge_done ps.pairC B.K B.W B.N B.g
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hOk := by
    obtain ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt⟩ :=
      B.spec base P hInst lim d x hp hn source mem live fr plan stop hIn hOk
    exact ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt.ready' hIn.2.2.1⟩

/-- `frontierL2B_prep` from the builder alone. -/
theorem frontierL2B_prep_viaSmall : type_of% @frontierL2B_prep := fun ps =>
  let ⟨B⟩ := frontierL2P_build ps
  ⟨B.toPrep'⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2P_crop_done
#print axioms APSPResearch.Frontier.frontierL2P_cyclicSplit_done
#print axioms APSPResearch.Frontier.frontierL2P_packed_done
#print axioms APSPResearch.Frontier.frontierL2P_charge_done
#print axioms APSPResearch.Frontier.frontierL2P_transfer_done
#print axioms APSPResearch.Frontier.L2BBuilder.toPrep'

end

/-! ### merged from `FrontierL2_Build_Width` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B4 math: the ragged width bound inside the H2 envelope

`l2WidthMax = O(polylog)·h2WidthMax·lowChannelCount`, with `h2WidthMax ≤ n^{3-b}·polylog` and
`lowChannelCount M ≤ (M+1)·(4^M)^ψ ≤ polylog·n^{(b+phase)ψ}` (`lowChannelCount_le`). The read
slot has exponent `3-b+(b+phase)·reads+10⁻¹³ ≤ readExp` with `ψ ≤ reads`
(`lowEntropy_le_readBudget`), and the polylog costs `n^{5·10⁻¹⁴}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
theorem l2Width_main (pairC : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2WidthMax pairC pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 54*((pairC : ℝ)+1)*2*A^5*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+5*ε₁
  have hReal : (l2WidthMax pairC pars : ℝ) ≤ K*(n : ℝ)^X := by
    have hW' : (l2WidthMax pairC pars : ℝ) ≤ 54*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^4*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^4 ≤ (A*(n : ℝ)^ε₁)^4 := pow_le_pow_left₀ (by positivity) hL 4
    calc (l2WidthMax pairC pars : ℝ) ≤ 54*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^4*(chan : ℝ))) := hW'
      _ ≤ 54*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^4*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(4+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,ε₁,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (l2WidthMax pairC pars : ℝ) ≤ (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (l2WidthMax pairC pars : ℝ) ≤ K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

theorem frontierL2Bd_widthEnv_done : type_of% @APSPResearch.Frontier.frontierL2Bd_widthEnv :=
  l2Width_main

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2Bd_widthEnv_done

end

/-! ### merged from `FrontierL2_Build_LayClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 clock: the polylog envelope

`l2LayEnv j pars = (u+1)·(L^j·#channels)` with `u = ⌈n/s⌉·n²`, `L = log₂ n+M+1`, is inside the H2
envelope for every fixed `j` (`l2LayEnv_le`). This is the bound of `frontierL2Bd_widthEnv_done`
with `j` log factors: each costs `n^{10⁻¹⁴/(j+1)}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Requests `⌈n/s⌉·n²` read off the parameters. -/
def l2Req (pars : List ℕ) : ℕ := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)

/-- The polylog `log₂ n+M+1`. -/
def l2Lg (pars : List ℕ) : ℕ := Nat.log 2 (parN pars)+h2Mid pars+1

/-- The envelope form `(u+1)·L^j·#channels`. -/
def l2LayEnv (j : ℕ) (pars : List ℕ) : ℕ :=
  (l2Req pars+1)*(l2Lg pars^j*lowChannelCount (h2Mid pars))

set_option maxHeartbeats 2000000 in
theorem l2LayEnv_le (j : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2LayEnv j pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/(10^14*((j : ℝ)+1))
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 3*A^(j+1)*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by positivity
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := l2Req pars with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := l2Lg pars with hLdef
  have hLe : L = ℓ+M+1 := rfl
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hu : ((u+1 : ℕ) : ℝ) ≤ 3*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold l2Req walshNativeBlockCount; rw [← hn,← hsdef,hs]; ring
    have h1 : (1 : ℝ) ≤ (n : ℝ)^(3-b) := Real.one_le_rpow hnR (by unfold b fullFoldWitnessBlockExponent; norm_num)
    rw [Nat.cast_add,he,Nat.cast_one]
    linarith
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+((j : ℝ)+1)*ε₁
  have hReal : (l2LayEnv j pars : ℝ) ≤ K*(n : ℝ)^X := by
    have e0 : l2LayEnv j pars = (u+1)*(L^j*chan) := rfl
    rw [e0]
    have hLj : (L : ℝ)^j ≤ (A*(n : ℝ)^ε₁)^j := pow_le_pow_left₀ (by positivity) hL j
    push_cast
    calc ((u : ℝ)+1)*((L : ℝ)^j*(chan : ℝ)) ≤ (3*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^j*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ)))) := by
          have hu' : (u : ℝ)+1 ≤ 3*(n : ℝ)^(3-b) := by exact_mod_cast hu
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(j+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    have hjε : ((j : ℝ)+1)*ε₁ = 1/10^14 := by
      simp only [ε₁]; field_simp
    simp only [X,hjε,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (l2LayEnv j pars : ℝ) ≤ (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (l2LayEnv j pars : ℝ) ≤ K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.l2LayEnv_le

end

/-! ### merged from `FrontierL2_Build_Bank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of `frontierL2W_bank`

`frontierL2W_bank_of` proves `frontierL2W_bank` from the parts below (taken as hypotheses).

## Memory map (from the input frame `[0,r,fr]`; `len = |D|`)

```
fr          : [r', fr+5, len, lay, B]   new plan record `pr = fr` (L2WPlanAt needs `pr+5 ≤ tab`)
fr+5        : copy of the 8·len job table (row pointers etc. still point below fr)
bt          = fr+5+8·len : the len panel pointers `l2wbPtr D bt j`
bt+len      : the padded B panels, one after the other (`l2wbSize = (inner·cols)^depth`)
l2wbEnd     : scratch of the fill, up to f
r' = f      : the bank record [f+5, fr, bt, lay, B]
```

The plan record of the input cannot be reused: `L2WBanked` needs `mem pr = r'` and every cell
below `fr` is kept, so the header and the job table are copied above `fr`.

## Body

```
v3 := M(r+2) ; v5 := M(r+3) ; v6 := M(r+4)        -- len, lay, B
v4 := fr+5+8·v3                                    -- bt
M(fr+1) := fr+5 ; M(fr+2) := v3 ; M(fr+3) := v5 ; M(fr+4) := v6
call copy [M(r+1), fr+5, 8·v3]                     -- the job table
v5 := call alloc [r, bt]              -- pointer table and zeroed panels; returns l2wbEnd
v6 := call fill [r, bt, v5]           -- the B2 bank; returns the free pointer f
M(fr) := f ; M(f) := f+5 ; M(f+1) := fr ; M(f+2) := bt ; M(f+3) := v5 ; M(f+4) := v6
return f
```

## Parts

| part | content | size |
|---|---|---|
| `frontierL2WB_alloc` | native: read the depths, write the panel pointers, zero the padded panels (`fill`) | S/M |
| `frontierL2WB_fill` | native: B2 proper (raw tables, channel roots, cyclic components, outer transform, scatter); time `C·(l2wBankWork+Σ l2wPanelWork+l2wEnvB+1)` | XL |
| `frontierL2WB_cells` | math: `9·len+Σ l2wbSize ≤ polyBound` for good plans | S/M |
| `frontierL2W_bank_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Panel geometry -/

/-- The padded `B` panel of a job. -/
def l2wbSize {M k : ℕ} (J : L2WJob M k) : ℕ := (l2wAction.inner*l2wAction.cols)^J.depth

/-- Start of panel `j`: after the `len` pointers and the panels before it. -/
def l2wbPtr {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) : ℕ :=
  bt+D.length+((D.take j).map l2wbSize).sum

/-- End of the panel area. -/
def l2wbEnd {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) : ℕ :=
  bt+D.length+(D.map l2wbSize).sum

/-- The pointer table at `bt` and the live panels (the output of alloc). -/
def L2WBTable {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ) (bt : ℕ) : Prop :=
  oracleLightDenseSpan live bt D.length ∧
  ∀ j : Fin D.length, mem (bt+j.val) = l2wbPtr D bt j.val ∧
    oracleLightDenseSpan live (l2wbPtr D bt j.val) (l2wbSize D[j])

/-- The panels are zero. -/
def L2WBZero {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (bt : ℕ) : Prop :=
  ∀ (j : Fin D.length), ∀ i < l2wbSize D[j], mem (l2wbPtr D bt j.val+i) = 0

/-- The panels hold the stored entries (for a good plan). -/
def L2WBFilled (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (bt : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    ∀ (j : Fin D.length) (c : Fin D[j].depth → Fin l2wAction.inner)
      (v : Fin D[j].depth → Fin l2wAction.cols),
      mem (l2wbPtr D bt j.val+h2QDenseIndex c v) =
        l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-! ## The procedures -/

/-- The allocation procedure, `[r, bt] ↦ l2wbEnd D bt`. It reads the plan at `r` (only the job
count and the depths), writes the pointer table and zeroes the panels. -/
structure L2WBAlloc where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ)
      (lay B r fr bt : ℕ),
    L2WPlanAt D lay B mem live r fr → fr ≤ bt → d+depth ≤ lim.depth → l2wbEnd D bt ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ)] mem live (C*((D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ret = (l2wbEnd D bt : ℤ) ∧ live ⊆ live' ∧ L2WBTable D μ' live' bt ∧
        L2WBZero D μ' bt ∧ ∀ z, (z < bt ∨ l2wbEnd D bt ≤ z) → μ' z = mem z

/-- The bank envelope: the residues (`h2EnvU`) and one setup-scale pass `n²(log₂ n+1)²` (the
bank prelude recomputes `Γ` and the good catalog with the setup procedures). -/
def l2wEnvB (pars : List ℕ) : ℕ :=
  h2EnvU pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2

theorem l2wEnvB_cheap_le (pars : List ℕ) (hn : 1 ≤ parN pars) (hs : 1 ≤ parS pars) :
    parN pars^2*(Nat.log 2 (parN pars)+1)^2 ≤ l2LayEnv 2 pars := by
  have hu : parN pars*parN pars ≤ l2Req pars := by
    change parN pars*parN pars ≤ (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)
    have : 1 ≤ (parN pars+parS pars-1)/parS pars := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    nlinarith
  have hL : Nat.log 2 (parN pars)+1 ≤ l2Lg pars := by
    unfold l2Lg; omega
  have hc := lowChannelCount_pos (h2Mid pars)
  unfold l2LayEnv
  calc parN pars^2*(Nat.log 2 (parN pars)+1)^2 ≤ (l2Req pars+1)*(l2Lg pars^2*1) := by
        rw [Nat.mul_one,sq]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

/-- The bank envelope fits the pass clock. -/
theorem l2wEnvB_clock : ∃ K N : ℕ, ∀ pars,
    l2wEnvB pars ≤ h2Clock K N (fun pars => parN pars^2*(Nat.log 2 (parN pars)+1)^2) pars := by
  obtain ⟨C,N,hC⟩ := l2LayEnv_le 2
  refine ⟨C+1,max N 1,fun pars => ?_⟩
  have hU := h2EnvU_le pars
  unfold l2wEnvB h2Clock
  beta_reduce
  by_cases hr : h2Regular (max N 1) pars
  · rw [if_pos hr]
    have hr' : h2Regular N pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have hn : 1 ≤ parN pars := le_trans (le_max_right _ _) hr.1
    have hs : 1 ≤ parS pars := by rw [hr.2.1]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
    have h1 := l2wEnvB_cheap_le pars hn hs
    have h2 := hC pars hr'
    have : (C+1)*(h2Env pars+1) = C*(h2Env pars+1)+(h2Env pars+1) := by ring
    omega
  · rw [if_neg hr]
    have : (C+1)*(h2Env pars+1) = C*(h2Env pars+1)+(h2Env pars+1) := by ring
    omega

/-- The bank procedure, `[r, bt, e] ↦ f` with `e = l2wbEnd D bt`. Scratch `[e, f)`. -/
structure L2WBFill (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr bt : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D gh.lay ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) mem live r fr → fr ≤ bt →
    L2WBTable D mem live bt → L2WBZero D mem bt → d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth →
    l2wbEnd D bt+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ),(l2wbEnd D bt : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ f : ℕ, ret = (f : ℤ) ∧ l2wbEnd D bt ≤ f ∧
        f ≤ l2wbEnd D bt+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z < bt+D.length, μ' z = mem z) ∧
        L2WBFilled x hp hn source plan D μ' bt

/-! ## The parts -/

/-- (alloc, native S/M) Read `len` and the depths from the plan table, write the pointers
`l2wbPtr`, zero each panel with `fill`. The literal `l2wAction.inner*l2wAction.cols` is `word`. -/
theorem frontierL2WB_alloc : Nonempty L2WBAlloc := by
  sorry

/-- (fill, native XL) B2 proper. Sub-skeleton in `FrontierL2_Build_BankFill.lean`. -/
theorem frontierL2WB_fill (ps : PlanStage) : Nonempty (L2WBFill ps) := by
  sorry

/-- (cells, math S/M) The table copy, the pointers and the padded panels of a good plan take
polynomial space: `|D| ≤ k·#requests`, `depth = clog inner`, `inner ≤ 2^W ≤ poly`. -/
def L2WBCells (pairC : ℕ) : Prop := ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanOut x hp hn source plan D →
    9*D.length+(D.map l2wbSize).sum ≤ polyBound s k (foldedScratchOracleTask.pars x)

theorem frontierL2WB_cells (pairC : ℕ) : L2WBCells pairC := by
  sorry

/-! ## Geometry lemmas -/

theorem l2wbPtr_add_le {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) (j : Fin D.length) :
    l2wbPtr D bt j.val+l2wbSize D[j] ≤ l2wbEnd D bt := by
  unfold l2wbPtr l2wbEnd
  have h : ((D.take (j.val+1)).map l2wbSize).sum ≤ (D.map l2wbSize).sum := by
    conv_rhs => rw [← List.take_append_drop (j.val+1) D]
    rw [List.map_append, List.sum_append]
    omega
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem j.isLt] at h
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at h
  simp only [Fin.getElem_fin] at *
  omega

theorem l2wbPtr_ge {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) : bt+D.length ≤ l2wbPtr D bt j := by
  unfold l2wbPtr; omega

theorem h2QDenseIndex_lt' {a b n : ℕ} (u : Fin n → Fin a) (v : Fin n → Fin b) :
    h2QDenseIndex u v < (a*b)^n := by
  unfold h2QDenseIndex
  have hu := (finFunctionFinEquiv u).isLt
  have hv := (finFunctionFinEquiv v).isLt
  rw [mul_pow]
  calc (finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val
      < (finFunctionFinEquiv u).val*b^n+b^n := by omega
    _ = ((finFunctionFinEquiv u).val+1)*b^n := by ring
    _ ≤ a^n*b^n := Nat.mul_le_mul_right _ hu

theorem l2wPanelWork_pos {M k : ℕ} (J : L2WJob M k) : 1 ≤ l2wPanelWork J := by
  unfold l2wPanelWork
  have : 1 ≤ (l2wAction.rows*l2wAction.inner)^J.depth := by
    obtain ⟨t,ht,h1,h2,-⟩ := l2wAction_spec
    rw [h1,h2]; exact Nat.one_le_pow _ _ (by positivity)
  omega

theorem l2wPanel_len_le {M k : ℕ} (D : List (L2WJob M k)) :
    D.length ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := l2wPanelWork_pos J; omega

/-! ## Transport of the plan -/

theorem l2wPlanAt_transport {M k : ℕ} {D : List (L2WJob M k)} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay B r fr : ℕ} (h : L2WPlanAt D lay B mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    L2WPlanAt D lay B mem' live' r fr := by
  obtain ⟨tab,hSeg,hSp,h1,h2,hSpT,hJ⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i h1 h2 => hLive (h i h1 h2)
  have seg {a : ℕ} {l : List ℤ} (hs : Seg mem a l) (hb : a+l.length ≤ fr) : Seg mem' a l := by
    intro i hi
    rw [hSame _ (by omega)]
    exact hs i hi
  refine ⟨tab,seg hSeg (by simp; omega),sp hSp,h1,h2,sp hSpT,fun j => ?_⟩
  obtain ⟨rp,cp,gp,hS,hR,hC,hG,b1,b2,b3,s1,s2,s3⟩ := hJ j
  have hj := j.isLt
  refine ⟨rp,cp,gp,seg hS (by simp; omega),fun a => ?_,fun b => seg (hC b) ?_,
    seg hG (by simp [l2wGroupWords]; omega),b1,b2,b3,sp s1,sp s2,sp s3⟩
  · rw [hSame _ (by have := a.isLt; omega)]; exact hR a
  · have := b.isLt; simp; omega


/-! ## The body and the library -/

/-- Body, `copy`, the alloc library, the fill library. -/
def l2wbLib {ps : PlanStage} (A : L2WBAlloc) (F : L2WBFill ps) (base : ℕ) : Program :=
  [l2wbBody (base+1) (base+2+A.entry) (base+2+(A.lib (base+2)).length+F.entry), copyBody] ++
    A.lib (base+2) ++ F.lib (base+2+(A.lib (base+2)).length)

theorem l2wbLib_installed {ps : PlanStage} (A : L2WBAlloc) (F : L2WBFill ps) {P : Program}
    {base : ℕ} (h : Installed P base (l2wbLib A F base)) :
    P[base+0]? = some (l2wbBody (base+1) (base+2+A.entry) (base+2+(A.lib (base+2)).length+F.entry)) ∧
    P[base+1]? = some copyBody ∧ Installed P (base+2) (A.lib (base+2)) ∧
    Installed P (base+2+(A.lib (base+2)).length) (F.lib (base+2+(A.lib (base+2)).length)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbLib])]; simp [l2wbLib]
  · rw [h 1 (by simp [l2wbLib])]; simp [l2wbLib]
  · intro i hi
    have := h (2+i) (by simp [l2wbLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 2+i-(0+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (2+(A.lib (base+2)).length+i) (by simp [l2wbLib]; omega)
    rw [show base+(2+(A.lib (base+2)).length+i) = base+2+(A.lib (base+2)).length+i by omega] at this
    rw [this,l2wbLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

/-! ## Clock arithmetic -/

open Classical in
theorem l2wb_clock_combine (C K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) (pars : List ℕ) :
    C*(h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+1) ≤
      h2Clock (C*(K₁+K₂+1)) (max N₁ N₂) (fun pars => C*(g₁ pars+g₂ pars+1)) pars := by
  unfold h2Clock
  set e := h2Env pars
  by_cases hr : h2Regular (max N₁ N₂) pars
  · have h1 : h2Regular N₁ pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have h2 : h2Regular N₂ pars := ⟨le_trans (le_max_right _ _) hr.1,hr.2⟩
    rw [if_pos hr,if_pos h1,if_pos h2]
    have : C*(K₁*(e+1)+0+(K₂*(e+1)+0)+1) ≤ C*(K₁+K₂+1)*(e+1) := by
      have : K₁*(e+1)+0+(K₂*(e+1)+0)+1 ≤ (K₁+K₂+1)*(e+1) := by nlinarith
      calc C*(K₁*(e+1)+0+(K₂*(e+1)+0)+1) ≤ C*((K₁+K₂+1)*(e+1)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    omega
  · rw [if_neg hr]
    have hg1 : (if h2Regular N₁ pars then 0 else g₁ pars) ≤ g₁ pars := by split <;> omega
    have hg2 : (if h2Regular N₂ pars then 0 else g₂ pars) ≤ g₂ pars := by split <;> omega
    have : K₁*(e+1)+(if h2Regular N₁ pars then 0 else g₁ pars)+
        (K₂*(e+1)+(if h2Regular N₂ pars then 0 else g₂ pars))+1 ≤
        (K₁+K₂+1)*(e+1)+(g₁ pars+g₂ pars+1) := by nlinarith
    calc C*(K₁*(e+1)+(if h2Regular N₁ pars then 0 else g₁ pars)+
          (K₂*(e+1)+(if h2Regular N₂ pars then 0 else g₂ pars))+1)
        ≤ C*((K₁+K₂+1)*(e+1)+(g₁ pars+g₂ pars+1)) := Nat.mul_le_mul_left _ this
      _ = C*(K₁+K₂+1)*(e+1)+C*(g₁ pars+g₂ pars+1) := by ring

theorem l2wb_depth_poly {f : List ℕ → ℕ} (c : ℕ) (h : ∃ s k : ℕ, ∀ pars, f pars ≤ polyBound s k pars) :
    ∃ s k : ℕ, ∀ pars, f pars+c ≤ polyBound s k pars := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨s+c+1,k,fun pars => ?_⟩
  have a0 := polyBound_mono (show s ≤ s+c by omega) (le_refl k) pars
  have a1 := h2Q_polyBound_ge (s+c) k pars
  have e1 := h2Q_polyBound_succ (s+c) k pars
  have := h pars
  omega

theorem l2wb_clock_add (K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) (pars : List ℕ) :
    h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars ≤
      h2Clock (K₁+K₂) (max N₁ N₂) (fun pars => g₁ pars+g₂ pars) pars := by
  unfold h2Clock
  beta_reduce
  have e : (K₁+K₂)*(h2Env pars+1) = K₁*(h2Env pars+1)+K₂*(h2Env pars+1) := add_mul _ _ _
  by_cases hr : h2Regular (max N₁ N₂) pars
  · have h1 : h2Regular N₁ pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have h2 : h2Regular N₂ pars := ⟨le_trans (le_max_right _ _) hr.1,hr.2⟩
    rw [if_pos hr,if_pos h1,if_pos h2]
    omega
  · rw [if_neg hr]
    split_ifs <;> omega


/-! ## Composition (proved) -/

theorem l2wb_time_le (AC FC B W len : ℕ) (hlen : len ≤ W) :
    150+128*len+AC*(W+1)+FC*(B+W+1) ≤ (AC+FC+300)*(B+W+1) := by
  have h1 : AC*(W+1) ≤ AC*(B+W+1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (AC+FC+300)*(B+W+1) = AC*(B+W+1)+FC*(B+W+1)+300*(B+W+1) := by ring
  omega

set_option maxHeartbeats 8000000 in
/-- (composition) `frontierL2W_bank` from the parts. -/
theorem frontierL2W_bank_of (ps : PlanStage) (hA : Nonempty L2WBAlloc) (hF : Nonempty (L2WBFill ps))
    (hCl : L2WBCells ps.pairC) (hFit : L2WWorkFits ps.pairC l2wBankWork)
    (hPanel : L2WPanelFits ps.pairC) : Nonempty (L2Stage (L2WIndexed ps) (L2WBanked ps)) := by
  obtain ⟨A⟩ := hA
  obtain ⟨F⟩ := hF
  obtain ⟨sC,kC,hCells⟩ := hCl
  obtain ⟨K₁,N₁,g₁,h₁⟩ := hFit
  obtain ⟨K₂,N₂,g₂,h₂⟩ := hPanel
  obtain ⟨Ke,Ne,hEnv⟩ := l2wEnvB_clock
  obtain ⟨sS,kS,hS⟩ := F.scratch_poly
  obtain ⟨sW,kW,hWd⟩ := F.word_poly
  obtain ⟨sD,kD,hDd⟩ := F.depth_poly
  refine ⟨{
    lib := l2wbLib A F
    entry := 0
    K := (A.C+F.C+300)*(K₁+Ke+K₂+1)
    N := max (max N₁ Ne) N₂
    g := fun pars => (A.C+F.C+300)*(g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2+g₂ pars+1)
    need := fun pars => ⟨A.word+F.word pars+8,polyBound sC kC pars+F.scratch pars+10,A.depth+F.depth pars+1⟩
    need_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sC+sS+sW+A.word+sD+A.depth+22,kC+kS+kW+kD,fun pars => ?_⟩
    have hP := h2Q_polyBound_ge (sC+sS+sW+A.word+sD+A.depth+20) (kC+kS+kW+kD) pars
    have e1 := h2Q_polyBound_succ (sC+sS+sW+A.word+sD+A.depth+20) (kC+kS+kW+kD) pars
    have e2 := h2Q_polyBound_succ (sC+sS+sW+A.word+sD+A.depth+20+1) (kC+kS+kW+kD) pars
    have mC := polyBound_mono (show sC ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kC ≤ kC+kS+kW+kD by omega) pars
    have mS := polyBound_mono (show sS ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kS ≤ kC+kS+kW+kD by omega) pars
    have mW := polyBound_mono (show sW ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kW ≤ kC+kS+kW+kD by omega) pars
    have mD := polyBound_mono (show sD ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kD ≤ kC+kS+kW+kD by omega) pars
    have h1 := hS pars
    have h3 := hDd pars
    have h2 := hWd pars
    rw [show sC+sS+sW+A.word+sD+A.depth+22 = sC+sS+sW+A.word+sD+A.depth+20+1+1 by omega]
    refine ⟨?_,?_,?_⟩ <;> dsimp only <;> omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hIA,hIF⟩ := l2wbLib_installed A F hInst
  obtain ⟨hLaid,hLay,D,hOut,hPlan⟩ := hPre
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  have hWd' : ((A.word+F.word (foldedScratchOracleTask.pars x)+8 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hCl : fr+(polyBound sC kC (foldedScratchOracleTask.pars x)+
      F.scratch (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hOk.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hDp : d+(A.depth+F.depth (foldedScratchOracleTask.pars x)+1) ≤ lim.depth := hOk.depth
  have hC := hCells x hp hn source plan D hPG hOut
  have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have hm2 : mem (r+2) = (D.length : ℤ) := by simpa using hSeg 2 (by simp)
  have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
    have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
    have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
  have hm3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hSeg 3 (by simp)
  have hm4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by simpa using hSeg 4 (by simp)
  have hl3 : ((r+3 : ℕ) : ℤ) ∈ live := by
    have := hSpR 3 (by norm_num) (by norm_num); push_cast; exact this
  have hl4 : ((r+4 : ℕ) : ℤ) ∈ live := by
    have := hSpR 4 (by norm_num) (by norm_num); push_cast; exact this
  have hspT' : oracleLightDenseSpan live tab (8*D.length) := by exact_mod_cast hSpT
  have hE : l2wbEnd D (fr+5+8*D.length) = fr+5+8*D.length+D.length+(D.map l2wbSize).sum := rfl
  have hAW : (A.word : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have hFW : (F.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have h8 : (8 : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have hRun := l2wbBody_iends (lim := lim) (P := P) (d := d) (pCopy := base+1)
    (pAlloc := base+2+A.entry) (pFill := base+2+(A.lib (base+2)).length+F.entry)
    (mem := mem) (live := live) (r := r) (fr := fr) (tab := tab) (len := D.length)
    (lay := gh.lay) (B := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card)
    (e := l2wbEnd D (fr+5+8*D.length)) (keep := fr+5+8*D.length+D.length)
    (scr := F.scratch (foldedScratchOracleTask.pars x))
    (TA := A.C*((D.map l2wPanelWork).sum+1))
    (TF := F.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
    (RA := fun μ₃ live₃ => L2WBTable D μ₃ live₃ (fr+5+8*D.length) ∧ L2WBZero D μ₃ (fr+5+8*D.length))
    (RF := fun μ₄ _ => L2WBFilled x hp hn source plan D μ₄ (fr+5+8*D.length))
    hb1 (by omega) hsw h8 hm1 hm2 hm3 hm4 hl1 hl2 hl3 hl4 (by omega) htf hspT' (by rw [hE]; omega) (by rw [hE]; omega)
    (by rw [hE]; omega) ?_ ?_
  rotate_left
  · intro μ₂ live₂ hCop
    refine (A.spec (base+2) P hIA lim (d+1) D μ₂ live₂ gh.lay ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) r fr (fr+5+8*D.length)
      (l2wPlanAt_transport hPlan (fun z hz => hCop.2.1 z (Or.inl hz)) hCop.1) (by omega) (by omega)
      (by rw [hE]; omega) hsw hAW).mono le_rfl ?_
    rintro ret μ₃ live₃ ⟨h1,h2,h3,h4,h5⟩
    exact ⟨h1,h2,h5,h3,h4⟩
  · rintro μ₂ live₂ μ₃ live₃ hCop h23 hfr3 ⟨hTab,hZero⟩
    have hlow : ∀ z < fr, μ₃ z = mem z := fun z hz => by
      rw [hfr3 z (Or.inl (by omega))]; exact hCop.2.1 z (Or.inl hz)
    refine (F.spec (base+2+(A.lib (base+2)).length) P hIF lim (d+1) x hp hn source plan gh μ₃ live₃
      r fr (fr+5+8*D.length) D
      (frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) (hCop.1.trans h23)) hLay
      hOut (l2wPlanAt_transport hPlan hlow (hCop.1.trans h23)) (by omega) hTab hZero (by omega)
      (by rw [hE]; omega) hsw hFW).mono le_rfl ?_
    rintro ret μ₄ live₄ ⟨f,h1,h2,h3,h4,h5,h6⟩
    exact ⟨f,h1,h2,h3,h4,h5,h6⟩
  obtain ⟨σ',t,live',hExec,ht,f,μ₂,μ₃,μ₄,live₂,live₃,live₄,hloc,hf1,hf2,hCop,h23,hfr3,⟨hTab,hZero⟩,
    h34,hf4,hFill,hmem,hlive⟩ := hRun
  obtain ⟨hl2a,hlow2,hc1,hc2,hc3,hc4,hcopy,hlf1,hlf2,hlf3,hlf4,hspc⟩ := hCop
  rw [hE] at hf1 hf2
  -- final memory
  have hfin : ∀ z, z ≠ fr → z ≠ f → z ≠ f+1 → z ≠ f+2 → z ≠ f+3 → z ≠ f+4 → σ'.mem z = μ₄ z := by
    intro z a1 a2 a3 a4 a5 a6
    rw [hmem,Function.update_of_ne a6,Function.update_of_ne a5,Function.update_of_ne a4,
      Function.update_of_ne a3,Function.update_of_ne a2,Function.update_of_ne a1]
  have hlow : ∀ z < fr, σ'.mem z = mem z := by
    intro z hz
    rw [hfin z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hf4 z (by omega),hfr3 z (Or.inl (by omega))]
    exact hlow2 z (Or.inl hz)
  have hmid : ∀ z, fr < z → z < fr+5+8*D.length → σ'.mem z = μ₂ z := by
    intro z h1 h2
    rw [hfin z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hf4 z (by omega),hfr3 z (Or.inl (by omega))]
  have v0 : σ'.mem f = ((f+5 : ℕ) : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v1 : σ'.mem (f+1) = (fr : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v2 : σ'.mem (f+2) = ((fr+5+8*D.length : ℕ) : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v3 : σ'.mem (f+3) = (gh.lay : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v4 : σ'.mem (f+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have vfr : σ'.mem fr = (f : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  have hl4 : live ⊆ live₄ := hl2a.trans (h23.trans h34)
  have hl' : live₄ ⊆ live' := by
    rw [hlive]; intro z hz; simp [hz]
  have hfl : (f : ℤ) ∈ live' := by rw [hlive]; simp
  have hrange : fr+5+8*D.length+D.length+(D.map l2wbSize).sum ≤ f := hf1
  refine ⟨_,hb0,σ',t,live',f,f+5,?_,hExec,hloc,by omega,by omega,?_,v0,hfl,hlow,?_⟩
  · -- the clock
    have hW : (D.map l2wPanelWork).sum ≤ h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x) := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp
      · exact h₂ x hp hn source plan hW' D hPG hG
    have hB := h₁ x hp plan hPG
    -- the residues and the prelude pass: `l2wEnvB` fits its own pass clock
    have hB' : l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x) ≤
        h2Clock (K₁+Ke) (max N₁ Ne) (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2)
          (foldedScratchOracleTask.pars x) :=
      le_trans (Nat.add_le_add hB (hEnv _)) (l2wb_clock_add _ _ _ _ _ _ _)
    have hT := l2wb_time_le A.C F.C (l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x))
      ((D.map l2wPanelWork).sum) D.length (l2wPanel_len_le D)
    have hTF : F.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1) =
        F.C*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+(D.map l2wPanelWork).sum+1) := by
      ring
    have hM : (A.C+F.C+300)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+
        (D.map l2wPanelWork).sum+1) ≤
        (A.C+F.C+300)*(h2Clock (K₁+Ke) (max N₁ Ne)
          (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2) (foldedScratchOracleTask.pars x)+
          h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : (A.C+F.C+300)*(h2Clock (K₁+Ke) (max N₁ Ne)
          (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2) (foldedScratchOracleTask.pars x)+
          h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x)+1) ≤
        h2Clock ((A.C+F.C+300)*(K₁+Ke+K₂+1)) (max (max N₁ Ne) N₂)
          (fun pars => (A.C+F.C+300)*(g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2+g₂ pars+1))
          (foldedScratchOracleTask.pars x) :=
      l2wb_clock_combine (A.C+F.C+300) (K₁+Ke) (max N₁ Ne) K₂ N₂ _ g₂ (foldedScratchOracleTask.pars x)
    omega
  · show f+5 ≤ fr+(polyBound sC kC (foldedScratchOracleTask.pars x)+
      F.scratch (foldedScratchOracleTask.pars x)+10)
    omega
  -- the postcondition
  have hPlan' := l2wPlanAt_transport hPlan (fun z hz => hlow z hz) (hl4.trans hl')
  obtain ⟨tab',hSeg',-,hrt',htf',-,hJ'⟩ := hPlan'
  have htab' : tab' = tab := by
    have a := hSeg 1 (by simp); have b := hSeg' 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b
    rw [hlow _ (by omega),a] at b; exact_mod_cast b.symm
  subst tab'
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) (hl4.trans hl'),
    by omega,fr,fr+5+8*D.length,D,?_,?_,le_rfl,by omega,by omega,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    match i,hi with
    | 0,_ => simpa using v0
    | 1,_ => simpa using v1
    | 2,_ => simpa using v2
    | 3,_ => simpa using v3
    | 4,_ => simpa using v4
  · intro i h1 h2
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rw [hlive]
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp
  · -- the plan, at the new header
    refine ⟨fr+5,?_,?_,le_rfl,by omega,?_,fun j => ?_⟩
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      match i,hi with
      | 0,_ => simpa using vfr
      | 1,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc1
      | 2,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc2
      | 3,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc3
      | 4,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc4
    · intro i h1 h2
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      · simpa using (show (fr : ℤ) ∈ live' by rw [hlive]; simp)
      · have := hl' (h34 (h23 hlf1)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf2)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf3)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf4)); push_cast at this; simpa using this
    · intro i h1 h2
      have := hl' (h34 (h23 (hspc i h1 h2)))
      push_cast; exact this
    · obtain ⟨rp,cp,gp,hS,hR,hCc,hG,b1,b2,b3,s1,s2,s3⟩ := hJ' j
      refine ⟨rp,cp,gp,?_,hR,hCc,hG,by omega,by omega,by omega,s1,s2,s3⟩
      intro i hi
      have hj := j.isLt
      have hi8 : i < 8 := by simpa using hi
      rw [show fr+5+8*j.val+i = fr+5+(8*j.val+i) by omega,hmid _ (by omega) (by omega),
        hcopy _ (by omega),show tab+(8*j.val+i) = tab+8*j.val+i by omega,← hlow _ (by omega)]
      exact hS i hi
  · -- the panels
    rcases hOut with ⟨h0,hD⟩|⟨inst,hW',hG⟩
    · exact Or.inl ⟨h0,hD⟩
    · refine Or.inr ⟨inst,hW',hG,by omega,fun i h1 h2 => hl' (h34 (hTab.1 i h1 h2)),fun j => ?_⟩
      have hp1 := l2wbPtr_add_le D (fr+5+8*D.length) j
      have hp2 := l2wbPtr_ge D (fr+5+8*D.length) j.val
      unfold l2wbEnd at hp1
      obtain ⟨hpt,hsp⟩ := hTab.2 j
      refine ⟨l2wbPtr D (fr+5+8*D.length) j.val,?_,
        by have : (l2wAction.inner*l2wAction.cols)^D[j].depth = l2wbSize D[j] := rfl
           omega,
        fun i h1 h2 => hl' (h34 (hsp i h1 h2)),fun c w => ?_⟩
      · have hj := j.isLt
        rw [hfin _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hf4 _ (by omega)]
        exact hpt
      · have hidx := h2QDenseIndex_lt' c w
        have hsz : (l2wAction.inner*l2wAction.cols)^D[j].depth = l2wbSize D[j] := rfl
        rw [hfin _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hFill inst hW' hG j c w

/-- The bank stage, `type_of% @frontierL2W_bank`. -/
theorem frontierL2W_bank_done : type_of% @APSPResearch.Frontier.frontierL2W_bank :=
  fun ps hFit hPanel => frontierL2W_bank_of ps frontierL2WB_alloc (frontierL2WB_fill ps)
    (frontierL2WB_cells ps.pairC) hFit hPanel

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_bank_done

end

/-! ### merged from `FrontierL2_Build_BankFill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of the fill part `L2WBFill`

`frontierL2WB_fill_of` builds `L2WBFill ps` from two procedures:

* **bank** `[r, lay, B, e] ↦ st` (`lay = gh.lay`, `B = pcB`, read from the plan record) (native XL): the B2 bank proper. Per cell
  `(bandL, bandR, blockL, blockR, slab, run, shifts, side)` it builds the raw table and the channel
  roots, then for each start, opposite axis and level the outer transform to every key and
  degree. Finally it writes the *column sources* `L2WBSrcAt` at `st`: for job `j`, the inner size
  `l2wInner` and, for each column `v`, a pointer `q` to the `l2wInner` stored coefficients
  `l2wBEntry J c v` (`c < inner`). All of this lives in `[e, f)` with `mem st = f`.
  Time `C·(l2wBankWork+Σ l2wPanelWork+l2wEnvB+1)` (`l2wEnvB` pays the mod-`p` reductions of the
  BC/AC entries).
* **scatter** `[r, bt, st]` (native M): for each job `j`, column `v` and `c < inner`, copy
  `mem (q+c)` to `ptr j + h2QDenseIndex c v` (dense index by two offset tables, `O(d)` per row
  and per column). The padding is already zero (`L2WBZero`). Time `C·(Σ l2wPanelWork+1)`.

Body (frame `[r, bt, e]`):
```
v3 := call bank [r, M(r+3), M(r+4), e] ; v4 := call scatter [r, bt, v3] ; return M(v3)
```

| part | content | size |
|---|---|---|
| `frontierL2WBF_bank` | native: raw tables, channel roots, outer transforms, column sources | XL |
| `frontierL2WBF_scatter` | native: the dense copy of the column sources into the panels | M |
| `frontierL2WB_fill_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The column sources at `st` inside `[e, f)` (for a good plan): per job `j` the words
`[sp, inner]` at `st+1+2j`; `sp` holds one pointer per column; the pointer of column `v` holds the
`inner` stored coefficients `l2wBEntry J c v`. -/
def L2WBSrcAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (st e f : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    oracleLightDenseSpan live (st+1) (2*D.length) ∧ e ≤ st ∧ st+1+2*D.length ≤ f ∧
    ∀ j : Fin D.length, ∃ sp : ℕ, mem (st+1+2*j.val) = sp ∧
      mem (st+2+2*j.val) = l2wInner x hp hW D[j].grp ∧
      e ≤ sp ∧ sp+D[j].cols.length ≤ f ∧ oracleLightDenseSpan live sp D[j].cols.length ∧
      ∀ v : Fin D[j].cols.length, ∃ q : ℕ, mem (sp+v.val) = q ∧ e ≤ q ∧
        q+l2wInner x hp hW D[j].grp ≤ f ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[j].grp) ∧
        ∀ c < l2wInner x hp hW D[j].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[j] c v.val

/-- The bank procedure, `[r, lay, B, e] ↦ st`, scratch `[e, f)` with `mem st = f`. -/
structure L2WBBank (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr e : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr → fr ≤ e →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ st f : ℕ, ret = (st : ℤ) ∧ e ≤ st ∧ st < f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ μ' st = (f : ℤ) ∧ ((st : ℕ) : ℤ) ∈ live' ∧
        live ⊆ live' ∧ (∀ z < e, μ' z = mem z) ∧
        L2WBSrcAt x hp hn source plan D μ' live' st e f

/-- The scatter procedure `[r, bt, st]`: writes the panels from the column sources. -/
structure L2WBScatter where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay B r fr bt st f : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WPlanOut x hp hn source plan D → L2WPlanAt D lay B mem live r fr → fr ≤ bt →
    L2WBTable D mem live bt → L2WBZero D mem bt →
    L2WBSrcAt x hp hn source plan D mem live st (l2wbEnd D bt) f → l2wbEnd D bt ≤ st → st < f →
    d+depth ≤ lim.depth → f ≤ lim.space → (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ),(st : ℤ)] mem live
      (C*((D.map l2wPanelWork).sum+1))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < bt+D.length ∨ l2wbEnd D bt ≤ z) → μ' z = mem z) ∧
        L2WBFilled x hp hn source plan D μ' bt

/-! ## The parts -/

/-- (bank, native XL) B2 proper. -/
theorem frontierL2WBF_bank (ps : PlanStage) : Nonempty (L2WBBank ps) := by
  sorry

/-- (scatter, native M) The dense copy into the panels. -/
theorem frontierL2WBF_scatter : Nonempty L2WBScatter := by
  sorry

/-! ## Glue -/

/-- The fill body (frame `[r, bt, e]`). -/
def l2wbFillBody (pBank pScat : ℕ) : Stmt :=
  .call pBank [v 0, M (v 0 +' k 3), M (v 0 +' k 4), v 2] 3 ;; .call pScat [v 0, v 1, v 3] 4 ;;
  .set 0 (M (v 3))

def l2wbFillLib {ps : PlanStage} (B : L2WBBank ps) (S : L2WBScatter) (base : ℕ) : Program :=
  [l2wbFillBody (base+1+B.entry) (base+1+(B.lib (base+1)).length+S.entry)] ++ B.lib (base+1) ++
    S.lib (base+1+(B.lib (base+1)).length)

theorem l2wbFillLib_installed {ps : PlanStage} (B : L2WBBank ps) (S : L2WBScatter) {P : Program}
    {base : ℕ} (h : Installed P base (l2wbFillLib B S base)) :
    P[base+0]? = some (l2wbFillBody (base+1+B.entry) (base+1+(B.lib (base+1)).length+S.entry)) ∧
    Installed P (base+1) (B.lib (base+1)) ∧
    Installed P (base+1+(B.lib (base+1)).length) (S.lib (base+1+(B.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbFillLib])]; simp [l2wbFillLib]
  · intro i hi
    have := h (1+i) (by simp [l2wbFillLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbFillLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(B.lib (base+1)).length+i) (by simp [l2wbFillLib]; omega)
    rw [show base+(1+(B.lib (base+1)).length+i) = base+1+(B.lib (base+1)).length+i by omega] at this
    rw [this,l2wbFillLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

set_option maxHeartbeats 4000000 in
/-- (glue) The fill part from the bank and the scatter. -/
theorem frontierL2WB_fill_of (ps : PlanStage) (hB : Nonempty (L2WBBank ps))
    (hS : Nonempty L2WBScatter) : Nonempty (L2WBFill ps) := by
  obtain ⟨B⟩ := hB
  obtain ⟨S⟩ := hS
  obtain ⟨sS,kS,hSc⟩ := B.scratch_poly
  obtain ⟨sW,kW,hWd⟩ := B.word_poly
  refine ⟨{
    lib := l2wbFillLib B S
    entry := 0
    C := B.C+S.C+20
    depth := fun pars => B.depth pars+(S.depth+1)
    depth_poly := l2wb_depth_poly _ B.depth_poly
    scratch := B.scratch
    scratch_poly := ⟨sS,kS,hSc⟩
    word := fun pars => B.word pars+S.word
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sW+S.word+1,kW,fun pars => ?_⟩
    have h1 := hWd pars
    have h2 := polyBound_mono (show sW ≤ sW+S.word by omega) (show kW ≤ kW from le_rfl) pars
    have h3 := h2Q_polyBound_ge (sW+S.word) kW pars
    have h4 := h2Q_polyBound_succ (sW+S.word) kW pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr bt D hLaid hLay hOut hPlan hfb
    hTab hZero hDep hSp hsw hWd'
  obtain ⟨hb0,hIB,hIS⟩ := l2wbFillLib_installed B S hInst
  have hWB : (B.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by
    have : ((B.word (foldedScratchOracleTask.pars x)+S.word : ℕ) : ℤ) ≤ lim.word := hWd'
    push_cast at this; omega
  have hWS : (S.word : ℤ) ≤ lim.word := by
    have : ((B.word (foldedScratchOracleTask.pars x)+S.word : ℕ) : ℤ) ≤ lim.word := hWd'
    push_cast at this; omega
  have hDep' : d+(B.depth (foldedScratchOracleTask.pars x)+(S.depth+1)) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hbe : bt+D.length ≤ l2wbEnd D bt := by unfold l2wbEnd; omega
  have hTX : (B.C+S.C+20)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      B.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      S.C*((D.map l2wPanelWork).sum+1)+
      (S.C*l2wBankWork x hp plan+S.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        20*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by ring
  have hBank := B.spec (base+1) P hIB lim (d+1) x hp hn source plan gh mem live r fr (l2wbEnd D bt) D
    hLaid hLay hOut hPlan (by omega) (by omega) hSp hsw hWB
  refine IMeets.of_body hb0 ?_
  unfold l2wbFillBody
  obtain ⟨tab,hSeg,hSpR,hrt,htf,-⟩ := id hPlan
  have hm3 : mem ((r : ℤ)+3).toNat = (gh.lay : ℤ) := by
    rw [show ((r : ℤ)+3).toNat = r+3 by omega]; simpa using hSeg 3 (by simp)
  have hm4 : mem ((r : ℤ)+4).toNat = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    rw [show ((r : ℤ)+4).toNat = r+4 by omega]; simpa using hSeg 4 (by simp)
  have hl3 : (r : ℤ)+3 ∈ live := by simpa using hSpR 3 (by norm_num) (by norm_num)
  have hl4 : (r : ℤ)+4 ∈ live := by simpa using hSpR 4 (by norm_num) (by norm_num)
  refine IEnds.callToThen (l := [(r : ℤ),(bt : ℤ),(l2wbEnd D bt : ℤ)]) hBank ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,Op.eval,frame,hm3,hm4]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl3,hl4]
  rintro ret μ₁ live₁ ⟨st,f,rfl,hes,hsf,hfe,hmst,hlst,hL1,hF1,hSrc⟩
  have hFr : ∀ z < l2wbEnd D bt, μ₁ z = mem z := fun z hz => hF1 z hz
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hFr z (by omega)) hL1
  have hTab1 : L2WBTable D μ₁ live₁ bt := by
    obtain ⟨t1,t2⟩ := hTab
    refine ⟨fun i h1 h2 => hL1 (t1 i h1 h2),fun j => ?_⟩
    obtain ⟨a1,a2⟩ := t2 j
    have := l2wbPtr_ge D bt j.val
    have := j.isLt
    refine ⟨by rw [hFr _ (by omega)]; exact a1,fun i h1 h2 => hL1 (a2 i h1 h2)⟩
  have hZero1 : L2WBZero D μ₁ bt := by
    intro j i hi
    have := l2wbPtr_add_le D bt j
    rw [hFr _ (by omega)]
    exact hZero j i hi
  have hScat := S.spec (base+1+(B.lib (base+1)).length) P hIS lim (d+1) x hp hn source plan μ₁ live₁
    gh.lay _ r fr bt st f D hOut hPlan1 hfb hTab1 hZero1 hSrc hes hsf (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hScat ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨hL2,hF2,hFill⟩
  have hst2 : μ₂ st = (f : ℤ) := by rw [hF2 st (Or.inr hes)]; exact hmst
  have hlst2 : (st : ℤ) ∈ live₂ := hL2 hlst
  refine IEnds.setTo (f : ℤ) ⟨?_,?_⟩ ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · lp_side [setLocal]
  · simp [Expr.val,frame,setLocal,hst2]
  · simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlst2]
  refine ⟨f,by simp [frame,setLocal],by omega,hfe,hL1.trans hL2,fun z hz => ?_,hFill⟩
  dsimp only
  rw [hF2 z (Or.inl hz),hF1 z (by omega)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BankKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of the bank part `L2WBBank`

The bank works on *column keys*. A job column `(j, v)` stores the column
`c ↦ l2wBEntry D[j] c v`. This column depends only on the group and the column triple
`(slab, copy rank, degree)`, not on the row chunk (`frontierL2WBK_rowFree`). Its key is
`l2wbColKey D[j] v = l2wGroupWords grp ++ [slab, copy rank, degree]` (13 words).

Procedures (frame `[r, lay, B, e]` of the bank):

* **dir** `[r, e] ↦ d₁` (native M/L): computes the key of every column, then sorts and
  deduplicates them. Record at `d₁`: `[f₁, m, dk, rk]`.
  * `dk`: the `m` distinct keys, 15 words each: the key and a witness `(j, v)`. They are sorted
    by key, so the columns of one cell are adjacent.
  * `rk`: per job a pointer to the ranks of its columns.
* **vec** `[r, lay, B, d₁] ↦ d₂` (native XL; B2 proper): computes the stored column of every
  distinct key at its witness. This is done cell by cell, sharing the raw table and the channel
  roots within a cell. Record at `d₂`: `[f₂, vt]`. `vt` holds `[q_i, len_i]` per key, with
  `len_i = l2wInner` and `mem (q_i+c) = l2wBEntry D[j_w] c v_w`.
* **src** `[r, d₁, d₂] ↦ st` (native S): writes the column sources `L2WBSrcAt`, pointing
  column `(j, v)` at `q_{rank(j,v)}`.

| part | content | size |
|---|---|---|
| `frontierL2WBK_rowFree` | math: equal column keys give equal stored columns (good plans) | M |
| `frontierL2WBK_dir` | native: keys, dedup, ranks (needs `PlanGood`) | M/L |
| `frontierL2WBK_vec` | native: raw tables, channel roots, cyclic components, outer transform | XL |
| `frontierL2WBK_src` | native: the column-source table | S |
| `frontierL2WBF_bank_of` | glue | **proved** |

The clocks of dir/vec are stated against `l2wBankWork+Σ l2wPanelWork`. A `U`-dependent
residue for the source reads is pending (see the coordinator's note); only `vec` reads `source`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The key of column `v` of a job: the group words and the column triple. -/
def l2wbColKey {M k : ℕ} (J : L2WJob M k) (v : ℕ) : List ℤ :=
  l2wGroupWords J.grp ++
    [((J.cols.getD v (0,0,0)).1 : ℤ),((J.cols.getD v (0,0,0)).2.1 : ℤ),((J.cols.getD v (0,0,0)).2.2 : ℤ)]

/-- (rowFree, math M) For a good plan, the stored column depends only on its key. The group words
determine the group (`siteMask`, `l2wKeyCode` are injective). The component of
`(grp, row, col)` does not depend on the row of the group (same bands, blocks, run, slab,
shifts). -/
theorem frontierL2WBK_rowFree (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j j' : Fin D.length) (v v' : ℕ) (hv : v < D[j].cols.length) (hv' : v' < D[j'].cols.length)
    (hk : l2wbColKey D[j] v = l2wbColKey D[j'] v') :
    l2wInner x hp hW D[j].grp = l2wInner x hp hW D[j'].grp ∧
      ∀ c, l2wBEntry x hp hn source plan hW D[j] c v = l2wBEntry x hp hn source plan hW D[j'] c v' := by
  sorry

/-- The directory at `d₁ = [f₁, m, dk, rk]` inside `[e, f₁)`. -/
def L2WBDirAt {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ) (d₁ e f₁ : ℕ) : Prop :=
  ∃ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] ∧ oracleLightDenseSpan live d₁ 4 ∧
    e ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ e ≤ dk ∧ dk+15*m ≤ f₁ ∧ oracleLightDenseSpan live dk (15*m) ∧
    e ≤ rk ∧ rk+D.length ≤ f₁ ∧ oracleLightDenseSpan live rk D.length ∧
    (∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) ∧
    (∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') ∧
    ∀ j : Fin D.length, ∃ rp : ℕ, mem (rk+j.val) = rp ∧ e ≤ rp ∧ rp+D[j].cols.length ≤ f₁ ∧
      oracleLightDenseSpan live rp D[j].cols.length ∧
      ∀ v < D[j].cols.length, ∃ i < m, mem (rp+v) = (i : ℤ) ∧
        ∀ (jw : Fin D.length) (vw : ℕ), Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
          l2wbColKey D[j] v = l2wbColKey D[jw] vw

/-- The vectors at `d₂ = [f₂, vt]` inside `[e₂, f₂)` (for a good plan): per distinct key `i` with
witness `(jw, vw)`, `[q_i, l2wInner]` at `vt+2i` and the stored column at `q_i`. -/
def L2WBVecAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk m d₂ e₂ f₂ : ℕ) : Prop :=
  ∃ vt : ℕ, Seg mem d₂ [(f₂ : ℤ),(vt : ℤ)] ∧ oracleLightDenseSpan live d₂ 2 ∧ e₂ ≤ d₂ ∧ d₂+2 ≤ f₂ ∧
    e₂ ≤ vt ∧ vt+2*m ≤ f₂ ∧ oracleLightDenseSpan live vt (2*m) ∧
    ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
      ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ),
        Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
        ∃ q : ℕ, mem (vt+2*i) = q ∧ mem (vt+2*i+1) = l2wInner x hp hW D[jw].grp ∧ e₂ ≤ q ∧
          q+l2wInner x hp hW D[jw].grp ≤ f₂ ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[jw].grp) ∧
          ∀ c < l2wInner x hp hW D[jw].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[jw] c vw

/-- The directory procedure `[r, e] ↦ d₁`. The keys are deduplicated (`m` = number of distinct
column keys); their order is free (`vec` buckets them by cell itself). -/
structure L2WBDir (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay B r fr e : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan ps.pairC →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D lay B mem live r fr → fr ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ d₁ f₁ : ℕ, ret = (d₁ : ℤ) ∧ f₁ ≤ e+scratch (foldedScratchOracleTask.pars x) ∧
        live ⊆ live' ∧ (∀ z, (z < e ∨ f₁ ≤ z) → μ' z = mem z) ∧ L2WBDirAt D μ' live' d₁ e f₁ ∧
        3*D.length+(D.map fun J => J.cols.length).sum+1 ≤ scratch (foldedScratchOracleTask.pars x)

/-- The vector procedure `[r, lay, B, d₁] ↦ d₂` (B2 proper). -/
structure L2WBVec (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e d₁ f₁ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e → L2WBDirAt D mem live d₁ e f₁ →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → f₁+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ)]
      mem live (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ d₂ f₂ : ℕ, ret = (d₂ : ℤ) ∧ f₂ ≤ f₁+scratch (foldedScratchOracleTask.pars x) ∧
        live ⊆ live' ∧ (∀ z < f₁, μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVecAt x hp hn source plan D μ' live' dk m d₂ f₁ f₂

/-- The source procedure `[r, d₁, d₂] ↦ st`: column `(j,v)` gets the vector of its rank. -/
structure L2WBSrc where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ)
      (lay B r fr e d₁ f₁ d₂ f₂ m dk rk vt : ℕ),
    L2WPlanAt D lay B mem live r fr → fr ≤ e →
    Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] → Seg mem d₂ [(f₂ : ℤ),(vt : ℤ)] →
    oracleLightDenseSpan live d₁ 4 → oracleLightDenseSpan live d₂ 2 → e ≤ d₁ → d₁+4 ≤ f₁ →
    f₁ ≤ d₂ → d₂+2 ≤ f₂ → rk+D.length ≤ f₂ → vt+2*m ≤ f₂ →
    oracleLightDenseSpan live rk D.length → oracleLightDenseSpan live vt (2*m) →
    (∀ j : Fin D.length, ∃ rp : ℕ, mem (rk+j.val) = rp ∧ rp+D[j].cols.length ≤ f₂ ∧
      oracleLightDenseSpan live rp D[j].cols.length ∧ ∀ v < D[j].cols.length, ∃ i < m, mem (rp+v) = (i : ℤ)) →
    d+depth ≤ lim.depth → f₂+3*D.length+(D.map fun J => J.cols.length).sum+1 ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(d₁ : ℤ),(d₂ : ℤ)] mem live
      (C*((D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ st f : ℕ, ret = (st : ℤ) ∧ f₂ ≤ st ∧ st < f ∧
        f ≤ f₂+3*D.length+(D.map fun J => J.cols.length).sum+1 ∧ μ' st = (f : ℤ) ∧
        ((st : ℕ) : ℤ) ∈ live' ∧ live ⊆ live' ∧ (∀ z, (z < f₂ ∨ f ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' (st+1) (2*D.length) ∧ st+1+2*D.length ≤ f ∧
        ∀ j : Fin D.length, ∃ sp rp : ℕ, μ' (st+1+2*j.val) = sp ∧ mem (rk+j.val) = rp ∧
          f₂ ≤ sp ∧ sp+D[j].cols.length ≤ f ∧ oracleLightDenseSpan live' sp D[j].cols.length ∧
          (0 < D[j].cols.length → ∃ i0 : ℕ, mem rp = (i0 : ℤ) ∧ μ' (st+2+2*j.val) = mem (vt+2*i0+1)) ∧
          ∀ v < D[j].cols.length, ∃ i : ℕ, mem (rp+v) = (i : ℤ) ∧ μ' (sp+v) = mem (vt+2*i)

/-! ## The parts -/

theorem frontierL2WBK_dir (ps : PlanStage) : Nonempty (L2WBDir ps) := by
  sorry

theorem frontierL2WBK_vec (ps : PlanStage) : Nonempty (L2WBVec ps) := by
  sorry

theorem frontierL2WBK_src : Nonempty L2WBSrc := by
  sorry

/-- The bank body (frame `[r, lay, B, e]`). -/
def l2wbBankBody (pDir pVec pSrc : ℕ) : Stmt :=
  .call pDir [v 0, v 3] 4 ;; .call pVec [v 0, v 1, v 2, v 4] 5 ;; .call pSrc [v 0, v 4, v 5] 6 ;;
  .set 0 (v 6)

def l2wbBankLib {ps : PlanStage} (Dr : L2WBDir ps) (V : L2WBVec ps) (S : L2WBSrc) (base : ℕ) : Program :=
  [l2wbBankBody (base+1+Dr.entry) (base+1+(Dr.lib (base+1)).length+V.entry)
    (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length+S.entry)] ++
    Dr.lib (base+1) ++ V.lib (base+1+(Dr.lib (base+1)).length) ++
    S.lib (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)

theorem l2wbBankLib_installed {ps : PlanStage} (Dr : L2WBDir ps) (V : L2WBVec ps) (S : L2WBSrc)
    {P : Program} {base : ℕ} (h : Installed P base (l2wbBankLib Dr V S base)) :
    P[base+0]? = some (l2wbBankBody (base+1+Dr.entry) (base+1+(Dr.lib (base+1)).length+V.entry)
      (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length+S.entry)) ∧
    Installed P (base+1) (Dr.lib (base+1)) ∧
    Installed P (base+1+(Dr.lib (base+1)).length) (V.lib (base+1+(Dr.lib (base+1)).length)) ∧
    Installed P (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)
      (S.lib (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbBankLib])]; simp [l2wbBankLib],?_⟩
  set a := (Dr.lib (base+1)).length
  set b := (V.lib (base+1+a)).length
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := h (1+i) (by simp [l2wbBankLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbBankLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+i) (by simp [l2wbBankLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,l2wbBankLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 1+a+i-(0+1)-(Dr.lib (base+1)).length = i by simp only [a]; omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+b+i) (by simp [l2wbBankLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,l2wbBankLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

set_option maxHeartbeats 8000000 in
/-- (glue) The bank from its parts. -/
theorem frontierL2WBF_bank_of (ps : PlanStage) (hD : Nonempty (L2WBDir ps)) (hV : Nonempty (L2WBVec ps))
    (hS : Nonempty L2WBSrc) : Nonempty (L2WBBank ps) := by
  obtain ⟨Dr⟩ := hD
  obtain ⟨V⟩ := hV
  obtain ⟨S⟩ := hS
  obtain ⟨s1,k1,h1⟩ := Dr.scratch_poly
  obtain ⟨s2,k2,h2⟩ := V.scratch_poly
  obtain ⟨s3,k3,h3⟩ := Dr.word_poly
  obtain ⟨s4,k4,h4⟩ := V.word_poly
  refine ⟨{
    lib := l2wbBankLib Dr V S
    entry := 0
    C := Dr.C+V.C+S.C+20
    depth := fun pars => V.depth pars+(Dr.depth+S.depth+1)
    depth_poly := l2wb_depth_poly _ V.depth_poly
    scratch := fun pars => 2*Dr.scratch pars+V.scratch pars
    scratch_poly := ?_
    word := fun pars => Dr.word pars+V.word pars+S.word
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+1+1,k1+k2,fun pars => ?_⟩
    show 2*Dr.scratch pars+V.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2 by omega) (show k1 ≤ k1+k2 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2 by omega) (show k2 ≤ k1+k2 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2) (k1+k2) pars
    have e2 := h2Q_polyBound_succ (s1+s2+1) (k1+k2) pars
    have := h1 pars; have := h2 pars
    omega
  · refine ⟨s3+s4+S.word+1+1,k3+k4,fun pars => ?_⟩
    show Dr.word pars+V.word pars+S.word ≤ _
    have a1 := polyBound_mono (show s3 ≤ s3+s4+S.word by omega) (show k3 ≤ k3+k4 by omega) pars
    have a2 := polyBound_mono (show s4 ≤ s3+s4+S.word by omega) (show k4 ≤ k3+k4 by omega) pars
    have a3 := h2Q_polyBound_ge (s3+s4+S.word) (k3+k4) pars
    have e1 := h2Q_polyBound_succ (s3+s4+S.word) (k3+k4) pars
    have e2 := h2Q_polyBound_succ (s3+s4+S.word+1) (k3+k4) pars
    have := h3 pars; have := h4 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e D hLaid hLay hOut hPlan hfe hDep
    hSp hsw hWd
  obtain ⟨hb0,hID,hIV,hIS⟩ := l2wbBankLib_installed Dr V S hInst
  have hWall : ((Dr.word (foldedScratchOracleTask.pars x)+V.word (foldedScratchOracleTask.pars x)+
      S.word : ℕ) : ℤ) ≤ lim.word := hWd
  push_cast at hWall
  have n1 := Int.natCast_nonneg (Dr.word (foldedScratchOracleTask.pars x))
  have n2 := Int.natCast_nonneg (V.word (foldedScratchOracleTask.pars x))
  have n3 := Int.natCast_nonneg S.word
  have hWD : (Dr.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWV : (V.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWS : (S.word : ℤ) ≤ lim.word := by omega
  have hTX : (Dr.C+V.C+S.C+20)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      Dr.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      V.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      S.C*((D.map l2wPanelWork).sum+1)+
      (S.C*l2wBankWork x hp plan+Dr.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        S.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        20*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by ring
  have hSp' : e+(2*Dr.scratch (foldedScratchOracleTask.pars x)+V.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hDep' : d+(V.depth (foldedScratchOracleTask.pars x)+(Dr.depth+S.depth+1)) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hDir := Dr.spec (base+1) P hID lim (d+1) x hp hn source plan mem live gh.lay _ r fr e D
    hLaid.1.2.2.1 hOut hPlan hfe (by omega) (by omega) hsw hWD
  refine IMeets.of_body hb0 ?_
  unfold l2wbBankBody
  refine IEnds.callToThen (l := [(r : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(e : ℤ)]) hDir ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side []
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨d₁,f₁,rfl,hf₁,hL1,hF1,hDirAt,hSz⟩
  have hDirAt' := hDirAt
  obtain ⟨m,dk,rk,hSeg1,hSp1,hed1,hd1f1,hedk,hdkf,hSpdk,herk,hrkf,hSprk,hWit,-,hRank⟩ := hDirAt'
  have hlow1 : ∀ z < e, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hlow1 z (by omega)) hL1
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hlow1 z (by omega)) hL1
  have hVec := V.spec (base+1+(Dr.lib (base+1)).length) P hIV lim (d+1) x hp hn source plan gh μ₁
    live₁ r fr e d₁ f₁ D hLaid1 hLay hOut hPlan1 hfe hDirAt (by omega) (by omega) hsw hWV
  refine IEnds.callToThen hVec ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨d₂,f₂,rfl,hf₂,hL2,hF2,hVecAt⟩
  have hVA := hVecAt m dk rk hSeg1
  obtain ⟨vt,hSeg2,hSp2,hf1d2,hd2f2,hf1vt,hvtf2,hSpvt,hVals⟩ := hVA
  have hk1 : ∀ z < f₁, μ₂ z = μ₁ z := fun z hz => hF2 z hz
  have hPlan2 := l2wPlanAt_transport hPlan1 (fun z hz => hk1 z (by omega)) hL2
  have hSeg1' : Seg μ₂ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] := fun i hi => by
    simp at hi; rw [hk1 _ (by omega)]; exact hSeg1 i (by simpa using hi)
  have hRank2 : ∀ j : Fin D.length, ∃ rp : ℕ, μ₂ (rk+j.val) = rp ∧ rp+D[j].cols.length ≤ f₂ ∧
      oracleLightDenseSpan live₂ rp D[j].cols.length ∧ ∀ v < D[j].cols.length, ∃ i < m, μ₂ (rp+v) = (i : ℤ) := by
    intro j
    obtain ⟨rp,a1,a2,a3,a4,a5⟩ := hRank j
    have := j.isLt
    refine ⟨rp,by rw [hk1 _ (by omega)]; exact a1,by omega,fun i b1 b2 => hL2 (a4 i b1 b2),fun v hv => ?_⟩
    obtain ⟨i,hi,c1,-⟩ := a5 v hv
    exact ⟨i,hi,by rw [hk1 _ (by omega)]; exact c1⟩
  have hSrc := S.spec (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)
    P hIS lim (d+1) D μ₂ live₂ gh.lay _ r fr e d₁ f₁ d₂ f₂ m dk rk vt hPlan2 hfe hSeg1' hSeg2
    (fun i a b => hL2 (hSp1 i a b)) hSp2 hed1 hd1f1 hf1d2 hd2f2 (by omega) hvtf2
    (fun i a b => hL2 (hSprk i a b)) hSpvt hRank2
    (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hSrc ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₃ live₃ ⟨st,f,rfl,hf2st,hstf,hff,hmst,hlst,hL3,hF3,hSpst,hstf',hTab⟩
  refine IEnds.setTo (st : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hk2 : ∀ z < f₂, μ₃ z = μ₂ z := fun z hz => hF3 z (Or.inl hz)
  refine ⟨st,f,by simp [frame,setLocal],by omega,hstf,by beta_reduce; omega,hmst,hlst,
    hL1.trans (hL2.trans hL3),fun z hz => ?_,?_⟩
  · dsimp only
    rw [hF3 z (Or.inl (by omega)),hF2 z (by omega),hF1 z (Or.inl hz)]
  -- the column sources
  intro inst hW hG
  have hG3 := hG.2.2.1
  refine ⟨hSpst,by omega,hstf',fun j => ?_⟩
  obtain ⟨sp,rp,a1,a2,a3,a4,a5,a6,a7⟩ := hTab j
  obtain ⟨rp',b1,b2,b3,b4,b5⟩ := hRank j
  have hj := j.isLt
  have hrp : rp' = rp := by
    have : μ₂ (rk+j.val) = μ₁ (rk+j.val) := hk1 _ (by omega)
    rw [this,b1] at a2; exact_mod_cast a2
  subst rp'
  -- a column's vector
  have hcol : ∀ v < D[j].cols.length, ∃ (i : ℕ) (jw : Fin D.length) (vw : ℕ), i < m ∧
      μ₂ (rp+v) = (i : ℤ) ∧ vw < D[jw].cols.length ∧
      Seg μ₂ (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) ∧
      l2wbColKey D[j] v = l2wbColKey D[jw] vw := by
    intro v hv
    obtain ⟨i,hi,c1,c2⟩ := b5 v hv
    obtain ⟨jw,vw,hvw,hSegw⟩ := hWit i hi
    refine ⟨i,jw,vw,hi,by rw [hk1 _ (by omega)]; exact c1,hvw,fun t ht => ?_,c2 jw vw hSegw⟩
    have : t < 15 := by simpa [l2wbColKey,l2wGroupWords] using ht
    rw [hk1 _ (by omega)]; exact hSegw t ht
  have hc0 : 0 < D[j].cols.length := (hG3 j).2.2.2.1
  obtain ⟨i0,jw0,vw0,hi0,c0,hvw0,hSeg0,hkey0⟩ := hcol 0 hc0
  obtain ⟨q0,-,hinner0,-⟩ := hVals inst hW hG i0 hi0 jw0 vw0 hSeg0
  obtain ⟨i0',e0,e1⟩ := a6 hc0
  have hi0' : i0' = i0 := by
    rw [Nat.add_zero] at c0
    rw [c0] at e0; exact_mod_cast e0.symm
  subst i0'
  have hrf0 := frontierL2WBK_rowFree x hp hn source plan hW D hG j jw0 0 vw0 hc0 hvw0 hkey0
  refine ⟨sp,a1,?_,by omega,a4,a5,fun v => ?_⟩
  · change μ₃ (st+2+2*j.val) = _
    rw [e1,hinner0,hrf0.1]
  obtain ⟨i,jw,vw,hi,c1,hvw,hSegw,hkey⟩ := hcol v.val v.isLt
  obtain ⟨q,d1,d2,d3,d4,d5,d6⟩ := hVals inst hW hG i hi jw vw hSegw
  obtain ⟨i',g1,g2⟩ := a7 v.val v.isLt
  have hii : i' = i := by
    rw [c1] at g1; exact_mod_cast g1.symm
  subst i'
  have hrf := frontierL2WBK_rowFree x hp hn source plan hW D hG j jw v.val vw v.isLt hvw hkey
  refine ⟨q,by change μ₃ (sp+v.val) = _; rw [g2,d1],by omega,by rw [hrf0.1, ← hrf0.1, hrf.1]; omega,
    fun t b1' b2' => hL3 (by rw [hrf.1] at b2'; exact d5 t b1' b2'),fun c hc => ?_⟩
  rw [hrf.1] at hc
  change μ₃ (q+c) = _
  rw [hk2 _ (by omega),d6 c hc,hrf.2 c]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the vector procedure `L2WBVec`

`frontierL2WBK_vec_of` proves `type_of% @frontierL2WBK_vec` from four procedures.

* **prelude** `[lay, e] ↦ pg` (native M). Recomputes `Γ.1`, `Γ.2` and the sorted good masks once per
  bank; the record at `pg` is `[f, g1, g2, sc]` (`L2WBVPreAt`). Time
  `C·(l2wbvPreWork+n²(log₂ n+1)²+1)`: the catalog part fits by `frontierL2WBV_preFits`, the setup
  pass by the `n²(log₂ n+1)²` term of `l2wEnvB`.

* **res** `[lay, e] ↦ rt` (native S/M). Reduces the `2n²` entries of `BC` and `AC` modulo `p`
  once, with `emod`, into a residue table `rt+1 …`. The free end is `mem rt`. Every later read of
  `source` goes through this table. Time `C·(h2EnvU+1)`. `stop = mem (lay+10)` gives the pass
  context `[n, U, ab, bc, ac, s, p, …]`.
* **sort** `[r, lay, d₁, e] ↦ so` (native M). Buckets the `m` distinct keys of the directory by
  their *cell* `l2wbvCellAt`: bands, block masks, slab, run, shift pair `copy rank % shifts`,
  side. The record at `so` is `[f, ns, ord, sb]`. `ord` lists the keys in bucket order, and `sb`
  holds the `ns+1` bucket boundaries. Keys of one bucket share the cell, and different buckets
  have different cells (`L2WBVSortAt`). Time `C·(l2wBankWork+Σ l2wPanelWork+1)`.
* **cells** `[r, lay, B, d₁, rt, so, pg] ↦ d₂` (native XL). For each bucket it builds the raw table
  from the residues, then the channel roots, then the outer transform. It writes `[q_i, inner]`
  at `vt+2i` and the stored column at `q_i` for every key `i` of the bucket. The record at `d₂`
  is `[f₂, vt]` (`L2WBVecAt`). Time `C·(l2wBankWork+Σ l2wPanelWork+1)`.

Body (frame `[r, lay, B, d₁]`):
```
v4 := call prelude [lay, M(d₁)] ; v5 := call res [lay, M(v4)] ; v6 := call sort [r, lay, d₁, M(v5)] ;
v7 := call cells [r, lay, B, d₁, v5, v6, v4] ; return v7
```

| part | content | size |
|---|---|---|
| `frontierL2WBV_prelude` | native: `Γ.1`, `Γ.2`, sorted good masks | M |
| `frontierL2WBV_preFits` | math: prelude work ≤ `C·(bank work + h2EnvU + 1)` | S |
| `frontierL2WBV_res` | native: the residue table (`emod` per entry) | S/M |
| `frontierL2WBV_sort` | native: bucket the keys by cell | M |
| `frontierL2WBV_cells` | native: raw tables, roots, outer transforms, columns | XL |
| `frontierL2WBK_vec_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Memory formats -/

/-- The cell words of key `i` in the directory `dk`: bands, block masks, slab, run, shift pair
(`copy rank % sh`, with `sh = shiftsL·shiftsR`), side. -/
def l2wbvCellAt (sh : ℕ) (mem : ℕ → ℤ) (dk i : ℕ) : List ℤ :=
  [mem (dk+15*i),mem (dk+15*i+1),mem (dk+15*i+2),mem (dk+15*i+3),mem (dk+15*i+10),
    mem (dk+15*i+4),mem (dk+15*i+11)%(sh : ℤ),mem (dk+15*i+5)]

/-- The residue table at `rt` inside `[e, f)`: `mem rt = f`, then the residues of `BC` and of
`AC` modulo `p`, row-major. -/
def L2WBVResAt (x : OracleInst) (source mem : ℕ → ℤ) (live : Set ℤ) (rt e f : ℕ) : Prop :=
  e ≤ rt ∧ rt+1+2*(x.n*x.n) ≤ f ∧ mem rt = (f : ℤ) ∧ oracleLightDenseSpan live rt (1+2*(x.n*x.n)) ∧
  ∀ a < x.n, ∀ b < x.n, mem (rt+1+(a*x.n+b)) = source (x.bc+a*x.n+b)%(x.p : ℤ) ∧
    mem (rt+1+x.n*x.n+(a*x.n+b)) = source (x.ac+a*x.n+b)%(x.p : ℤ)

/-- The buckets at `so = [f, ns, ord, sb]` inside `[e, f)`, with explicit witnesses. `ord t = π t`
lists the keys (a permutation of `[0, m)`); bucket `s` is `[bd s, bd (s+1))`. -/
def L2WBVBuckets (sh : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dk m so e f ns ord sb : ℕ) (π bd : ℕ → ℕ) :
    Prop :=
  Seg mem so [(f : ℤ),(ns : ℤ),(ord : ℤ),(sb : ℤ)] ∧ oracleLightDenseSpan live so 4 ∧
    e ≤ so ∧ so+4 ≤ f ∧ e ≤ ord ∧ ord+m ≤ f ∧ oracleLightDenseSpan live ord m ∧
    e ≤ sb ∧ sb+ns+1 ≤ f ∧ oracleLightDenseSpan live sb (ns+1) ∧
    (∀ t < m, mem (ord+t) = (π t : ℤ) ∧ π t < m) ∧
    (∀ t < m, ∀ t' < m, π t = π t' → t = t') ∧
    (∀ s ≤ ns, mem (sb+s) = (bd s : ℤ)) ∧ bd 0 = 0 ∧ bd ns = m ∧ (∀ s < ns, bd s < bd (s+1)) ∧
    (∀ s < ns, ∀ t, bd s ≤ t → t < bd (s+1) →
      l2wbvCellAt sh mem dk (π t) = l2wbvCellAt sh mem dk (π (bd s))) ∧
    (∀ s < ns, ∀ s' < ns,
      l2wbvCellAt sh mem dk (π (bd s)) = l2wbvCellAt sh mem dk (π (bd s')) → s = s')

/-- The buckets at `so` inside `[e, f)`. -/
def L2WBVSortAt (sh : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dk m so e f : ℕ) : Prop :=
  ∃ (ns ord sb : ℕ) (π bd : ℕ → ℕ), L2WBVBuckets sh mem live dk m so e f ns ord sb π bd

/-- The inner locator matrix `Γ.1` (row-major, `M × (M+k)`) at `g1`, below `top`. -/
def L2WGamma1At (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ) (g1 top : ℕ) : Prop :=
  (∀ (i : Fin (mid x hp)) (q : Fin (pcW x hp)),
    mem (g1+i.val*pcW x hp+q.val) = (((pcΓ x hp).1 i q).val : ℤ)) ∧
  g1+mid x hp*pcW x hp ≤ top ∧ oracleLightDenseSpan live g1 (mid x hp*pcW x hp)

/-- The bank prelude at `pg = [f, g1, g2, sc]` inside `[·, f)`: the locator matrices `Γ.1`,
`Γ.2` and the sorted good masks. -/
def L2WBVPreAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ)
    (pg f : ℕ) : Prop :=
  ∃ g1 g2 sc : ℕ, Seg mem pg [(f : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ)] ∧ oracleLightDenseSpan live pg 4 ∧
    pg+4 ≤ f ∧ L2WGamma1At x hp mem live g1 f ∧ L2WGammaAt x hp mem live g2 f ∧
    L2WSortedAt x hp mem live sc f

theorem l2wbvPreAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {pg f : ℕ} (h : L2WBVPreAt x hp mem live pg f)
    (hSame : ∀ z < f, mem' z = mem z) (hLive : live ⊆ live') : L2WBVPreAt x hp mem' live' pg f := by
  obtain ⟨g1,g2,sc,h1,h2,h3,⟨a1,a2,a3⟩,⟨b1,b2,b3⟩,⟨c1,c2,c3,c4⟩⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i a b => hLive (h i a b)
  refine ⟨g1,g2,sc,fun t ht => ?_,sp h2,h3,⟨fun i q => ?_,a2,sp a3⟩,⟨fun i q => ?_,b2,sp b3⟩,
    ⟨c1,fun j hj => ?_,c3,sp c4⟩⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact h1 t ht
  · have : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
      have := i.isLt; have := q.isLt; nlinarith
    rw [hSame _ (by omega)]; exact a1 i q
  · have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
      have := i.isLt; have := q.isLt; nlinarith
    rw [hSame _ (by omega)]; exact b1 i q
  · rw [hSame _ (by omega)]; exact c2 j hj

theorem l2wbvResAt_mono {x : OracleInst} {source mem : ℕ → ℤ} {live : Set ℤ} {rt e e' f : ℕ}
    (h : L2WBVResAt x source mem live rt e f) (he : e' ≤ e) : L2WBVResAt x source mem live rt e' f := by
  obtain ⟨h1,h2⟩ := h
  exact ⟨by omega,h2⟩

/-- The work of the bank prelude: `(W+1)^6·2^k·C(W,M)`. -/
def l2wbvPreWork (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  (pcW x hp+1)^6*2^(outer x hp)*(pcW x hp).choose (mid x hp)

/-! ## The procedures -/

/-- The bank prelude `[lay, e] ↦ pg`: `Γ.1`, `Γ.2` and the sorted good masks, recomputed once
per bank. -/
structure L2WBVPre (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (e : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(e : ℤ)] mem live (C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1))
      fun ret μ' live' => ∃ pg f : ℕ, ret = (pg : ℤ) ∧ e ≤ pg ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z < e, μ' z = mem z) ∧ L2WBVPreAt x hp μ' live' pg f

/-- The residue procedure `[lay, e] ↦ rt`. -/
structure L2WBVRes (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (e : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(e : ℤ)] mem live
      (C*(h2EnvU (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ rt f : ℕ, ret = (rt : ℤ) ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧ L2WBVResAt x source μ' live' rt e f

/-- The bucket procedure `[r, lay, d₁, e] ↦ so`. -/
structure L2WBVSort (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ e : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ → f₁ ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),(d₁ : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ so f : ℕ, ret = (so : ℤ) ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) μ' live' dk m so e f

/-- The cell procedure `[r, lay, B, d₁, rt, so] ↦ d₂`. Its scratch starts at `e = mem so`. -/
structure L2WBVCells (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ →
    L2WBVPreAt x hp mem live pg fp → f₁ ≤ pg → fp ≤ rt →
    L2WBVResAt x source mem live rt f₁ e₁ →
    (∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
      L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e) →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (rt : ℤ),(so : ℤ),(pg : ℤ)]
      mem live (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ d₂ f₂ : ℕ, ret = (d₂ : ℤ) ∧ e ≤ f₂ ∧
        f₂ ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f₂ ≤ z) → μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVecAt x hp hn source plan D μ' live' dk m d₂ e f₂

/-! ## The parts -/

/-- (prelude, native M) `Γ.1`, `Γ.2` and the sorted good masks (reusing the `ISetup` procedures
and the `FrontierP_Cover_Loc*` locator pass). -/
theorem frontierL2WBV_prelude (ps : PlanStage) : Nonempty (L2WBVPre ps) := by
  sorry

/-- (preFits, math) The prelude work fits the bank clock up to a constant. Proof: the bank work
is at least the root line `12^W·(2W+1)`, since `good ≥ 1` (`l2bk_good_pos`), bands, runs and
slabs are `≥ 1` (`n ≥ 1`), and shifts are `≥ 1` (by `PlanGood`, since the catalog is nonempty).
Then `12^W ≥ 2^W·6^W ≥ 2^k·C(W,M)·(W+1)^6` for `W ≥ 30`, and small `W` go into `C`. -/
theorem frontierL2WBV_preFits (ps : PlanStage) : ∃ C : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    0 < x.n → ∀ (plan : Plan x hp), PlanGood x hp plan ps.pairC →
    l2wbvPreWork x hp ≤ C*(l2wBankWork x hp plan+h2EnvU (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (res, native S/M) The residue table. -/
theorem frontierL2WBV_res (ps : PlanStage) : Nonempty (L2WBVRes ps) := by
  sorry

/-- (sort, native M) The buckets by cell. -/
theorem frontierL2WBV_sort (ps : PlanStage) : Nonempty (L2WBVSort ps) := by
  sorry

/-- (cells, native XL) Raw tables, channel roots, outer transforms, columns. -/
theorem frontierL2WBV_cells (ps : PlanStage) : Nonempty (L2WBVCells ps) := by
  sorry

/-! ## Transport lemmas -/

theorem l2wbDirAt_transport {M k : ℕ} {D : List (L2WJob M k)} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {d₁ e f₁ : ℕ} (h : L2WBDirAt D mem live d₁ e f₁) (hSame : ∀ z < f₁, mem' z = mem z)
    (hLive : live ⊆ live') : L2WBDirAt D mem' live' d₁ e f₁ := by
  obtain ⟨m,dk,rk,hSeg,hSp,h1,h2,h3,h4,hSpk,h5,h6,hSpr,hWit,hUniq,hRank⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i h1 h2 => hLive (h i h1 h2)
  have hkey : ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ),
      (Seg mem' (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) ↔
        Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) := by
    intro i hi jw vw
    have hl : (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]).length = 15 := by
      simp [l2wbColKey,l2wGroupWords]
    constructor
    · intro hs t ht
      rw [← hSame _ (by rw [hl] at ht; nlinarith)]; exact hs t ht
    · intro hs t ht
      rw [hSame _ (by rw [hl] at ht; nlinarith)]; exact hs t ht
  refine ⟨m,dk,rk,fun t ht => ?_,sp hSp,h1,h2,h3,h4,sp hSpk,h5,h6,sp hSpr,fun i hi => ?_,
    fun i hi i' hi' jw jw' vw vw' a b c => hUniq i hi i' hi' jw jw' vw vw'
      ((hkey i hi jw vw).1 a) ((hkey i' hi' jw' vw').1 b) c,fun j => ?_⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact hSeg t ht
  · obtain ⟨jw,vw,hv,hs⟩ := hWit i hi
    exact ⟨jw,vw,hv,(hkey i hi jw vw).2 hs⟩
  · obtain ⟨rp,a1,a2,a3,a4,a5⟩ := hRank j
    have hj := j.isLt
    refine ⟨rp,by rw [hSame _ (by omega)]; exact a1,a2,a3,sp a4,fun v hv => ?_⟩
    obtain ⟨i,hi,b1,b2⟩ := a5 v hv
    exact ⟨i,hi,by rw [hSame _ (by omega)]; exact b1,fun jw vw hs => b2 jw vw ((hkey i hi jw vw).1 hs)⟩

theorem l2wbvResAt_transport {x : OracleInst} {source mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rt e f : ℕ} (h : L2WBVResAt x source mem live rt e f) (hSame : ∀ z < f, mem' z = mem z)
    (hLive : live ⊆ live') : L2WBVResAt x source mem' live' rt e f := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1,h2,by rw [hSame _ (by omega)]; exact h3,fun i a b => hLive (h4 i a b),fun a ha b hb => ?_⟩
  have hab : a*x.n+b < x.n*x.n := by nlinarith
  obtain ⟨c1,c2⟩ := h5 a ha b hb
  exact ⟨by rw [hSame _ (by omega)]; exact c1,by rw [hSame _ (by omega)]; exact c2⟩

theorem l2wbVecAt_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))} {mem : ℕ → ℤ} {live : Set ℤ}
    {dk m d₂ e e' f₂ : ℕ} (h : L2WBVecAt x hp hn source plan D mem live dk m d₂ e f₂) (he : e' ≤ e) :
    L2WBVecAt x hp hn source plan D mem live dk m d₂ e' f₂ := by
  obtain ⟨vt,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨vt,h1,h2,by omega,h4,by omega,h6,h7,fun inst hW hG i hi jw vw hs => ?_⟩
  obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := h8 inst hW hG i hi jw vw hs
  exact ⟨q,a1,a2,by omega,a4,a5,a6⟩

/-! ## Glue -/

/-- The vector body (frame `[r, lay, B, d₁]`). -/
def l2wbvBody (pPre pRes pSort pCells : ℕ) : Stmt :=
  .call pPre [v 1, M (v 3)] 4 ;; .call pRes [v 1, M (v 4)] 5 ;; .call pSort [v 0, v 1, v 3, M (v 5)] 6 ;;
  .call pCells [v 0, v 1, v 2, v 3, v 5, v 6, v 4] 7 ;; .set 0 (v 7)

def l2wbvLib {ps : PlanStage} (Q : L2WBVPre ps) (R : L2WBVRes ps) (S : L2WBVSort ps) (Cl : L2WBVCells ps)
    (base : ℕ) : Program :=
  let a := (Q.lib (base+1)).length
  let b := (R.lib (base+1+a)).length
  let c := (S.lib (base+1+a+b)).length
  [l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry) (base+1+a+b+c+Cl.entry)] ++
    Q.lib (base+1) ++ R.lib (base+1+a) ++ S.lib (base+1+a+b) ++ Cl.lib (base+1+a+b+c)

theorem l2wbvLib_installed {ps : PlanStage} (Q : L2WBVPre ps) (R : L2WBVRes ps) (S : L2WBVSort ps)
    (Cl : L2WBVCells ps) {P : Program} {base : ℕ} (h : Installed P base (l2wbvLib Q R S Cl base)) :
    let a := (Q.lib (base+1)).length
    let b := (R.lib (base+1+a)).length
    let c := (S.lib (base+1+a+b)).length
    P[base+0]? = some (l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry)
      (base+1+a+b+c+Cl.entry)) ∧
    Installed P (base+1) (Q.lib (base+1)) ∧ Installed P (base+1+a) (R.lib (base+1+a)) ∧
    Installed P (base+1+a+b) (S.lib (base+1+a+b)) ∧ Installed P (base+1+a+b+c) (Cl.lib (base+1+a+b+c)) := by
  intro a b c
  have hL : l2wbvLib Q R S Cl base = [l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry)
      (base+1+a+b+c+Cl.entry)] ++ (Q.lib (base+1) ++ (R.lib (base+1+a) ++ (S.lib (base+1+a+b) ++
        Cl.lib (base+1+a+b+c)))) := by simp [l2wbvLib,a,b,c]
  rw [hL] at h
  have hQ : (Q.lib (base+1)).length = a := rfl
  have hR : (R.lib (base+1+a)).length = b := rfl
  have hS : (S.lib (base+1+a+b)).length = c := rfl
  refine ⟨by rw [h 0 (by simp)]; simp,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have := h (1+i) (by simp; omega)
    rw [show base+(1+i) = base+1+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_left (by simp; omega)]
    simp
  · have := h (1+a+i) (by simp; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp [hQ]
    try (congr 1; omega)
  · have := h (1+a+b+i) (by simp; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
    simp [hQ,hR]
    congr 1; omega
  · have := h (1+a+b+c+i) (by simp; omega)
    rw [show base+(1+a+b+c+i) = base+1+a+b+c+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by simp; omega)]
    simp [hQ,hR,hS]
    congr 1; omega

theorem l2wbv_word_split (a b c e : ℕ) (lw : ℤ) (h : ((a+b+c+e : ℕ) : ℤ) ≤ lw) :
    (a : ℤ) ≤ lw ∧ (b : ℤ) ≤ lw ∧ (c : ℤ) ≤ lw ∧ (e : ℤ) ≤ lw := by
  push_cast at h; omega

set_option maxHeartbeats 16000000 in
theorem frontierL2WBK_vec_of (ps : PlanStage) (hQ : Nonempty (L2WBVPre ps)) (hR : Nonempty (L2WBVRes ps))
    (hS : Nonempty (L2WBVSort ps)) (hC : Nonempty (L2WBVCells ps)) : Nonempty (L2WBVec ps) := by
  obtain ⟨Q⟩ := hQ
  obtain ⟨R⟩ := hR
  obtain ⟨S⟩ := hS
  obtain ⟨Cl⟩ := hC
  obtain ⟨Cp,hCp⟩ := frontierL2WBV_preFits ps
  obtain ⟨s0,k0,h0⟩ := Q.scratch_poly
  obtain ⟨s1,k1,h1⟩ := R.scratch_poly
  obtain ⟨s2,k2,h2⟩ := S.scratch_poly
  obtain ⟨s3,k3,h3⟩ := Cl.scratch_poly
  obtain ⟨w0,l0,g0⟩ := Q.word_poly
  obtain ⟨w1,l1,g1⟩ := R.word_poly
  obtain ⟨w2,l2,g2⟩ := S.word_poly
  obtain ⟨w3,l3,g3⟩ := Cl.word_poly
  refine ⟨{
    lib := l2wbvLib Q R S Cl
    entry := 0
    C := Q.C*(Cp+1)+R.C+S.C+Cl.C+60
    depth := fun pars => Q.depth pars+R.depth+S.depth+Cl.depth+1
    depth_poly := ?_
    scratch := fun pars => Q.scratch pars+R.scratch pars+S.scratch pars+Cl.scratch pars
    scratch_poly := ?_
    word := fun pars => Q.word pars+R.word pars+S.word pars+Cl.word pars
    word_poly := ?_
    spec := ?_ }⟩
  · obtain ⟨sd,kd,hdp⟩ := Q.depth_poly
    refine ⟨sd+R.depth+S.depth+Cl.depth+1+1,kd,fun pars => ?_⟩
    show Q.depth pars+R.depth+S.depth+Cl.depth+1 ≤ _
    have a0 := polyBound_mono (show sd ≤ sd+R.depth+S.depth+Cl.depth by omega) (le_refl kd) pars
    have a1 := h2Q_polyBound_ge (sd+R.depth+S.depth+Cl.depth) kd pars
    have e1 := h2Q_polyBound_succ (sd+R.depth+S.depth+Cl.depth) kd pars
    have e2 := h2Q_polyBound_succ (sd+R.depth+S.depth+Cl.depth+1) kd pars
    have := hdp pars
    omega
  · refine ⟨s0+s1+s2+s3+1+1,k0+k1+k2+k3,fun pars => ?_⟩
    show Q.scratch pars+R.scratch pars+S.scratch pars+Cl.scratch pars ≤ _
    have a0 := polyBound_mono (show s0 ≤ s0+s1+s2+s3 by omega) (show k0 ≤ k0+k1+k2+k3 by omega) pars
    have a1 := polyBound_mono (show s1 ≤ s0+s1+s2+s3 by omega) (show k1 ≤ k0+k1+k2+k3 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s0+s1+s2+s3 by omega) (show k2 ≤ k0+k1+k2+k3 by omega) pars
    have a3 := polyBound_mono (show s3 ≤ s0+s1+s2+s3 by omega) (show k3 ≤ k0+k1+k2+k3 by omega) pars
    have e1 := h2Q_polyBound_succ (s0+s1+s2+s3) (k0+k1+k2+k3) pars
    have e2 := h2Q_polyBound_succ (s0+s1+s2+s3+1) (k0+k1+k2+k3) pars
    have := h0 pars; have := h1 pars; have := h2 pars; have := h3 pars
    omega
  · refine ⟨w0+w1+w2+w3+1+1,l0+l1+l2+l3,fun pars => ?_⟩
    show Q.word pars+R.word pars+S.word pars+Cl.word pars ≤ _
    have a0 := polyBound_mono (show w0 ≤ w0+w1+w2+w3 by omega) (show l0 ≤ l0+l1+l2+l3 by omega) pars
    have a1 := polyBound_mono (show w1 ≤ w0+w1+w2+w3 by omega) (show l1 ≤ l0+l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w0+w1+w2+w3 by omega) (show l2 ≤ l0+l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w0+w1+w2+w3 by omega) (show l3 ≤ l0+l1+l2+l3 by omega) pars
    have e1 := h2Q_polyBound_succ (w0+w1+w2+w3) (l0+l1+l2+l3) pars
    have e2 := h2Q_polyBound_succ (w0+w1+w2+w3+1) (l0+l1+l2+l3) pars
    have := g0 pars; have := g1 pars; have := g2 pars; have := g3 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e d₁ f₁ D hLaid hLay hOut hPlan hfe
    hDirAt hDep hSp hsw hWd
  obtain ⟨hb0,hIQ,hIR,hIS,hIC⟩ := l2wbvLib_installed Q R S Cl hInst
  obtain ⟨hWQ,hWR,hWS,hWC⟩ := l2wbv_word_split _ _ _ _ _ hWd
  have hSp' : f₁+(Q.scratch (foldedScratchOracleTask.pars x)+R.scratch (foldedScratchOracleTask.pars x)+
      S.scratch (foldedScratchOracleTask.pars x)+Cl.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  have hDep' : d+(Q.depth (foldedScratchOracleTask.pars x)+R.depth+S.depth+Cl.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hFits := hCp x hp hn plan hLaid.1.2.2.1
  have hTX : (Q.C*(Cp+1)+R.C+S.C+Cl.C+60)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      Q.C*(Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      R.C*(l2wEnvB (foldedScratchOracleTask.pars x)+1)+S.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      Cl.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      (Q.C*(Cp+1)*(D.map l2wPanelWork).sum+R.C*l2wBankWork x hp plan+R.C*(D.map l2wPanelWork).sum+
        S.C*l2wEnvB (foldedScratchOracleTask.pars x)+Cl.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        60*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by
    ring
  have hEU : h2EnvU (foldedScratchOracleTask.pars x) ≤ l2wEnvB (foldedScratchOracleTask.pars x) := by
    unfold l2wEnvB; omega
  have hEC : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2wEnvB (foldedScratchOracleTask.pars x) := by
    unfold l2wEnvB; exact Nat.le_add_left _ _
  have hRT : R.C*(h2EnvU (foldedScratchOracleTask.pars x)+1) ≤
      R.C*(l2wEnvB (foldedScratchOracleTask.pars x)+1) := Nat.mul_le_mul_left _ (by omega)
  have hQT : Q.C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1) ≤
      Q.C*(Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) =
        Cp*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
        (l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) := by ring
    have : Cp*(l2wBankWork x hp plan+h2EnvU (foldedScratchOracleTask.pars x)+1) ≤
        Cp*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hDirAt' := hDirAt
  obtain ⟨m,dk,rk,hSeg1,hSp1,hed1,hd1f1,-⟩ := hDirAt'
  have hm0 : mem d₁ = (f₁ : ℤ) := by simpa using hSeg1 0 (by simp)
  have hl0 : ((d₁ : ℕ) : ℤ) ∈ live := by simpa using hSp1 0 (by norm_num) (by norm_num)
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hlayr : gh.lay+11 ≤ f₁ := by omega
  -- prelude
  have hPre := Q.spec (base+1) P hIQ lim (d+1) x hp source plan gh mem live f₁
    hLaid hlayr (by omega) (by omega) hsw hWQ
  refine IMeets.of_body hb0 ?_
  unfold l2wbvBody
  refine IEnds.callToThen (l := [(r : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ)]) hPre ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [hm0]
  · simp [Expr.val,frame,hm0]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,hl0]
  rintro ret₀ μ₀ live₀ ⟨pg,fp,rfl,hf1pg,hf1fp,hfp,hL0,hF0,hPreAt⟩
  have hk0 : ∀ z < f₁, μ₀ z = mem z := fun z hz => hF0 z hz
  have hDir0 := l2wbDirAt_transport hDirAt hk0 hL0
  have hPlan0 := l2wPlanAt_transport hPlan (fun z hz => hk0 z (by omega)) hL0
  have hLaid0 := frontierL2Bd_laidTransport hLaid (fun z hz => hk0 z (by omega)) hL0
  have hPreAt' := hPreAt
  obtain ⟨pg1,pg2,pg3,hpgs,hpgsp,hpgf,-⟩ := hPreAt'
  have hmpg : μ₀ pg = (fp : ℤ) := by simpa using hpgs 0 (by simp)
  have hlpg : ((pg : ℕ) : ℤ) ∈ live₀ := by simpa using hpgsp 0 (by norm_num) (by norm_num)
  -- res
  have hRes := R.spec (base+1+(Q.lib (base+1)).length) P hIR lim (d+1) x hp source plan gh μ₀ live₀ fp
    hLaid0 (by omega) (by omega) (by omega) hsw hWR
  refine IEnds.callToThen hRes ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [setLocal,hmpg]
  · simp [Expr.val,frame,setLocal,hmpg]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlpg]
  rintro ret₁ μ₁ live₁ ⟨rt,e₁,rfl,hfpe1,he1,hL1,hF1,hResAt⟩
  have hk1 : ∀ z < fp, μ₁ z = μ₀ z := fun z hz => hF1 z (Or.inl hz)
  have hk10 : ∀ z < f₁, μ₁ z = mem z := fun z hz => by rw [hk1 z (by omega)]; exact hk0 z hz
  have hDir1 := l2wbDirAt_transport hDirAt hk10 (hL0.trans hL1)
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hk10 z (by omega)) (hL0.trans hL1)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hk10 z (by omega)) (hL0.trans hL1)
  have hPre1 := l2wbvPreAt_transport hPreAt hk1 hL1
  have hResAt' := hResAt
  obtain ⟨hrt1,hrte1,hmrt,hSprt,-⟩ := hResAt'
  have hlrt : ((rt : ℕ) : ℤ) ∈ live₁ := by simpa using hSprt 0 (by norm_num) (by positivity)
  -- sort
  have hSort := S.spec (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length)
    P hIS lim (d+1) x hp hn source plan gh μ₁ live₁
    r fr e d₁ f₁ e₁ D hLaid1 hLay hOut hPlan1 hfe hDir1 (by omega) (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hSort ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal,hmrt]
  · simp [Expr.val,frame,setLocal,hmrt]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlrt]
  rintro ret₂ μ₂ live₂ ⟨so,e₂,rfl,he1e2,he2,hL2,hF2,hSortAt⟩
  have hk2 : ∀ z < e₁, μ₂ z = μ₁ z := fun z hz => hF2 z (Or.inl hz)
  have hk21 : ∀ z < f₁, μ₂ z = mem z := fun z hz => by rw [hk2 z (by omega)]; exact hk10 z hz
  have hL02 := hL0.trans (hL1.trans hL2)
  have hDir2 := l2wbDirAt_transport hDirAt hk21 hL02
  have hPlan2 := l2wPlanAt_transport hPlan (fun z hz => hk21 z (by omega)) hL02
  have hLaid2 := frontierL2Bd_laidTransport hLaid (fun z hz => hk21 z (by omega)) hL02
  have hRes2 := l2wbvResAt_mono (l2wbvResAt_transport hResAt hk2 hL2) hf1fp
  have hPre2 := l2wbvPreAt_transport hPre1 (fun z hz => hk2 z (by omega)) hL2
  have hSeg {μ μ' : ℕ → ℤ} (hk : ∀ z < f₁, μ' z = μ z) (m' dk' rk' : ℕ) :
      Seg μ' d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] → Seg μ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] :=
    fun hs t ht => by
      have : t < 4 := by simpa using ht
      rw [← hk _ (by omega)]; exact hs t ht
  have hSort2 : ∀ m' dk' rk' : ℕ, Seg μ₂ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] →
      L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) μ₂ live₂ dk' m' so e₁ e₂ :=
    fun m' dk' rk' hs => hSortAt m' dk' rk' (hSeg (fun z hz => hk2 z (by omega)) m' dk' rk' hs)
  have hCells := Cl.spec (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length+
      (S.lib (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length)).length)
    P hIC lim (d+1) x hp hn source plan gh μ₂ live₂ r fr e d₁ f₁ pg fp rt e₁ so e₂ D hLaid2 hLay hOut hPlan2 hfe
    hDir2 hPre2 hf1pg hrt1 hRes2 hSort2 (by omega) (by omega) hsw hWC
  refine IEnds.callToThen hCells ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₃ live₃ ⟨d₂,f₂,rfl,he2f2,hf2,hL3,hF3,hVecAt⟩
  have hs20 : Seg μ₂ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] :=
    fun t ht => by
      have : t < 4 := by simpa using ht
      rw [hk21 _ (by omega)]; exact hSeg1 t ht
  obtain ⟨vt0,-,-,-,hd2f2,-⟩ := hVecAt m dk rk hs20
  refine IEnds.setTo (d₂ : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  refine ⟨d₂,f₂,by simp [frame,setLocal],by omega,hL02.trans hL3,fun z hz => ?_,
    fun m' dk' rk' hs => ?_⟩
  · dsimp only
    rw [hF3 z (Or.inl (by omega)),hF2 z (Or.inl (by omega)),hF1 z (Or.inl (by omega)),hF0 z hz]
  · have hs2 : Seg μ₂ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] :=
      fun t ht => by
        have : t < 4 := by simpa using ht
        rw [hk21 _ (by omega)]; exact hs t ht
    exact l2wbVecAt_mono (hVecAt m' dk' rk' hs2) (by omega)

/-- `frontierL2WBK_vec` from the four parts. -/
theorem frontierL2WBK_vec_done : type_of% @frontierL2WBK_vec :=
  fun ps => frontierL2WBK_vec_of ps (frontierL2WBV_prelude ps) (frontierL2WBV_res ps) (frontierL2WBV_sort ps)
    (frontierL2WBV_cells ps)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBK_vec_done

end

/-! ### merged from `FrontierL2_Build_BKVecCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the cell procedure `L2WBVCells`

`frontierL2WBV_cells_of` proves `type_of% @frontierL2WBV_cells` from one native procedure and
three math facts.

* **cell** `[r, lay, B, d₁, rt, so, s, vt, g] ↦ g'` (native XL): the work of one bucket `s`. From the
  cell words of the bucket (bands, blocks, slab, run, shift pair, side) and the residue table
  it builds the raw table (`l2bkRawAt`, `12^{M+k}` words). Then it builds the channel roots and,
  for each start, opposite axis and channel, the cyclic component and the outer transform. For
  each key `i` of the bucket it writes the column `l2wBEntry D[jw] · vw` at a fresh `q_i ∈ [g, g')`
  and `[q_i, inner]` at `vt+2i`. Its own workspace also lies in `[g, g')`.
  Time `C·(l2wbvCellWork + Σ_{keys of s} (inner+1))`.
* **count** (math): the number of buckets is at most `l2wbvCellCount`. Buckets have pairwise
  distinct cells, and every cell lies in the box of `l2wBankWork`.
* **mass** (math): `Σ_{i<m} (inner_i+1) ≤ 2·Σ l2wPanelWork`.
* **space** (math): `m + Σ_{i<m} inner_i` is polynomial in `pars`.

Driver body (frame `[r, lay, B, d₁, rt, so]`):
```
v6 := M(so) ; v7 := v6 + 2·M(d₁+1)
for v8 < M(so+1): v7 := call cell [r, lay, B, d₁, rt, so, v8, v6, v7]
M(v7) := v7+2 ; M(v7+1) := v6 ; return v7
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Counts -/

/-- The number of cells of `l2wBankWork`. -/
def l2wbvCellCount (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  (x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1)^2*
    ((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*
    (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card^2

/-- The work of one cell in `l2wBankWork`: the root line and the Yates line. -/
def l2wbvCellWork (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)+
    outer x hp*2*(4^(2*outer x hp)/2^l2Win x hp+1)*
      (∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)),
        (2*mid x hp).choose a*binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*l2Win x hp/outer x hp))*
      selectorLowFullFoldCutoff (mid x hp)*(2*outer x hp+1)

theorem l2wBankWork_cells (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wBankWork x hp plan = l2wbvCellCount x hp plan*l2wbvCellWork x hp := rfl

/-- The inner size of a remaining budget (`l2wInner` as a range sum). -/
def l2wbvInner (x : OracleInst) (hp : 0 < x.p) (rem : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (l2wCapOf x hp rem+1), (l2Win x hp).choose j

theorem l2wInner_eq_bv {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g = l2wbvInner x hp g.rem := by
  unfold l2wInner l2wbvInner
  exact Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j) _

/-- The inner size of key `i`, read from its `rem` word. -/
def l2wbvInnerAt (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (dk i : ℕ) : ℕ :=
  l2wbvInner x hp (mem (dk+15*i+7)).toNat

/-- Key `i` is done: its column lies in `[lo, hi)` and `[q, inner]` stands at `vt+2i`. -/
def L2WBVKeyDone (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk vt i lo hi : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    ∀ (jw : Fin D.length) (vw : ℕ), Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      ∃ q : ℕ, mem (vt+2*i) = q ∧ mem (vt+2*i+1) = l2wInner x hp hW D[jw].grp ∧ lo ≤ q ∧
        q+l2wInner x hp hW D[jw].grp ≤ hi ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[jw].grp) ∧
        ∀ c < l2wInner x hp hW D[jw].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[jw] c vw

/-! ## The cell procedure -/

/-- One bucket `s`, `[r, lay, B, d₁, rt, so, s, vt, g] ↦ g'`. -/
structure L2WBVCell (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s vt g : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ → Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
    L2WBVPreAt x hp mem live pg fp → f₁ ≤ pg → fp ≤ rt →
    L2WBVResAt x source mem live rt f₁ e₁ →
    L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd →
    s < ns → e ≤ vt → vt+2*m ≤ g →
    d+depth ≤ lim.depth →
    g+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
      scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (rt : ℤ),(so : ℤ),(s : ℤ),(vt : ℤ),(g : ℤ),(pg : ℤ)]
      mem live (C*(l2wbvCellWork x hp+
        ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1)))
      fun ret μ' live' => ∃ g' : ℕ, ret = (g' : ℤ) ∧ g ≤ g' ∧
        g' ≤ g+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
          scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ g' ≤ z) →
          (∀ t, bd s ≤ t → t < bd (s+1) → z ≠ vt+2*π t ∧ z ≠ vt+2*π t+1) → μ' z = mem z) ∧
        ∀ t, bd s ≤ t → t < bd (s+1) →
          ((vt+2*π t : ℕ) : ℤ) ∈ live' ∧ ((vt+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
          L2WBVKeyDone x hp hn source plan D μ' live' dk vt (π t) g g'

/-! ## The math parts -/

/-- (count, math M) For a good plan, the buckets are at most the cells of `l2wBankWork`. -/
theorem frontierL2WBV_count (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk so e₁ e ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay)
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)])
    (hB : L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd) :
    ns ≤ l2wbvCellCount x hp plan := by
  sorry

/-- (mass, math M) The columns of the distinct keys fit the panel work. -/
theorem frontierL2WBV_mass {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) ≤ 2*(D.map l2wPanelWork).sum := by
  sorry

/-- (space, math S/M) The keys and their columns take polynomial space. -/
theorem frontierL2WBV_space (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (e₀ d₁ f₁ m dk rk : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanOut x hp hn source plan D → L2WBDirAt D mem live d₁ e₀ f₁ →
    Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
    m+∑ i ∈ Finset.range m, l2wbvInnerAt x hp mem dk i ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

/-- (cell, native XL) One bucket. -/
theorem frontierL2WBV_cell (ps : PlanStage) : Nonempty (L2WBVCell ps) := by
  sorry


/-! ## Helpers -/

theorem l2wbv_bd_mono {bd : ℕ → ℕ} {ns : ℕ} (h : ∀ s < ns, bd s < bd (s+1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ ns) : bd a ≤ bd b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h1|h1
    · exact (ih (by omega) (by omega)).trans (h b (by omega)).le
    · obtain rfl : a = b+1 := by omega
      exact le_rfl

theorem l2wbv_bd_ge {bd : ℕ → ℕ} {ns : ℕ} (h : ∀ s < ns, bd s < bd (s+1)) {a : ℕ} (ha : a ≤ ns) :
    a ≤ bd a := by
  induction a with
  | zero => omega
  | succ a ih => have := ih (by omega); have := h a (by omega); omega

theorem l2wbv_sum_buckets (f : ℕ → ℕ) {bd : ℕ → ℕ} {ns : ℕ} (h0 : bd 0 = 0)
    (h : ∀ s < ns, bd s < bd (s+1)) {n : ℕ} (hn : n ≤ ns) :
    ∑ j ∈ Finset.range n, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), f t = ∑ t ∈ Finset.range (bd n), f t := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega),Finset.sum_range_add_sum_Ico _ (h n (by omega)).le]

theorem l2wbvCellAt_congr {sh : ℕ} {mem mem' : ℕ → ℤ} {dk i : ℕ}
    (h : ∀ c < 15, mem' (dk+15*i+c) = mem (dk+15*i+c)) :
    l2wbvCellAt sh mem' dk i = l2wbvCellAt sh mem dk i := by
  have h0 := h 0 (by norm_num)
  simp only [Nat.add_zero] at h0
  unfold l2wbvCellAt
  rw [h0,h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 10 (by norm_num),h 4 (by norm_num),
    h 11 (by norm_num),h 5 (by norm_num)]

theorem l2wbvBuckets_transport {sh : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {dk m so e f ns ord sb : ℕ} {π bd : ℕ → ℕ}
    (h : L2WBVBuckets sh mem live dk m so e f ns ord sb π bd) (hdk : dk+15*m ≤ f)
    (hSame : ∀ z < f, mem' z = mem z) (hLive : live ⊆ live') :
    L2WBVBuckets sh mem' live' dk m so e f ns ord sb π bd := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i a b => hLive (h i a b)
  have hc : ∀ i < m, l2wbvCellAt sh mem' dk i = l2wbvCellAt sh mem dk i := fun i hi =>
    l2wbvCellAt_congr (fun c hc => hSame _ (by omega))
  have hbm : ∀ s < ns, bd (s+1) ≤ m := fun s hs => by
    rw [← h15]; exact l2wbv_bd_mono h16 (by omega) le_rfl
  refine ⟨fun t ht => ?_,sp h2,h3,h4,h5,h6,sp h7,h8,h9,sp h10,fun t ht => ?_,h12,fun s hs => ?_,h14,h15,
    h16,fun s hs t a b => ?_,fun s hs s' hs' hq => ?_⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact h1 t ht
  · rw [hSame _ (by omega)]; exact h11 t ht
  · rw [hSame _ (by omega)]; exact h13 s hs
  · have := hbm s hs; have := h16 s hs
    rw [hc _ (h11 t (by omega)).2,hc _ (h11 (bd s) (by omega)).2]
    exact h17 s hs t a b
  · have := hbm s hs; have := h16 s hs; have := hbm s' hs'; have := h16 s' hs'
    rw [hc _ (h11 (bd s) (by omega)).2,hc _ (h11 (bd s') (by omega)).2] at hq
    exact h18 s hs s' hs' hq

theorem l2wbvKeyDone_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {dk vt i lo hi lo' hi' : ℕ}
    (h : L2WBVKeyDone x hp hn source plan D μ live dk vt i lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hLive : live ⊆ live')
    (hS : ∀ z, (lo ≤ z ∧ z < hi) ∨ z = vt+2*i ∨ z = vt+2*i+1 ∨ (dk+15*i ≤ z ∧ z < dk+15*i+15) →
      μ' z = μ z) :
    L2WBVKeyDone x hp hn source plan D μ' live' dk vt i lo' hi' := by
  intro inst hW hG jw vw hs
  have hs' : Seg μ (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) := fun t ht => by
    have : t < 15 := by simpa [l2wbColKey,l2wGroupWords] using ht
    rw [← hS _ (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))]; exact hs t ht
  obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := h inst hW hG jw vw hs'
  refine ⟨q,by rw [hS _ (Or.inr (Or.inl rfl))]; exact a1,
    by rw [hS _ (Or.inr (Or.inr (Or.inl rfl)))]; exact a2,by omega,by omega,
    fun t a b => hLive (a5 t a b),fun c hc => ?_⟩
  rw [hS _ (Or.inl ⟨by omega,by omega⟩)]; exact a6 c hc

theorem l2wbv_polyBound_mul (s k s' k' : ℕ) (pars : List ℕ) :
    polyBound s k pars*polyBound s' k' pars = polyBound (s+s') (k+k') pars := by
  unfold polyBound; ring

theorem l2wbv_polyBound_pos (s k : ℕ) (pars : List ℕ) : 1 ≤ polyBound s k pars := by
  have := h2Q_polyBound_ge s k pars
  rcases Nat.eq_zero_or_pos s with rfl|h
  · unfold polyBound
    have : 1 ≤ ((pars.map (· + 1)).prod)^k := Nat.pow_pos (List.prod_pos (by simp))
    simpa using this
  · omega

/-- The image of the bucket order is all of `[0, m)`. -/
theorem l2wbv_perm_surj {m : ℕ} {π : ℕ → ℕ} (hlt : ∀ t < m, π t < m)
    (hinj : ∀ t < m, ∀ t' < m, π t = π t' → t = t') (i : ℕ) (hi : i < m) : ∃ t < m, π t = i := by
  have hsub : (Finset.range m).image π ⊆ Finset.range m := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hlt t (Finset.mem_range.mp ht))
  have hcard : (Finset.range m).card ≤ ((Finset.range m).image π).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a (by simpa using ha) b (by simpa using hb) hab)]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : i ∈ (Finset.range m).image π := by rw [heq]; exact Finset.mem_range.mpr hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp this
  exact ⟨t,Finset.mem_range.mp ht,rfl⟩

theorem l2wbv_sum_perm_le (f : ℕ → ℕ) {m : ℕ} {π : ℕ → ℕ} (hlt : ∀ t < m, π t < m)
    (hinj : ∀ t < m, ∀ t' < m, π t = π t' → t = t') :
    ∑ t ∈ Finset.range m, f (π t) ≤ ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_image (g := π) (f := f)
    (fun a ha b hb hab => hinj a (by simpa using ha) b (by simpa using hb) hab)]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_range.mpr (hlt t (Finset.mem_range.mp ht))

/-! ## Glue -/

/-- The loop invariant before bucket `j`, with the cursor at `g`. -/
def L2WBVLoopInv (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk m e S : ℕ) (π bd : ℕ → ℕ) (j g : ℕ) (μ : ℕ → ℤ) (live' : Set ℤ) : Prop :=
  e+2*m ≤ g ∧ g ≤ e+2*m+(∑ t ∈ Finset.range (bd j), l2wbvInnerAt x hp mem dk (π t))+j*S ∧
  live ⊆ live' ∧ (∀ z, (z < e ∨ g ≤ z) → μ z = mem z) ∧
  ∀ t < bd j, ((e+2*π t : ℕ) : ℤ) ∈ live' ∧ ((e+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
    L2WBVKeyDone x hp hn source plan D μ live' dk e (π t) (e+2*m) g

/-- The driver body (frame `[r, lay, B, d₁, rt, so]`). -/
def l2wbvCellsBody (pCell : ℕ) : Stmt :=
  .set 7 (M (v 5)) ;; .set 8 (v 7 +' k 2 *' M (v 3 +' k 1)) ;;
  .for 9 (M (v 5 +' k 1)) (.call pCell [v 0, v 1, v 2, v 3, v 4, v 5, v 9, v 7, v 8, v 6] 8) ;;
  .store (v 8) (v 8 +' k 2) ;; .store (v 8 +' k 1) (v 7) ;; .set 0 (v 8)

def l2wbvCellsLib {ps : PlanStage} (Cl : L2WBVCell ps) (base : ℕ) : Program :=
  [l2wbvCellsBody (base+1+Cl.entry)] ++ Cl.lib (base+1)

theorem l2wbvCellsLib_installed {ps : PlanStage} (Cl : L2WBVCell ps) {P : Program} {base : ℕ}
    (h : Installed P base (l2wbvCellsLib Cl base)) :
    P[base+0]? = some (l2wbvCellsBody (base+1+Cl.entry)) ∧ Installed P (base+1) (Cl.lib (base+1)) := by
  refine ⟨by rw [h 0 (by simp [l2wbvCellsLib])]; simp [l2wbvCellsLib],fun i hi => ?_⟩
  have := h (1+i) (by simp [l2wbvCellsLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2wbvCellsLib,List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 1+i-(0+1) = i by omega]


set_option maxHeartbeats 16000000 in
/-- (glue) The cell procedure from one bucket and the math parts. -/
theorem frontierL2WBV_cells_of (ps : PlanStage) (hC : Nonempty (L2WBVCell ps)) :
    Nonempty (L2WBVCells ps) := by
  obtain ⟨Cl⟩ := hC
  obtain ⟨sp,kp,hsp⟩ := frontierL2WBV_space ps.pairC
  obtain ⟨s1,k1,h1⟩ := Cl.scratch_poly
  refine ⟨{
    lib := l2wbvCellsLib Cl
    entry := 0
    C := 2*Cl.C+200
    depth := Cl.depth+1
    scratch := fun pars => 3*polyBound sp kp pars*(Cl.scratch pars+1)+8
    scratch_poly := ?_
    word := Cl.word
    word_poly := Cl.word_poly
    spec := ?_ }⟩
  · refine ⟨sp+s1+4,kp+k1,fun pars => ?_⟩
    show 3*polyBound sp kp pars*(Cl.scratch pars+1)+8 ≤ _
    have e1 := l2wbv_polyBound_mul sp kp s1 k1 pars
    have e2 := h2Q_polyBound_succ (sp+s1) (kp+k1) pars
    have e3 := h2Q_polyBound_succ (sp+s1+1) (kp+k1) pars
    have e4 := h2Q_polyBound_succ (sp+s1+2) (kp+k1) pars
    have e5 := h2Q_polyBound_succ (sp+s1+3) (kp+k1) pars
    have p1 := l2wbv_polyBound_pos sp kp pars
    have p2 := l2wbv_polyBound_pos s1 k1 pars
    have hS := h1 pars
    have : polyBound sp kp pars*(Cl.scratch pars+1) ≤ polyBound sp kp pars*(2*polyBound s1 k1 pars) :=
      Nat.mul_le_mul_left _ (by omega)
    have : 1 ≤ polyBound sp kp pars*polyBound s1 k1 pars := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : polyBound sp kp pars*(2*polyBound s1 k1 pars) = 2*(polyBound sp kp pars*polyBound s1 k1 pars) := by ring
    nlinarith
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e D hLaid hLay hOut
    hPlan hfe hDir hPre hf1pg hfprt hRes hSortAll hDep hSp hsw hWd
  obtain ⟨hb0,hIC⟩ := l2wbvCellsLib_installed Cl hInst
  have hDir' := hDir
  obtain ⟨m,dk,rk,hSeg,hSpd,hed1,hd1f1,hedk,hdkf,-,-,-,-,-,-,-⟩ := hDir'
  obtain ⟨ns,ord,sb,π,bd,hB⟩ := hSortAll m dk rk hSeg
  have hB' := hB
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,-,-⟩ := hB'
  have hRes' := hRes
  obtain ⟨r1,r2,-,-,-⟩ := hRes'
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hm1 : mem (d₁+1) = (m : ℤ) := by simpa using hSeg 1 (by simp)
  have hl1 : ((d₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpd 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl1' : (d₁ : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hmso : mem so = (e : ℤ) := by simpa using b1 0 (by simp)
  have hmso1 : mem (so+1) = (ns : ℤ) := by simpa using b1 1 (by simp)
  have hlso : ((so : ℕ) : ℤ) ∈ live := by simpa using b2 0 (by norm_num) (by norm_num)
  have hlso1 : ((so+1 : ℕ) : ℤ) ∈ live := by
    have := b2 1 (by norm_num) (by norm_num); push_cast; exact this
  have hnsm : ns ≤ m := by have := l2wbv_bd_ge b16 (le_refl ns); omega
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  -- names
  have hPoly := hsp x hp hn source plan mem live e₀ d₁ f₁ m dk rk D hLaid.1.2.2.1 hOut hDir hSeg
  have hPerm := l2wbv_sum_perm_le (l2wbvInnerAt x hp mem dk) (fun t ht => (b11 t ht).2) b12
  have hSp' : e+(3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8) ≤ lim.space := hSp
  have hPoly' : m+∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) i ≤ polyBound sp kp (foldedScratchOracleTask.pars x) := hPoly
  have hroom : 2*m+(∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t))+ns*(Cl.scratch (foldedScratchOracleTask.pars x))+2 ≤ 3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8 := by
    have : ns*(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ polyBound sp kp (foldedScratchOracleTask.pars x)*(Cl.scratch (foldedScratchOracleTask.pars x)) := Nat.mul_le_mul_right _ (by omega)
    have : polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1) = polyBound sp kp (foldedScratchOracleTask.pars x)*(Cl.scratch (foldedScratchOracleTask.pars x))+polyBound sp kp (foldedScratchOracleTask.pars x) := by ring
    have : 3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1) = 3*(polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)) := by ring
    omega
  have hWC : (Cl.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := hWd
  have hDep' : d+(Cl.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hinnerμ : ∀ μ : ℕ → ℤ, (∀ z < e, μ z = mem z) → ∀ i < m, l2wbvInnerAt x hp μ dk i = (l2wbvInnerAt x hp mem dk) i :=
    fun μ hμ i hi => by
      simp only [l2wbvInnerAt]; rw [hμ _ (by omega)]
  -- the loop
  let L : ℕ → ℕ → List ℤ := fun g j => [(r : ℤ),(gh.lay : ℤ),
    ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),(rt : ℤ),(so : ℤ),(pg : ℤ),
    (e : ℤ),(g : ℤ),(j : ℤ)]
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' => ∃ (g : ℕ) (μ : ℕ → ℤ),
    σ = ⟨frame (L g j),μ⟩ ∧ L2WBVLoopInv x hp hn source plan D mem live dk m e (Cl.scratch (foldedScratchOracleTask.pars x)) π bd j g μ r'
  let b : ℕ → ℕ := fun j => 12+Cl.C*(l2wbvCellWork x hp+
    ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), ((l2wbvInnerAt x hp mem dk) (π t)+1))
  have hcost : (M (v 5 +' k 1)).cost = 4 := by simp [Expr.cost]
  have hFor : IEnds lim P d (Stmt.for 9 (M (v 5 +' k 1))
      (.call (base+1+Cl.entry) [v 0, v 1, v 2, v 3, v 4, v 5, v 9, v 7, v 8, v 6] 8))
      ⟨frame [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),
        (d₁ : ℤ),(rt : ℤ),(so : ℤ),(pg : ℤ),(e : ℤ),((e+2*m : ℕ) : ℤ)],mem⟩ live
      ((∑ j ∈ Finset.range ns, ((M (v 5 +' k 1)).cost+b j+7))+(M (v 5 +' k 1)).cost+5) (I ns) := by
    refine IEnds.forVar I ns b ?_ ?_ (fun σ r' _ h => h) ?_ (by push_cast; omega) le_rfl
    · -- start
      refine ⟨e+2*m,mem,?_,le_rfl,by simp,le_rfl,fun z _ => rfl,fun t ht => by simp [b14] at ht⟩
      simp only [L]
      rw [update_frame_setLocal]; simp [setLocal]
    · -- a round
      rintro j σ r' hj hσj ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
      have hμe : ∀ z < e, μ z = mem z := fun z hz => hI4 z (Or.inl hz)
      have hbj := b16 j hj
      have hbj1 := hbm (j+1) (by omega)
      have hsumle : ∑ t ∈ Finset.range (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) ≤ ∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hbj1)
      have hsplit : ∑ t ∈ Finset.range (bd j), (l2wbvInnerAt x hp mem dk) (π t)+∑ t ∈ Finset.Ico (bd j) (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) =
          ∑ t ∈ Finset.range (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) := Finset.sum_range_add_sum_Ico _ hbj.le
      have hIcoμ : ∀ F : ℕ → ℕ, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), F (l2wbvInnerAt x hp μ dk (π t)) =
          ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), F ((l2wbvInnerAt x hp mem dk) (π t)) := fun F =>
        Finset.sum_congr rfl fun t ht => by
          obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
          rw [hinnerμ μ hμe _ (b11 t (by omega)).2]
      have hIcoE : ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), l2wbvInnerAt x hp μ dk (π t) =
          ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) := hIcoμ id
      have hjS : j*(Cl.scratch (foldedScratchOracleTask.pars x))+(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ ns*(Cl.scratch (foldedScratchOracleTask.pars x)) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hLaidμ := frontierL2Bd_laidTransport hLaid (fun z hz => hμe z (by omega)) hI3
      have hPlanμ := l2wPlanAt_transport hPlan (fun z hz => hμe z (by omega)) hI3
      have hDirμ := l2wbDirAt_transport hDir (fun z hz => hμe z (by omega)) hI3
      have hSegμ : Seg μ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] := fun t ht => by
        have : t < 4 := by simpa using ht
        rw [hμe _ (by omega)]; exact hSeg t ht
      have hResμ := l2wbvResAt_transport hRes (fun z hz => hμe z (by omega)) hI3
      have hBμ := l2wbvBuckets_transport hB (by omega) hμe hI3
      have hPreμ := l2wbvPreAt_transport hPre (fun z hz => hμe z (by omega)) hI3
      have hCell := Cl.spec (base+1) P hIC lim (d+1) x hp hn source plan gh μ r' r fr e₀ d₁ f₁ pg fp rt e₁ so e
        m dk rk ns ord sb j e g π bd D hLaidμ hLay hOut hPlanμ hfe hDirμ hSegμ hPreμ hf1pg hfprt hResμ hBμ hj
        le_rfl hI1
        (by omega) (by rw [hIcoE]; omega) hsw hWC
      refine IEnds.callTo (l := L g j) hCell ⟨?_,?_⟩ ?_ hd ?_ ?_
      · intro y hy
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [L]
      · simp [Expr.val,frame,L]
      · intro y hy
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
      · simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b]
        rw [hIcoμ (fun a => a+1)]; omega
      rintro ret μ' r'' ⟨g',rfl,hgg',hg'le,hL',hF',hDone⟩
      rw [hIcoE] at hg'le
      refine ⟨by simp [frame,L,setLocal],g',μ',?_,?_⟩
      · simp only [L]
        rw [update_frame_setLocal]; simp [setLocal]
      have hslot : ∀ z, z < e+2*m → (∀ t, bd j ≤ t → t < bd (j+1) → z ≠ e+2*π t ∧ z ≠ e+2*π t+1) →
          μ' z = μ z := fun z hz hn' => hF' z (Or.inl (by omega)) hn'
      have hj1S : (j+1)*(Cl.scratch (foldedScratchOracleTask.pars x)) = j*(Cl.scratch (foldedScratchOracleTask.pars x))+(Cl.scratch (foldedScratchOracleTask.pars x)) := by ring
      refine ⟨by omega,by omega,hI3.trans hL',fun z hz => ?_,fun t ht => ?_⟩
      · rcases hz with hz|hz
        · rw [hF' z (Or.inl (by omega)) (fun t a b' => ⟨by omega,by omega⟩)]; exact hI4 z (Or.inl hz)
        · rw [hF' z (Or.inr hz) (fun t a b' => ⟨by have := (b11 t (by omega)).2; omega,
            by have := (b11 t (by omega)).2; omega⟩)]
          exact hI4 z (Or.inr (by omega))
      rcases Nat.lt_or_ge t (bd j) with htj|htj
      · -- an old key
        obtain ⟨c1,c2,c3⟩ := hI5 t htj
        have hπt := (b11 t (by omega)).2
        have hne : ∀ t', bd j ≤ t' → t' < bd (j+1) → π t' ≠ π t := fun t' a b' h =>
          absurd (b12 t' (by omega) t (by omega) h) (by omega)
        refine ⟨hL' c1,hL' c2,l2wbvKeyDone_mono c3 le_rfl (by omega) hL' fun z hz => ?_⟩
        rcases hz with ⟨a1,a2⟩|rfl|rfl|⟨a1,a2⟩
        · exact hF' z (Or.inl a2) fun t' a b' => ⟨by have := (b11 t' (by omega)).2; omega,
            by have := (b11 t' (by omega)).2; omega⟩
        · exact hF' _ (Or.inl (by omega)) fun t' a b' => ⟨by have := hne t' a b'; omega,by omega⟩
        · exact hF' _ (Or.inl (by omega)) fun t' a b' => ⟨by omega,by have := hne t' a b'; omega⟩
        · have : dk+15*π t+15 ≤ dk+15*m := by omega
          exact hF' z (Or.inl (by omega)) fun t' a b' => ⟨by omega,by omega⟩
      · -- a new key
        obtain ⟨c1,c2,c3⟩ := hDone t htj ht
        exact ⟨c1,c2,l2wbvKeyDone_mono c3 hI1 le_rfl le_rfl fun z _ => rfl⟩
    · -- the bound
      rintro j σ r' hj hσj ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
      have hμ : μ (so+1) = (ns : ℤ) := by rw [hI4 _ (Or.inl (by omega))]; exact hmso1
      refine ⟨?_,?_,?_⟩
      · lp_side [L,hμ]
      · simp [Expr.val,Op.eval,frame,L,hμ]
      · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,L]
        exact hI3 hlso1
  -- the clock of the loop
  have hBuckets := l2wbv_sum_buckets (fun t => (l2wbvInnerAt x hp mem dk) (π t)+1) b14 b16 (le_refl ns)
  rw [b15] at hBuckets
  have hMass := frontierL2WBV_mass hOut hDir hSeg
  have hCount := frontierL2WBV_count ps hLaid hOut hDir hSeg hB
  have hMassP := l2wbv_sum_perm_le (fun i => (l2wbvInnerAt x hp mem dk) i+1) (fun t ht => (b11 t ht).2) b12
  have hmW : m ≤ ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) := by
    rw [Finset.sum_add_distrib]; simp
  have hBw := l2wBankWork_cells x hp plan
  have hcw : ns*l2wbvCellWork x hp ≤ l2wBankWork x hp plan := by
    rw [hBw]; exact Nat.mul_le_mul_right _ hCount
  have hLoopT : (∑ j ∈ Finset.range ns, ((M (v 5 +' k 1)).cost+b j+7))+(M (v 5 +' k 1)).cost+5+60 ≤
      (2*Cl.C+200)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1) := by
    rw [hcost]
    have e1 : ∑ j ∈ Finset.range ns, (4+b j+7) = ns*23+Cl.C*(ns*l2wbvCellWork x hp+
        ∑ j ∈ Finset.range ns, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), ((l2wbvInnerAt x hp mem dk) (π t)+1)) := by
      have gen : ∀ (X : ℕ → ℕ) (n : ℕ), ∑ j ∈ Finset.range n, (4+(12+Cl.C*(l2wbvCellWork x hp+X j))+7) =
          n*23+Cl.C*(n*l2wbvCellWork x hp+∑ j ∈ Finset.range n, X j) := by
        intro X n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring
      exact gen _ ns
    rw [e1,hBuckets]
    set W := (D.map l2wPanelWork).sum
    set Bw := l2wBankWork x hp plan
    have hX : ∑ t ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) (π t)+1) ≤ 2*W := by
      have : ∑ i ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) i+1) ≤ 2*W := hMass
      exact hMassP.trans this
    have hY : Cl.C*(ns*l2wbvCellWork x hp+∑ t ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) (π t)+1)) ≤ Cl.C*(Bw+2*W) :=
      Nat.mul_le_mul_left _ (by omega)
    have hZ : (2*Cl.C+200)*(Bw+W+1) = Cl.C*(Bw+2*W)+(Cl.C*Bw+2*Cl.C+200*Bw+200*W+200) := by ring
    have : ns ≤ 2*W := by have : m ≤ 2*W := hmW.trans hMass; omega
    omega
  -- the body
  refine IMeets.of_body hb0 ?_
  unfold l2wbvCellsBody
  refine IEnds.setToThen (e : ℤ) ⟨by lp_side [hmso],by simp [Expr.val,frame,hmso]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,frame,hlso]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((e+2*m : ℕ) : ℤ) ⟨by lp_side [setLocal,hm1],
      by simp [Expr.val,Op.eval,frame,setLocal,hm1]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,hl1'])
    (by simp [Expr.cost]; omega) ?_
  simp only [setLocal]
  refine IEnds.seq _ hFor ?_ (by simp only [Expr.cost] at hLoopT ⊢; omega)
  rintro σ r' ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
  have hsumle : ∑ t ∈ Finset.range (bd ns), (l2wbvInnerAt x hp mem dk) (π t) ≤ ∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t) := by
    rw [b15]
  have hgle : g+2 ≤ e+(3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8) := by
    have : ns*(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ ns*(Cl.scratch (foldedScratchOracleTask.pars x)) := le_rfl
    omega
  have hgsp : g+2 ≤ lim.space := by omega
  refine IEnds.storeToThen g ((g+2 : ℕ) : ℤ) ⟨⟨by lp_side [L],by simp [Expr.val,frame,L]⟩,
      ⟨by lp_side [L],by simp [Expr.val,Op.eval,frame,L]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  refine IEnds.storeToThen (g+1) (e : ℤ) ⟨⟨by lp_side [L],by simp [Expr.val,Op.eval,frame,L]⟩,
      ⟨by lp_side [L],by simp [Expr.val,frame,L]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  refine IEnds.setTo (g : ℤ) ⟨by lp_side [L],by simp [Expr.val,frame,L]⟩
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  set μf := Function.update (Function.update μ g ((g+2 : ℕ) : ℤ)) (g+1) (e : ℤ) with hμfd
  have hμf : ∀ z, z ≠ g → z ≠ g+1 → μf z = μ z := fun z a1 a2 => by
    rw [hμfd,Function.update_of_ne a2,Function.update_of_ne a1]
  have hlf : ∀ z ∈ r', z ∈ insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r') := fun z hz =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
  refine ⟨g,g+2,by simp [frame,setLocal,L],by omega,by omega,
    fun z hz => hlf z (hI3 hz),fun z hz => ?_,fun m' dk' rk' hs => ?_⟩
  · show μf z = mem z
    rw [hμf z (by omega) (by omega)]; exact hI4 z (by omega)
  -- the vectors
  have em : (m' : ℤ) = m := by
    have a := hs 1 (by simp); have b' := hSeg 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b'; rw [← a,← b']
  have edk : (dk' : ℤ) = dk := by
    have a := hs 2 (by simp); have b' := hSeg 2 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b'; rw [← a,← b']
  have em' : m = m' := by exact_mod_cast em.symm
  have edk' : dk = dk' := by exact_mod_cast edk.symm
  subst em' edk'
  have hg2 : μf g = ((g+2 : ℕ) : ℤ) := by
    rw [hμfd,Function.update_of_ne (by omega)]; simp
  have hg1 : μf (g+1) = (e : ℤ) := by rw [hμfd]; simp
  refine ⟨e,?_,?_,by omega,by omega,le_rfl,by omega,?_,?_⟩
  · intro t ht
    simp only [List.length_cons,List.length_nil] at ht
    match t,ht with
    | 0,_ => simpa using hg2
    | 1,_ => simpa using hg1
  · intro t h1 h2
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl|rfl
    · simp
    · simp
  · intro t h1 h2
    obtain ⟨a,ha⟩ : ∃ a : ℕ, t = a := ⟨t.toNat,by omega⟩
    subst ha
    have ha : a < 2*m := by omega
    obtain ⟨u,hu,hπu⟩ := l2wbv_perm_surj (fun t ht => (b11 t ht).2) b12 (a/2) (by omega)
    obtain ⟨c1,c2,-⟩ := hI5 u (by rw [b15]; exact hu)
    rcases Nat.even_or_odd a with ⟨w,hw⟩|⟨w,hw⟩
    · have : e+2*π u = e+a := by omega
      rw [this] at c1; push_cast at c1; exact hlf _ c1
    · have : e+2*π u+1 = e+a := by omega
      rw [this] at c2; push_cast at c2; exact hlf _ c2
  · intro inst hW hG i hi jw vw hsk
    obtain ⟨u,hu,hπu⟩ := l2wbv_perm_surj (fun t ht => (b11 t ht).2) b12 i hi
    obtain ⟨-,-,c3⟩ := hI5 u (by rw [b15]; exact hu)
    rw [hπu] at c3
    have c4 := l2wbvKeyDone_mono (μ' := μf) (live' := insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r'))
      (lo' := e) (hi' := g+2) c3 (by omega) (by omega) (fun z hz => hlf z hz) (fun z hz => by
        apply hμf z <;> rcases hz with ⟨a1,a2⟩|rfl|rfl|⟨a1,a2⟩ <;> omega)
    obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := c4 inst hW hG jw vw hsk
    exact ⟨q,a1,a2,a3,a4,a5,a6⟩

theorem frontierL2WBV_cells_done : type_of% @frontierL2WBV_cells :=
  fun ps => frontierL2WBV_cells_of ps (frontierL2WBV_cell ps)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_cells_done

end

/-! ### merged from `FrontierL2_Build_BKRow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: `frontierL2WBK_rowFree`

Equal column keys give equal stored columns in a good plan. The group words determine the group
(`l2bk_groupWords_inj`); the column of one key decodes, in either job, to requests with the same
side, copy rank, run, slab, bands and blocks, whose cyclic components agree
(`l2bk_entry_congr`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The physical band of a packed layout depends on the index only through its slab. -/
theorem l2bk_physicalWalshBand_congr {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) {q q' : ℕ}
    (h : q/(x.n*x.n) = q'/(x.n*x.n)) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock (Nat.clog 4 (x.s*x.p)) k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    (oracleUnitPackedLayout x q hp).physicalWalshBand right μ good e band =
      (oracleUnitPackedLayout x q' hp).physicalWalshBand right μ good e band := by
  funext Q normal a hh
  unfold OraclePackedLayout.physicalWalshBand OraclePackedLayout.physicalBandSource
    OraclePackedLayout.middleDecode OraclePackedLayout.middleRank FullFoldWalshRequest.blockIndices
    OraclePackedLayout.physicalBandDecode
  rw [h]
  rfl

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

variable (x hp source) in
/-- The physical band of index `q` used by `l2Ops`. -/
def l2bkBand (q : ℕ) (right : Bool) (band : ℕ) : WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  (oracleUnitPackedLayout x q hp).physicalWalshBand right source (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (selectorPhysicalSortedSuffixRank _) band

theorem l2bkBand_congr {q q' : ℕ} (h : q/(x.n*x.n) = q'/(x.n*x.n)) (right : Bool) (band : ℕ) :
    l2bkBand x hp source q right band = l2bkBand x hp source q' right band :=
  l2bk_physicalWalshBand_congr hp h right source _ _ band

variable (x hp source plan) in
/-- The raw half of `l2Raw`, as a function of side, endpoint index, run, shift pair, bands and
blocks. -/
def l2bkRawAt (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let runZ : ℤ := (run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  let pair := deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2
    (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j runZ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) blockL).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) blockR).symm
  if side then fun a => raw.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => raw.1 (a.1 ∘ eL,a.2 ∘ eR)

theorem l2bk_raw_eq (ρ : L2Req x hp plan) :
    l2Raw x hp hn source plan ρ = l2bkRawAt x hp source plan ρ.1.2.1 ρ.q ρ.run ρ.copy.2.1 ρ.copy.2.2
      (l2wGeom x hp hn source plan ρ).1 (l2wGeom x hp hn source plan ρ).2.1
      (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 := rfl

theorem l2bkRawAt_congr (side : Bool) {q q' : ℕ} (h : q/(x.n*x.n) = q'/(x.n*x.n)) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (bandL bandR : ℕ)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR =
      l2bkRawAt x hp source plan side q' run i j bandL bandR blockL blockR := by
  unfold l2bkRawAt
  rw [l2bkBand_congr h false,l2bkBand_congr h true]

/-- The cyclic component of a request depends only on its side, copy rank, run, slab, bands
and blocks. -/
theorem l2bk_comp_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {ρ ρ' : L2Req x hp plan}
    (t : Fin (outer x hp)) (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) (hr : ρ.run = ρ'.run)
    (hq : ρ.q/(x.n*x.n) = ρ'.q/(x.n*x.n))
    (hg : l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ') :
    l2Comp x hp hn source plan hW ρ t = l2Comp x hp hn source plan hW ρ' t := by
  have hraw : l2Raw x hp hn source plan ρ = l2Raw x hp hn source plan ρ' := by
    have hb1 : (l2Ops x hp hn source plan ρ).2.1.1 = (l2Ops x hp hn source plan ρ').2.1.1 :=
      Subtype.ext (congrArg (fun g => g.2.2.1) hg)
    have hb2 : (l2Ops x hp hn source plan ρ).2.1.2 = (l2Ops x hp hn source plan ρ').2.1.2 :=
      Subtype.ext (congrArg (fun g => g.2.2.2) hg)
    have hl1 : (l2wGeom x hp hn source plan ρ).1 = (l2wGeom x hp hn source plan ρ').1 := by rw [hg]
    have hl2 : (l2wGeom x hp hn source plan ρ).2.1 = (l2wGeom x hp hn source plan ρ').2.1 := by rw [hg]
    rw [l2bk_raw_eq ρ,l2bk_raw_eq ρ',hs,L2Req.copy_congr hc,hr,hb1,hb2,hl1,hl2,l2bkRawAt_congr _ hq]
  unfold l2Comp
  rw [l2Opp_congr hs hc,l2Rem_congr hs hc,hraw,hs,L2Req.copy_congr hc]

/-- Words of a group determine the group. -/
theorem l2bk_groupWords_inj {M k : ℕ} {g g' : L2WGroup M k} (h : l2wGroupWords g = l2wGroupWords g') :
    g = g' := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := g
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ := g'
  simp only [l2wGroupWords,List.cons.injEq,Nat.cast_inj,and_true] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  have e6 : a6 = b6 := by cases a6 <;> cases b6 <;> simp_all
  have e7 : a7 = b7 := by cases a7 <;> cases b7 <;> simp_all
  subst h1 h2 h5 h8 h9 e6 e7
  rw [siteMask_inj h3,siteMask_inj h4,l2wKeyCode_inj h10]

theorem l2bk_compOf_of [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) (ρ : L2Req x hp plan)
    (h : ρ.1 = l2wReqOf x hp plan g row col) :
    l2wCompOf x hp hn source plan hW g row col = l2Comp x hp hn source plan hW ρ (l2wStart x hp g) := by
  have hd : l2wDec x hp plan g row col = some ρ := by
    unfold l2wDec
    dsimp only
    rw [dif_pos (by rw [← h]; exact ρ.2)]
    exact congrArg some (Subtype.ext h.symm)
  simp only [l2wCompOf,hd]
  rfl

/-- A stored entry depends only on the group, the column and the column's component. -/
theorem l2bk_BEntry_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (J J' : L2WJob (mid x hp) (outer x hp)) (v v' : ℕ) (hv : v < J.cols.length)
    (hv' : v' < J'.cols.length) (hg : J.grp = J'.grp) (hc : J.cols[v] = J'.cols[v'])
    (hcomp : l2wCompOf x hp hn source plan hW J.grp (J.rows.headD 0) J.cols[v] =
      l2wCompOf x hp hn source plan hW J'.grp (J'.rows.headD 0) J'.cols[v']) (c : ℕ) :
    l2wBEntry x hp hn source plan hW J c v = l2wBEntry x hp hn source plan hW J' c v' := by
  obtain ⟨g,d,rs,cs⟩ := J
  obtain ⟨g',d',rs',cs'⟩ := J'
  dsimp only at hv hv' hg hc hcomp
  subst hg
  unfold l2wBEntry
  dsimp only
  by_cases h1 : c < l2wInner x hp hW g
  · rw [dif_pos ⟨h1,hv⟩,dif_pos ⟨h1,hv'⟩]
    simp only [selectorLowGroupedDegreeStored,Fin.getElem_fin]
    rw [hcomp,hc]
  · rw [dif_neg (fun h => h1 h.1),dif_neg (fun h => h1 h.1)]

theorem l2bk_headD (l : List ℕ) (h : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => simp

/-- (rowFree core) In a good plan, two job columns with the same group and the same column
triple store the same column. -/
theorem l2bk_entry_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j j' : Fin D.length) (v v' : ℕ) (hv : v < D[j].cols.length) (hv' : v' < D[j'].cols.length)
    (hgrp : D[j].grp = D[j'].grp) (hcol : D[j].cols[v] = D[j'].cols[v']) (c : ℕ) :
    l2wBEntry x hp hn source plan hW D[j] c v = l2wBEntry x hp hn source plan hW D[j'] c v' := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 j).2.1
  have hr0' : 0 < D[j'].rows.length := (hG.2.2.1 j').2.1
  obtain ⟨ρ,s,e1,e2,-,e4⟩ := hG.2.1 ⟨j,(⟨0,hr0⟩,⟨v,hv⟩)⟩
  obtain ⟨ρ',s',f1,f2,-,f4⟩ := hG.2.1 ⟨j',(⟨0,hr0'⟩,⟨v',hv'⟩)⟩
  dsimp only at e1 e2 e4 f1 f2 f4
  simp only [Fin.getElem_fin] at e1 e2 e4 f1 f2 f4
  have hh0 := l2bk_headD _ hr0
  have hh0' := l2bk_headD _ hr0'
  apply l2bk_BEntry_congr hW _ _ v v' hv hv' hgrp hcol
  simp only [Fin.getElem_fin] at hh0 hh0' hgrp hcol ⊢
  rw [hh0,hh0',l2bk_compOf_of hW _ _ _ ρ e1,l2bk_compOf_of hW _ _ _ ρ' f1,← hgrp]
  have hgg : l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s' := by
    rw [← e2,← f2,hgrp]
  have hcc : ρ.col = ρ'.col := by rw [← e4,← f4,hcol]
  have hs : ρ.1.2.1 = ρ'.1.2.1 := congrArg L2WGroup.side hgg
  have hr : ρ.run = ρ'.run := congrArg L2WGroup.run hgg
  have hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan := congrArg (fun t => t.2.1) hcc
  have hq : ρ.q/(x.n*x.n) = ρ'.q/(x.n*x.n) := congrArg (fun t => t.1) hcc
  have hgeom : l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ' :=
    Prod.ext (congrArg L2WGroup.bandL hgg) (Prod.ext (congrArg L2WGroup.bandR hgg)
      (Prod.ext (congrArg L2WGroup.blockL hgg) (congrArg L2WGroup.blockR hgg)))
  exact l2bk_comp_congr hW _ hs hc hr hq hgeom

end

theorem frontierL2WBK_rowFree_done : type_of% @frontierL2WBK_rowFree := by
  intro x _ hp hn source plan _ hW D hG j j' v v' hv hv' hk
  unfold l2wbColKey at hk
  obtain ⟨hgw,htr⟩ := List.append_inj hk (by simp [l2wGroupWords])
  have hgrp := l2bk_groupWords_inj hgw
  have hcol : D[j].cols[v] = D[j'].cols[v'] := by
    rw [List.getD_eq_getElem _ _ hv,List.getD_eq_getElem _ _ hv'] at htr
    simp only [List.cons.injEq,Nat.cast_inj,and_true] at htr
    obtain ⟨a,b,c⟩ := htr
    exact Prod.ext a (Prod.ext b c)
  exact ⟨by rw [hgrp],l2bk_entry_congr hW D hG j j' v v' hv hv' hgrp hcol⟩

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBK_rowFree_done

end

/-! ### merged from `FrontierL2_Build_BKVecCell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of one bucket `L2WBVCell`

`frontierL2WBV_cell_of` proves `type_of% @frontierL2WBV_cell` from three procedures. The cell
words `cw = l2wbvCellAt sh mem dk i` (`i = π (bd s)`, the bucket's first key) decode to:
* the bands `cw[0]`, `cw[1]`;
* the block masks `cw[2]`, `cw[3]`;
* the slab `cw[4]` (so `q = slab·n²`);
* the run `cw[5]`;
* the shift pair `finProdFinEquiv.symm cw[6]`;
* the side `cw[7] = 1`.

* **raw** `[r, lay, d₁, rt, so, s, g] ↦ tb` (native L). Writes the raw table
  `l2wbvCellRaw cw blockL blockR` at `tb+1+l2wbvRawIdx a`. That is `12^{M+k}` words, base-12
  digits `3·normal+opposite`, inner sites low. It reads the residue table, the plan and the
  layout; it needs the band transforms of the cell's two blocks and the regional crop and gates.
  Time `C·l2wbvRootLine`.
* **roots** `[lay, tb, w, e] ↦ rb` (native L). Writes the channel roots of any table for side
  `w = 1`: coefficient `deg ≤ 2M` of `lowRunChannelRoot side raw ch o`, for every channel mask
  `ch` (`< 4^M`) and outer word `o`. It is a Yates pass over the `2M` inner sites (each step
  `4 → 2·deg` or `3 → 2`), with total size `O(12^{M+k})`. Time `C·l2wbvRootLine`.
* **outer** `[r, lay, B, d₁, so, s, vt, rb, e] ↦ g'` (native XL). For each key of the bucket:
  * the channel from its copy rank (key words);
  * the cyclic component of the roots (`selectorLowCyclicComponent`);
  * the outer transform to the column `l2wBEntry D[jw] · vw`, written at a fresh
    `q ∈ [e, g')` with `[q, inner]` at `vt+2i`.

  Time `C·(l2wbvYatesLine+Σ_{keys}(inner+1))`. Correctness needs the link (math): under a good
  plan, the decoded cell gives `l2Raw ρ` of the key's requests (`l2bk_raw_eq`,
  `l2bk_comp_congr`).

Body (frame `[r, lay, B, d₁, rt, so, s, vt, g]`):
```
v9 := M(d₁+2) (dk) ; v10 := M(so+3) (sb) ; v10 := M(v10+s) (bd s) ; v11 := M(so+2) (ord) ;
v10 := M(v11+v10) (i) ; v11 := M(v9+15·i+5) (side word) ;
v12 := call raw [r, lay, d₁, rt, so, s, g] ; v13 := call roots [lay, v12, v11, M v12] ;
v14 := call outer [r, lay, B, d₁, so, s, vt, v13, M v13] ; return v14
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Lines of the cell work -/

/-- The root line: the raw table and the channel roots. -/
def l2wbvRootLine (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)

/-- The Yates line: outer transforms to every key, degree and start. -/
def l2wbvYatesLine (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  outer x hp*2*(4^(2*outer x hp)/2^l2Win x hp+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)),
      (2*mid x hp).choose a*binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*l2Win x hp/outer x hp))*
    selectorLowFullFoldCutoff (mid x hp)*(2*outer x hp+1)

theorem l2wbvCellWork_eq (x : OracleInst) (hp : 0 < x.p) :
    l2wbvCellWork x hp = l2wbvRootLine x hp+l2wbvYatesLine x hp := rfl

/-! ## Memory formats -/

/-- The index of a raw word: base-12 digits `3·normal+opposite`, sites in `finSumFinEquiv` order
(inner sites low). -/
def l2wbvRawIdx {M k : ℕ} (w : AlignedRawHalf M k) : ℕ :=
  ∑ i : Fin (M+k), (3*(w.1 (finSumFinEquiv.symm i)).val+(w.2 (finSumFinEquiv.symm i)).val)*12^i.val

/-- The index of an outer word: base-12 digits `3·normal+opposite`. -/
def l2wbvOuterIdx {k : ℕ} (o : LowRunOuterLetters k) : ℕ :=
  ∑ j : Fin k, (3*(o (.inl j)).val+(o (.inr j)).val)*12^j.val

/-- The bit of a low-run site: `inl j ↦ j`, `inr j ↦ M+j`. -/
def l2wbvSiteBit {M : ℕ} : LowRunSite M → ℕ := Sum.elim (fun j => j.val) (fun j => M+j.val)

/-- The mask of a channel (`< 4^M`). -/
def l2wbvChMask {M : ℕ} (ch : Finset (LowRunSite M)) : ℕ := ∑ i ∈ ch, 2^l2wbvSiteBit i

/-- The decoded shift index of the cell words. -/
def l2wbvShift (cw : List ℤ) : ℕ := (cw.getD 6 0).toNat

/-- The raw half of the cell words `cw` for blocks `blockL`, `blockR`. -/
def l2wbvCellRaw (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp)
    (cw : List ℤ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (hsh : l2wbvShift cw < plan.shiftsL.length*plan.shiftsR.length) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  l2bkRawAt x hp source plan (decide (cw.getD 7 0 = 1)) ((cw.getD 4 0).toNat*(x.n*x.n)) (cw.getD 5 0).toNat
    (finProdFinEquiv.symm ⟨l2wbvShift cw,hsh⟩).1 (finProdFinEquiv.symm ⟨l2wbvShift cw,hsh⟩).2
    (cw.getD 0 0).toNat (cw.getD 1 0).toNat blockL blockR

/-- The blocks named by the cell words. -/
def L2WBVBlocks (x : OracleInst) (hp : 0 < x.p) (cw : List ℤ)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) : Prop :=
  (siteMask blockL.val : ℤ) = cw.getD 2 0 ∧ (siteMask blockR.val : ℤ) = cw.getD 3 0

/-- The magnitude bound of the raw words. -/
def l2wbvRawBound (x : OracleInst) (hp : 0 < x.p) : ℕ := (x.p+1)^2*16^(mid x hp+outer x hp)

/-- The raw table of the cell words `cw` at `tb` (`mem tb = f`). -/
def L2WBVRawAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp)
    (cw : List ℤ) (mem : ℕ → ℤ) (live : Set ℤ) (tb f : ℕ) : Prop :=
  tb+1+12^(mid x hp+outer x hp) ≤ f ∧ mem tb = (f : ℤ) ∧
  oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) ∧
  (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ (l2wbvRawBound x hp : ℤ)) ∧
  ∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (hsh : l2wbvShift cw < plan.shiftsL.length*plan.shiftsR.length), L2WBVBlocks x hp cw blockL blockR →
    ∀ w, mem (tb+1+l2wbvRawIdx w) = l2wbvCellRaw x hp source plan cw blockL blockR hsh w

/-- The size of a roots table: outer words, channel masks, degrees `≤ 2M`. -/
def l2wbvRootsSize (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1)

/-- The channel roots of `raw` at `rb` (`mem rb = f`), for every channel. -/
def L2WBVRootsAt (x : OracleInst) (hp : 0 < x.p) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (mem : ℕ → ℤ) (live : Set ℤ) (rb f : ℕ) : Prop :=
  rb+1+l2wbvRootsSize x hp ≤ f ∧ mem rb = (f : ℤ) ∧ oracleLightDenseSpan live rb (1+l2wbvRootsSize x hp) ∧
  ∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
    deg < 2*mid x hp+1 →
    mem (rb+1+((l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch)*(2*mid x hp+1)+deg)) =
      (lowRunChannelRoot side raw ch o).coeff deg

/-- The common context of a bucket: plan, directory, residues and buckets, all below `e`. -/
def L2WBVCtx (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ) (π bd : ℕ → ℕ)
    (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  L2WPlanOut x hp hn source plan D ∧
  L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr ∧
  fr ≤ e₀ ∧ L2WBDirAt D mem live d₁ e₀ f₁ ∧ Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] ∧
  L2WBVPreAt x hp mem live pg fp ∧ f₁ ≤ pg ∧ fp ≤ rt ∧
  L2WBVResAt x source mem live rt f₁ e₁ ∧
  L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd

/-- The directory fields named by its header. -/
theorem l2wbDirAt_seg {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ}
    {d₁ e₀ f₁ m dk rk : ℕ} (h : L2WBDirAt D mem live d₁ e₀ f₁)
    (hs : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    oracleLightDenseSpan live d₁ 4 ∧ e₀ ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ e₀ ≤ dk ∧ dk+15*m ≤ f₁ ∧
      oracleLightDenseSpan live dk (15*m) := by
  obtain ⟨m',dk',rk',hS',a1,a2,a3,a4,a5,a6,-⟩ := h
  have a := hS' 1 (by simp); have b := hs 1 (by simp)
  have c := hS' 2 (by simp); have d := hs 2 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b c d
  have e1 : m' = m := by exact_mod_cast a.symm.trans b
  have e2 : dk' = dk := by exact_mod_cast c.symm.trans d
  subst e1 e2
  exact ⟨a1,a2,a3,a4,a5,a6⟩

theorem l2wbvCtx_bounds {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ}
    {live : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D) :
    gh.lay+11 ≤ e₀ ∧ e₀ ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ dk+15*m ≤ f₁ ∧ f₁ ≤ e₁ ∧ e₁ ≤ so ∧ so+4 ≤ e ∧
      ord+m ≤ e ∧ sb+ns+1 ≤ e := by
  obtain ⟨-,h2,-,h4,h5,h6,h7,-,-,-,h8,h9⟩ := h
  obtain ⟨-,a2,a3,-,a5,-⟩ := l2wbDirAt_seg h6 h7
  obtain ⟨r1,r2,-⟩ := h8
  obtain ⟨-,-,b3,b4,-,b6,-,-,b9,-⟩ := h9
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id h4
  omega

theorem l2wbvCtx_transport {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D)
    (hSame : ∀ z < e, mem' z = mem z) (hLive : live ⊆ live') :
    L2WBVCtx ps lim x hp hn source plan gh mem' live' r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D := by
  have hb := l2wbvCtx_bounds h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,p1,p2,p3,h8,h9⟩ := h
  have hr8 := h8
  obtain ⟨r1,r2,-⟩ := hr8
  refine ⟨frontierL2Bd_laidTransport h1 (fun z hz => hSame z (by omega)) hLive,h2,h3,
    l2wPlanAt_transport h4 (fun z hz => hSame z (by omega)) hLive,h5,
    l2wbDirAt_transport h6 (fun z hz => hSame z (by omega)) hLive,fun t ht => ?_,
    l2wbvPreAt_transport p1 (fun z hz => hSame z (by omega)) hLive,p2,p3,
    l2wbvResAt_transport h8 (fun z hz => hSame z (by omega)) hLive,
    l2wbvBuckets_transport h9 (by omega) hSame hLive⟩
  have : t < 4 := by simpa using ht
  rw [hSame _ (by omega)]; exact h7 t ht

/-! ## The procedures -/

/-- The raw table of bucket `s`, `[r, lay, d₁, rt, so, s, g] ↦ tb`. -/
structure L2WBVRaw (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s g : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D →
    s < ns → e ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),(d₁ : ℤ),(rt : ℤ),(so : ℤ),(s : ℤ),(g : ℤ),(pg : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ tb f : ℕ, ret = (tb : ℤ) ∧ g ≤ tb ∧ tb ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVRawAt x hp source plan
          (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) μ' live' tb f

/-- The channel roots of a raw table, `[lay, tb, side, e] ↦ rb`. -/
structure L2WBVRoots (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (tb e : ℕ) (w : ℤ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ tb →
    tb+1+12^(mid x hp+outer x hp) ≤ e → oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) →
    (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ (l2wbvRawBound x hp : ℤ)) →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ rb f : ℕ, ret = (rb : ℤ) ∧ e ≤ rb ∧ rb ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧
        ∀ raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ,
          (∀ a, mem (tb+1+l2wbvRawIdx a) = raw a) → L2WBVRootsAt x hp (decide (w = 1)) raw μ' live' rb f

/-- The outer transforms and the columns of bucket `s`, `[r, lay, B, d₁, so, s, vt, rb, e] ↦ g'`. -/
structure L2WBVOuter (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so eb m dk rk ns ord sb s vt rb e : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so eb m dk rk ns ord sb π bd D →
    s < ns → eb ≤ vt → vt+2*m ≤ rb → rb ≤ e →
    (∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (hsh : l2wbvShift (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) <
        plan.shiftsL.length*plan.shiftsR.length),
      L2WBVBlocks x hp (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) blockL blockR →
      L2WBVRootsAt x hp (decide ((l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))).getD 7 0 = 1))
        (l2wbvCellRaw x hp source plan (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s)))
          blockL blockR hsh) mem live rb e) →
    d+depth ≤ lim.depth →
    e+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
      scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (so : ℤ),(s : ℤ),(vt : ℤ),(rb : ℤ),(e : ℤ),(pg : ℤ)]
      mem live (C*(l2wbvYatesLine x hp+
        ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1)))
      fun ret μ' live' => ∃ g' : ℕ, ret = (g' : ℤ) ∧ e ≤ g' ∧
        g' ≤ e+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
          scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ g' ≤ z) →
          (∀ t, bd s ≤ t → t < bd (s+1) → z ≠ vt+2*π t ∧ z ≠ vt+2*π t+1) → μ' z = mem z) ∧
        ∀ t, bd s ≤ t → t < bd (s+1) →
          ((vt+2*π t : ℕ) : ℤ) ∈ live' ∧ ((vt+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
          L2WBVKeyDone x hp hn source plan D μ' live' dk vt (π t) e g'

/-! ## The parts -/

/-- (raw, native L) The raw table of a cell. -/
theorem frontierL2WBV_raw (ps : PlanStage) : Nonempty (L2WBVRaw ps) := by
  sorry

/-- (roots, native L) The channel roots of a raw table. -/
theorem frontierL2WBV_roots (ps : PlanStage) : Nonempty (L2WBVRoots ps) := by
  sorry

/-- (outer, native XL) Components, outer transforms, columns. -/
theorem frontierL2WBV_outer (ps : PlanStage) : Nonempty (L2WBVOuter ps) := by
  sorry

/-! ## Glue -/

def l2wbvCellBody (pRaw pRoots pOuter : ℕ) : Stmt :=
  .set 10 (M (v 3 +' k 2)) ;; .set 11 (M (v 5 +' k 3)) ;; .set 11 (M (v 11 +' v 6)) ;;
  .set 12 (M (v 5 +' k 2)) ;; .set 11 (M (v 12 +' v 11)) ;;
  .set 12 (M ((v 10 +' (k 15 *' v 11)) +' k 5)) ;;
  .call pRaw [v 0, v 1, v 3, v 4, v 5, v 6, v 8, v 9] 13 ;;
  .call pRoots [v 1, v 13, v 12, M (v 13)] 14 ;;
  .call pOuter [v 0, v 1, v 2, v 3, v 5, v 6, v 7, v 14, M (v 14), v 9] 15 ;; .set 0 (v 15)

def l2wbvCellLib {ps : PlanStage} (R : L2WBVRaw ps) (S : L2WBVRoots ps) (O : L2WBVOuter ps) (base : ℕ) :
    Program :=
  [l2wbvCellBody (base+1+R.entry) (base+1+(R.lib (base+1)).length+S.entry)
    (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length+O.entry)] ++
    R.lib (base+1) ++ S.lib (base+1+(R.lib (base+1)).length) ++
    O.lib (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)

theorem l2wbvCellLib_installed {ps : PlanStage} (R : L2WBVRaw ps) (S : L2WBVRoots ps) (O : L2WBVOuter ps)
    {P : Program} {base : ℕ} (h : Installed P base (l2wbvCellLib R S O base)) :
    P[base+0]? = some (l2wbvCellBody (base+1+R.entry) (base+1+(R.lib (base+1)).length+S.entry)
      (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length+O.entry)) ∧
    Installed P (base+1) (R.lib (base+1)) ∧
    Installed P (base+1+(R.lib (base+1)).length) (S.lib (base+1+(R.lib (base+1)).length)) ∧
    Installed P (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)
      (O.lib (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbvCellLib])]; simp [l2wbvCellLib],?_⟩
  set a := (R.lib (base+1)).length
  set b := (S.lib (base+1+a)).length
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := h (1+i) (by simp [l2wbvCellLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbvCellLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+i) (by simp [l2wbvCellLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,l2wbvCellLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 1+a+i-(0+1)-(R.lib (base+1)).length = i by simp only [a]; omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+b+i) (by simp [l2wbvCellLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,l2wbvCellLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

theorem l2wbvRootLine_pos (x : OracleInst) (hp : 0 < x.p) : 1 ≤ l2wbvRootLine x hp := by
  unfold l2wbvRootLine; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

set_option maxHeartbeats 16000000 in
/-- (glue) One bucket from the raw table, the channel roots and the outer part. -/
theorem frontierL2WBV_cell_of (ps : PlanStage) (hR : Nonempty (L2WBVRaw ps)) (hS : Nonempty (L2WBVRoots ps))
    (hO : Nonempty (L2WBVOuter ps)) : Nonempty (L2WBVCell ps) := by
  obtain ⟨R⟩ := hR
  obtain ⟨S⟩ := hS
  obtain ⟨O⟩ := hO
  obtain ⟨s1,k1,h1⟩ := R.scratch_poly
  obtain ⟨s2,k2,h2⟩ := S.scratch_poly
  obtain ⟨s3,k3,h3⟩ := O.scratch_poly
  obtain ⟨w1,l1,g1⟩ := R.word_poly
  obtain ⟨w2,l2,g2⟩ := S.word_poly
  obtain ⟨w3,l3,g3⟩ := O.word_poly
  refine ⟨{
    lib := l2wbvCellLib R S O
    entry := 0
    C := R.C+S.C+O.C+100
    depth := R.depth+S.depth+O.depth+1
    scratch := fun pars => R.scratch pars+S.scratch pars+O.scratch pars
    scratch_poly := ?_
    word := fun pars => R.word pars+S.word pars+O.word pars
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+s3+1+1,k1+k2+k3,fun pars => ?_⟩
    show R.scratch pars+S.scratch pars+O.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2+s3 by omega) (show k1 ≤ k1+k2+k3 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2+s3 by omega) (show k2 ≤ k1+k2+k3 by omega) pars
    have a3 := polyBound_mono (show s3 ≤ s1+s2+s3 by omega) (show k3 ≤ k1+k2+k3 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2+s3) (k1+k2+k3) pars
    have e2 := h2Q_polyBound_succ (s1+s2+s3+1) (k1+k2+k3) pars
    have := h1 pars; have := h2 pars; have := h3 pars
    omega
  · refine ⟨w1+w2+w3+1+1,l1+l2+l3,fun pars => ?_⟩
    show R.word pars+S.word pars+O.word pars ≤ _
    have a1 := polyBound_mono (show w1 ≤ w1+w2+w3 by omega) (show l1 ≤ l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w1+w2+w3 by omega) (show l2 ≤ l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w1+w2+w3 by omega) (show l3 ≤ l1+l2+l3 by omega) pars
    have e1 := h2Q_polyBound_succ (w1+w2+w3) (l1+l2+l3) pars
    have e2 := h2Q_polyBound_succ (w1+w2+w3+1) (l1+l2+l3) pars
    have := g1 pars; have := g2 pars; have := g3 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s
    vt g π bd D hLaid hLay hOut hPlan hfe hDir hSeg hPre hf1pg hfprt hRes hB hs hevt hvtg hDep hSp hsw hWd
  obtain ⟨hb0,hIR,hIS,hIO⟩ := l2wbvCellLib_installed R S O hInst
  have hCtx : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D :=
    ⟨hLaid,hLay,hOut,hPlan,hfe,hDir,hSeg,hPre,hf1pg,hfprt,hRes,hB⟩
  have hbd := l2wbvCtx_bounds hCtx
  obtain ⟨dsp,-,-,-,hdkf,dksp⟩ := l2wbDirAt_seg hDir hSeg
  have hB' := hB
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,-,-⟩ := hB'
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  have hbs : bd s < m := by have := b16 s hs; have := hbm (s+1) (by omega); omega
  set i := π (bd s) with hi
  have him : i < m := (b11 (bd s) hbs).2
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  -- the words read by the body
  have v_dk : mem (d₁+2) = (dk : ℤ) := by simpa using hSeg 2 (by simp)
  have l_dk : (d₁ : ℤ)+2 ∈ live := by have := dsp 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_sb : mem (so+3) = (sb : ℤ) := by simpa using b1 3 (by simp)
  have l_sb : (so : ℤ)+3 ∈ live := by have := b2 3 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_ord : mem (so+2) = (ord : ℤ) := by simpa using b1 2 (by simp)
  have l_ord : (so : ℤ)+2 ∈ live := by have := b2 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_bd : mem (sb+s) = (bd s : ℤ) := b13 s hs.le
  have l_bd : (sb : ℤ)+s ∈ live := by
    have := b10 s (by omega) (by omega); push_cast at this; exact this
  have v_i : mem (ord+bd s) = (i : ℤ) := (b11 (bd s) hbs).1
  have l_i : (ord : ℤ)+(bd s : ℕ) ∈ live := by
    have := b7 (bd s) (by omega) (by omega); push_cast at this; exact this
  have l_w : (dk : ℤ)+15*(i : ℕ)+5 ∈ live := by
    have := dksp (15*i+5) (by omega) (by omega); push_cast at this; rw [← add_assoc] at this; exact this
  set w := mem (dk+15*i+5) with hw
  have hcw7 : (l2wbvCellAt sh mem dk i).getD 7 0 = w := by simp [l2wbvCellAt,hw]
  -- the clocks
  have hWall : ((R.word (foldedScratchOracleTask.pars x)+S.word (foldedScratchOracleTask.pars x)+O.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hWd
  push_cast at hWall
  have n1 := Int.natCast_nonneg (R.word (foldedScratchOracleTask.pars x))
  have n2 := Int.natCast_nonneg (S.word (foldedScratchOracleTask.pars x))
  have n3 := Int.natCast_nonneg (O.word (foldedScratchOracleTask.pars x))
  have hWR : (R.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWS : (S.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWO : (O.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hd : d < lim.depth := by omega
  set X := ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t) with hX
  set Y := ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1) with hY
  have hSp' : g+X+(R.scratch (foldedScratchOracleTask.pars x)+S.scratch (foldedScratchOracleTask.pars x)+O.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  have hDep' : d+(R.depth+S.depth+O.depth+1) ≤ lim.depth := hDep
  have hrl := l2wbvRootLine_pos x hp
  have hTX : (R.C+S.C+O.C+100)*(l2wbvCellWork x hp+Y) =
      R.C*l2wbvRootLine x hp+S.C*l2wbvRootLine x hp+O.C*(l2wbvYatesLine x hp+Y)+
      (R.C*(l2wbvYatesLine x hp+Y)+S.C*(l2wbvYatesLine x hp+Y)+O.C*l2wbvRootLine x hp+
        100*(l2wbvCellWork x hp+Y)) := by rw [l2wbvCellWork_eq]; ring
  have hcw100 : 100 ≤ 100*(l2wbvCellWork x hp+Y) := by rw [l2wbvCellWork_eq]; omega
  -- the six reads
  refine IMeets.of_body hb0 ?_
  unfold l2wbvCellBody
  refine IEnds.setToThen (dk : ℤ) ⟨by lp_side [v_dk],by simp [Expr.val,Op.eval,frame]; rw [show ((d₁:ℤ)+2).toNat = d₁+2 by omega]; exact v_dk⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,l_dk]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (sb : ℤ) ⟨by lp_side [setLocal,v_sb],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+3).toNat = so+3 by omega]; exact v_sb⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_sb]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (bd s : ℤ) ⟨by lp_side [setLocal,v_bd],by simp [Expr.val,Op.eval,frame,setLocal,v_bd]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_bd]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (ord : ℤ) ⟨by lp_side [setLocal,v_ord],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+2).toNat = so+2 by omega]; exact v_ord⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_ord]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (i : ℤ) ⟨by lp_side [setLocal,v_i],by simp [Expr.val,Op.eval,frame,setLocal,v_i]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_i]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen w ⟨by lp_side [setLocal,hw],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((dk:ℤ)+15*(i:ℤ)+5).toNat = dk+15*i+5 by omega]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_w]) (by simp [Expr.cost]; omega) ?_
  -- raw
  have hRaw := R.spec (base+1) P hIR lim (d+1) x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk
    ns ord sb s g π bd D hCtx hs (by omega) (by omega) (by omega) hsw hWR
  refine IEnds.callToThen hRaw ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨tb,f₁',rfl,hgtb,htbf,hf1',hL1,hF1,hRawAt⟩
  have hk1 : ∀ z < g, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  have hRawAt' := hRawAt
  obtain ⟨ra1,ra2,ra3,ra5,ra4⟩ := hRawAt'
  have l_tb : ((tb : ℕ) : ℤ) ∈ live₁ := by simpa using ra3 0 (by norm_num) (by positivity)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hk1 z (by omega)) hL1
  have hf1'' : f₁' ≤ g+R.scratch (foldedScratchOracleTask.pars x) := hf1'
  have htbsp : tb+1 ≤ lim.space := by
    have a : g+R.scratch (foldedScratchOracleTask.pars x) ≤ lim.space := le_trans (by omega) hSp'
    calc tb+1 ≤ tb+1+12^(mid x hp+outer x hp) := Nat.le_add_right _ _
      _ ≤ f₁' := ra1
      _ ≤ g+R.scratch (foldedScratchOracleTask.pars x) := hf1''
      _ ≤ lim.space := a
  have v_tb : μ₁ tb = (f₁' : ℤ) := ra2
  -- roots
  have hRoots := S.spec (base+1+(R.lib (base+1)).length) P hIS lim (d+1) x hp source plan gh μ₁ live₁ tb f₁' w
    hLaid1 (by omega) ra1 ra3 ra5 (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hRoots ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal,v_tb]
  · simp [Expr.val,frame,setLocal,ra2]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_tb]
  rintro ret₂ μ₂ live₂ ⟨rb,f₂,rfl,hfrb,hrbf,hf2,hL2,hF2,hRootsAt⟩
  have hk2 : ∀ z < g, μ₂ z = mem z := fun z hz => by rw [hF2 z (Or.inl (by omega))]; exact hk1 z hz
  have hk2e : ∀ z < e, μ₂ z = mem z := fun z hz => hk2 z (by omega)
  have hCtx2 := l2wbvCtx_transport hCtx hk2e (hL1.trans hL2)
  have hcw : ∀ j < m, l2wbvCellAt sh μ₂ dk j = l2wbvCellAt sh mem dk j := fun j hj =>
    l2wbvCellAt_congr fun c hc => hk2e _ (by omega)
  have hinner : ∀ j < m, l2wbvInnerAt x hp μ₂ dk j = l2wbvInnerAt x hp mem dk j := fun j hj => by
    simp only [l2wbvInnerAt]; rw [hk2e _ (by omega)]
  have hX2 : ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp μ₂ dk (π t) = X :=
    Finset.sum_congr rfl fun t ht => by
      obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
      have := hbm (s+1) (by omega)
      exact hinner _ (b11 t (by omega)).2
  have hY2 : ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp μ₂ dk (π t)+1) = Y :=
    Finset.sum_congr rfl fun t ht => by
      obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
      have := hbm (s+1) (by omega)
      rw [hinner _ (b11 t (by omega)).2]
  have hRoots2 : ∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (hsh' : l2wbvShift (l2wbvCellAt sh μ₂ dk (π (bd s))) < sh),
      L2WBVBlocks x hp (l2wbvCellAt sh μ₂ dk (π (bd s))) blockL blockR →
      L2WBVRootsAt x hp (decide ((l2wbvCellAt sh μ₂ dk (π (bd s))).getD 7 0 = 1))
        (l2wbvCellRaw x hp source plan (l2wbvCellAt sh μ₂ dk (π (bd s))) blockL blockR hsh') μ₂ live₂ rb f₂ := by
    rw [← hi,hcw i him,hcw7]
    intro blockL blockR hsh' hbl
    exact hRootsAt _ (ra4 blockL blockR hsh' hbl)
  have l_rb : ((rb : ℕ) : ℤ) ∈ live₂ := by
    obtain ⟨-,-,sp,-⟩ := hRootsAt _ (fun a => rfl)
    simpa using sp 0 (by norm_num) (by positivity)
  have v_rb : μ₂ rb = (f₂ : ℤ) := (hRootsAt _ (fun a => rfl)).2.1
  have hrbf2 : rb+1 ≤ f₂ := by have := (hRootsAt _ (fun a => rfl)).1; omega
  -- outer
  have hOuter := O.spec (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)
    P hIO lim (d+1) x hp hn source plan gh μ₂ live₂ r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s vt rb f₂ π bd D
    hCtx2 hs hevt (by omega) (by omega) hRoots2 (by omega) (by rw [hX2]; omega) hsw hWO
  rw [hY2] at hOuter
  refine IEnds.callToThen hOuter ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal,v_rb]
  · simp [Expr.val,frame,setLocal,v_rb]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_rb]
  rintro ret₃ μ₃ live₃ ⟨g',rfl,hf2g',hg',hL3,hF3,hDone⟩
  rw [hX2] at hg'
  refine IEnds.setTo (g' : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  refine ⟨g',by simp [frame,setLocal],by omega,by omega,hL1.trans (hL2.trans hL3),fun z hz hn' => ?_,
    fun t a b' => ?_⟩
  · show μ₃ z = mem z
    rcases hz with hz|hz
    · rw [hF3 z (Or.inl (by omega)) hn',hF2 z (Or.inl (by omega)),hF1 z (Or.inl hz)]
    · rw [hF3 z (Or.inr hz) hn',hF2 z (Or.inr (by omega)),hF1 z (Or.inr (by omega))]
  · obtain ⟨c1,c2,c3⟩ := hDone t a b'
    exact ⟨c1,c2,l2wbvKeyDone_mono c3 (by omega) le_rfl subset_rfl fun z _ => rfl⟩

/-- `frontierL2WBV_cell` from the three parts. -/
theorem frontierL2WBV_cell_done : type_of% @frontierL2WBV_cell :=
  fun ps => frontierL2WBV_cell_of ps (frontierL2WBV_raw ps) (frontierL2WBV_roots ps) (frontierL2WBV_outer ps)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_cell_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawDiv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw table: the division procedure `[a, dv] ↦ a/dv`

Repeated addition: `q := 0`; if `dv ≠ 0`, `acc := dv` and while `acc < a+1`, `q += 1`,
`acc += dv`. Time `14·(a/dv)+20`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- Division `[a, dv] ↦ a/dv` (`0` if `dv = 0`). -/
def l2wbvDivBody : Stmt :=
  .set 2 (k 0) ;;
  .ite (.eq (v 1) (k 0)) .skip
    (.set 3 (v 1) ;; .while (.lt (v 3) (v 0 +' k 1)) (.set 2 (v 2 +' k 1) ;; .set 3 (v 3 +' v 1))) ;;
  .set 0 (v 2)

/-- The clock of the division. -/
def l2wbvDivTime (q : ℕ) : ℕ := 14*q+20

theorem l2wbv_div_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2wbvDivBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {a dv : ℕ} (hw : ((a+dv+1 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(dv : ℤ)] μ r (l2wbvDivTime (a/dv))
      fun ret μ' r' => ret = ((a/dv : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
  have h1 : (1 : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  have hW : ∀ z : ℕ, z ≤ a+dv+1 → |(z : ℤ)| ≤ lim.word := fun z hz => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hz) hw
  set σ0 : State := ⟨frame [(a : ℤ),(dv : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = a := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = dv := by simp [hσ0,frame]
  unfold l2wbvDivBody l2wbvDivTime
  refine IEnds.setThen 0 (by simpa [Expr.Safe] using h0) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ0 with loc := Function.update σ0.loc 2 0 } with hσ1
  have g0 : σ1.loc 0 = a := by simp [hσ1,f0]
  have g1 : σ1.loc 1 = dv := by simp [hσ1,f1]
  have g2 : σ1.loc 2 = 0 := by simp [hσ1]
  refine IEnds.seq (14*(a/dv)+16)
    (Q₁ := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 2 = ((a/dv : ℕ) : ℤ)) ?_ ?_
    (by simp only [Expr.cost]; omega)
  · refine IEnds.ite ⟨trivial,by simpa [Expr.Safe] using h0⟩ ⟨trivial,trivial⟩ ?_ ?_
      (by simp only [Cond.cost,Expr.cost]; omega)
    · intro hc
      have hdv : dv = 0 := by
        have : σ1.loc 1 = 0 := by simpa [Cond.Holds,Expr.val] using hc
        rw [g1] at this; exact_mod_cast this
      refine IEnds.skip ⟨rfl,rfl,?_⟩
      rw [g2,hdv]; simp
    · intro hc
      have hdv : dv ≠ 0 := by
        intro h0'; apply hc; simp [Cond.Holds,Expr.val,g1,h0']
      have hdv1 : 1 ≤ dv := Nat.one_le_iff_ne_zero.mpr hdv
      have hq := Nat.lt_mul_div_succ a (show 0 < dv by omega)
      have hq' := Nat.div_mul_le_self a dv
      refine IEnds.seq 2 (Q₁ := fun σ' r' => σ' = { σ1 with loc := Function.update σ1.loc 3 dv } ∧ r' = r)
        (IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp [Expr.val,g1],rfl⟩) ?_
        (by simp only [Cond.cost,Expr.cost]; omega)
      rintro σ2 r2 ⟨rfl,hr2⟩
      rw [hr2]
      have hWh := IEnds.while (lim := lim) (P := P) (d := d)
        (c := .lt (v 3) (v 0 +' k 1)) (s := .set 2 (v 2 +' k 1) ;; .set 3 (v 3 +' v 1))
        (σ := { σ1 with loc := Function.update σ1.loc 3 dv }) (r := r)
        (Q := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 2 = ((a/dv : ℕ) : ℤ))
        (fun j σ r' => σ.mem = μ ∧ r' = r ∧ σ.loc 0 = a ∧ σ.loc 1 = dv ∧ σ.loc 2 = j ∧
          σ.loc 3 = (((j+1)*dv : ℕ) : ℤ) ∧ j ≤ a/dv) (a/dv) 8
        ⟨by simp [hσ1,hσ0],rfl,by simp [g0],by simp [g1],by simp [g2],by simp,Nat.zero_le _⟩ ?_ ?_
      · refine hWh.mono ?_ (fun _ _ h => h)
        simp only [Cond.cost,Expr.cost]
        omega
      · rintro j σ r' hj ⟨hm,hr,e0,e1,e2,e3,-⟩
        have hle : (j+1)*dv ≤ a := (Nat.le_div_iff_mul_le (by omega)).mp (show j+1 ≤ a/dv by omega)
        have hj1 : j+1 ≤ a := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
        refine ⟨⟨trivial,⟨trivial,by simpa [Expr.Safe] using h1,?_⟩⟩,?_,
          by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
        · simp only [Expr.val,Op.eval,e0]
          exact_mod_cast hW (a+1) (by omega)
        · simp only [Cond.Holds,Expr.val,Op.eval,e0,e3]
          exact_mod_cast (show (j+1)*dv < a+1 by omega)
        · refine IEnds.seq 4 (Q₁ := fun σ' r'' => σ' = { σ with loc := Function.update σ.loc 2 ((j : ℤ)+1) } ∧ r'' = r')
            (IEnds.set ⟨trivial,by simpa [Expr.Safe] using h1,?_⟩
              (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega)
              ⟨by simp [Expr.val,Op.eval,e2],rfl⟩) ?_ (by omega)
          · simp only [Expr.val,Op.eval,e2]
            exact_mod_cast hW (j+1) (by omega)
          rintro σ3 r3 ⟨rfl,hr3⟩
          rw [hr3]
          refine IEnds.set ⟨trivial,trivial,?_⟩ (by simp [OracleNativeExpressionReads])
            (by simp only [Expr.cost]; omega) ⟨by simp [hm],hr,?_⟩
          · simp only [Expr.val,Op.eval,Function.update_apply,e3,e1]
            simp only [show (3 : ℕ) ≠ 2 by omega,ite_false]
            exact_mod_cast hW ((j+1)*dv+dv) (by omega)
          · refine ⟨?_,?_,?_,?_,by omega⟩ <;>
              simp [Expr.val,Op.eval,Function.update_apply,e3,e1,e0,e2] <;> push_cast <;> ring
      · rintro σ r' ⟨hm,hr,e0,e1,e2,e3,hjn⟩
        refine ⟨⟨trivial,⟨trivial,by simpa [Expr.Safe] using h1,?_⟩⟩,?_,
          by simp [OracleNativeConditionReads,OracleNativeExpressionReads],hm,hr,e2⟩
        · simp only [Expr.val,Op.eval,e0]
          exact_mod_cast hW (a+1) (by omega)
        · simp only [Cond.Holds,Expr.val,Op.eval,e0,e3,not_lt]
          exact_mod_cast (show a+1 ≤ (a/dv+1)*dv by nlinarith)
  · rintro σ' r' ⟨hm,hr,e2⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ?_
    simp [Expr.val,e2,hm,hr]

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wbv_div_imeets

end

/-! ### merged from `FrontierL2_Build_BKVecRaw` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the raw table `frontierL2WBV_raw`

`frontierL2WBV_raw_of` proves `type_of% @frontierL2WBV_raw` from four native parts and one math
part. The cell words `cw = l2wbvCellAt sh mem dk i` (`i = π (bd s)`) sit at `cb = dk+15·i`:
`bandL = M cb`, `bandR = M (cb+1)`, the masks `M (cb+2)`, `M (cb+3)`, `run = M (cb+4)`,
`w = M (cb+5)` (side `w = 1`), `slab = M (cb+10)`, `copy = M (cb+11)`.

`l2bkRawAt` is rewritten (`l2bkRawAt_eq_fill`) as `l2wbvFillRaw` of a single band:
`l2bkBand q side (if side then bandR else bandL)`.

Parts:
* **div** `[a, dv] ↦ a/dv` (`0` if `dv = 0`), time `O(a/dv+1)`. Proved here.
* **bands** `[lay, rt, sc, B, w, bL, bR, slab, g] ↦ bt` (native L). The Walsh-transformed
  physical band `walshTransformBand (l2bkBand (slab·n²) (w = 1) (w = 1 ? bR : bL))` of every good
  block, addressed by catalog rank `ρ` (`l2wSorted`), `B·4^W` words (`L2WBVBandTabAt`).
* **gates** `[lay, g1, sc, B, w, i, j, g] ↦ gt` (native M). The first-accept route gate
  `l2wbvGate` of every good block and middle half, `B·2^M` words (`L2WBVGateTabAt`).
* **fill** `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g] ↦ tb` (native L). The
  `12^W` raw words `l2wbvFillRaw` (`L2WBVFillAt`): decode `a`, run test, regional crop, private
  block, binary search for its rank, normal bits, `Γ.1`/`Γ.2` addresses, translated band read,
  gate.
* **key** (math, S/M) `frontierL2WBV_rawKey`: the key's cell words are naturals and
  `copy < 4^M·sh`.

Body (frame `[r, lay, d₁, rt, so, s, g, pg]`):
```
v8 := M(d₁+2) (dk) ; v9 := M(so+3) ; v9 := M(v9+s) ; v10 := M(so+2) ; v9 := M(v10+v9) (i) ;
v9 := v8+15·v9 (cb) ; v10..v12 := M(pg+1..3) (g1, g2, sc) ; v13 := M(r+4) (B) ;
v14 := M(lay+10) ; v14 := M(v14+12) (free) ; v15 := M v14 (#L) ; v16 := M(v14+1) (#R) ;
v17 := v15·v16 (sh) ; v18 := div [M(cb+11), v17] ; v18 := M(cb+11)-v18·v17 (shift) ;
v19 := div [v18, v16] (i) ; v20 := v18-v19·v16 (j) ;
v21 := bands [...] ; v22 := gates [..., M v21] ; v23 := fill [..., M v22] ; return v23
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Formats -/

/-- The Walsh index of a bit vector. -/
abbrev l2wbvWI {n : ℕ} (b : Fin n → Bool) : ℕ := (walshWordIndex n b).val

/-- The size of a band table: good blocks × normal bits × frequencies × middles. -/
def l2wbvBandSize (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  pcB x hp*(4^outer x hp*4^mid x hp)

/-- The index of a band word: rank `ρ`, normal bits, frequency, middle pair. -/
def l2wbvBandIdx {M k : ℕ} (ρ : ℕ) (nb f : Fin k → Bool) (h : FoldMiddle M) : ℕ :=
  ((ρ*2^k+l2wbvWI nb)*2^k+l2wbvWI f)*4^M+(l2wbvWI h.1+2^M*l2wbvWI h.2)

/-- The transformed band `walshTransformBand band` of every good block at `bt` (`mem bt = f`). -/
def L2WBVBandTabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (mem : ℕ → ℤ) (live : Set ℤ) (bt f : ℕ) :
    Prop :=
  bt+1+l2wbvBandSize x hp ≤ f ∧ mem bt = (f : ℤ) ∧ oracleLightDenseSpan live bt (1+l2wbvBandSize x hp) ∧
  (∀ c < l2wbvBandSize x hp, |mem (bt+1+c)| ≤ ((2^outer x hp : ℕ) : ℤ)) ∧
  ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
    ∀ (nb fq : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
      mem (bt+1+l2wbvBandIdx ρ nb fq h) = walshTransformBand band Q nb fq h

/-- The first-accept route gate of block `Q` at the middle half `h` (side `side`, translation
`ti`), as in `walshRegionalSourceGatedBand`. -/
def l2wbvGate (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (side : Bool) (ti : ℕ)
    (Q : WalshBandBlock (mid x hp) (outer x hp)) (h : Fin (mid x hp) → Bool) : Bool :=
  let shifts := if side then plan.shiftsR else plan.shiftsL
  let cap := if side then plan.capR else plan.capL
  decide (routeTranslation shifts
    (fun q shift => walshRegionalTranslationGood (pcΓ x hp).1 Q plan.regions plan.sites cap
      (walshVectorEquiv (mid x hp) q) shift)
    ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti)

/-- The gates of every good block at `gt` (`mem gt = f`): word `ρ·2^M+WI h` is `0/1`. -/
def L2WBVGateTabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (ti : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (gt f : ℕ) : Prop :=
  gt+1+pcB x hp*2^mid x hp ≤ f ∧ mem gt = (f : ℤ) ∧ oracleLightDenseSpan live gt (1+pcB x hp*2^mid x hp) ∧
  (∀ c < pcB x hp*2^mid x hp, mem (gt+1+c) = 0 ∨ mem (gt+1+c) = 1) ∧
  ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
    ∀ h : Fin (mid x hp) → Bool,
      mem (gt+1+(ρ*2^mid x hp+l2wbvWI h)) = if l2wbvGate x hp plan side ti Q h then 1 else 0

/-- The raw half of one band: `l2bkRawAt` with the band of the side. -/
def l2wbvFillRaw (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let runZ : ℤ := (run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  let pair := deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2 band band
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j runZ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) blockL).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) blockR).symm
  if side then fun a => raw.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => raw.1 (a.1 ∘ eL,a.2 ∘ eR)

/-- The filled raw table at `tb` (`mem tb = f`). -/
def L2WBVFillAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (mL mR : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (tb f : ℕ) : Prop :=
  tb+1+12^(mid x hp+outer x hp) ≤ f ∧ mem tb = (f : ℤ) ∧
  oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) ∧
  (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ)) ∧
  ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
    siteMask blockL.val = mL → siteMask blockR.val = mR →
    ∀ a, mem (tb+1+l2wbvRawIdx a) = l2wbvFillRaw x hp plan band (decide (w = 1)) run i j blockL blockR a

/-- `l2bkRawAt` uses only the band of its side. -/
theorem l2bkRawAt_eq_fill (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (plan : Plan x hp) (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR =
      l2wbvFillRaw x hp plan (l2bkBand x hp source q side (if side then bandR else bandL)) side run i j
        blockL blockR := by
  unfold l2bkRawAt l2wbvFillRaw
  cases side <;> simp only [walshRegionalSourceGatedOperands,Bool.false_eq_true,ite_false,ite_true]

/-! ## The parts -/

/-- The band tables of a cell, `[lay, rt, sc, B, w, bL, bR, slab, g] ↦ bt`. -/
structure L2WBVRawBands (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rt f₁ e₁ sc top g : ℕ) (w : ℤ) (bL bR slab : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVResAt x source mem live rt f₁ e₁ → e₁ ≤ g →
    L2WSortedAt x hp mem live sc top → top ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(rt : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ bt f : ℕ, ret = (bt : ℤ) ∧ g ≤ bt ∧ bt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVBandTabAt x hp
          (l2bkBand x hp source (slab*(x.n*x.n)) (decide (w = 1)) (if w = 1 then bR else bL)) μ' live' bt f

/-- The gate tables of a cell, `[lay, g1, sc, B, w, i, j, g] ↦ gt`. -/
structure L2WBVRawGates (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (g1 sc top g : ℕ) (w : ℤ) (i j : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WGamma1At x hp mem live g1 top → L2WSortedAt x hp mem live sc top → top ≤ g →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(g1 : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ gt f : ℕ, ret = (gt : ℤ) ∧ g ≤ gt ∧ gt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) μ' live' gt f

/-- The raw words of a cell, `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g] ↦ tb`. -/
structure L2WBVRawFill (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (band : WalshBandTransform ℤ (mid x hp) (outer x hp))
      (g1 g2 sc top bt fb gt fg g : ℕ) (w : ℤ) (run i j mL mR : ℕ)
      (hi : i < plan.shiftsL.length) (hj : j < plan.shiftsR.length),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WGamma1At x hp mem live g1 top → L2WGammaAt x hp mem live g2 top →
    L2WSortedAt x hp mem live sc top → top ≤ g →
    L2WBVBandTabAt x hp band mem live bt fb → fb ≤ g →
    L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg → fg ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),
        (i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ tb f : ℕ, ret = (tb : ℤ) ∧ g ≤ tb ∧ tb ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVFillAt x hp plan band w run ⟨i,hi⟩ ⟨j,hj⟩ mL mR μ' live' tb f

/-- (key, math S/M) The key's cell words are naturals and its copy word is below `4^M·sh`. -/
theorem frontierL2WBV_rawKey {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ}
    {live : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D)
    {i : ℕ} (hi : i < m) :
    (∀ t < 15, ∃ c : ℕ, mem (dk+15*i+t) = c) ∧
    ∃ c : ℕ, mem (dk+15*i+11) = c ∧ c < 4^mid x hp*(plan.shiftsL.length*plan.shiftsR.length) := by
  sorry

/-- (bands, native L) -/
theorem frontierL2WBV_rawBands (ps : PlanStage) : Nonempty (L2WBVRawBands ps) := by
  sorry

/-- (gates, native M) -/
theorem frontierL2WBV_rawGates (ps : PlanStage) : Nonempty (L2WBVRawGates ps) := by
  sorry

/-- (fill, native L) -/
theorem frontierL2WBV_rawFill (ps : PlanStage) : Nonempty (L2WBVRawFill ps) := by
  sorry

/-- (poly, math S) The table sizes are polynomial. -/
theorem frontierL2WBV_rawPoly : ∃ s k : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    16^(mid x hp+outer x hp) ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBands` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the band tables `frontierL2WBV_rawBands`

The band source of the cell does not depend on the good block `Q`, only on its sorted rank `ρ`
(`l2wSorted[ρ] = mask Q`): the physical rank of `(Q,nb,a)` is `WI a + 2^k·(WI nb + 2^k·ρ)`
(`selectorPhysicalSortedSuffixRank`), the outer address is `r = band·(B·4^k) + rank`,
`(j, col) = (r / side, r % side)`, the middle code is `WI h.2 + 2^M·WI h.1 = (t - slab·s)·p + z`,
and the 0/1 source compares `z` with the residue table `R` (`rt+1+…`).

Parts (all `sorry`, to be filled by `FrontierL2_Build_BKVecRawBands*`):
* **src** (native L) `[lay, rt, B, w, bL, bR, slab, g] ↦ st`: the `B·4^k·4^M` 0/1 words
  `l2wbvSrcVal` at `st+1+l2wbvBandIdx ρ nb a h` (`L2WBVSrcTabAt`).
* **fwht** (native L) `[lay, st, B, g] ↦ st` (in place over the `a` axis, stride `4^M`, `k` butterfly
  stages; reuse `walshButterflyStage_meets`): `L2WBVSrcTabAt v` ⇒ table of `∑ a, binaryWalsh a f·v`.
* **math** `l2wbvSrcVal` = `l2bkBand` at good `Q` (`l2wbv_bandSrc_eq`), and the bound `2^k`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The 0/1 band source by sorted rank `ρ`, from the residue function `R` (row-major `BC` then `AC`
residues). `side = oracleUnitSide p`, `width = B·4^k`. -/
def l2wbvSrcVal (x : OracleInst) (hp : 0 < x.p) (R : ℕ → ℤ) (slab : ℕ) (right : Bool) (band : ℕ)
    (ρ : ℕ) (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)) : ℤ :=
  let r := band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ))
  let side := oracleUnitSide x.p
  let mc := l2wbvWI h.2+2^mid x hp*l2wbvWI h.1
  let inner := min x.s (x.n-slab*x.s)
  if r < x.n*side ∧ mc < inner*x.p then
    let j := r/side
    let col := r%side
    let t := slab*x.s+mc/x.p
    let z : ℤ := ((mc%x.p : ℕ) : ℤ)
    if right then
      if z = (-R (x.n*x.n+(j*x.n+t))-((side*col : ℕ) : ℤ))%(x.p : ℤ) then 1 else 0
    else
      if z = (R (j*x.n+t)+(col : ℤ))%(x.p : ℤ) then 1 else 0
  else 0

/-- A table of values `v (ρ,nb,a,h)` of absolute value `≤ bd` at `bt` (`mem bt = f`). -/
def L2WBVSrcTabAt (x : OracleInst) (hp : 0 < x.p)
    (v : ℕ → (Fin (outer x hp) → Bool) → (Fin (outer x hp) → Bool) → FoldMiddle (mid x hp) → ℤ)
    (bd : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bt f : ℕ) : Prop :=
  bt+1+l2wbvBandSize x hp ≤ f ∧ mem bt = (f : ℤ) ∧
  oracleLightDenseSpan live bt (1+l2wbvBandSize x hp) ∧
  (∀ c < l2wbvBandSize x hp, |mem (bt+1+c)| ≤ (bd : ℤ)) ∧
  ∀ ρ < pcB x hp, ∀ (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
    mem (bt+1+l2wbvBandIdx ρ nb a h) = v ρ nb a h

/-- The two words before the table hold `M` and `k`. -/
def L2WBVMetaAt (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ) (bt : ℕ) : Prop :=
  2 ≤ bt ∧ mem (bt-2) = (mid x hp : ℤ) ∧ mem (bt-1) = (outer x hp : ℤ) ∧
    (((bt-2 : ℕ) : ℤ)) ∈ live ∧ (((bt-1 : ℕ) : ℤ)) ∈ live

/-- Part src. -/
structure L2WBVBandSrc (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rt f₁ e₁ g : ℕ) (w : ℤ) (bL bR slab : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVResAt x source mem live rt f₁ e₁ → e₁ ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(rt : ℤ),(pcB x hp : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ bt f : ℕ, ret = (bt : ℤ) ∧ g ≤ bt ∧ bt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (l2wbvSrcVal x hp (fun c => mem (rt+1+c)) slab (decide (w = 1)) (if w = 1 then bR else bL))
          1 μ' live' bt f ∧ L2WBVMetaAt x hp μ' live' bt

/-- Part fwht: in place over the `a` axis, `[lay, bt, B, g] ↦ 0`, with scratch `g…`. -/
structure L2WBVBandFwht (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (v : ℕ → (Fin (outer x hp) → Bool) → (Fin (outer x hp) → Bool) → FoldMiddle (mid x hp) → ℤ)
      (bt f g : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVSrcTabAt x hp v 1 mem live bt f → L2WBVMetaAt x hp mem live bt → f ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(bt : ℤ),(pcB x hp : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ret = 0 ∧ live ⊆ live' ∧
        (∀ z, (z < bt ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (fun ρ nb fq h => ∑ a : Fin (outer x hp) → Bool, binaryWalsh a fq * v ρ nb a h)
          (2^outer x hp) μ' live' bt f

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsFwhtMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the strided in-place Walsh stage semantics

The table at `base` has the words `(c·2^k+f)·S+h` (`c < N`, `f < 2^k`, `h < S`, `S = 4^M`). Stage
`s` (width `W = 2^s·S`, `N·2^(k-s-1)` blocks) pairs `f` with `f+2^s` inside blocks of `2^(s+1)`
frequencies. After `s` stages the word is the block value `wbvN s (inp c h) (f/2^s) (f%2^s)`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- `walshBlockValue` with a natural frequency (zero out of range). -/
def wbvN (s : ℕ) (inp : ℕ → ℤ) (blk f : ℕ) : ℤ :=
  if h : f < 2^s then walshBlockValue s inp blk ⟨f,h⟩ else 0

theorem wbvN_zero (inp : ℕ → ℤ) (blk f : ℕ) (hf : f < 1) : wbvN 0 inp blk f = inp blk := by
  have : f = 0 := by omega
  subst this
  simp [wbvN]

theorem wbvN_step_low (s : ℕ) (inp : ℕ → ℤ) (q r : ℕ) (hr : r < 2^s) :
    wbvN (s+1) inp q r = wbvN s inp (2*q) r+wbvN s inp (2*q+1) r := by
  have h1 : r < 2^(s+1) := by rw [pow_succ]; omega
  have := walshBlockValue_step s inp q ⟨r,hr⟩ false
  simp only [wbvN,dif_pos hr,dif_pos h1]
  simpa using this

theorem wbvN_step_high (s : ℕ) (inp : ℕ → ℤ) (q r : ℕ) (hr : r < 2^s) :
    wbvN (s+1) inp q (r+2^s) = wbvN s inp (2*q) r-wbvN s inp (2*q+1) r := by
  have h1 : r+2^s < 2^(s+1) := by rw [pow_succ]; omega
  have := walshBlockValue_step s inp q ⟨r,hr⟩ true
  simp only [wbvN,dif_pos hr,dif_pos h1]
  simpa using this

/-- The strided stage semantics. -/
def FwhtSem (base k S N : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (s : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ c < N, ∀ f < 2^k, ∀ h < S, mem (base+(c*2^k+f)*S+h) = wbvN s (inp c h) (f/2^s) (f%2^s)

theorem fwhtSem_initial {base k S N : ℕ} {inp : ℕ → ℕ → ℕ → ℤ} {mem : ℕ → ℤ}
    (h : ∀ c < N, ∀ f < 2^k, ∀ h < S, mem (base+(c*2^k+f)*S+h) = inp c h f) :
    FwhtSem base k S N inp 0 mem := by
  intro c hc f hf hh hhS
  rw [h c hc f hf hh hhS]
  simp only [pow_zero,Nat.div_one,Nat.mod_one]
  rw [wbvN_zero _ _ _ (by omega)]

/-- One stage: the pair formulas of `walshButterflyStage_meets` give the next semantics. -/
theorem fwhtSem_step {base k S N s : ℕ} {inp : ℕ → ℕ → ℕ → ℤ} {mem out : ℕ → ℤ} (hs : s < k)
    (hS : 0 < S) (h : FwhtSem base k S N inp s mem)
    (pairs : ∀ b < N*2^(k-s-1), ∀ j < 2^s*S,
      out (base+b*(2*(2^s*S))+j) = mem (base+b*(2*(2^s*S))+j)+mem (base+b*(2*(2^s*S))+2^s*S+j) ∧
      out (base+b*(2*(2^s*S))+2^s*S+j) =
        mem (base+b*(2*(2^s*S))+j)-mem (base+b*(2*(2^s*S))+2^s*S+j)) :
    FwhtSem base k S N inp (s+1) out := by
  intro c hc f hf hh hhS
  have hk : 2^k = 2^(s+1)*2^(k-s-1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2^s := by positivity
  have hq : f/2^(s+1) < 2^(k-s-1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [mul_comm]; exact hk ▸ hf
  set q := f/2^(s+1) with hqdef
  set r := f%2^(s+1) with hrdef
  have hfqr : f = q*2^(s+1)+r := by rw [hqdef,hrdef]; exact (Nat.div_add_mod' f _).symm
  have hr2 : r < 2^(s+1) := Nat.mod_lt _ (by positivity)
  have h2s : 2^(s+1) = 2*2^s := by rw [pow_succ]; ring
  set W := 2^s*S with hW
  set b := c*2^(k-s-1)+q with hb
  have hbN : b < N*2^(k-s-1) := by
    have : (c+1)*2^(k-s-1) ≤ N*2^(k-s-1) := Nat.mul_le_mul_right _ hc
    nlinarith
  have hdm : ∀ a t : ℕ, (a*2^s+t)/2^s = a+t/2^s ∧ (a*2^s+t)%2^s = t%2^s := fun a t =>
    ⟨by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.add_comm],by rw [Nat.add_comm,Nat.add_mul_mod_self_right]⟩
  have hmem : ∀ f' < 2^k, mem (base+(c*2^k+f')*S+hh) = wbvN s (inp c hh) (f'/2^s) (f'%2^s) :=
    fun f' hf' => h c hc f' hf' hh hhS
  have hfr : f = (2*q)*2^s+r := by rw [hfqr,h2s]; ring
  have hlt : ∀ t < 2^s, q*2^(s+1)+t+2^s < 2^k := by
    intro t ht
    have : (q+1)*2^(s+1) ≤ 2^(k-s-1)*2^(s+1) := Nat.mul_le_mul_right _ hq
    rw [hk]; nlinarith
  have hP := pairs b hbN
  by_cases hlo : r < 2^s
  · have hj : r*S+hh < W := by
      have : (r+1)*S ≤ 2^s*S := Nat.mul_le_mul_right _ hlo
      nlinarith
    obtain ⟨p1,-⟩ := hP (r*S+hh) hj
    have eL : base+(c*2^k+f)*S+hh = base+b*(2*W)+(r*S+hh) := by
      rw [hfqr,hk]; simp only [hb,hW,h2s]; ring
    have eR : base+(c*2^k+(f+2^s))*S+hh = base+b*(2*W)+W+(r*S+hh) := by
      rw [hfqr,hk]; simp only [hb,hW,h2s]; ring
    have hfR : f+2^s < 2^k := by rw [hfqr]; exact hlt r hlo
    have vL := hmem f hf
    have vR := hmem (f+2^s) hfR
    rw [eL] at vL
    rw [eR] at vR
    have hfs : f = (2*q)*2^s+r := hfr
    have d1 := hdm (2*q) r
    have d2 := hdm (2*q+1) r
    rw [show f+2^s = (2*q+1)*2^s+r by rw [hfs]; ring,d2.1,d2.2] at vR
    rw [hfs,d1.1,d1.2] at vL
    rw [Nat.div_eq_of_lt hlo,Nat.mod_eq_of_lt hlo] at vL vR
    simp only [Nat.add_zero] at vL vR
    have hstep := wbvN_step_low s (inp c hh) q r hlo
    rw [hstep,← vL,← vR]
    have := p1
    rw [show base+(c*2^k+f)*S+hh = base+b*(2*W)+(r*S+hh) from eL]
    simpa [add_assoc] using this
  · obtain ⟨t,ht⟩ : ∃ t, r = t+2^s := ⟨r-2^s, by omega⟩
    have htl : t < 2^s := by omega
    have hj : t*S+hh < W := by
      have : (t+1)*S ≤ 2^s*S := Nat.mul_le_mul_right _ htl
      nlinarith
    obtain ⟨-,p2⟩ := hP (t*S+hh) hj
    have eR : base+(c*2^k+f)*S+hh = base+b*(2*W)+W+(t*S+hh) := by
      rw [hfqr,hk,ht]; simp only [hb,hW,h2s]; ring
    have eL : base+(c*2^k+(q*2^(s+1)+t))*S+hh = base+b*(2*W)+(t*S+hh) := by
      rw [hk]; simp only [hb,hW,h2s]; ring
    have hfL : q*2^(s+1)+t < 2^k := by have := hlt t htl; omega
    have vL := hmem (q*2^(s+1)+t) hfL
    have vR := hmem f hf
    rw [eL] at vL
    rw [eR] at vR
    have d1 := hdm (2*q) t
    have d2 := hdm (2*q+1) t
    rw [show q*2^(s+1)+t = (2*q)*2^s+t by rw [h2s]; ring,d1.1,d1.2] at vL
    rw [show f = (2*q+1)*2^s+t by rw [hfqr,ht,h2s]; ring,d2.1,d2.2] at vR
    rw [Nat.div_eq_of_lt htl,Nat.mod_eq_of_lt htl] at vL vR
    simp only [Nat.add_zero] at vL vR
    have hstep := wbvN_step_high s (inp c hh) q t htl
    rw [ht,hstep,← vL,← vR,eR]
    simpa [add_assoc] using p2

/-- One stage over `blocks` blocks of `2*width` words: pairs, doubled bound, frame. -/
theorem strideStage_meets
    {lim : Limits} {P : Program} {d entry pBlock base width blocks Bd : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth) (hw : 0 < width) (hbs : 0 < blocks)
    (hregion : base+blocks*(2*width) ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*Bd ≤ lim.word)
    (hinput : ∀ i < blocks*(2*width), |μ (base+i)| ≤ (Bd : ℤ)) :
    Meets lim P entry d [base,width,blocks] μ (walshButterflyStageTime width blocks) (fun _ mem =>
      (∀ b < blocks, ∀ j < width,
        mem (base+b*(2*width)+j) = μ (base+b*(2*width)+j)+μ (base+b*(2*width)+width+j) ∧
        mem (base+b*(2*width)+width+j) = μ (base+b*(2*width)+j)-μ (base+b*(2*width)+width+j)) ∧
      (∀ i < blocks*(2*width), |mem (base+i)| ≤ ((2*Bd : ℕ) : ℤ)) ∧
      SameOutside μ mem base (blocks*(2*width))) := by
  have hfit : ((2*width : ℕ) : ℤ) ≤ lim.word ∧ (blocks : ℤ) ≤ lim.word := by
    have h1 : 2*width ≤ blocks*(2*width) := Nat.le_mul_of_pos_left _ hbs
    have h2 : blocks ≤ blocks*(2*width) := Nat.le_mul_of_pos_right _ (by positivity)
    have : ((blocks*(2*width) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (le_trans (Nat.le_add_left _ base) hregion)) hspace
    exact ⟨by omega, by omega⟩
  have hLeft (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) : b*(2*width)+j < blocks*(2*width) := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hRight (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) :
      b*(2*width)+width+j < blocks*(2*width) := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have h := walshButterflyStage_meets (fun b j => μ (base+b*(2*width)+j))
    (fun b j => μ (base+b*(2*width)+width+j)) Bd he hb hdepth hregion hspace hfit hword
    (fun b hb j hj => ⟨rfl, by simpa only [Nat.add_assoc] using hinput _ (hLeft b hb j hj)⟩)
    (fun b hb j hj => ⟨rfl, by simpa only [Nat.add_assoc] using hinput _ (hRight b hb j hj)⟩)
  refine h.mono le_rfl fun _ mem ⟨hvals,hframe⟩ => ⟨hvals, ?_, hframe⟩
  intro i hi'
  obtain ⟨b,hb,j,hj,ha | ha⟩ := walshStageIndex hw hi'
  all_goals
    have hl : |μ (base+b*(2*width)+j)| ≤ (Bd : ℤ) := by
      simpa only [Nat.add_assoc] using hinput _ (hLeft b hb j hj)
    have hr : |μ (base+b*(2*width)+width+j)| ≤ (Bd : ℤ) := by
      simpa only [Nat.add_assoc] using hinput _ (hRight b hb j hj)
    rw [ha, ← Nat.add_assoc]
    push_cast
  · rw [(hvals b hb j hj).1]
    have := abs_add_le (μ (base+b*(2*width)+j)) (μ (base+b*(2*width)+width+j))
    omega
  · rw [← Nat.add_assoc, (hvals b hb j hj).2]
    have := abs_sub (μ (base+b*(2*width)+j)) (μ (base+b*(2*width)+width+j))
    omega

/-- The frequency-free input of the table `v` at block `c`, middle code `hidx`, position `n`. -/
def l2wbvInp (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (c hidx n : ℕ) : ℤ :=
  if hn : n < 2^k then
    v (c/2^k) ((walshWordIndex k).symm ⟨c%2^k,Nat.mod_lt _ (by positivity)⟩)
      ((walshWordIndex k).symm ⟨n,hn⟩)
      ((walshWordIndex M).symm ⟨hidx%2^M,Nat.mod_lt _ (by positivity)⟩,
        (walshWordIndex M).symm ⟨hidx/2^M%2^M,Nat.mod_lt _ (by positivity)⟩)
  else 0

theorem l2wbvInp_idx (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (ρ : ℕ) (nb a : Fin k → Bool) (h : FoldMiddle M) :
    l2wbvInp M k v (ρ*2^k+(walshWordIndex k nb).val) ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)
      (walshWordIndex k a).val = v ρ nb a h := by
  have hnb := (walshWordIndex k nb).isLt
  have h1 := (walshWordIndex M h.1).isLt
  have h2 := (walshWordIndex M h.2).isLt
  unfold l2wbvInp
  rw [dif_pos (walshWordIndex k a).isLt]
  have e1 : (ρ*2^k+(walshWordIndex k nb).val)/2^k = ρ := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hnb]; simp
  have e2 : (ρ*2^k+(walshWordIndex k nb).val)%2^k = (walshWordIndex k nb).val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hnb]
  have e3 : ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)%2^M = (walshWordIndex M h.1).val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]
  have e4 : ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)/2^M%2^M = (walshWordIndex M h.2).val := by
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h1,Nat.zero_add,Nat.mod_eq_of_lt h2]
  simp only [e1,e2,e3,e4]
  have : ∀ (n : ℕ) (b : Fin n → Bool) (hb : (walshWordIndex n b).val < 2^n),
      (walshWordIndex n).symm ⟨(walshWordIndex n b).val,hb⟩ = b := fun n b hb => by
    exact (Equiv.symm_apply_eq _).mpr (Fin.ext rfl)
  rw [this k nb,this k a,this M h.1,this M h.2]

/-- The final block value is the Walsh sum. -/
theorem l2wbvInp_final (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (c hidx : ℕ) (fq : Fin k → Bool) :
    wbvN k (l2wbvInp M k v c hidx) 0 (walshWordIndex k fq).val =
      ∑ a : Fin k → Bool, binaryWalsh a fq * l2wbvInp M k v c hidx (walshWordIndex k a).val := by
  unfold wbvN
  rw [dif_pos (walshWordIndex k fq).isLt]
  unfold walshBlockValue walshAddressValue
  have := walshButterfly_get k (fun x => l2wbvInp M k v c hidx (0*2^k+(walshWordIndex k x).val)) fq
  simpa using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the Yates tables (math)

The channel roots of a raw table (`lowRunChannelRoot`) are computed by a Yates pass over the `M`
inner coordinates. Coordinate `j` has the raw digit `d = 3·n+o` (normal letter `n`, opposite
letter `o`) and the two channel bits `α` (site `inl j`) and `β` (site `inr j`). Its factor
`l2wbrF right α β d` has degree `≤ 1`.

Stage `t` is a flat table `l2wbrV t`. Its index is `l2wbrEnc (2^t) D h b a g`, where
* `h < K·12^{M-t}` is the outer index times `12^{M-t}` plus the unprocessed digits;
* `b, a < 2^t` are the bits of the processed `inr`/`inl` sites;
* `g < D = 2M+1` is the degree.

Stage `0` is the raw table with a degree axis, and stage `t+1` is `l2wbrStep` of stage `t`. At
`t = M` the index is `(outerIdx o·4^M + chMask ch)·D + g`, the `L2WBVRootsAt` format
(`l2wbr_final`).

Parts (math):
* `l2wbr_prog_eq` (S): the stage program's 4-term formula equals the `Σ_d` step;
* `l2wbrV_T` (M): `l2wbrV` holds the coefficients of the polynomial stages `l2wbrT`;
* `l2wbr_root` (M): `l2wbrT` at `t = M` is `lowRunChannelRoot`;
* `l2wbrV_bound` (S): `|l2wbrV t i| ≤ 8^t·B`;
* `l2wbr_sizes` (S): the stage sizes sum to at most the raw size.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

/-! ## Factors -/

/-- The normal channel factor of the letter `n`. -/
def l2wbrN (bit : Bool) (n : Fin 4) : ℤ[X] :=
  alignedChannelNormal bit (fun l => if l = n then 1 else 0)

/-- The opposite channel factor of the letter `o`. -/
def l2wbrO (bit : Bool) (o : Fin 3) : ℤ[X] :=
  alignedChannelOpposite bit (fun l => if l = o then 1 else 0)

/-- The factor of one inner coordinate with digit `d = 3n+o` and channel bits `α` (site `inl j`),
`β` (site `inr j`). -/
def l2wbrF (right α β : Bool) (d : Fin 12) : ℤ[X] :=
  if right then l2wbrO α ((finProdFinEquiv (m := 4) (n := 3)).symm d).2 *
      l2wbrN β ((finProdFinEquiv (m := 4) (n := 3)).symm d).1
  else l2wbrN α ((finProdFinEquiv (m := 4) (n := 3)).symm d).1 *
      l2wbrO β ((finProdFinEquiv (m := 4) (n := 3)).symm d).2

def l2wbrC0 (right α β : Bool) (d : Fin 12) : ℤ := (l2wbrF right α β d).coeff 0
def l2wbrC1 (right α β : Bool) (d : Fin 12) : ℤ := (l2wbrF right α β d).coeff 1

/-- The polynomial stages: `h` holds the outer index and the unprocessed digits, low digit first. -/
def l2wbrT (right : Bool) (rawN : ℕ → ℤ) (A B : ℕ → Bool) : ℕ → ℕ → ℤ[X]
  | 0, h => C (rawN h)
  | t+1, h => ∑ d : Fin 12, l2wbrF right (A t) (B t) d * l2wbrT right rawN A B t (12*h+d.val)

/-! ## Flat tables -/

/-- The flat index of `(h, b, a, g)` at stage `t` (`P = 2^t`). -/
def l2wbrEnc (P D h b a g : ℕ) : ℕ := ((h*P+b)*P+a)*D+g

/-- The size of stage `t`. -/
def l2wbrSize (K M D t : ℕ) : ℕ := K*12^(M-t)*4^t*D

/-- One stage: entry `i` of stage `t+1` from the stage-`t` table `W`. -/
def l2wbrStep (right : Bool) (D t : ℕ) (W : ℕ → ℤ) (i : ℕ) : ℤ :=
  let P := 2^t
  let g := i % D
  let q := i / D
  let a' := q % (2*P)
  let b' := q / (2*P) % (2*P)
  let h := q / (2*P) / (2*P)
  ∑ d : Fin 12, (l2wbrC0 right (decide (P ≤ a')) (decide (P ≤ b')) d *
      W (l2wbrEnc P D (12*h+d.val) (b' % P) (a' % P) g) +
    if 1 ≤ g then l2wbrC1 right (decide (P ≤ a')) (decide (P ≤ b')) d *
      W (l2wbrEnc P D (12*h+d.val) (b' % P) (a' % P) (g-1)) else 0)

/-- The flat stages: stage `0` is the raw table `rawN` with a degree axis. -/
def l2wbrV (right : Bool) (rawN : ℕ → ℤ) (D : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i % D = 0 then rawN (i / D) else 0
  | t+1 => l2wbrStep right D t (l2wbrV right rawN D t)

/-- The 4-term value the stage program computes. `x d` is the input of digit `d` at degree
`g`, and `y` is the input of digit `6+oo` at degree `g-1` (or `0` at `g = 0`). -/
def l2wbrProg (right α β : Bool) (x : ℕ → ℤ) (y : ℤ) : ℤ :=
  let nb := if right then β else α
  let ob := if right then α else β
  let oo : ℕ := if ob then 2 else 0
  let wo : ℤ := if ob then 1 else 2
  wo*(if nb then x (9+oo) else -x oo-x (3+oo)+x (6+oo)+y)

/-! ## The math parts -/

/-- (S) The stage program's formula is the step. -/
theorem l2wbr_prog_eq (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) :
    (∑ d : Fin 12, (l2wbrC0 right α β d*x d.val+
      if 1 ≤ g then l2wbrC1 right α β d*x' d.val else 0)) =
    l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0) := by
  sorry

/-- (M) The flat stages hold the coefficients of the polynomial stages. -/
theorem l2wbrV_T (right : Bool) (rawN : ℕ → ℤ) (D t h b a g : ℕ) (hb : b < 2^t) (ha : a < 2^t)
    (hg : g < D) :
    l2wbrV right rawN D t (l2wbrEnc (2^t) D h b a g) =
      (l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) t h).coeff g := by
  sorry

/-- (M) The last polynomial stage is the channel root. The channel mask splits as
`a + 2^M·b` (`inl` sites low). -/
theorem l2wbr_root {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k) :
    ∃ a b : ℕ, a < 2^M ∧ b < 2^M ∧ l2wbvChMask ch = a+2^M*b ∧
      l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) M (l2wbvOuterIdx o) =
        lowRunChannelRoot right raw ch o := by
  sorry

/-- (S) The stages grow by at most `8` per step. -/
theorem l2wbrV_bound (right : Bool) (rawN : ℕ → ℤ) (K M D B : ℕ)
    (hB : ∀ c < K*12^M, |rawN c| ≤ (B : ℤ)) (t : ℕ) (ht : t ≤ M) (i : ℕ) (hi : i < l2wbrSize K M D t) :
    |l2wbrV right rawN D t i| ≤ ((8^t*B : ℕ) : ℤ) := by
  sorry

/-- (S) The stage sizes: `2·Σ_{t<M} size(t+1) ≤ size 0`. -/
theorem l2wbr_sizes (K M D : ℕ) :
    2*∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) ≤ l2wbrSize K M D 0 := by
  sorry

/-! ## The final table -/

theorem l2wbr_enc_final (M D o b a g : ℕ) :
    l2wbrEnc (2^M) D o b a g = (o*4^M+(a+2^M*b))*D+g := by
  unfold l2wbrEnc
  rw [show (4 : ℕ)^M = 2^M*2^M by rw [← mul_pow]; norm_num]
  ring

/-- The last flat stage in the `L2WBVRootsAt` format. -/
theorem l2wbr_final {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k)
    (g : ℕ) (hg : g < 2*M+1) :
    l2wbrV right rawN (2*M+1) M ((l2wbvOuterIdx o*4^M+l2wbvChMask ch)*(2*M+1)+g) =
      (lowRunChannelRoot right raw ch o).coeff g := by
  obtain ⟨a,b,ha,hb,hm,hT⟩ := l2wbr_root right raw rawN hraw ch o
  rw [hm,← l2wbr_enc_final,l2wbrV_T right rawN (2*M+1) M _ b a g hb ha hg,hT]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_LayCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 code: the layout stage body and its callee bridges

Frame `[0,stop,stop+14]`. The body loads `s,p`, the slab width `E = hi-lo` and the shift counts
from the pass context and the plan header, computes `M = clog₄(s·p)` (`pcClog4Body`), the cutoff
and `copies = Σ_{k<cut} C(2M,k)·#L·#R` (Pascal rows, `binomBody`), lays out

```
pas = stop+14 (2M+2) | lengths (jobs) | ragged (2·cut·jobs) | hdr (7) | lay (11)
```

writes the channel cards into `lengths[0,copies)` (`selectorLowChannelCardinalityBody`), turns
them into `cut-card`, replicates them over the endpoints, zero-fills the ragged region, writes the
header (`oracleLightLowWorkspaceHeaderBody`) and the record, and returns `lay`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Light.Sec2

noncomputable section

/-! ## Code -/

/-- `cut := ⌊2M·c/10¹⁷⌋+1` into register 11, from `M` in register 9. -/
def l2LayCutLoop : Stmt :=
  .set 11 (k 0) ;;
  .while (k 100000000000000000 *' (v 11 +' k 1) <' k 16049728942921248 *' v 9 +' k 1)
    (.set 11 (v 11 +' k 1)) ;;
  .set 11 (v 11 +' k 1)

/-- `copies := (Σ_{k<cut} C(sites,k))·tr` into register 12 (Pascal workspace at `v 2`). -/
def l2LayCopiesLoop (b : ℕ) : Stmt :=
  .set 12 (k 0) ;;
  .for 23 (v 11) (.call (b+4) [v 10,v 23,v 2] 24 ;; .set 12 (v 12 +' v 24)) ;;
  .set 12 (v 12 *' v 8)

/-- The layout registers `13..20`. -/
def l2LayAddrs : Stmt :=
  .set 13 (v 6 *' v 12) ;;
  .set 14 (v 2) ;;
  .set 15 (v 14 +' (v 10 +' k 2)) ;;
  .set 16 (v 15 +' v 13) ;;
  .set 17 ((v 11 +' v 11) *' v 13) ;;
  .set 18 (v 16 +' v 17) ;;
  .set 19 (v 18 +' k 7) ;;
  .set 20 (v 19 +' k 11)

/-- Loads and register-only layout values. -/
def l2LayLoads (b : ℕ) : Stmt :=
  .set 4 (M (v 1 +' k 5)) ;;
  .set 5 (M (v 1 +' k 6)) ;;
  .set 6 (M (v 1 +' k 10) -' M (v 1 +' k 9)) ;;
  .set 7 (M (v 1 +' k 12)) ;;
  .set 8 (M (v 7) *' M (v 7 +' k 1)) ;;
  .call (b+1) [v 4,v 5] 9 ;;
  .set 10 (v 9 +' v 9)

def l2LayPre (b : ℕ) : Stmt :=
  l2LayLoads b ;; l2LayCutLoop ;; l2LayCopiesLoop b ;; l2LayAddrs

/-- `lengths[i] := cut - lengths[i]` for `i < copies`. -/
def l2LayTrans : Stmt :=
  .for 21 (v 12) (.store (v 15 +' v 21) (v 11 -' M (v 15 +' v 21)))

/-- `lengths[copies+i] := lengths[i]` for `i < jobs-copies`. -/
def l2LayRepl : Stmt :=
  .for 22 (v 13 -' v 12) (.store ((v 15 +' v 12) +' v 22) (M (v 15 +' v 22)))

def l2LayRecExprs : List Expr :=
  [v 20,v 18,v 16,k 0,k 0,k 0,k 0,k 0,k 0,v 15,v 1]

def l2LayPost (b : ℕ) : Stmt :=
  .call (b+3) [v 15,v 10,v 11,v 8,v 14] 21 ;;
  l2LayTrans ;;
  l2LayRepl ;;
  .call (b+5) [v 16,v 17,k 0] 21 ;;
  .call (b+6) [v 18,v 6,v 12,v 11,v 10,v 8,v 16,v 15] 21 ;;
  selectorArenaEmit (v 19) 0 l2LayRecExprs ;;
  .set 0 (v 19)

def l2LayBody (b : ℕ) : Stmt := l2LayPre b ;; l2LayPost b

/-- The library: entry `0`. -/
def l2LayLib (b : ℕ) : Program :=
  [l2LayBody b,pcClog4Body,pcChooseBody,selectorLowChannelCardinalityBody (b+4) (b+5),
    binomBody,fillBody,oracleLightLowWorkspaceHeaderBody]

theorem l2LayLib_get {P : Program} {b : ℕ} (h : Installed P b (l2LayLib b)) :
    P[b+0]? = some (l2LayBody b) ∧ P[b+1]? = some pcClog4Body ∧
    P[b+3]? = some (selectorLowChannelCardinalityBody (b+4) (b+5)) ∧
    P[b+4]? = some binomBody ∧ P[b+5]? = some fillBody ∧
    P[b+6]? = some oracleLightLowWorkspaceHeaderBody := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2LayLib])]; rfl

/-! ## Callee bridges -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p d [(s : ℤ),q] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(s : ℤ),q] μ (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcClog4_ends hB hB4 hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2_binom_imeets {p L m pas : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some binomBody)
    (std : Std lim) (hPas : pas+(L+2) ≤ lim.space) (hm : m ≤ L) (hW : ((2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(L : ℤ),m,pas] μ r (30*(L+1)^2)
      (fun ret μ' r' => ret = (L.choose m : ℤ) ∧ SameOutside μ μ' pas (L+2) ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(L : ℤ),m,pas] μ (30*(L+1)^2)
      (fun ret μ' => ret = (L.choose m : ℤ) ∧ SameOutside μ μ' pas (L+2)) :=
    ⟨_,hP,binom_spec std hPas hm hW⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h,_⟩ := oracleLightBinom_initialized (ready := r) he
    (by simp [frame]) (by simp [frame]; exact_mod_cast hm)
  exact ⟨r',h,h.keeps⟩

theorem l2_card_imeets {p pB pF dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (selectorLowChannelCardinalityBody pB pF))
    (hb : P[pB]? = some binomBody) (hf : P[pF]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1)
    (hOut : dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff ≤ lim.space)
    (hPas : pas+(Fintype.card (LowRunSite M)+2) ≤ lim.space)
    (hShift : ((shiftsL*shiftsR : ℕ) : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      pas (Fintype.card (LowRunSite M)+2))
    (hPow : ((2^Fintype.card (LowRunSite M) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ),(Fintype.card (LowRunSite M) : ℕ),cutoff,(shiftsL*shiftsR : ℕ),pas] μ r
      (selectorLowChannelCardinalityTime (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      (fun _ μ' r' =>
        oracleLightDenseSpan r' dst
          (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff) ∧
        (∀ c : Fin (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff),
          μ' (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
        SameOutside2 μ μ' dst
          (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
          pas (Fintype.card (LowRunSite M)+2) ∧ r ⊆ r') := by
  obtain ⟨out,t,final,ht,hE,hSpan,hVal,hSame⟩ :=
    oracleLightSelectorLowGradedCopyCardinality_ends (μ := μ) (ready := r) (M := M)
      (shiftsL := shiftsL) (shiftsR := shiftsR) hP hb hf std hDepth hCut hOut hPas hShift hApart hPow
  exact ⟨_,hP,out,t,final,hE,ht,hSpan,hVal,hSame,hE.keeps⟩

theorem l2_header_imeets {p free endpoints copies width sites translations ragged lengths : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some oracleLightLowWorkspaceHeaderBody)
    (hFit : free+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [endpoints,copies,width,sites,translations,ragged,lengths], (i : ℤ) ≤ lim.word) :
    IMeets lim P p d [(free : ℤ),endpoints,copies,width,sites,translations,ragged,lengths] μ r 37
      (fun _ μ' r' =>
        Seg μ' free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
        oracleLightDenseSpan r' free 7 ∧ SameOutside μ μ' free 7 ∧ r ⊆ r') := by
  obtain ⟨out,t,final,ht,hE,hSeg,hSpan,hSame⟩ :=
    oracleLightLowWorkspaceHeader_ends (P := P) (d := d) (μ := μ) (ready := r) hFit hSpace hArgs
  exact ⟨_,hP,out,t,final,hE,ht,hSeg,hSpan,hSame,hE.keeps⟩

end Bridges

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRoots` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: sub-skeleton of `frontierL2WBV_roots`

`frontierL2WBV_roots_of` proves `type_of% @frontierL2WBV_roots` from two procedures and the
math of `FrontierL2_Build_BKVecRootsMath`.

* **copy** `[src, out, N, D] ↦ ·` (native S). It writes stage `0`: `out+j` gets `mem (src+j/D)` if
  `j % D = 0`, else `0`, for `j < N·D`. Time `C·(N·D+1)`.
* **stage** `[inB, outB, H, 2^t, D, rf] ↦ ·` (native M). Stage `t → t+1`: `outB+j` gets
  `l2wbrStep right D t W j` for `j < H·4^{t+1}·D`, where `W` is the stage-`t` table at `inB`
  (`12H·4^t·D` words). It is one flat loop with an odometer `(h, b', a', g)`. Each output uses
  four or five loads (`l2wbr_prog_eq`). Time `C·(H·4^{t+1}·D+1)`.

Driver body (frame `[lay, tb, w, e]`):
```
stop := M(lay+10) ; Mi := call clog4 [M(stop+5), M(stop+6)] ; T := call ceil [Mi] ; k := T-Mi ;
D := 2Mi+1 ; K := 12^k ; P12 := 12^Mi ; rf := (w = 1) ; N := K·P12 ;
call copy [tb+1, e+1, N, D] ; cur := e+1 ; H := N ; P := 1 ;
for t < Mi : (q := 12^(Mi-t-1) ; H' := K·q ; nxt := cur+H·P·P·D+1 ;
             call stage [cur, nxt, H', P, D, rf] ; cur := nxt ; H := H' ; P := 2P) ;
mem[cur-1] := cur+H·P·P·D ; return cur-1
```
Every stage leaves one free cell before its data, so the last free cell becomes the header `rb`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The procedures -/

/-- Stage `0`: the raw table with a degree axis, `[src, out, N, D]`. -/
structure L2WBRCopy where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (src out N D : ℕ),
    oracleLightDenseSpan live src N → src+N ≤ out → out+N*D ≤ lim.space → 1 ≤ D →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word →
    IMeets lim P (base+entry) d [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)] mem live (C*(N*D+1))
      fun _ μ' live' => live ⊆ live' ∧ (∀ z, (z < out ∨ out+N*D ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' out (N*D) ∧
        ∀ j < N*D, μ' (out+j) = if j % D = 0 then mem (src+j/D) else 0

/-- One Yates stage `t → t+1`, `[inB, outB, H, 2^t, D, rf]`. -/
structure L2WBRStage where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (right : Bool) (t H D inB outB : ℕ)
      (W : ℕ → ℤ),
    (∀ j < 12*H*4^t*D, mem (inB+j) = W j) → oracleLightDenseSpan live inB (12*H*4^t*D) →
    (∀ j < 12*H*4^t*D, 8*|W j| ≤ lim.word) →
    inB+12*H*4^t*D ≤ outB → outB+H*4^(t+1)*D ≤ lim.space → 1 ≤ D →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → 64 ≤ lim.word →
    IMeets lim P (base+entry) d [(inB : ℤ),(outB : ℤ),(H : ℤ),((2^t : ℕ) : ℤ),(D : ℤ),
        (if right then 1 else 0)] mem live (C*(H*4^(t+1)*D+1))
      fun _ μ' live' => live ⊆ live' ∧ (∀ z, (z < outB ∨ outB+H*4^(t+1)*D ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' outB (H*4^(t+1)*D) ∧
        ∀ j < H*4^(t+1)*D, μ' (outB+j) = l2wbrStep right D t W j

/-! ## The parts -/

/-- (copy, native S) -/
theorem frontierL2WBR_copy : Nonempty L2WBRCopy := by
  sorry

/-- (stage, native M) -/
theorem frontierL2WBR_stage : Nonempty L2WBRStage := by
  sorry

/-! ## Glue -/

/-- `M` from the parameters `[n, U, s, p]`. -/
def l2wbrMid (pars : List ℕ) : ℕ := Nat.clog 4 (parS pars*parP pars)

/-- `k` from the parameters. -/
def l2wbrOut (pars : List ℕ) : ℕ := ⌈(10107/1000 : ℝ)*((l2wbrMid pars : ℕ) : ℝ)⌉₊-l2wbrMid pars

theorem l2wbrMid_eq (x : OracleInst) (hp : 0 < x.p) : l2wbrMid (foldedScratchOracleTask.pars x) = mid x hp := rfl
theorem l2wbrOut_eq (x : OracleInst) (hp : 0 < x.p) :
    l2wbrOut (foldedScratchOracleTask.pars x) = outer x hp := rfl

def l2wbrDriver (pClog pCeil pCopy pStage : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 10)) ;;
  .call pClog [M (v 4 +' k 5), M (v 4 +' k 6)] 5 ;;
  .call pCeil [v 5] 6 ;; .set 6 (v 6 -' v 5) ;;
  .set 7 (v 5 +' v 5 +' k 1) ;;
  .set 8 (k 1) ;; Stmt.for 9 (v 6) (.set 8 (v 8 *' k 12)) ;;
  .set 10 (k 1) ;; Stmt.for 9 (v 5) (.set 10 (v 10 *' k 12)) ;;
  .ite (v 2 =' k 1) (.set 11 (k 1)) (.set 11 (k 0)) ;;
  .set 12 (v 8 *' v 10) ;;
  .call pCopy [v 1 +' k 1, v 3 +' k 1, v 12, v 7] 13 ;;
  .set 14 (v 3 +' k 1) ;; .set 15 (v 12) ;; .set 16 (k 1) ;;
  Stmt.for 17 (v 5)
    (.set 18 (k 1) ;; Stmt.for 19 (v 5 -' v 17 -' k 1) (.set 18 (v 18 *' k 12)) ;;
     .set 18 (v 8 *' v 18) ;;
     .set 20 (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1) ;;
     .call pStage [v 14, v 20, v 18, v 16, v 7, v 11] 13 ;;
     .set 14 (v 20) ;; .set 15 (v 18) ;; .set 16 (v 16 +' v 16)) ;;
  .store (v 14 -' k 1) (v 14 +' v 15 *' v 16 *' v 16 *' v 7) ;;
  .set 0 (v 14 -' k 1)

/-- (glue) The roots procedure from copy and stage. -/
theorem frontierL2WBV_roots_of (ps : PlanStage) (hC : Nonempty L2WBRCopy) (hS : Nonempty L2WBRStage) :
    Nonempty (L2WBVRoots ps) := by
  sorry

theorem frontierL2WBV_roots_done : type_of% @frontierL2WBV_roots :=
  fun ps => frontierL2WBV_roots_of ps frontierL2WBR_copy frontierL2WBR_stage

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_roots_done

end

/-! ### merged from `FrontierL2_Build_IBucketsLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the code loop and the break scan
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem ESR.args {lim : Limits} {σ : State} {r : Set ℤ} {es : List Expr} {zs : List ℤ}
    (h : List.Forall₂ (ESR lim σ r) es zs) :
    (∀ e ∈ es, e.Safe lim σ) ∧ es.map (·.val σ) = zs ∧
      ∀ e ∈ es, OracleNativeExpressionReads σ r e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1,a2,a3⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.1; exact a1 e he
    · simp only [List.map_cons,h.2.1,a2]
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.2.2; exact a3 e he

namespace L2wbkCfg

variable (c : L2wbkCfg)

/-- The bits of the code of pair `q` in round `τ`. -/
def word (μ : ℕ → ℤ) (τ q : ℕ) : Fin c.T → Bool :=
  (walshWordIndex c.T).symm ⟨c.cd μ τ q % 2^c.T,Nat.mod_lt _ (by positivity)⟩

theorem word_index {μ : ℕ → ℤ} {live : Set ℤ} (h : c.TabOk μ live) {τ q : ℕ} (hτ : τ < 4*c.k)
    (hq : q < c.N) : (walshWordIndex c.T (c.word μ τ q)).val = c.cd μ τ q := by
  simp only [word,Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt (c.cd_lt h hτ hq)

theorem word_index' {μ : ℕ → ℤ} (τ q : ℕ) :
    (walshWordIndex c.T (c.word μ τ q)).val = c.cd μ τ q % 2^c.T := by
  simp only [word,Equiv.apply_symm_apply]

/-- Layout facts. -/
theorem lay_facts {lim : Limits} (ok : c.Ok lim) :
    c.bt = c.fr+c.T ∧ c.dig = c.bt+12*c.k ∧ c.P0 = c.dig+c.N*c.T ∧ c.Z = 3*c.N+4 ∧
    c.top = c.P0+4*c.k*c.Z ∧ c.top+8 ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧
    c.S = 4+4*c.k ∧ c.T = 80*c.b ∧ c.N = c.n*c.n :=
  ⟨rfl,rfl,rfl,rfl,rfl,ok.room,ok.space,rfl,rfl,rfl⟩

theorem word_le {lim : Limits} (ok : c.Ok lim) {z : ℕ} (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  have := ok.space
  omega

end L2wbkCfg

section Codes

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the code loop. -/
def L2wbkCodesInv (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 18 → y ≠ 19 → σ.loc y = σ0.loc y) ∧
  (∀ z, (z < c.dig ∨ c.dig+c.N*c.T ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ q < j, ∀ i : Fin c.T, σ.mem (c.dig+q*c.T+i.val) = (if c.word μ0 τ q i then 1 else 0) ∧
    ((c.dig+q*c.T+i.val : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem l2wbkCE_cost (qe : Expr) : (l2wbkCE qe).cost = 5*qe.cost+49 := by
  simp only [l2wbkCE,l2wbkRow,Expr.cost]; ring

set_option maxHeartbeats 4000000 in
theorem l2wbkCodes_iends {base τ : ℕ} {σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hR : c.Regs σ) (h17 : σ.loc 17 = τ) (hτ : τ < 4*c.k)
    (hBits : P[base+3]? = some walshPackedSelectorBitsBody) (hd : d < lim.depth)
    (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (hlive : live0 ⊆ r)
    (hpow : ∀ i < c.T, σ.mem (c.fr+i) = ((2^i : ℕ) : ℤ))
    (hpowL : OracleWalshInitializedRange r c.fr c.T) :
    IEnds lim P d (l2wbkCodes base) σ r (c.N*(75*c.T+100)+10)
      (fun σ' r' => L2wbkCodesInv c μ0 τ σ r c.N σ' r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hNT : c.dig+c.N*c.T ≤ c.top := by omega
  have hTw : ((2^c.T : ℕ) : ℤ) ≤ lim.word := ok.pow
  have hTlt : c.T < 2^c.T := Nat.lt_two_pow_self
  have hTw' : (c.T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hTlt.le) hTw
  have hNle : c.N ≤ c.N*c.T := Nat.le_mul_of_pos_right _ (by have := ok.b1; omega)
  unfold l2wbkCodes
  refine IEnds.forVar (L2wbkCodesInv c μ0 τ σ r) c.N (fun _ => 75*c.T+90) ?_ ?_
    (fun σ' r' _ h => h) ?_ (c.word_le ok (by omega)) ?_
  · refine ⟨fun y h1 _ => by simp [Function.update_apply,h1],fun z _ => rfl,
      fun q hq => absurd hq (Nat.not_lt_zero _),le_rfl⟩
  · intro j σ' r' hj h18 hI
    obtain ⟨i1,i2,i3,i4⟩ := hI
    have hR' : c.Regs σ' := hR.of_loc fun y hy => by
      simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
      exact i1 y (by omega) (by omega)
    have h17' : σ'.loc 17 = τ := by rw [i1 17 (by omega) (by omega)]; exact h17
    have hmem' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
      rw [i2 z (Or.inl (by omega))]; exact hmem z hz
    have hjN := Nat.mul_le_mul_right c.T (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hjN
    have hq : ESR lim σ' r' (v 18) (j : ℤ) := ESR.var h18
    have hCE := l2wbkCE_esr hR' h17' hτ hq hj ok tab hmem' (hlive.trans i4)
    have hIdx := c.word_index tab hτ hj
    have hdst : ESR lim σ' r' (v 27 +' v 18 *' v 13) ((c.dig+j*c.T : ℕ) : ℤ) :=
      ESR.addN (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (ESR.mulN hq
        (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.1) (c.word_le ok (by omega))) (c.word_le ok (by omega))
    have hargs := ESR.args (List.Forall₂.cons (hIdx ▸ hCE : ESR lim σ' r' (l2wbkCE (v 18))
        ((walshWordIndex c.T (c.word μ0 τ j)).val : ℤ))
      (List.Forall₂.cons (ESR.var hR'.2.1 : ESR lim σ' r' (v 2) (c.fr : ℤ))
      (List.Forall₂.cons hdst (List.Forall₂.cons
        (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.1 : ESR lim σ' r' (v 13) (c.T : ℤ)) List.Forall₂.nil))))
    have hpow' : ∀ i < c.T, σ'.mem (c.fr+i) = ((2^i : ℕ) : ℤ) := fun i hi => by
      rw [i2 _ (Or.inl (by omega))]; exact hpow i hi
    refine IEnds.call (x := 19) (l2wbk_bits_imeets (d := d+1) (r := r') (c.word μ0 τ j) hBits hpow'
      (hpowL.mono i4) (by omega) (by omega) (Or.inl (by omega)) hsw (by have := ok.big; omega) hTw)
      hargs.1 hargs.2.1 hargs.2.2 hd ?_ ?_
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbkCE_cost,Expr.cost,
        walshPackedSelectorBitsTime]
      omega
    · rintro ret μ' r'' ⟨w1,w2,w3,w4⟩
      refine ⟨by simp [Function.update_apply,h18],?_,?_,?_,i4.trans w3⟩
      · intro y h1 h2
        simp only [Function.update_apply]
        rw [if_neg h1,if_neg h2]
        exact i1 y h1 h2
      · intro z hz
        change μ' z = σ.mem z
        rw [w2 z (by rcases hz with hz|hz <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact i2 z hz
      · intro q hq i
        change μ' _ = _ ∧ _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq|rfl
        · have hqT := Nat.mul_le_mul_right c.T (Nat.succ_le_of_lt hq)
          rw [Nat.succ_mul] at hqT
          rw [w2 _ (Or.inl (by have := i.isLt; omega))]
          exact ⟨(i3 q hq i).1,w3 (i3 q hq i).2⟩
        · refine ⟨?_,?_⟩
          · rw [w1 i]; simp [walshLocatorBitWord]
          · have := w4 i.val (by omega) (by exact_mod_cast i.isLt)
            push_cast; exact this
  · rintro j σ' r' hj h18 ⟨i1,-,-,-⟩
    refine ⟨trivial,?_,trivial⟩
    simp only [Expr.val]; rw [i1 6 (by omega) (by omega)]; exact hR.2.2.2.2.2.1
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
    have : c.N*(1+(75*c.T+90)+7) ≤ c.N*(75*c.T+100) := Nat.mul_le_mul_left _ (by omega)
    omega

end Codes

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Scan

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The sorted codes of round `τ`. -/
def l2wbkF (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (π : List ℕ) (i : ℕ) : ℕ := c.cd μ0 τ (π.getD i 0)

/-- The invariant of the scan loop. -/
def L2wbkScanInv (c : L2wbkCfg) (f : ℕ → ℕ) (op : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 24 → y ≠ 25 → σ.loc y = σ0.loc y) ∧ σ.loc 24 = ((l2wBrk f j).length : ℤ) ∧
  (∀ z, (z < op ∨ op+c.N+1 ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ b (h : b < (l2wBrk f j).length), σ.mem (op+b) = ((l2wBrk f j)[b] : ℤ) ∧
    ((op+b : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem l2wbk_permload_esr {σ : State} {r : Set ℤ} {pp i : ℕ} {π : List ℕ} {e : Expr}
    (he : ESR lim σ r e ((pp+i : ℕ) : ℤ)) (hi : i < π.length) (hseg : SegN σ.mem pp π)
    (hL : OracleWalshInitializedRange r pp π.length) (hsp : pp+π.length ≤ lim.space) :
    ESR lim σ r (M e) ((π.getD i 0 : ℕ) : ℤ) := by
  refine ESR.load he (by omega) ?_ ?_
  · rw [List.getD_eq_getElem _ _ hi]; exact hseg.getElem hi
  · have := hL i (by omega) (by exact_mod_cast hi); push_cast; exact this

set_option maxHeartbeats 8000000 in
theorem l2wbkScan_iends {τ : ℕ} {π : List ℕ} {σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hR : c.Regs σ) (h17 : σ.loc 17 = τ) (hτ : τ < 4*c.k)
    (h20 : σ.loc 20 = c.perm τ) (h23 : σ.loc 23 = c.off τ)
    (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (hlive : live0 ⊆ r)
    (hlen : π.length = c.N) (hlt : ∀ i ∈ π, i < c.N) (hseg : SegN σ.mem (c.perm τ) π)
    (hpl : OracleWalshInitializedRange r (c.perm τ) c.N) :
    IEnds lim P d l2wbkScan σ r (c.N*200+40) (fun σ' r' =>
      (∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧
      σ'.loc 24 = ((l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length : ℤ) ∧
      (∀ z, (z < c.off τ ∨ c.off τ+c.N+1 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ b ≤ (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length,
        σ'.mem (c.off τ+b) = (l2wOff (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)) c.N b : ℤ) ∧
        ((c.off τ+b : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; nlinarith
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  have hopp : c.off τ = c.perm τ+2*c.N+3 := rfl
  have hopE : c.off τ+c.N+1 ≤ c.top := by rw [Nat.succ_mul] at hτZ; omega
  have hfr : c.fr ≤ c.perm τ := by omega
  have hbig := ok.big
  have hBrkLen : ∀ j, (l2wBrk (l2wbkF c μ0 τ π) j).length ≤ j+1 := l2wBrk_length_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hk1 : ESR lim σ r (k 1) ((1 : ℕ) : ℤ) := ESR.const (hW 1 (by omega))
  unfold l2wbkScan
  -- off[0] := 0
  refine IEnds.storeThen (c.off τ) 0 trivial (by simp [Expr.val,h23]) (by simp [Expr.Safe]; omega)
    (by simp [Expr.val]) (by omega) trivial trivial (by simp [Expr.cost]) ?_
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]) ?_
  set σ1 : State := { loc := Function.update σ.loc 24 1, mem := Function.update σ.mem (c.off τ) 0 }
    with hσ1
  have hσ1l : ∀ y, y ≠ 24 → σ1.loc y = σ.loc y := fun y hy => by
    rw [hσ1]; exact Function.update_of_ne hy _ _
  have hσ1m : ∀ z, z ≠ c.off τ → σ1.mem z = σ.mem z := fun z hz => by
    rw [hσ1]; exact Function.update_of_ne hz _ _
  refine IEnds.seq (Q₁ := L2wbkScanInv c (l2wbkF c μ0 τ π) (c.off τ) σ1 (insert ((c.off τ : ℕ) : ℤ) r)
    (c.N-1)) ((c.N-1)*175+8) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2wbkScanInv c (l2wbkF c μ0 τ π) (c.off τ) σ1
      (insert ((c.off τ : ℕ) : ℤ) r)) (c.N-1) (fun _ => 165) ?_ ?_ (fun σ' r' _ h => h) ?_
      (hW _ (by omega)) ?_
    · refine ⟨fun y h1 h2 => Function.update_of_ne h2 _ _,?_,fun z _ => rfl,?_,le_rfl⟩
      · show Function.update σ1.loc 25 0 24 = _
        rw [Function.update_of_ne (by omega),hσ1]; simp [l2wBrk]
      · intro b hb
        simp only [l2wBrk,List.length_singleton] at hb
        obtain rfl : b = 0 := by omega
        show σ1.mem (c.off τ+0) = _ ∧ _
        rw [hσ1]; simp [l2wBrk]
    · intro j σ' r' hj h25 hI
      obtain ⟨i1,i24,i2,i3,i4⟩ := hI
      have hloc : ∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y := fun y h1 h2 => by
        rw [i1 y h1 h2,hσ1l y h1]
      have hR' : c.Regs σ' := hR.of_loc fun y hy => by
        simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hloc y (by omega) (by omega)
      have h17' : σ'.loc 17 = τ := by rw [hloc 17 (by omega) (by omega)]; exact h17
      have h20' : σ'.loc 20 = c.perm τ := by rw [hloc 20 (by omega) (by omega)]; exact h20
      have h23' : σ'.loc 23 = c.off τ := by rw [hloc 23 (by omega) (by omega)]; exact h23
      have hmemσ : ∀ z, z < c.off τ → σ'.mem z = σ.mem z := fun z hz => by
        rw [i2 z (Or.inl hz),hσ1m z (by omega)]
      have hmem' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
        rw [hmemσ z (by omega)]; exact hmem z hz
      have hseg' : SegN σ'.mem (c.perm τ) π := fun i hi => by
        have : i < c.N := by simpa [hlen] using hi
        rw [hmemσ _ (by omega)]; exact hseg i hi
      have hr' : r ⊆ r' := (Set.subset_insert _ _).trans i4
      have hpl' : OracleWalshInitializedRange r' (c.perm τ) π.length := by
        rw [hlen]; exact hpl.mono hr'
      have hsp : c.perm τ+π.length ≤ lim.space := by omega
      have hj1 : j+1 < π.length := by omega
      have hk1' : ESR lim σ' r' (k 1) ((1 : ℕ) : ℤ) := ESR.const (hW 1 (by omega))
      have hA1 : ESR lim σ' r' (v 20 +' v 25 +' k 1) ((c.perm τ+(j+1) : ℕ) : ℤ) :=
        ESR.addN (za := c.perm τ+j) (zb := 1)
          (ESR.addN (za := c.perm τ) (zb := j) (ESR.var h20') (ESR.var h25) (hW _ (by omega))) hk1'
          (hW _ (by omega))
      have hA0 : ESR lim σ' r' (v 20 +' v 25) ((c.perm τ+j : ℕ) : ℤ) :=
        ESR.addN (za := c.perm τ) (zb := j) (ESR.var h20') (ESR.var h25) (hW _ (by omega))
      have hq1 := l2wbk_permload_esr hA1 hj1 hseg' hpl' hsp
      have hq0 := l2wbk_permload_esr hA0 (by omega) hseg' hpl' hsp
      have hgl : ∀ i < π.length, π.getD i 0 < c.N := fun i hi => by
        rw [List.getD_eq_getElem _ _ hi]; exact hlt _ (List.getElem_mem hi)
      have hC1 := l2wbkCE_esr hR' h17' hτ hq1 (hgl _ hj1) ok tab hmem' (hlive.trans hr')
      have hC0 := l2wbkCE_esr hR' h17' hτ hq0 (hgl _ (by omega)) ok tab hmem' (hlive.trans hr')
      have hc1c : (l2wbkCE (M (v 20 +' v 25 +' k 1))).cost = 79 := by
        simp only [l2wbkCE_cost,Expr.cost]
      have hc0c : (l2wbkCE (M (v 20 +' v 25))).cost = 69 := by
        simp only [l2wbkCE_cost,Expr.cost]
      have hLj := hBrkLen j
      unfold l2wbkScanStep
      refine IEnds.ite ⟨hC1.1,hC0.1⟩ ⟨hC1.2.2,hC0.2.2⟩ ?_ ?_
        (by simp only [Cond.cost,hc1c,hc0c]; omega)
      · intro hc
        have hfe : l2wbkF c μ0 τ π (j+1) = l2wbkF c μ0 τ π j := by
          have : (c.cd μ0 τ (π.getD (j+1) 0) : ℤ) = c.cd μ0 τ (π.getD j 0) := by
            have := hc; simp only [Cond.Holds] at this; rw [hC1.2.1,hC0.2.1] at this; exact this
          exact_mod_cast this
        have hB : l2wBrk (l2wbkF c μ0 τ π) (j+1) = l2wBrk (l2wbkF c μ0 τ π) j := by
          rw [l2wBrk_succ,if_pos hfe,List.append_nil]
        refine IEnds.skip ⟨h25,?_⟩
        simp only [L2wbkScanInv]
        rw [hB]
        refine ⟨fun y h1 h2 => ?_,?_,i2,i3,i4⟩
        · show Function.update σ'.loc 25 _ y = _
          rw [Function.update_of_ne h2]; exact i1 y h1 h2
        · show Function.update σ'.loc 25 _ 24 = _
          rw [Function.update_of_ne (by omega)]; exact i24
      · intro hc
        have hfe : ¬ l2wbkF c μ0 τ π (j+1) = l2wbkF c μ0 τ π j := by
          intro h; apply hc; simp only [Cond.Holds]; rw [hC1.2.1,hC0.2.1]; exact_mod_cast h
        have hB : l2wBrk (l2wbkF c μ0 τ π) (j+1) = l2wBrk (l2wbkF c μ0 τ π) j ++ [j+1] := by
          rw [l2wBrk_succ,if_neg hfe]
        generalize hL : l2wBrk (l2wbkF c μ0 τ π) j = L at i24 i3 hB hLj
        have hS1 : ESR lim σ' r' (v 23 +' v 24) ((c.off τ+L.length : ℕ) : ℤ) :=
          ESR.addN (ESR.var h23') (ESR.var i24) (hW _ (by omega))
        have hS2 : ESR lim σ' r' (v 25 +' k 1) ((j+1 : ℕ) : ℤ) :=
          ESR.addN (ESR.var h25) hk1' (hW _ (by omega))
        refine IEnds.storeThen (c.off τ+L.length) ((j+1 : ℕ) : ℤ) hS1.1 hS1.2.1 hS2.1 hS2.2.1
          (by omega) hS1.2.2 hS2.2.2 (by simp only [Cond.cost,hc1c,hc0c,Expr.cost]; omega) ?_
        have hS3 : ESR lim { σ' with mem := Function.update σ'.mem (c.off τ+L.length) ((j+1 : ℕ) : ℤ) }
            (insert ((c.off τ+L.length : ℕ) : ℤ) r') (v 24 +' k 1) ((L.length+1 : ℕ) : ℤ) :=
          ESR.addN (ESR.var i24) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
        refine IEnds.set hS3.1 hS3.2.2 (by simp only [Cond.cost,hc1c,hc0c,Expr.cost]; omega) ?_
        rw [hS3.2.1]
        refine ⟨(Function.update_of_ne (show (25:ℕ) ≠ 24 by omega) (((L.length+1 : ℕ) : ℤ))
          σ'.loc).trans h25,?_⟩
        simp only [L2wbkScanInv]
        rw [hB]
        refine ⟨fun y h1 h2 => ?_,?_,fun z hz => ?_,fun b hb => ?_,
          i4.trans (Set.subset_insert _ _)⟩
        · exact (Function.update_of_ne h2 _ _).trans ((Function.update_of_ne h1 _ _).trans (i1 y h1 h2))
        · refine (Function.update_of_ne (show (24:ℕ) ≠ 25 by omega) _ _).trans
            ((Function.update_self _ _ _).trans ?_)
          simp
        · exact (Function.update_of_ne (by omega) _ _).trans (i2 z hz)
        · simp only [List.length_append,List.length_singleton] at hb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb|rfl
          · refine ⟨(Function.update_of_ne (by omega) _ _).trans ?_,
              Set.mem_insert_of_mem _ (i3 b hb).2⟩
            rw [List.getElem_append_left hb]; exact (i3 b hb).1
          · refine ⟨(Function.update_self _ _ _).trans ?_,Set.mem_insert _ _⟩
            simp
    · rintro j σ' r' hj h25 ⟨i1,-⟩
      have h6 : σ'.loc 6 = ((c.N : ℕ) : ℤ) := by
        rw [i1 6 (by omega) (by omega),hσ1l 6 (by omega)]; exact hR.2.2.2.2.2.1
      have := ESR.subN (r := r') (ESR.var h6) (ESR.const (hW 1 (by omega))) hN1 (hW _ (by omega))
      exact ⟨this.1,this.2.1,this.2.2⟩
    · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
      have : (c.N-1)*(3+165+7) = (c.N-1)*175 := by ring
      omega
  · rintro σ' r' ⟨i1,i24,i2,i3,i4⟩
    have hloc : ∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y := fun y h1 h2 => by
      rw [i1 y h1 h2,hσ1l y h1]
    have h23' : σ'.loc 23 = c.off τ := by rw [hloc 23 (by omega) (by omega)]; exact h23
    have h6 : σ'.loc 6 = ((c.N : ℕ) : ℤ) := by
      rw [hloc 6 (by omega) (by omega)]; exact hR.2.2.2.2.2.1
    have hLl := hBrkLen (c.N-1)
    generalize hL : l2wBrk (l2wbkF c μ0 τ π) (c.N-1) = L at i24 i3 hLl ⊢
    have hS1 : ESR lim σ' r' (v 23 +' v 24) ((c.off τ+L.length : ℕ) : ℤ) :=
      ESR.addN (ESR.var h23') (ESR.var i24) (hW _ (by omega))
    refine IEnds.store hS1.1 trivial ?_ hS1.2.2 trivial (by simp only [Expr.cost]; omega) ?_
    · rw [hS1.2.1]; exact ⟨by positivity,by exact_mod_cast (show c.off τ+L.length < lim.space by omega)⟩
    rw [hS1.2.1]
    simp only [Expr.val,h6,Int.toNat_natCast]
    refine ⟨fun y h1 h2 => hloc y h1 h2,i24,fun z hz => ?_,fun b hb => ?_,
      (Set.subset_insert _ _).trans (i4.trans (Set.subset_insert _ _))⟩
    · rw [Function.update_of_ne (by omega),i2 z hz,hσ1m z (by omega)]
    · rcases Nat.lt_or_ge b L.length with hb'|hb'
      · rw [Function.update_of_ne (by omega),l2wOff_lt_of hb']
        exact ⟨(i3 b hb').1,Set.mem_insert_of_mem _ (i3 b hb').2⟩
      · obtain rfl : b = L.length := by omega
        simp [l2wOff_len]

end Scan

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: one round and the round loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The facts of round `τ` in memory: the sorted permutation at `perm τ`, the offsets at
`off τ`, the header at `bt+3τ`. -/
def L2wbkHdrOk (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ π : List ℕ, π.Perm (List.range c.N) ∧ SegN mem (c.perm τ) π ∧
    (π.map (c.cd μ0 τ)).Pairwise (· ≤ ·) ∧ OracleWalshInitializedRange live (c.perm τ) c.N ∧
    mem (c.bt+3*τ) = (c.perm τ : ℤ) ∧
    mem (c.bt+3*τ+1) = ((l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length : ℤ) ∧
    mem (c.bt+3*τ+2) = (c.off τ : ℤ) ∧
    (∀ i < 3, ((c.bt+3*τ+i : ℕ) : ℤ) ∈ live) ∧
    ∀ b ≤ (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length,
      mem (c.off τ+b) = (l2wOff (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)) c.N b : ℤ) ∧
      ((c.off τ+b : ℕ) : ℤ) ∈ live

theorem l2wbk_brk_len_le {c : L2wbkCfg} (f : ℕ → ℕ) (hN : 1 ≤ c.N) :
    (l2wBrk f (c.N-1)).length ≤ c.N := by
  have := l2wBrk_length_le (f := f) (c.N-1); omega

theorem L2wbkHdrOk.transport {c : L2wbkCfg} {μ0 : ℕ → ℤ} {τ : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : L2wbkHdrOk c μ0 τ mem live) (hN : 1 ≤ c.N)
    (hh : ∀ i < 3, mem' (c.bt+3*τ+i) = mem (c.bt+3*τ+i))
    (hz : ∀ z, c.perm τ ≤ z → z < c.perm τ+c.Z → mem' z = mem z) (hl : live ⊆ live') :
    L2wbkHdrOk c μ0 τ mem' live' := by
  obtain ⟨π,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hlen : π.length = c.N := by simpa using h1.length_eq
  have hLl := l2wbk_brk_len_le (c := c) (l2wbkF c μ0 τ π) hN
  have hZ : c.Z = 3*c.N+4 := rfl
  have hoff : c.off τ = c.perm τ+2*c.N+3 := rfl
  refine ⟨π,h1,fun i hi => ?_,h3,h4.mono hl,?_,?_,?_,fun i hi => hl (h8 i hi),fun b hb => ?_⟩
  · have : i < c.N := by simpa [hlen] using hi
    rw [hz _ (by omega) (by omega)]; exact h2 i hi
  · have := hh 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h5
  · rw [hh 1 (by omega)]; exact h6
  · rw [hh 2 (by omega)]; exact h7
  · rw [hz _ (by omega) (by omega)]; exact ⟨(h9 b hb).1,hl (h9 b hb).2⟩

/-- The invariant of the round loop. -/
def L2wbkTauInv (c : L2wbkCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (τ : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  c.Regs σ ∧ (∀ y < 17, σ.loc y = σ0.loc y) ∧
  (∀ i < c.T, σ.mem (c.fr+i) = ((2^i : ℕ) : ℤ)) ∧
  OracleWalshInitializedRange r c.fr c.T ∧ (∀ z < c.fr, σ.mem z = μ0 z) ∧ live0 ⊆ r ∧
  (∀ τ' < τ, L2wbkHdrOk c μ0 τ' σ.mem r)

/-- The time of one round. -/
def l2wbkRoundTime (c : L2wbkCfg) : ℕ := c.N*(160*c.T+400)+220*c.T+400

section Round

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem IEnds.storeVB {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (b : ℕ) (z : ℤ) (ha : a.Safe lim σ) (hav : a.val σ = b) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hb : b < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha he ?_ hra hre hT ?_
  · rw [hav]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [hav,hev,Int.toNat_natCast]; exact h

set_option maxHeartbeats 16000000 in
theorem l2wbkRound_iends {base τ : ℕ} {σ0 σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hτ : τ < 4*c.k)
    (hBits : P[base+3]? = some walshPackedSelectorBitsBody)
    (hRadix : P[base+4]? = some (selectorGoodCatalogRadixBody (base+5) (base+6)))
    (hCount : P[base+5]? = some countSortBody) (hCopy : P[base+6]? = some copyBody)
    (hd : d+1 < lim.depth) (h17 : σ.loc 17 = τ) (hI : L2wbkTauInv c μ0 live0 σ0 τ σ r) :
    IEnds lim P d (l2wbkRound base) σ r (l2wbkRoundTime c) (fun σ' r' =>
      σ'.loc 17 = τ ∧ L2wbkTauInv c μ0 live0 σ0 (τ+1)
        { σ' with loc := Function.update σ'.loc 17 ((τ : ℤ)+1) } r') := by
  obtain ⟨hR,hlo,hpow,hpowL,hmem,hlive,hhdr⟩ := hI
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; nlinarith
  have hb1 := ok.b1
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hτZ
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  have hop : c.off τ = c.perm τ+2*c.N+3 := rfl
  have hNT : c.N ≤ c.N*c.T := Nat.le_mul_of_pos_right _ (by omega)
  have hTw : ((2^c.T : ℕ) : ℤ) ≤ lim.word := ok.pow
  have hTlt : c.T < 2^c.T := Nat.lt_two_pow_self
  have hbig := ok.big
  have e160 : c.N*(160*c.T+400) = 160*(c.N*c.T)+400*c.N := by ring
  have e75 : c.N*(75*c.T+100) = 75*(c.N*c.T)+100*c.N := by ring
  have eRad : selectorGoodCatalogRadixTime c.N c.T = 24*c.N+84*(c.N*c.T)+220*c.T+60 := by
    unfold selectorGoodCatalogRadixTime; ring
  unfold l2wbkRound l2wbkRoundTime
  rw [e160]
  -- the codes
  refine IEnds.seq (c.N*(75*c.T+100)+10)
    (l2wbkCodes_iends (d := d) ok tab hR h17 hτ hBits (by omega) hmem hlive hpow hpowL) ?_
    (by rw [e75]; omega)
  rintro σ1 r1 ⟨a1,a2,a3,a4⟩
  have hR1 : c.Regs σ1 := hR.of_loc fun y hy => by
    simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact a1 y (by omega) (by omega)
  have h17' : σ1.loc 17 = τ := by rw [a1 17 (by omega) (by omega)]; exact h17
  -- perm
  have hP : ESR lim σ1 r1 (v 21 +' v 17 *' v 22) ((c.perm τ : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (ESR.mulN (ESR.var h17')
      (ESR.var hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))
  refine IEnds.setThen _ hP.1 hP.2.1 hP.2.2 (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 20 ((c.perm τ : ℕ) : ℤ) }
  have hR2 : c.Regs σ2 := hR1.update (by decide) _
  have h20 : σ2.loc 20 = c.perm τ := by simp [σ2]
  have hargs := ESR.args (List.Forall₂.cons
      (ESR.var hR2.2.2.2.2.2.1 : ESR lim σ2 r1 (v 6) (c.N : ℤ))
    (List.Forall₂.cons (ESR.var hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 : ESR lim σ2 r1 (v 27) (c.dig : ℤ))
    (List.Forall₂.cons (ESR.var hR2.2.2.2.2.2.2.2.2.2.2.2.1 : ESR lim σ2 r1 (v 13) (c.T : ℤ))
    (List.Forall₂.cons (ESR.addN (ESR.addN (ESR.var h20) (ESR.var hR2.2.2.2.2.2.1)
        (c.word_le ok (by omega))) (ESR.var hR2.2.2.2.2.2.1) (c.word_le ok (by omega)) :
        ESR lim σ2 r1 (v 20 +' v 6 +' v 6) ((c.perm τ+c.N+c.N : ℕ) : ℤ))
    (List.Forall₂.cons (ESR.const (by omega) : ESR lim σ2 r1 (k 0) ((0 : ℕ) : ℤ))
    (List.Forall₂.cons (ESR.var h20) List.Forall₂.nil))))))
  have hData : ∀ i < c.N, ∀ j : Fin c.T, σ2.mem (c.dig+i*c.T+j.val) =
      if c.word μ0 τ i j then 1 else 0 := fun i hi j => (a3 i hi j).1
  have hDLive : ∀ i < c.N, ∀ j : Fin c.T, ((c.dig+i*c.T+j.val : ℕ) : ℤ) ∈ r1 :=
    fun i hi j => (a3 i hi j).2
  refine IEnds.callThen (x := 19) (l2wbk_radix_imeets (d := d+1) (r := r1) (n := c.N) (digits := c.dig)
    (bits := c.T) (cnt := c.perm τ+c.N+c.N) (perm := c.perm τ) (c.word μ0 τ) hRadix hCount hCopy
    (by omega) hsw (by omega) (le_trans (by exact_mod_cast hTlt.le) hTw) (by omega) (by omega)
    (by omega) hData hDLive) hargs.1 (by simpa using hargs.2.1) hargs.2.2 (by omega)
    (by simp only [eRad,e75,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret μ3 r3 ⟨⟨π,hπ,hseg,hsort⟩,hkeep,hr3,hpl⟩
  have hπlen : π.length = c.N := by simpa using hπ.length_eq
  have hπlt : ∀ i ∈ π, i < c.N := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  have hsort' : (π.map (c.cd μ0 τ)).Pairwise (· ≤ ·) := by
    have e : ∀ i ∈ π, (walshWordIndex c.T (c.word μ0 τ i)).val = c.cd μ0 τ i :=
      fun i hi => c.word_index tab hτ (hπlt i hi)
    rw [List.map_congr_left e] at hsort
    exact hsort
  set σ3 : State := ⟨Function.update σ2.loc 19 ret,μ3⟩
  have hR3 : c.Regs σ3 := hR2.update (by decide) _
  have h20' : σ3.loc 20 = c.perm τ := by simp [σ3,σ2]
  have h17'' : σ3.loc 17 = τ := by simp [σ3,σ2,h17']
  have hO : ESR lim σ3 r3 (v 20 +' v 6 +' v 6 +' k 3) ((c.off τ : ℕ) : ℤ) := by
    have := ESR.addN (ESR.addN (ESR.addN (ESR.var h20') (ESR.var hR3.2.2.2.2.2.1)
      (c.word_le ok (by omega))) (ESR.var hR3.2.2.2.2.2.1) (c.word_le ok (by omega)))
      (ESR.const (by omega) : ESR lim σ3 r3 (k 3) ((3 : ℕ) : ℤ)) (c.word_le ok (by omega))
    rwa [show c.perm τ+c.N+c.N+3 = c.off τ by omega] at this
  refine IEnds.setThen _ hO.1 hO.2.1 hO.2.2 (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 23 ((c.off τ : ℕ) : ℤ) }
  have hR4 : c.Regs σ4 := hR3.update (by decide) _
  have hmem4 : ∀ z < c.fr, σ4.mem z = μ0 z := fun z hz => by
    change μ3 z = _
    rw [hkeep z (by omega)]
    change σ1.mem z = _
    rw [a2 z (Or.inl (by omega))]; exact hmem z hz
  refine IEnds.seq (c.N*200+40) (l2wbkScan_iends (d := d) (π := π) ok tab hR4 (by simp [σ4,h17''])
    hτ (by simp [σ4,h20']) (by simp [σ4]) hmem4 (hlive.trans (a4.trans hr3)) hπlen hπlt
    (by simpa [σ4,σ3] using hseg) (by simpa [σ4,σ3] using hpl)) ?_ (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ5 r5 ⟨s1,s24,s2,s3,s4⟩
  have hR5 : c.Regs σ5 := hR4.of_loc fun y hy => by
    simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact s1 y (by omega) (by omega)
  have h17_5 : σ5.loc 17 = τ := by rw [s1 17 (by omega) (by omega)]; simp [σ4,h17'']
  have h20_5 : σ5.loc 20 = c.perm τ := by rw [s1 20 (by omega) (by omega)]; simp [σ4,h20']
  have h23_5 : σ5.loc 23 = c.off τ := by rw [s1 23 (by omega) (by omega)]; simp [σ4]
  set L := l2wBrk (l2wbkF c μ0 τ π) (c.N-1)
  have hLl : L.length ≤ c.N := l2wbk_brk_len_le _ hN1
  -- header
  have hH : ∀ i < 3, ESR lim σ5 r5 (v 26 +' k 3 *' v 17 +' k i) ((c.bt+3*τ+i : ℕ) : ℤ) := by
    intro i hi
    exact ESR.addN (ESR.addN (ESR.var hR5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (ESR.mulN (ESR.const (by omega)) (ESR.var h17_5) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))) (ESR.const (by omega)) (c.word_le ok (by omega))
  have hH0 : ESR lim σ5 r5 (v 26 +' k 3 *' v 17) ((c.bt+3*τ : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (ESR.mulN (ESR.const (by omega)) (ESR.var h17_5) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))
  unfold l2wbkHdr
  refine IEnds.storeThen (c.bt+3*τ) (c.perm τ : ℤ) hH0.1 hH0.2.1 trivial h20_5 (by omega) hH0.2.2
    trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hH1 := hH 1 (by omega)
  refine IEnds.storeThen (c.bt+3*τ+1) (L.length : ℤ) hH1.1 hH1.2.1 trivial s24 (by omega)
    hH1.2.2 trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hH2 := hH 2 (by omega)
  refine IEnds.storeVB (c.bt+3*τ+2) (c.off τ : ℤ) hH2.1 hH2.2.1 trivial h23_5 (by omega) hH2.2.2
    trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  -- the new invariant
  set mem6 := Function.update (Function.update (Function.update σ5.mem (c.bt+3*τ) (c.perm τ : ℤ))
    (c.bt+3*τ+1) (L.length : ℤ)) (c.bt+3*τ+2) (c.off τ : ℤ)
  have hmem6 : ∀ z, z ≠ c.bt+3*τ → z ≠ c.bt+3*τ+1 → z ≠ c.bt+3*τ+2 → mem6 z = σ5.mem z := by
    intro z h1 h2 h3
    simp only [mem6,Function.update_apply,if_neg h1,if_neg h2,if_neg h3]
  -- σ5.mem vs σ.mem
  have hm5 : ∀ z, z < c.perm τ → (z < c.dig ∨ c.dig+c.N*c.T ≤ z) → σ5.mem z = σ.mem z := by
    intro z hz hz'
    rw [s2 z (Or.inl (by omega))]
    change μ3 z = _
    rw [hkeep z hz]
    exact a2 z hz'
  refine ⟨by simp [Function.update_apply,h17_5],?_⟩
  refine ⟨hR5.update (by decide) _,fun y hy => ?_,fun i hi => ?_,?_,fun z hz => ?_,
    hlive.trans (a4.trans (hr3.trans (s4.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))))),fun τ' hτ' => ?_⟩
  · simp only [Function.update_apply,if_neg (show y ≠ 17 by omega)]
    rw [s1 y (by omega) (by omega)]
    simp only [σ4,σ3,σ2,Function.update_apply,if_neg (show y ≠ 23 by omega),
      if_neg (show y ≠ 19 by omega),if_neg (show y ≠ 20 by omega)]
    rw [a1 y (by omega) (by omega)]
    exact hlo y hy
  · change mem6 _ = _
    rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
    exact hpow i hi
  · exact hpowL.mono (a4.trans (hr3.trans (s4.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))))
  · change mem6 _ = _
    rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
    exact hmem z hz
  · set r6 := insert ((c.bt+3*τ+2 : ℕ) : ℤ) (insert ((c.bt+3*τ+1 : ℕ) : ℤ)
      (insert ((c.bt+3*τ : ℕ) : ℤ) r5))
    have hr56 : r5 ⊆ r6 := (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
      (Set.subset_insert _ _))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hτ' with hτ'|rfl
    · -- an old round
      have hτ'Z : (τ'+1)*c.Z ≤ τ*c.Z := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hτ'Z
      have hpp' : c.perm τ' = c.P0+τ'*c.Z := rfl
      refine (hhdr τ' hτ').transport hN1 (fun i hi => ?_) (fun z hz1 hz2 => ?_)
        (a4.trans (hr3.trans (s4.trans hr56)))
      · change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
      · change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inr (by omega))]
    · -- the new round
      refine ⟨π,hπ,fun i hi => ?_,hsort',?_,?_,?_,?_,?_,fun b hb => ?_⟩
      · have : i < c.N := by simpa [hπlen] using hi
        change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),s2 _ (Or.inl (by omega))]
        exact hseg i hi
      · intro i h1 h2
        exact hr56 (s4 (hpl i h1 h2))
      · simp [mem6]
      · simp [mem6,Function.update_apply,L]
      · simp [mem6,Function.update_apply]
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl|rfl|rfl <;> simp [r6]
      · obtain ⟨t1,t2⟩ := s3 b hb
        change mem6 _ = _ ∧ _
        rw [hmem6 _ (by omega) (by omega) (by omega)]
        exact ⟨t1,hr56 t2⟩

end Round

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the prelude
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Pre

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

/-- The doubling loop: `v 11 = 2^b ≥ 2n`, `v 12 = b = clog₂(2n)`. -/
theorem l2wbk_double_iends {σ : State} {r : Set ℤ} {n : ℕ} (hn : 1 ≤ n) (h5 : σ.loc 5 = n)
    (h11 : σ.loc 11 = 1) (h12 : σ.loc 12 = 0) (hw : ((4*n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.while (v 11 <' v 5 +' v 5) (.set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)))
      σ r (Nat.clog 2 (2*n)*14+6) (fun σ' r' =>
        σ'.loc 11 = ((2^Nat.clog 2 (2*n) : ℕ) : ℤ) ∧ σ'.loc 12 = (Nat.clog 2 (2*n) : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  set m := Nat.clog 2 (2*n)
  have hlt : ∀ i < m, 2^i < 2*n := fun i hi => (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hi
  have hge : 2*n ≤ 2^m := Nat.le_pow_clog (by norm_num) _
  have hm4 : ∀ i ≤ m, 2^i ≤ 4*n := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simp; omega
    · have := hlt (i-1) (by omega)
      have e : 2^i = 2*2^(i-1) := by rw [← pow_succ']; congr 1; omega
      omega
  have hmn : m ≤ 4*n := le_trans (Nat.lt_two_pow_self).le (hm4 m le_rfl)
  have hW : ∀ v ≤ 4*n, (v : ℤ) ≤ lim.word := fun v hv => le_trans (by exact_mod_cast hv) hw
  have hcost : (v 11 <' v 5 +' v 5).cost = 5 := by simp [Cond.cost,Expr.cost]
  have := IEnds.while (lim := lim) (P := P) (d := d) (c := v 11 <' v 5 +' v 5)
    (s := .set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)) (σ := σ) (r := r)
    (Q := fun σ' r' => σ'.loc 11 = ((2^m : ℕ) : ℤ) ∧ σ'.loc 12 = (m : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (fun i σ' r' => σ'.loc 11 = ((2^i : ℕ) : ℤ) ∧ σ'.loc 12 = (i : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) m 8
    ⟨by simp [h11],by simp [h12],fun _ _ _ => rfl,rfl,rfl⟩ ?_ ?_
  · rw [hcost] at this; exact this
  · rintro i σ' r' hi ⟨a11,a12,ay,am,rfl⟩
    have h5' : σ'.loc 5 = n := by rw [ay 5 (by omega) (by omega)]; exact h5
    have h2i := hlt i hi
    have h2i1 := hm4 (i+1) hi
    have hc := ESR.addN (r := r') (ESR.var (lim := lim) h5') (ESR.var h5') (hW (n+n) (by omega))
    refine ⟨⟨trivial,hc.1⟩,?_,⟨trivial,hc.2.2⟩,?_⟩
    · show σ'.loc 11 < (v 5 +' v 5).val σ'
      rw [hc.2.1,a11]; exact_mod_cast (show 2^i < n+n by omega)
    have hd := ESR.addN (r := r') (ESR.var (lim := lim) a11) (ESR.var a11) (hW _ (by omega))
    refine IEnds.setE hd (by simp [Expr.cost]) ?_
    have a12' : ({ σ' with loc := Function.update σ'.loc 11 ((2^i+2^i : ℕ) : ℤ) } : State).loc 12 = i := by
      simp [Function.update_apply,a12]
    have he := ESR.addN (r := r') (ESR.var (lim := lim) a12') (ESR.const (hW 1 (by omega)))
      (hW (i+1) (by have := (Nat.lt_two_pow_self (n := i+1)); omega))
    refine IEnds.set he.1 he.2.2 (by simp [Expr.cost]) ⟨?_,?_,?_,am,rfl⟩
    · simp [Function.update_apply]; rw [pow_succ]; push_cast; ring
    · rw [he.2.1]; simp [Function.update_apply]
    · intro y h1 h2; simp [Function.update_apply,h1,h2,ay y h1 h2]
  · rintro σ' r' ⟨a11,a12,ay,am,rfl⟩
    have h5' : σ'.loc 5 = n := by rw [ay 5 (by omega) (by omega)]; exact h5
    have hc := ESR.addN (r := r') (ESR.var (lim := lim) h5') (ESR.var h5') (hW (n+n) (by omega))
    refine ⟨⟨trivial,hc.1⟩,?_,⟨trivial,hc.2.2⟩,a11,a12,ay,am,rfl⟩
    show ¬ σ'.loc 11 < (v 5 +' v 5).val σ'
    rw [hc.2.1,a11]; exact_mod_cast (show ¬ 2^m < n+n by omega)

/-- The powers loop: `pow[j] = 2^j` for `j < T`. -/
theorem l2wbk_powers_iends {σ : State} {r : Set ℤ} {fr T : ℕ} (h2 : σ.loc 2 = fr) (h13 : σ.loc 13 = T)
    (h14 : σ.loc 14 = 1) (hw : ((2^T : ℕ) : ℤ) ≤ lim.word) (hsp : fr+T ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 13) (.store (v 2 +' v 15) (v 14) ;; .set 14 (v 14 +' v 14)))
      σ r (T*18+6) (fun σ' r' =>
        (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
        (∀ i < T, σ'.mem (fr+i) = ((2^i : ℕ) : ℤ)) ∧
        (∀ z, (z < fr ∨ fr+T ≤ z) → σ'.mem z = σ.mem z) ∧
        OracleWalshInitializedRange r' fr T ∧ r ⊆ r') := by
  have hW : ∀ i ≤ T, ((2^i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi) hw
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le) hw
  refine IEnds.forVar (fun j σ' r' => σ'.loc 14 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, σ'.mem (fr+i) = ((2^i : ℕ) : ℤ) ∧ ((fr+i : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < fr ∨ fr+j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') T (fun _ => 10) ?_ ?_ ?_ ?_ hTw ?_
  · exact ⟨by simp [Function.update_apply,h14],fun y h1 h2 => by simp [Function.update_apply,h2],
      fun i hi => absurd hi (Nat.not_lt_zero _),fun z _ => rfl,le_rfl⟩
  · rintro j σ' r' hj h15 ⟨a14,ay,ai,az,ar⟩
    have h2' : σ'.loc 2 = fr := by rw [ay 2 (by omega) (by omega)]; exact h2
    have hA := ESR.addN (lim := lim) (r := r') (ESR.var h2') (ESR.var h15)
      (le_trans (by exact_mod_cast (show fr+j ≤ lim.space by omega)) hsw)
    refine IEnds.storeThen (fr+j) ((2^j : ℕ) : ℤ) hA.1 hA.2.1 trivial a14 (by omega) hA.2.2 trivial
      (by simp [Expr.cost]) ?_
    refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩ (by simp [Expr.cost]) ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [Expr.val,Op.eval,a14]
      rw [abs_of_nonneg (by positivity)]
      have := hW (j+1) hj; push_cast at this ⊢; rw [pow_succ] at this; linarith
    · simp [Function.update_apply,h15]
    · simp [Function.update_apply,Expr.val,Op.eval,a14,pow_succ]; ring
    · intro y h1 h2; simp [Function.update_apply,h1,h2,ay y h1 h2]
    · intro i hi
      change Function.update σ'.mem (fr+j) _ (fr+i) = _ ∧ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [Function.update_of_ne (by omega)]; exact ⟨(ai i hi).1,Set.mem_insert_of_mem _ (ai i hi).2⟩
      · simp
    · intro z hz
      change Function.update σ'.mem (fr+j) _ z = _
      rw [Function.update_of_ne (by omega)]; exact az z (by omega)
    · exact ar.trans (Set.subset_insert _ _)
  · rintro σ' r' h15 ⟨a14,ay,ai,az,ar⟩
    refine ⟨ay,fun i hi => (ai i hi).1,az,fun i h1 h2 => ?_,ar⟩
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := (ai j (by omega)).2
    push_cast at this; exact this
  · rintro j σ' r' hj h15 ⟨a14,ay,-⟩
    exact ⟨trivial,by simp [Expr.val,ay 13 (by omega) (by omega),h13],trivial⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]; omega

end Pre

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: from the round facts to `L2WBucketsAt`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem l2wTau_surj {k τ : ℕ} (hτ : τ < 4*k) :
    ∃ side opp start, start < k ∧ l2wTau k side opp start = τ := by
  unfold l2wTau
  by_cases h1 : τ < k
  · exact ⟨false,false,τ,h1,by simp⟩
  by_cases h2 : τ < 2*k
  · exact ⟨false,true,τ-k,by omega,by simp; omega⟩
  by_cases h3 : τ < 3*k
  · exact ⟨true,false,τ-2*k,by omega,by simp; omega⟩
  · exact ⟨true,true,τ-3*k,by omega,by simp; omega⟩

section Tab

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

/-- The pair table gives the table facts and the codes of the signatures. -/
theorem l2wbk_tab_of {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (c : L2wbkCfg)
    (hk : c.k = outer x hp) (hN : c.N = x.n*x.n)
    (hR1 : x.n*x.p ≤ c.R) (hR2 : 2^(mid x hp+outer x hp) ≤ c.R) (hR3 : 4^(outer x hp+outer x hp) ≤ c.R)
    (h : L2WPairTabAt x hp hn source mem live c.pt top) :
    c.TabOk mem live ∧ (∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      c.cd mem (l2wTau c.k side opp start) q = l2wSigCode c.R (l2wPairSig x hp hn source q side opp start)) ∧
    c.pt+c.N*c.S ≤ top := by
  obtain ⟨h1,h2,h3⟩ := h
  have hS : l2wPairStride x hp = c.S := by simp only [l2wPairStride,L2wbkCfg.S,hk]
  rw [hS] at h1 h2 h3
  have hlt := l2wPairSig_lt (hn := hn) (source := source) hR1 hR2 hR3
  have hSS : c.S = 4+4*c.k := rfl
  -- the word cells
  have hw : ∀ q < c.N, ∀ i < 4, ∃ w : ℕ, w < c.R ∧ mem (c.pt+q*c.S+i) = w ∧
      (∀ side opp start, i = 0 → w = (l2wPairSig x hp hn source q side opp start).1.1) ∧
      (∀ side opp start, i = 1 → w = (l2wPairSig x hp hn source q side opp start).1.2.1) ∧
      (∀ side opp start, i = 2 → w = (l2wPairSig x hp hn source q side opp start).1.2.2.1) ∧
      (∀ side opp start, i = 3 → w = (l2wPairSig x hp hn source q side opp start).1.2.2.2) := by
    intro q hq i hi
    obtain ⟨hseg,-⟩ := h1 q (by rw [← hN]; exact hq)
    have l0 := hlt q false false 0
    interval_cases i
    · exact ⟨_,l0.1,hseg 0 (by simp),fun _ _ _ _ => rfl,fun _ _ _ h => by omega,
        fun _ _ _ h => by omega,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.1,hseg 1 (by simp),fun _ _ _ h => by omega,fun _ _ _ _ => rfl,
        fun _ _ _ h => by omega,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.2.1,hseg 2 (by simp),fun _ _ _ h => by omega,fun _ _ _ h => by omega,
        fun _ _ _ _ => rfl,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.2.2.1,hseg 3 (by simp),fun _ _ _ h => by omega,fun _ _ _ h => by omega,
        fun _ _ _ h => by omega,fun _ _ _ _ => rfl⟩
  have hkey : ∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      mem (c.pt+q*c.S+(4+l2wTau c.k side opp start)) =
        ((l2wPairSig x hp hn source q side opp start).2 : ℤ) := by
    intro q hq side opp start hs
    have := (h1 q (by rw [← hN]; exact hq)).2 side opp start (by rw [← hk]; exact hs)
    rw [hk,← Nat.add_assoc]; exact this
  refine ⟨fun q hq j hj => ?_,fun q hq side opp start hs => ?_,by rw [hN]; exact h2⟩
  · have hlive : ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live := by
      have hqS := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at hqS
      have hlt' : q*c.S+j < c.N*c.S := by omega
      rw [hN] at hlt'
      have := h3 ((q*c.S+j : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt')
      push_cast at this ⊢; rw [← add_assoc] at this; exact this
    by_cases hj4 : j < 4
    · obtain ⟨w,hwR,hm,-⟩ := hw q hq j hj4
      rw [hm]; exact ⟨by positivity,by exact_mod_cast hwR,hlive⟩
    · obtain ⟨side,opp,start,hs,hτ⟩ := l2wTau_surj (k := c.k) (τ := j-4) (by omega)
      have e := hkey q hq side opp start hs
      rw [hτ,show 4+(j-4) = j by omega] at e
      rw [e]
      exact ⟨by positivity,by exact_mod_cast (hlt q side opp start).2.2.2.2,hlive⟩
  · unfold L2wbkCfg.cd L2wbkCfg.wd
    obtain ⟨w0,-,m0,e0,-⟩ := hw q hq 0 (by omega)
    obtain ⟨w1,-,m1,-,e1,-⟩ := hw q hq 1 (by omega)
    obtain ⟨w2,-,m2,-,-,e2,-⟩ := hw q hq 2 (by omega)
    obtain ⟨w3,-,m3,-,-,-,e3⟩ := hw q hq 3 (by omega)
    rw [m0,m1,m2,m3,hkey q hq side opp start hs]
    simp only [Int.toNat_natCast]
    rw [e0 side opp start rfl,e1 side opp start rfl,e2 side opp start rfl,e3 side opp start rfl]

end Tab

section Buckets

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wOff_le_N {f : ℕ → ℕ} {N b : ℕ} (hN : 0 < N) : l2wOff (l2wBrk f (N-1)) N b ≤ N := by
  unfold l2wOff
  rcases Nat.lt_or_ge b (l2wBrk f (N-1)).length with hb|hb
  · rw [List.getD_eq_getElem _ _ hb]
    have := l2wBrk_le (List.getElem_mem hb); omega
  · rw [List.getD_eq_default _ _ hb]

/-- The round facts give the bucket format. -/
theorem l2wbk_bucketsAt {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (c : L2wbkCfg) (μ0 : ℕ → ℤ)
    (hk : c.k = outer x hp) (hN : c.N = x.n*x.n) (hN1 : 1 ≤ c.N)
    (hcode : ∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      c.cd μ0 (l2wTau c.k side opp start) q = l2wSigCode c.R (l2wPairSig x hp hn source q side opp start))
    (hlt : ∀ q side opp start, L2wSigLt c.R (l2wPairSig x hp hn source q side opp start))
    (hall : ∀ τ < 4*c.k, L2wbkHdrOk c μ0 τ mem live) (htop : c.top ≤ top) :
    L2WBucketsAt x hp hn source mem live c.bt top := by
  have hdg : c.dig = c.bt+12*c.k := rfl
  have hP0 : c.P0 = c.dig+c.N*c.T := rfl
  have htp : c.top = c.P0+4*c.k*c.Z := rfl
  have hZ : c.Z = 3*c.N+4 := rfl
  unfold L2WBucketsAt
  rw [← hk]
  refine ⟨by omega,fun i h0 h1 => ?_,fun side opp start hs => ?_⟩
  · -- the headers are live
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have hj : j < 12*c.k := by omega
    obtain ⟨-,-,-,-,-,-,-,-,hl,-⟩ := hall (j/3) (by omega)
    have := hl (j%3) (Nat.mod_lt _ (by norm_num))
    rw [show c.bt+3*(j/3)+j%3 = c.bt+j by omega] at this
    push_cast at this; exact this
  set τ := l2wTau c.k side opp start with hτdef
  have hτ : τ < 4*c.k := l2wTau_lt side opp hs
  obtain ⟨π,hπ,hseg,hsort,hpl,h5,h6,h7,-,hoff⟩ := hall τ hτ
  have hπlen : π.length = c.N := by simpa using hπ.length_eq
  have hnd : π.Nodup := hπ.nodup_iff.mpr (List.nodup_range)
  have hπlt : ∀ i ∈ π, i < c.N := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  set f := l2wbkF c μ0 τ π with hf
  set L := l2wBrk f (c.N-1) with hL
  have hNpos : 0 < c.N := by omega
  obtain ⟨o0,oN,oinc,oconst⟩ := l2wBrk_facts (f := f) hNpos
  have hLl : L.length ≤ c.N := by
    have := l2wBrk_length_le (f := f) (c.N-1); rw [← hL] at this; omega
  have hgd : ∀ i (hi : i < c.N), π.getD i 0 = π[i]'(by rw [hπlen]; exact hi) := fun i hi =>
    List.getD_eq_getElem _ _ _
  have hgl : ∀ i < c.N, π.getD i 0 < c.N := fun i hi => by
    rw [hgd i hi]; exact hπlt _ (List.getElem_mem _)
  have hfcode : ∀ i < c.N, f i = l2wSigCode c.R (l2wPairSig x hp hn source (π.getD i 0) side opp start) :=
    fun i hi => hcode _ (hgl i hi) side opp start hs
  have hmono : ∀ i j, i ≤ j → j < c.N → f i ≤ f j := by
    intro i j hij hj
    rcases Nat.lt_or_eq_of_le hij with hij|rfl
    · have := List.pairwise_iff_getElem.mp hsort i j (by simp; omega) (by simp; omega) hij
      simp only [List.getElem_map] at this
      simp only [hf,l2wbkF]; rw [hgd i (by omega),hgd j hj]; exact this
    · exact le_rfl
  have hoffN : ∀ b, l2wOff L c.N b ≤ c.N := fun b => l2wOff_le_N hNpos
  rw [hN] at hNpos
  refine ⟨c.perm τ,L.length,c.off τ,fun i => π.getD i 0,l2wOff L c.N,?_,?_,?_,?_,o0,?_,?_,?_,?_,?_,?_,
    ?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · simpa using h5
    · simpa using h6
    · simpa using h7
  · intro i hi
    rw [← hN] at hi
    refine ⟨?_,by rw [← hN]; exact hgl i hi⟩
    have := hseg i (by rw [List.length_map,hπlen]; exact hi)
    simp only [List.getElem_map] at this
    show _ = ((π.getD i 0 : ℕ) : ℤ)
    rw [this,hgd i hi]
  · intro i hi j hj e
    rw [← hN] at hi hj
    change π.getD i 0 = π.getD j 0 at e
    rw [hgd i hi,hgd j hj] at e
    exact (hnd.getElem_inj_iff).mp e
  · intro b hb; exact (hoff b hb).1
  · rw [oN,hN]
  · exact oinc
  · intro b hb i h1 h2
    have hi : i < c.N := lt_of_lt_of_le h2 (hoffN _)
    have hb' : l2wOff L c.N b < c.N := lt_of_le_of_lt h1 hi
    have e := oconst b hb i h1 h2
    rw [hfcode i hi,hfcode _ hb'] at e
    exact l2wSigCode_inj (hlt _ _ _ _) (hlt _ _ _ _) e
  · intro b hb b' hb' hne e
    have hb1 : l2wOff L c.N b < c.N := lt_of_lt_of_le (oinc b hb) (hoffN _)
    have hb1' : l2wOff L c.N b' < c.N := lt_of_lt_of_le (oinc b' hb') (hoffN _)
    apply l2wBrk_distinct (f := f) (by omega) hmono hb hb' hne
    rw [hfcode _ hb1,hfcode _ hb1',e]
  · have : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    have : c.perm τ = c.P0+τ*c.Z := rfl
    rw [← hN]; omega
  · have : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    have : c.off τ = c.P0+τ*c.Z+2*c.N+3 := rfl
    omega
  · intro i h0 h1
    have := hpl i h0 (by rw [hN] at *; exact h1)
    exact this
  · intro i h0 h1
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := (hoff j (by omega)).2
    push_cast at this; exact this

end Buckets

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BankSize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: `l2wb_sizePoly`

The request count `outer·l2Packed` and the crude panel side `Q^{W+1}` are polynomial in `pars`.
With `P = (n+1)(U+1)(s+1)(p+1)` and `M = mid = clog₄(sp)`, `4^M ≤ 4sp+1 ≤ 4P`. Then:
* `outer·l2Packed ≤ outer·l2WidthMax ≤ 294840·pairC·P^9` (`frontierL2P_packed_done`).
* `Q^{W+1} ≤ (2^{262t})^{M+1} ≤ (16P)^{131t}` (`W+1 ≤ 2M+2`, `Q = 2^{131t}`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wb_pars_prod (x : OracleInst) :
    ((foldedScratchOracleTask.pars x).map (·+1)).prod = (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := rfl

theorem l2wb_mid_eq (x : OracleInst) (hp : 0 < x.p) : mid x hp = Nat.clog 4 (x.s*x.p) := rfl

theorem l2wb_pow_mid_le (x : OracleInst) (hp : 0 < x.p) : 4^(mid x hp) ≤ 4*(x.s*x.p)+1 := by
  rw [l2wb_mid_eq]
  rcases Nat.lt_or_ge 1 (x.s*x.p) with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) h
    have e : 4^(Nat.clog 4 (x.s*x.p)) = 4*4^(Nat.clog 4 (x.s*x.p)).pred := by
      rw [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel hc]
    rw [e]
    have := Nat.mul_le_mul_left 4 h1.le
    omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wb_ceil_le (M : ℕ) : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ ≤ 11*M+1 := by
  apply Nat.ceil_le.mpr
  push_cast
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem l2wb_log_le (n : ℕ) : Nat.log 2 n+1 ≤ n+1 := by
  have := Nat.log_le_self 2 n
  omega

theorem l2wb_cutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ 2*M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024864471460624/10^17 ≤ 2*M :=
    Nat.div_le_of_le_mul (by nlinarith)
  omega

theorem l2wb_h2Mid (x : OracleInst) (hp : 0 < x.p) :
    h2Mid (foldedScratchOracleTask.pars x) = mid x hp := by rw [l2wb_mid_eq]; rfl

theorem l2wb_parN (x : OracleInst) : parN (foldedScratchOracleTask.pars x) = x.n := rfl
theorem l2wb_parS (x : OracleInst) : parS (foldedScratchOracleTask.pars x) = x.s := rfl

theorem l2wb_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    fun y hy => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hy; have := l2wb_cutoff_le M; omega)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

set_option maxHeartbeats 2000000 in
/-- (size) The request count and the crude panel side are polynomial. -/
theorem l2wb_sizePoly_done (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC →
    outer x hp*l2Packed x hp plan ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
    (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  obtain ⟨t,ht,hr,hi,hc,-⟩ := l2wAction_spec
  refine ⟨524*t+19+pairC,131*t+9,fun x _ hp plan hG => ?_⟩
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  have hpb : polyBound (524*t+19+pairC) (131*t+9) (foldedScratchOracleTask.pars x) =
      2^(524*t+19+pairC)*P^(131*t+9) := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  set M := mid x hp with hM
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hP1 : 0 < P := by rw [hP]; positivity
  have hR : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP,mul_one]
    calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
  have hNS : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP,mul_one]
    apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNS
  have hPs : x.n+x.s ≤ P := by
    have : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
    omega
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hMP : M ≤ 4*P := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4P
  clear_value P
  have hPk : P^9 ≤ P^(131*t+9) := Nat.pow_le_pow_right hP1 (by omega)
  have h2s : 2^(19+pairC) ≤ 2^(524*t+19+pairC) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpc : pairC < 2^pairC := Nat.lt_two_pow_self
  constructor
  · -- the request count
    have hPk' := frontierL2P_packed_done pairC x hp plan hG
    have hC := l2wb_ceil_le M
    have hO : outer x hp ≤ 45*P := by
      have e : outer x hp = ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M := rfl
      omega
    have hH : h2WidthMax (foldedScratchOracleTask.pars x) ≤ P*(P*P)*(91*P) := by
      unfold h2WidthMax
      rw [l2wb_h2Mid x hp,l2wb_parN,l2wb_parS]
      have a1 : (x.n+x.s-1)/x.s ≤ P := (Nat.div_le_self _ _).trans (by omega)
      have a2 : x.n*x.n ≤ P*P := Nat.mul_le_mul (by omega) (by omega)
      have a3 : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 91*P := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    have hCh : lowChannelCount M ≤ 4*P := (l2wb_channelCount_le M).trans h4P
    have hLg : (Nat.log 2 x.n+1)^2 ≤ P^2 := Nat.pow_le_pow_left ((l2wb_log_le x.n).trans hPn) 2
    have hCu : selectorLowFullFoldCutoff M ≤ 9*P := by have := l2wb_cutoff_le M; omega
    have hWM : l2WidthMax pairC (foldedScratchOracleTask.pars x) ≤
        2*((P*(P*P)*(91*P))*((4*P)*(pairC*P^2)))*(9*P) := by
      unfold l2WidthMax
      rw [l2wb_h2Mid x hp,l2wb_parN]
      gcongr
    calc outer x hp*l2Packed x hp plan
        ≤ (45*P)*(2*((P*(P*P)*(91*P))*((4*P)*(pairC*P^2)))*(9*P)) :=
          Nat.mul_le_mul hO (hPk'.trans hWM)
      _ = (294840*pairC)*P^9 := by ring
      _ ≤ 2^(19+pairC)*P^9 := by
          gcongr
          rw [pow_add]
          exact Nat.mul_le_mul (by norm_num) hpc.le
      _ ≤ 2^(524*t+19+pairC)*P^(131*t+9) := Nat.mul_le_mul h2s hPk
  · -- the crude panel side
    have hW : l2Win x hp+1 ≤ 2*M+2 := by unfold l2Win; omega
    have hQ : l2wAction.rows*l2wAction.inner*l2wAction.cols = 2^(131*t) := by
      rw [hr,hi,hc,← mul_pow,← mul_pow,← pow_add,← pow_add,← pow_mul]
    have e1 : (2^(131*t))^(2*M+2) = 2^(2*(M+1)*(131*t)) := by
      rw [← pow_mul]; congr 1; ring
    have e2 : (4*4^M)^(131*t) = 2^(2*(M+1)*(131*t)) := by
      rw [← pow_succ',show (4 : ℕ)^(M+1) = 2^(2*(M+1)) by rw [pow_mul]; norm_num,← pow_mul]
    calc (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)
        ≤ (2^(131*t))^(2*M+2) := by rw [hQ]; exact Nat.pow_le_pow_right (by positivity) hW
      _ = (4*4^M)^(131*t) := by rw [e1,e2]
      _ ≤ (16*P)^(131*t) := Nat.pow_le_pow_left (by omega) _
      _ = 2^(524*t)*P^(131*t) := by
          rw [mul_pow,show (16 : ℕ) = 2^4 by norm_num,← pow_mul,show 4*(131*t) = 524*t by ring]
      _ ≤ 2^(524*t+19+pairC)*P^(131*t+9) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right hP1 (by omega))

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.l2wb_sizePoly_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 4000000 in
/-- (math) helper lemmas and the source value. -/
theorem l2wbv_finEquiv_symm_symm (n : ℕ) [NeZero n] (m : Fin n) :
    (ZMod.finEquiv n).symm.symm m = ((m.val : ℕ) : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact (Fin.cast_val_eq_self m).symm

theorem l2wbv_middleLayout_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index : ℕ)
    (h : FoldMiddle (mid x hp)) :
    ((walshMiddleLayout (oracleUnitPackedLayout x index hp).middleBits) h).val =
      l2wbvWI h.2+2^mid x hp*l2wbvWI h.1 := by
  rfl

theorem l2wbv_middleDecode_some {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index : ℕ)
    (h : FoldMiddle (mid x hp))
    (hm : l2wbvWI h.2+2^mid x hp*l2wbvWI h.1 < min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p) :
    ∃ t, (oracleUnitPackedLayout x index hp).middleDecode h = some t ∧
      t.1.val = (index/(x.n*x.n))*x.s+(l2wbvWI h.2+2^mid x hp*l2wbvWI h.1)/x.p ∧
      t.2 = (((l2wbvWI h.2+2^mid x hp*l2wbvWI h.1)%x.p : ℕ) : ZMod x.p) := by
  unfold OraclePackedLayout.middleDecode decodeWalshAddress
  simp only [l2wbv_middleLayout_val]
  rw [dif_pos hm]
  refine ⟨_,rfl,?_,?_⟩
  · simp only [OraclePackedLayout.middleRank,walshMiddleRank,Equiv.symm_trans_apply,
      finProdFinEquiv_symm_apply]
    erw [Equiv.prodCongr_symm]
    simp only [Equiv.prodCongr_apply,Prod.map,Fin.coe_divNat]
    rfl
  · simp only [OraclePackedLayout.middleRank,walshMiddleRank,Equiv.symm_trans_apply,
      finProdFinEquiv_symm_apply]
    erw [Equiv.prodCongr_symm]
    simp only [Equiv.prodCongr_apply,Prod.map,Fin.coe_modNat]
    exact (l2wbv_finEquiv_symm_symm _ _).trans rfl

theorem l2wbv_middleDecode_none {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index : ℕ)
    (h : FoldMiddle (mid x hp))
    (hm : ¬ l2wbvWI h.2+2^mid x hp*l2wbvWI h.1 < min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p) :
    (oracleUnitPackedLayout x index hp).middleDecode h = none := by
  unfold OraclePackedLayout.middleDecode decodeWalshAddress
  simp only [l2wbv_middleLayout_val]
  rw [dif_neg hm]

theorem l2wbv_zmod_iff (p : ℕ) [NeZero p] (z : ℕ) (hz : z < p) (u : ℤ) :
    (((z : ℕ) : ZMod p) = (u : ZMod p)) ↔ (z : ℤ) = u % (p : ℤ) := by
  rw [show (((z : ℕ) : ZMod p)) = (((z : ℤ) : ℤ) : ZMod p) by simp,ZMod.intCast_eq_intCast_iff]
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hz)]

theorem l2wbv_rowDecode {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index width band rank : ℕ) :
    (oracleUnitPackedLayout x index hp).physicalBandDecode width band rank =
      if hr : band*width+rank < x.n*oracleUnitSide x.p then
        some (finProdFinEquiv.symm ⟨band*width+rank,hr⟩) else none := by
  unfold OraclePackedLayout.physicalBandDecode selectorPhysicalBandDecode
  by_cases hr : band*width+rank < x.n*oracleUnitSide x.p
  · have hr' : band*width+rank < x.n*(oracleUnitPackedLayout x index hp).side := hr
    simp only [hr,hr',dite_true,Option.map_some]; rfl
  · have hr' : ¬ band*width+rank < x.n*(oracleUnitPackedLayout x index hp).side := hr
    simp only [hr,hr',dite_false,Option.map_none]; rfl

theorem l2wbv_negmod (a c p : ℤ) : (-(a % p)-c) % p = (-a-c) % p := by
  have : -(a % p)-c = (-a-c)+p*(a/p) := by rw [Int.emod_def]; ring
  rw [this,Int.add_mul_emod_self_left]

theorem l2wbv_rowDecode_some {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index width band rank r : ℕ)
    (hr : r < x.n*oracleUnitSide x.p) (e : band*width+rank = r) :
    (oracleUnitPackedLayout x index hp).physicalBandDecode width band rank =
      some (finProdFinEquiv.symm ⟨r,hr⟩) := by
  rw [l2wbv_rowDecode]
  subst e
  rw [dif_pos hr]

theorem l2wbv_rowDecode_none {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (index width band rank r : ℕ)
    (hr : ¬ r < x.n*oracleUnitSide x.p) (e : band*width+rank = r) :
    (oracleUnitPackedLayout x index hp).physicalBandDecode width band rank = none := by
  rw [l2wbv_rowDecode]
  subst e
  rw [dif_neg hr]; rfl

theorem l2wbv_ffl_some {I K H L : Type} (block : Finset K) (A : I → K → ℤ) (d width : ℕ)
    (middle : H → Option (block × ZMod d)) (row : L → Option (I × Fin width)) (h : H) (l : L)
    (t : block × ZMod d) (i : I × Fin width) (hm : middle h = some t) (hr : row l = some i) :
    fullFoldWalshLeftOperand block A d width middle row h l =
      if t.2 = (A i.1 t.1 : ZMod d)+(i.2.val : ZMod d) then 1 else 0 := by
  simp [fullFoldWalshLeftOperand,hm,hr]

theorem l2wbv_ffr_some {J K H L : Type} (block : Finset K) (B : K → J → ℤ) (d width height : ℕ)
    (middle : H → Option (block × ZMod d)) (col : L → Option (J × Fin height)) (h : H) (l : L)
    (t : block × ZMod d) (j : J × Fin height) (hm : middle h = some t) (hr : col l = some j) :
    fullFoldWalshRightOperand block B d width height middle col h l =
      if t.2 = -(B t.1 j.1 : ZMod d)-((width*j.2.val : ℕ) : ZMod d) then 1 else 0 := by
  simp [fullFoldWalshRightOperand,hm,hr]

theorem l2wbv_ffl_none1 {I K H L : Type} (block : Finset K) (A : I → K → ℤ) (d width : ℕ)
    (middle : H → Option (block × ZMod d)) (row : L → Option (I × Fin width)) (h : H) (l : L)
    (hm : middle h = none) : fullFoldWalshLeftOperand block A d width middle row h l = 0 := by
  simp [fullFoldWalshLeftOperand,hm]

theorem l2wbv_ffl_none2 {I K H L : Type} (block : Finset K) (A : I → K → ℤ) (d width : ℕ)
    (middle : H → Option (block × ZMod d)) (row : L → Option (I × Fin width)) (h : H) (l : L)
    (hr : row l = none) : fullFoldWalshLeftOperand block A d width middle row h l = 0 := by
  simp [fullFoldWalshLeftOperand,hr]

theorem l2wbv_ffr_none1 {J K H L : Type} (block : Finset K) (B : K → J → ℤ) (d width height : ℕ)
    (middle : H → Option (block × ZMod d)) (col : L → Option (J × Fin height)) (h : H) (l : L)
    (hm : middle h = none) : fullFoldWalshRightOperand block B d width height middle col h l = 0 := by
  simp [fullFoldWalshRightOperand,hm]

theorem l2wbv_ffr_none2 {J K H L : Type} (block : Finset K) (B : K → J → ℤ) (d width height : ℕ)
    (middle : H → Option (block × ZMod d)) (col : L → Option (J × Fin height)) (h : H) (l : L)
    (hr : col l = none) : fullFoldWalshRightOperand block B d width height middle col h l = 0 := by
  simp [fullFoldWalshRightOperand,hr]

theorem l2wbv_bandSrc_eq {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (source : ℕ → ℤ) (R : ℕ → ℤ)
    (hR : ∀ a < x.n, ∀ b < x.n, R (a*x.n+b) = source (x.bc+a*x.n+b)%(x.p : ℤ) ∧
      R (x.n*x.n+(a*x.n+b)) = source (x.ac+a*x.n+b)%(x.p : ℤ))
    (slab : ℕ) (right : Bool) (band : ℕ)
    (Q : WalshBandBlock (mid x hp) (outer x hp))
    (hQ : Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) (ρ : ℕ)
    (hρ : (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q))
    (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)) :
    l2bkBand x hp source (slab*(x.n*x.n)) right band Q nb a h =
      l2wbvSrcVal x hp R slab right band ρ nb a h := by
  unfold l2bkBand OraclePackedLayout.physicalWalshBand
  refine (dif_pos hQ).trans ?_
  unfold OraclePackedLayout.physicalBandSource
  have hrank : (selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
      (⟨Q,hQ⟩,nb,a)).val = ρ*4^outer x hp+l2wbvWI nb*2^outer x hp+l2wbvWI a := by
    rw [selectorPhysicalSortedSuffixRank_val]
    have : ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort.idxOf
      (selectorPhysicalGoodMask Q) = ρ := by
      have hl : ρ < (l2wSorted x hp).length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hρ; simp at hρ
      have h2 : (l2wSorted x hp)[ρ] = selectorPhysicalGoodMask Q := by
        rw [List.getElem?_eq_getElem hl] at hρ; exact Option.some.inj hρ
      have hnd : (l2wSorted x hp).Nodup := Finset.sort_nodup _ _
      rw [← h2]
      exact hnd.idxOf_getElem ρ hl
    rw [this]
  have hinner : min x.s (x.n-(slab*(x.n*x.n))/(x.n*x.n)*x.s) = min x.s (x.n-slab*x.s) := by
    rcases Nat.eq_zero_or_pos x.n with h0|h0
    · simp [h0]
    · rw [Nat.mul_div_cancel _ (Nat.mul_pos h0 h0)]
  have h4 : (4:ℕ)^outer x hp = 2^outer x hp*2^outer x hp := by rw [← mul_pow]; norm_num
  have hrr : band*selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) +
      (ρ*4^outer x hp+l2wbvWI nb*2^outer x hp+l2wbvWI a) =
      band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ)) := by
    unfold selectorPhysicalBandWidth pcB
    rw [h4]; ring
  unfold l2wbvSrcVal
  dsimp only
  have e : band*selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) +
      ((selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
        (⟨Q,hQ⟩,nb,a)).val = band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ)) := by
    rw [hrank]; exact hrr
  generalize hrdef : band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ)) = r at e ⊢
  generalize hmdef : l2wbvWI h.2+2^mid x hp*l2wbvWI h.1 = mc
  have hmd1 := l2wbv_middleDecode_some (hp := hp) (slab*(x.n*x.n)) h
  have hmd2 := l2wbv_middleDecode_none (hp := hp) (slab*(x.n*x.n)) h
  rw [hinner,hmdef] at hmd1 hmd2
  by_cases hr : r < x.n*oracleUnitSide x.p
  · by_cases hm : mc < min x.s (x.n-slab*x.s)*x.p
    · obtain ⟨t,ht,ht1,ht2⟩ := hmd1 hm
      have hn0 : 0 < x.n := by
        rcases Nat.eq_zero_or_pos x.n with h0|h0
        · simp [h0] at hm
        · exact h0
      rw [Nat.mul_div_cancel _ (Nat.mul_pos hn0 hn0)] at ht1
      have htn : t.1.val < x.n := (Finset.mem_range.mp (Finset.mem_filter.mp t.1.2).1)
      have hjn : r/oracleUnitSide x.p < x.n := by
        have := (oracleUnitSide_bounds hp).1
        exact (Nat.div_lt_iff_lt_mul this).2 hr
      obtain ⟨hR1,hR2⟩ := hR _ hjn t.1.val htn
      have hrow : (oracleUnitPackedLayout x (slab * (x.n * x.n)) hp).physicalBandDecode
          (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))) band
          ((selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
            (⟨Q,hQ⟩,nb,a)).val = some (finProdFinEquiv.symm ⟨r,hr⟩) :=
        l2wbv_rowDecode_some (x := x) (hp := hp) (slab*(x.n*x.n)) _ band _ r hr e
      simp only [hr,hm,and_self,if_true]
      cases right
      · simp only [Bool.false_eq_true,if_false]
        refine (l2wbv_ffl_some _ _ _ _ _ _ _ _ t (finProdFinEquiv.symm ⟨r,hr⟩) ht hrow).trans ?_
        refine if_congr ?_ rfl rfl
        rw [ht2,← ht1,hR1]
        have h1 : ((finProdFinEquiv.symm ⟨r,hr⟩).1 : Fin x.n).val = r/oracleUnitSide x.p := rfl
        have h2 : ((finProdFinEquiv.symm ⟨r,hr⟩).2).val = r%oracleUnitSide x.p := rfl
        simp only [oraclePackedLeft,h1,h2]
        rw [show ((source (x.bc+r/oracleUnitSide x.p*x.n+↑t.1) : ℤ) : ZMod x.p) +
            ((r%oracleUnitSide x.p : ℕ) : ZMod x.p) =
            ((source (x.bc+r/oracleUnitSide x.p*x.n+↑t.1)+((r%oracleUnitSide x.p : ℕ) : ℤ) : ℤ) : ZMod x.p) from by
            rw [Int.cast_add,Int.cast_natCast],
          l2wbv_zmod_iff _ _ (Nat.mod_lt _ hp) _]
        rw [Int.emod_add_emod]
      · simp only [if_true]
        refine (l2wbv_ffr_some _ _ _ _ _ _ _ _ _ t (finProdFinEquiv.symm ⟨r,hr⟩) ht hrow).trans ?_
        refine if_congr ?_ rfl rfl
        rw [ht2,← ht1,hR2]
        have h1 : ((finProdFinEquiv.symm ⟨r,hr⟩).1 : Fin x.n).val = r/oracleUnitSide x.p := rfl
        have h2 : ((finProdFinEquiv.symm ⟨r,hr⟩).2).val = r%oracleUnitSide x.p := rfl
        have h3 : (oracleUnitPackedLayout x (slab * (x.n * x.n)) hp).side = oracleUnitSide x.p := rfl
        simp only [oraclePackedRight,h1,h2,h3]
        rw [show -((source (x.ac+r/oracleUnitSide x.p*x.n+↑t.1) : ℤ) : ZMod x.p) -
            (((oracleUnitSide x.p)*(r%oracleUnitSide x.p) : ℕ) : ZMod x.p) =
            ((-source (x.ac+r/oracleUnitSide x.p*x.n+↑t.1)-(((oracleUnitSide x.p)*(r%oracleUnitSide x.p) : ℕ) : ℤ) : ℤ) : ZMod x.p) from by
            rw [Int.cast_sub,Int.cast_neg,Int.cast_natCast],
          l2wbv_zmod_iff _ _ (Nat.mod_lt _ hp) _]
        rw [l2wbv_negmod]
    · have hrow : (oracleUnitPackedLayout x (slab * (x.n * x.n)) hp).physicalBandDecode
          (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))) band
          ((selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
            (⟨Q,hQ⟩,nb,a)).val = some (finProdFinEquiv.symm ⟨r,hr⟩) :=
        l2wbv_rowDecode_some (x := x) (hp := hp) (slab*(x.n*x.n)) _ band _ r hr e
      have hmd := hmd2 hm
      have hcond : ¬ (r < x.n*oracleUnitSide x.p ∧ mc < min x.s (x.n-slab*x.s)*x.p) := fun hh => hm hh.2
      simp only [hcond,if_false]
      cases right
      · exact l2wbv_ffl_none1 _ _ _ _ _ _ _ _ hmd
      · exact l2wbv_ffr_none1 _ _ _ _ _ _ _ _ _ hmd
  · have hrow := l2wbv_rowDecode_none (x := x) (hp := hp) (slab*(x.n*x.n))
      (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))) band
      ((selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
            (⟨Q,hQ⟩,nb,a)).val r hr e
    have hcond : ¬ (r < x.n*oracleUnitSide x.p ∧ mc < min x.s (x.n-slab*x.s)*x.p) := fun hh => hr hh.1
    simp only [hcond,if_false]
    cases right
    · exact l2wbv_ffl_none2 _ _ _ _ _ _ _ _ hrow
    · exact l2wbv_ffr_none2 _ _ _ _ _ _ _ _ _ hrow

/-- (math) Absolute values of the Walsh sum of a `|·| ≤ 1` table. -/
theorem l2wbv_walsh_bound (x : OracleInst) (hp : 0 < x.p)
    (v : (Fin (outer x hp) → Bool) → ℤ) (hv : ∀ a, |v a| ≤ 1) (fq : Fin (outer x hp) → Bool) :
    |∑ a : Fin (outer x hp) → Bool, binaryWalsh a fq * v a| ≤ ((2^outer x hp : ℕ) : ℤ) := by
  have hw : ∀ a : Fin (outer x hp) → Bool, |(binaryWalsh a fq : ℤ)| = 1 := by
    intro a
    unfold binaryWalsh
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  calc |∑ a : Fin (outer x hp) → Bool, binaryWalsh a fq * v a|
      ≤ ∑ a : Fin (outer x hp) → Bool, |(binaryWalsh a fq : ℤ) * v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (outer x hp) → Bool, (1 : ℤ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul,hw a,one_mul]; exact hv a
    _ = ((2^outer x hp : ℕ) : ℤ) := by simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WriteBank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: towards `frontierL2W_bankFits` (the root-line exponent)

The B2 count `l2wBankWork` has two terms, `cells·good²·(root+yates)`.

**Root term.** Use `bands·|good| ≤ n·side/4^k+|good|` and `width = |good|·4^k`. The term splits into
* `A = (n·side)²·(n/s)·12^M·(3/4)^k·polylog`;
* `B = |good|²·12^{M+k}·(n/s)·polylog`.

With `k ≥ (c-1)M`, `4^M ≥ sp` and `γ := log₄12+(c-1)·log₄(3/4) < 0`, term A is at most
`n^{3+b(γ-1)+φ(1+γ)}`, against the read slot `n^{3-b+(b+φ)·reads}`. The exponent gap is
`R(φ) = b(reads-γ)-φ(1+γ-reads)`. It is linear in `φ` and positive on `[0, b+10⁻¹⁴]`:
`R(b) = 3.98·10⁻⁵`. Term B has the same gap at `φ = b`.

**Yates term.** Through `frontierL2P_levelStartup_done` it is at most `n^{3+φ/2-3b/2+(b+φ)ψ}`.
The gap is `(b-φ)/2+(b+φ)(reads-ψ) ≥ 9·10⁻¹⁰` with the provable `reads ≥ 0.40305471`. The
exact finite count has gap `≈ 0.023·log₂n` bits (scratch `l2w/bankfits_finite.py`).

This file proves the exponent facts: `l2w_logb_two_three_le`, `l2w_gamma_le` and
`l2w_root_gap`.
-/

namespace APSPResearch
namespace Frontier

/-- `log₂3 ≤ 485/306`, from `3^306 ≤ 2^485`. -/
theorem l2w_logb_two_three_le : Real.logb 2 3 ≤ 485/306 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  have h : (3 : ℝ)^(306 : ℕ) ≤ ((2 : ℝ)^((485/306 : ℝ)))^(306 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ)^((485/306 : ℝ))),← Real.rpow_mul (by norm_num)]
    norm_num
    have : (3 : ℕ)^306 ≤ 2^485 := by decide
    exact_mod_cast this
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

/-- The root rate: `γ = log₄12+(c-1)·log₄(3/4) ≤ -0.09736`. The true value is `-0.097392`. -/
theorem l2w_gamma_le :
    Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4) ≤ -9736/100000 := by
  have h4 : Real.logb 4 = fun y => Real.logb 2 y/2 := by
    funext y
    rw [show (4 : ℝ) = 2^(2 : ℕ) by norm_num,Real.logb,Real.logb,Real.log_pow]
    push_cast; ring
  have h12 : Real.logb 2 12 = 2+Real.logb 2 3 := by
    rw [show (12 : ℝ) = 2^(2 : ℕ)*3 by norm_num,Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_pow]
    simp [Real.logb_self_eq_one]
  have h34 : Real.logb 2 (3/4) = Real.logb 2 3-2 := by
    rw [Real.logb_div (by norm_num) (by norm_num),show (4 : ℝ) = 2^(2 : ℕ) by norm_num,
      Real.logb_pow]
    simp [Real.logb_self_eq_one]
  have h3 := l2w_logb_two_three_le
  simp only [h4,h12,h34]
  nlinarith

/-- (root gap) For every phase `0 ≤ φ ≤ b+10⁻¹⁴`, with `γ ≤ -0.09736` and the provable
`reads ≥ 0.40305471`, the root exponent sits below the read slot by `10⁻⁵`:
`b(γ-1)+φ(1+γ)+10⁻⁵ ≤ -b+(b+φ)·reads`. -/
theorem l2w_root_gap {γ reads φ : ℝ} (hγ : γ ≤ -9736/100000) 
    (hreads : 40305471/10^8 ≤ reads) (hφ : 0 ≤ φ)
    (hφb : φ ≤ fullFoldWitnessBlockExponent+1/10^14) :
    fullFoldWitnessBlockExponent*(γ-1)+φ*(1+γ)+1/10^5 ≤
      -fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+φ)*reads := by
  unfold fullFoldWitnessBlockExponent at *
  nlinarith

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_gamma_le
#print axioms APSPResearch.Frontier.l2w_root_gap

end

/-! ### merged from `FrontierL2_Prep_Startup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: the generalized startup lemma (B4-math)

`frontierL2P_levelStartup_done : type_of% @frontierL2P_levelStartup`, with `M₀ = 100`.

Proof (all exponents base 2, `W = ⌊(36M+24)/25⌋`, `k = ⌈10.107M⌉-M`, `A = cutoff-1 = ⌊2vM⌋`,
`t = A-a`, `r = rem·W/k`):
* discrete tangent for binomials: `C(2M,a)·8^t ≤ C(2M,A)` since `9A ≤ 2M`;
* `C(2M,A) ≤ lowChannelCount M` (one summand);
* geometric ball bound at `x = 1/20`: `ball(W,r) ≤ 2^{(9/125)W+(13/3)r}`;
* `r ≤ 0.047·W+t/2`, from `2rem ≤ (M-A)+t`, `1000(M-A) ≤ 94k` (`M ≥ 61`) and `W ≤ k`;
* exponent: `M+1.1((9/125)W+(13/3)r)-3t ≤ W` since `25W ≥ 36M`:
  the `W` coefficient is `25/36+0.0792+0.22403 = 0.99768 ≤ 1` and the `t` coefficient is
  `1.1·(13/3)/2-3 = -0.617 ≤ 0`.
-/

namespace APSPResearch
namespace Frontier

open APSP.PriceCertificate

/-- Discrete tangent line of the binomial row below `n/9`. -/
theorem l2s_choose_chain {n A : ℕ} (hA : 9*A ≤ n) :
    ∀ d a, a+d ≤ A → n.choose a*8^d ≤ n.choose (a+d) := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a h
    have h1 := ih a (by omega)
    have h2 := Nat.choose_succ_right_eq n (a+d)
    have h3 : 8*(a+d+1) ≤ n-(a+d) := by omega
    have h4 : n.choose (a+d)*8 ≤ n.choose (a+d+1) := by
      have : n.choose (a+d)*8*(a+d+1) ≤ n.choose (a+d+1)*(a+d+1) := by
        rw [h2,mul_assoc]; exact Nat.mul_le_mul_left _ h3
      exact Nat.le_of_mul_le_mul_right this (by omega)
    calc n.choose a*8^(d+1) = n.choose a*8^d*8 := by ring
      _ ≤ n.choose (a+d)*8 := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [show a+(d+1) = a+d+1 by omega]; exact h4

/-- The geometric ball bound at `x = 1/20`, in base 2. -/
theorem l2s_ball_le (size cap : ℕ) :
    (binaryBallVolume size cap : ℝ) ≤ (2 : ℝ)^((9/125 : ℝ)*size+(13/3 : ℝ)*cap) := by
  have hA : (21/20 : ℝ) ≤ (2 : ℝ)^(9/125 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 21/20)
      (by positivity : (0 : ℝ) ≤ 2^(9/125 : ℝ)) (by decide : (125 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (9/125 : ℝ)*((125 : ℕ) : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  have hB : (20 : ℝ) ≤ (2 : ℝ)^(13/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 20)
      (by positivity : (0 : ℝ) ≤ 2^(13/3 : ℝ)) (by decide : (3 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (13/3 : ℝ)*((3 : ℕ) : ℝ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
  have hG := selectorLowBinaryBall_geometric_le size cap (1/20) (by norm_num) (by norm_num)
  rw [one_div,inv_pow,mul_inv_le_iff₀ (by positivity : 0 < (20 : ℝ)^cap),
    show (1+(20 : ℝ)⁻¹ : ℝ) = 21/20 by norm_num] at hG
  refine hG.trans ?_
  calc
    _ ≤ ((2 : ℝ)^(9/125 : ℝ))^size*((2 : ℝ)^(13/3 : ℝ))^cap :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hA _) (pow_le_pow_left₀ (by positivity) hB _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

theorem frontierL2P_levelStartup_done : type_of% @frontierL2P_levelStartup := by
  refine ⟨100,?_⟩
  intro M hM a ha rem harem
  -- names
  set W : ℕ := (36*M+24)/25 with hWdef
  set K : ℕ := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M with hKdef
  set r : ℕ := rem*W/K with hrdef
  set A : ℕ := 2*M*8024864471460624/10^17 with hAdef
  have hcut : selectorLowFullFoldCutoff M = A+1 := rfl
  rw [hcut] at ha
  have haA : a ≤ A := by omega
  -- arithmetic facts on `A`
  have hZ : A*10^17 ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hZ' : 2*M*8024864471460624 < (A+1)*10^17 := by
    have := Nat.lt_mul_div_succ (2*M*8024864471460624) (show 0 < 10^17 by norm_num)
    rw [← hAdef] at this
    linarith
  have hAR : (16049728942921248 : ℝ)*M < ((A : ℝ)+1)*100000000000000000 := by
    have h : ((2*M*8024864471460624 : ℕ) : ℝ) < (((A+1)*10^17 : ℕ) : ℝ) := by exact_mod_cast hZ'
    push_cast at h
    linarith
  norm_num at hZ hZ'
  have h9A : 9*A ≤ 2*M := by omega
  have hAM : A ≤ M := by omega
  -- `W`
  have hW25 : 36*M ≤ 25*W := by omega
  have hW25' : 25*W ≤ 36*M+24 := by omega
  have hWR : (36 : ℝ)*M ≤ 25*W := by exact_mod_cast hW25
  have hWR' : (25 : ℝ)*W ≤ 36*M+24 := by exact_mod_cast hW25'
  -- `K`
  have hMR : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have hCeil : (10107/1000 : ℝ)*M ≤ (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hMC : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
    have : (M : ℝ) ≤ (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  have hKR : (9107/1000 : ℝ)*M ≤ (K : ℝ) := by
    rw [hKdef,Nat.cast_sub hMC]; linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hWK : (W : ℝ) ≤ K := by linarith
  have hMA : (1000 : ℝ)*((M : ℝ)-A) ≤ 94*K := by linarith
  -- `r ≤ 0.047 W + t/2`
  have hrem : (2 : ℝ)*rem ≤ (M : ℝ)-A+((A : ℝ)-a) := by
    have : 2*rem ≤ M-a := by omega
    have h' : ((2*rem : ℕ) : ℝ) ≤ ((M-a : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  have hr : (r : ℝ) ≤ (47/1000 : ℝ)*W+((A : ℝ)-a)/2 := by
    have h1 : (r : ℝ) ≤ ((rem*W : ℕ) : ℝ)/(K : ℝ) := Nat.cast_div_le
    push_cast at h1
    set q : ℝ := (W : ℝ)/K with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one hKpos).mpr hWK
    have hKq : (K : ℝ)*q = W := by rw [hq]; field_simp
    have h2 : (rem : ℝ)*W/K = rem*q := by rw [hq,mul_div_assoc]
    rw [h2] at h1
    have hta : (0 : ℝ) ≤ (A : ℝ)-a := by
      have : (a : ℝ) ≤ A := by exact_mod_cast haA
      linarith
    have h3 : (2 : ℝ)*rem*q ≤ ((M : ℝ)-A)*q+((A : ℝ)-a)*q := by
      have := mul_le_mul_of_nonneg_right hrem hq0
      linarith
    have h4 : (1000 : ℝ)*((M : ℝ)-A)*q ≤ 94*W := by
      have := mul_le_mul_of_nonneg_right hMA hq0
      rw [mul_assoc (94 : ℝ),hKq] at this
      linarith
    have h5 : ((A : ℝ)-a)*q ≤ (A : ℝ)-a := mul_le_of_le_one_right hta hq1
    linarith
  -- the three bounds
  have hChoose : ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)) ≤ ((2*M).choose A : ℝ) := by
    have h := l2s_choose_chain h9A (A-a) a (by omega)
    rw [show a+(A-a) = A by omega] at h
    have h' : ((2*M).choose a : ℝ)*(8 : ℝ)^(A-a) ≤ ((2*M).choose A : ℝ) := by exact_mod_cast h
    have h8 : (8 : ℝ)^(A-a) = (2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)) := by
      rw [← Nat.cast_sub haA, show (8 : ℝ) = (2 : ℝ)^(3 : ℝ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
    rw [h8] at h'
    exact h'
  have hCount : ((2*M).choose A : ℝ) ≤ (lowChannelCount M : ℝ) := by
    have : (2*M).choose A ≤ lowChannelCount M := by
      unfold lowChannelCount
      rw [hcut]
      exact Finset.single_le_sum (f := fun k => (2*M).choose k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self A))
    exact_mod_cast this
  have hFour : ((4 : ℝ)^M)^(1/2 : ℝ) = (2 : ℝ)^(M : ℝ) := by
    rw [show (4 : ℝ)^M = (2 : ℝ)^((2 : ℝ)*M) by
        rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)],
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hBall : (binaryBallVolume W r : ℝ)^(11/10 : ℝ) ≤
      (2 : ℝ)^((11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r)) := by
    rw [mul_comm (11/10 : ℝ),Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (l2s_ball_le W r) (by norm_num)
  have hTwoW : (2 : ℝ)^W = (2 : ℝ)^(W : ℝ) := (Real.rpow_natCast _ _).symm
  -- the exponent
  have hExp : (M : ℝ)+(11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r) ≤ (3 : ℝ)*((A : ℝ)-a)+W := by
    have hta : (0 : ℝ) ≤ (A : ℝ)-a := by
      have : (a : ℝ) ≤ A := by exact_mod_cast haA
      linarith
    have hW0 : (0 : ℝ) ≤ W := by positivity
    linarith
  rw [hFour,hTwoW]
  calc ((2*M).choose a : ℝ)*((2 : ℝ)^(M : ℝ)*(binaryBallVolume W r : ℝ)^(11/10 : ℝ))
      ≤ ((2*M).choose a : ℝ)*((2 : ℝ)^(M : ℝ)*
          (2 : ℝ)^((11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r))) := by gcongr
    _ = ((2*M).choose a : ℝ)*(2 : ℝ)^((M : ℝ)+(11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r)) := by
      rw [Real.rpow_add (by norm_num)]
    _ ≤ ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)+W) := by
      gcongr
      · norm_num
    _ = ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a))*(2 : ℝ)^(W : ℝ) := by
      rw [Real.rpow_add (by norm_num),mul_assoc]
    _ ≤ ((2*M).choose A : ℝ)*(2 : ℝ)^(W : ℝ) := by gcongr
    _ ≤ (lowChannelCount M : ℝ)*(2 : ℝ)^(W : ℝ) := by gcongr

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2P_levelStartup_done

end

/-! ### merged from `FrontierL2_Build_WriteBankFits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_bankFits` (proof)

`l2wBankWork = (bands·good)²·slabs·runs·shifts·2·(root+yates)`. With the band fit
`width ≤ n·side` (`selectorPhysicalBands_witnessFit_rounded`, for `n ≥ N`):
`(bands·good)²·16^k ≤ 4(n·side)² ≤ 16n²p`. Then
* root: `12^{M+k}/16^k ≤ (4^M)^γ ≤ n^{(b+φ)γ}` with `γ ≤ -0.09736` (`l2w_twelve_le`);
* yates: `Σ_a C(2M,a)·ball ≤ cutoff·#ch·2^W/2^M` (`l2w_yates_sum`), `#ch ≤ cutoff·(4^M)^ψ`.
The exponents are `3+b(γ-1)+φ(1+γ)` (`l2w_root_gap`) and `3-3b/2+φ/2+(b+φ)ψ`, both below
the read slot `3-b+(b+φ)·reads`; the polylog costs `n^{10⁻¹⁵·8}`. Off the regular set the
clock `g` is the same count with `shiftsL·shiftsR` replaced by `pairC·(log₂n+1)²`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `12^{M+k}/16^k ≤ (4^M)^γ` once `k ≥ (c-1)M`. -/
theorem l2w_twelve_le {M k : ℕ} (hk : (9107/1000 : ℝ)*M ≤ k) :
    (12 : ℝ)^(M+k)/(16 : ℝ)^k ≤
      ((4 : ℝ)^M)^(Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)) := by
  have e1 : (12 : ℝ)^(M+k)/(16 : ℝ)^k = 12^M*(3/4 : ℝ)^(k : ℝ) := by
    rw [Real.rpow_natCast, div_eq_iff (by first | pos_lite | positivity), pow_add, mul_assoc, ← mul_pow]
    norm_num
  have e2 : ((4 : ℝ)^M)^(Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)) =
      12^M*(3/4 : ℝ)^((9107/1000 : ℝ)*M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_add, Real.rpow_add (by norm_num)]
    congr 1
    · rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
    · rw [show (M : ℝ)*((9107/1000)*Real.logb 4 (3/4)) = Real.logb 4 (3/4)*((9107/1000)*M) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk) (by first | pos_lite | positivity)

/-- The startup inventory summed over the channel sizes: `Σ_a C(2M,a)·ball·2^M ≤ cutoff·#ch·2^W`. -/
theorem l2w_yates_sum : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
    ((∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume ((36*M+24)/25)
        ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℕ) : ℝ)*2^M ≤
      (selectorLowFullFoldCutoff M : ℝ)*((lowChannelCount M : ℝ)*2^((36*M+24)/25)) := by
  obtain ⟨M₀, h⟩ := frontierL2P_levelStartup_done
  refine ⟨M₀, fun M hM => ?_⟩
  have hsq : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by first | pos_lite | positivity)]
    norm_num
  push_cast
  rw [Finset.sum_mul]
  calc _ ≤ ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
        (lowChannelCount M : ℝ)*2^((36*M+24)/25) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hc := selectorLowFullFoldCutoff_le M
        have hb := h M hM a ha' ((M-a)/2) (by omega)
        rw [hsq] at hb
        set B := (binaryBallVolume ((36*M+24)/25)
          ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)
        have hB1 : (1 : ℝ) ≤ B := by
          simp only [B]; exact_mod_cast binaryBallVolume_pos _ _
        have hBB : B ≤ B^(11/10 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hB1 (show (1 : ℝ) ≤ 11/10 by norm_num)
        calc ((2*M).choose a : ℝ)*B*2^M = ((2*M).choose a : ℝ)*(2^M*B) := by ring
          _ ≤ ((2*M).choose a : ℝ)*(2^M*B^(11/10 : ℝ)) := by gcongr
          _ ≤ _ := hb
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- The regular case: `l2wBankWork ≤ K·(h2Env+1)` for `n ≥ N`. -/
theorem l2w_bank_regular (pairC : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp),
    PlanGood x hp plan pairC → h2Regular N (foldedScratchOracleTask.pars x) →
    l2wBankWork x hp plan ≤ K*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  obtain ⟨M₀, hY⟩ := l2w_yates_sum
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let γ := Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)
  let ε₁ : ℝ := 1/10^15
  let A : ℝ := 2*(2/ε₁+1)
  let C1 : ℝ := 10^6*((pairC : ℝ)+1)
  let K : ℝ := 4*C1*A^8
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψh : ψ ≤ 1/2 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    simp only [ψ]; linarith
  have hγ := l2w_gamma_le
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 1 ≤ A := by simp only [A]; have : 0 ≤ 2/ε₁ := by positivity
                        linarith
  have hC1 : 0 ≤ C1 := by positivity
  have hK : 0 ≤ K := by positivity
  have hEv1 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)*4^1000)^12 ≤ (n : ℝ)^(88/10^14 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hEv2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ)^M₀ ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (eventually_ge_atTop 2)))
  refine ⟨⌈K⌉₊, N₀, fun x hp plan hG hReg => ?_⟩
  obtain ⟨hN, hs, hp2, hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hReserve0, hM0n, hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hsLo,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsLo hsHi hs1 hsn
  have hp0 : (0 : ℝ) < pv := by exact_mod_cast (show 0 < pv by omega)
  set φ := Real.logb n pv with hφdef
  have hφ0 : 0 ≤ φ := Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ pv by omega))
  have hpφ : (pv : ℝ) = (n : ℝ)^φ := (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  have hφb : φ ≤ b+1/10^14 := (Real.logb_le_iff_le_rpow hn1R hp0).mpr hpb
  -- geometry
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set W := l2Win x hp with hWdef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hM4' : sv*pv ≤ 4^M := hMc ▸ Nat.le_pow_clog (by norm_num) _
  have hspR : (n : ℝ)^(b+φ) ≤ (4 : ℝ)^M := by
    have h1 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
    push_cast at h1
    calc (n : ℝ)^(b+φ) = (n : ℝ)^b*(n : ℝ)^φ := Real.rpow_add hn0 _ _
      _ ≤ (sv : ℝ)*pv := by rw [← hpφ]; gcongr
      _ ≤ _ := h1
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpn : pv ≤ n := by
      have h1 : (pv : ℝ) ≤ n := hpb.trans (by
        calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = n := Real.rpow_one _)
      exact_mod_cast h1
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(sv*pv) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hMM₀ : M₀ ≤ M := by
    have h1 : (4 : ℝ)^M₀ ≤ (4 : ℝ)^M := by
      have h2 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
      push_cast at h2
      have h3 : (sv : ℝ) ≤ (sv : ℝ)*pv := le_mul_of_one_le_right (by first | pos_lite | positivity)
        (by exact_mod_cast (show 1 ≤ pv by omega))
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp h1
  have hkceil := outer_le M
  have hkc : k = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := rfl
  have hkle : k ≤ 10*M+1 := by omega
  have hk : (9107/1000 : ℝ)*M ≤ k := by
    have h1 : (10107/1000 : ℝ)*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := Nat.le_ceil _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
      have : (M : ℝ) ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by linarith
      exact_mod_cast this
    rw [hkc, Nat.cast_sub h2]
    linarith
  -- the band fit `width ≤ n·side`
  have hfit : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) ≤ n*oracleUnitSide pv := by
    have hA1 : (1 : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    have hUp : (pv : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent := by
      rw [← Real.rpow_add hn0]; simpa [add_comm] using hpb
    have hRes : (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^savedFullFoldBandRate ≤
        (n : ℝ)^(1/10^12 : ℝ) := by
      have hbase : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ) := by
        have : (1 : ℝ) ≤ 2*(4 : ℝ)^1000 :=
          one_le_two.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
        exact one_le_mul_of_one_le_of_one_le this hA1
      have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
      calc _ ≤ (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hT
        _ = (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = ((2 : ℝ)*4^1000)^12*((n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by rw [mul_pow]
        _ = ((2 : ℝ)*4^1000)^12*(n : ℝ)^(12/10^14 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ)^(1/10^14 : ℝ)) 12, ← Real.rpow_mul hn0.le]; norm_num
        _ ≤ (n : ℝ)^(88/10^14 : ℝ)*(n : ℝ)^(12/10^14 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    exact selectorPhysicalBands_witnessFit_rounded (index := 0) hp (by omega) hn1 hs
      fullFoldWitnessBlockExponent _ hb0.le le_rfl hA1 hUp hRes _
  -- names of the count
  obtain ⟨good, hgood⟩ : ∃ v : ℕ, v = (selectorPhysicalGoodCatalog M k).card := ⟨_, rfl⟩
  obtain ⟨side, hside⟩ : ∃ v : ℕ, v = oracleUnitSide pv := ⟨_, rfl⟩
  obtain ⟨bands, hbands⟩ : ∃ v : ℕ, v = n*side/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1 := ⟨_, rfl⟩
  obtain ⟨slabs, hslabs⟩ : ∃ v : ℕ, v = (n+sv-1)/sv := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ v : ℕ, v = plan.shiftsL.length*plan.shiftsR.length := ⟨_, rfl⟩
  obtain ⟨cut, hcut⟩ : ∃ v : ℕ, v = selectorLowFullFoldCutoff M := ⟨_, rfl⟩
  obtain ⟨chan, hchan⟩ : ∃ v : ℕ, v = lowChannelCount M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v : ℕ, v = 4^(2*k)/2^W := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v : ℕ, v = ∑ a ∈ Finset.range cut, (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k) := ⟨_, rfl⟩
  have hform : l2wBankWork x hp plan = (bands*good)^2*slabs*(2*(M+k)+1)*sh*2*
      (12^(M+k)*(2*(M+k)+1)+k*2*(D+1)*S*cut*(2*k+1)) := by
    simp only [l2wBankWork, runs, hbands, hgood, hslabs, hsh, hcut, hD, hS, hside, hMdef, hkdef, hWdef,
      hndef, hsdef, hpdef]
    ring
  have hwidth : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) = good*4^k := by
    rw [hgood]; rfl
  have hsq := (oracleUnitSide_bounds hp).2.2.2
  rw [← hside] at hsq hfit
  have hX : bands*good*4^k ≤ 2*(n*side) := by
    have h1 : n*side/(good*4^k)*(good*4^k) ≤ n*side := Nat.div_mul_le_self _ _
    rw [hwidth] at hfit
    have e : bands*good*4^k = n*side/(good*4^k)*(good*4^k)+good*4^k := by
      rw [hbands, hwidth]; ring
    omega
  have e16 : (16 : ℝ)^k = ((4 : ℝ)^k)^2 := by rw [← pow_mul, pow_mul']; norm_num
  have hX2 : (((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k ≤ 16*((n : ℝ)^2*pv) := by
    have h1 : ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k ≤ 2*((n : ℝ)*side) := by exact_mod_cast hX
    have h2 : ((side*side : ℕ) : ℝ) ≤ 4*(pv : ℝ) := by exact_mod_cast hsq.le
    push_cast at h2
    have h0 : (0 : ℝ) ≤ ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    rw [e16]
    calc (((bands*good : ℕ) : ℝ))^2*((4 : ℝ)^k)^2 = (((bands*good : ℕ) : ℝ)*(4 : ℝ)^k)^2 := by ring
      _ ≤ (2*((n : ℝ)*side))^2 := pow_le_pow_left₀ h0 h1 2
      _ = 4*(n : ℝ)^2*((side : ℝ)*side) := by ring
      _ ≤ 4*(n : ℝ)^2*(4*pv) := by gcongr
      _ = _ := by ring
  -- root
  have hroot : (((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k) ≤ 16*((n : ℝ)^2*pv)*((4 : ℝ)^M)^γ := by
    calc (((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k) =
          ((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((12 : ℝ)^(M+k)/(16 : ℝ)^k) := by
          field_simp
      _ ≤ _ := mul_le_mul hX2 (l2w_twelve_le hk) (by first | pos_lite | positivity) (by first | pos_lite | positivity)
  -- yates
  have hWc : W = (36*M+24)/25 := rfl
  have hW4 : W ≤ 4*k := by
    have : 9*M ≤ k := by
      have h : ((9*M : ℕ) : ℝ) ≤ k := by push_cast; linarith only [hk, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      exact_mod_cast h
    omega
  have hDle : (D : ℝ)+1 ≤ 2*(16 : ℝ)^k/2^W := by
    have h1 : (D : ℝ) ≤ ((4^(2*k) : ℕ) : ℝ)/((2^W : ℕ) : ℝ) := by rw [hD]; exact Nat.cast_div_le
    have h2 : (2 : ℝ)^W ≤ (16 : ℝ)^k := by
      calc (2 : ℝ)^W ≤ (2 : ℝ)^(4*k) := pow_le_pow_right₀ (by norm_num) hW4
        _ = (16 : ℝ)^k := by rw [pow_mul]; norm_num
    have h3 : (1 : ℝ) ≤ (16 : ℝ)^k/2^W := (one_le_div (by first | pos_lite | positivity)).mpr h2
    push_cast at h1
    rw [show (4 : ℝ)^(2*k) = 16^k by rw [pow_mul]; norm_num] at h1
    rw [mul_div_assoc]
    linarith
  have hsq2 : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by first | pos_lite | positivity)]
    norm_num
  have hchanR : (chan : ℝ) ≤ cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M) := by
    have h := lowChannelCount_le M
    have e : ((2 : ℝ)^(2*M))^ψ = ((4 : ℝ)^M)^(ψ-1/2)*2^M := by
      rw [show (2 : ℝ)^(2*M) = 4^M by rw [pow_mul]; norm_num, ← hsq2,
        ← Real.rpow_add (by first | pos_lite | positivity)]
      congr 1; ring
    rw [e] at h; rw [hchan, hcut]; exact h
  have hSb : (S : ℝ) ≤ (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W := by
    have h := hY M hMM₀
    have h' : (S : ℝ)*2^M ≤ cut*((chan : ℝ)*2^W) := by rw [hS, hchan, hcut]; exact h
    have h2 : (S : ℝ)*2^M ≤ ((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)*2^M := by
      calc (S : ℝ)*2^M ≤ cut*((chan : ℝ)*2^W) := h'
        _ ≤ cut*((cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M))*2^W) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by first | pos_lite | positivity)
  have hyates : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤ 32*((n : ℝ)^2*pv)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
    calc (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
          (((bands*good : ℕ) : ℝ))^2*((2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)) := by gcongr
      _ = 2*((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
          have h2W : (2 : ℝ)^W ≠ 0 := by positivity
          have e : (2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W) =
              2*(16 : ℝ)^k*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
            rw [div_mul_eq_mul_div, div_eq_iff h2W]; ring
          rw [e]; ring
      _ ≤ 2*(16*((n : ℝ)^2*pv))*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by gcongr
      _ = _ := by ring
  -- polylog factors
  have hcutL : cut ≤ L := by rw [hcut]; have := selectorLowFullFoldCutoff_le M; omega
  have hshL : sh ≤ pairC*L^2 := by
    have h : sh ≤ pairC*(ℓ+1)^2 := hsh ▸ hG.2.2.1
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hrunsL : 2*(M+k)+1 ≤ 27*L := by omega
  have hk2L : 2*k+1 ≤ 27*L := by omega
  have hkL : k ≤ 10*L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLr1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hrunsR : ((2*(M+k)+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hrunsL
  have hk2R : ((2*k+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hk2L
  have hkR : (k : ℝ) ≤ 10*(L : ℝ) := by exact_mod_cast hkL
  have hcutR : (cut : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcutL
  have hshR : (sh : ℝ) ≤ (pairC : ℝ)*(L : ℝ)^2 := by exact_mod_cast hshL
  have hwR : (l2wBankWork x hp plan : ℝ) =
      (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*(sh : ℝ)*2*(((2*(M+k)+1 : ℕ) : ℝ)*
        ((((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k))) +
      (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*(sh : ℝ)*2*((k : ℝ)*2*(cut : ℝ)*((2*k+1 : ℕ) : ℝ))*
        ((((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S)) := by
    rw [hform]; push_cast; ring
  have hcut2 : (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2) ≤ (L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2) := by gcongr
  have hL48 : (L : ℝ)^4 ≤ (L : ℝ)^8 := pow_le_pow_right₀ hLr1 (by norm_num)
  have hpc : (pairC : ℝ) ≤ (pairC : ℝ)+1 := by linarith
  have hP : (l2wBankWork x hp plan : ℝ) ≤
      (slabs : ℝ)*((n : ℝ)^2*pv)*((pairC : ℝ)+1)*
        (10^6*(L : ℝ)^8*((4 : ℝ)^M)^γ+10^6*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := by
    clear_value n sv M k W ℓ L ψ b γ
    rw [hwR]
    have hyL : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
        32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := hyates.trans (by gcongr)
    calc _ ≤ (slabs : ℝ)*(27*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*2*((27*(L : ℝ))*
          (16*((n : ℝ)^2*pv)*((4 : ℝ)^M)^γ)) +
        (slabs : ℝ)*(27*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*2*((10*(L : ℝ))*2*(L : ℝ)*(27*(L : ℝ)))*
          (32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2))) :=
          add_le_add (mul_le_mul (by gcongr) (mul_le_mul hrunsR hroot (by first | pos_lite | positivity) (by first | pos_lite | positivity))
            (by first | pos_lite | positivity) (by first | pos_lite | positivity))
            (mul_le_mul (by gcongr) hyL (by first | pos_lite | positivity) (by first | pos_lite | positivity))
      _ = (slabs : ℝ)*((n : ℝ)^2*pv)*(pairC : ℝ)*
          (23328*(L : ℝ)^4*((4 : ℝ)^M)^γ+933120*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := by ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · norm_num
  -- the powers of `n`
  have hslabs : (slabs : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
    have h1 : (slabs : ℝ) ≤ ((n+sv-1 : ℕ) : ℝ)/(sv : ℝ) := hslabs ▸ Nat.cast_div_le
    have h2 : ((n+sv-1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
      have : n+sv-1 ≤ 2*n := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) < (n : ℝ)^b := by positivity
    calc (slabs : ℝ) ≤ 2*(n : ℝ)/(sv : ℝ) := h1.trans (by gcongr)
      _ ≤ 2*(n : ℝ)/(n : ℝ)^b := by gcongr
      _ = 2*(n : ℝ)^(1-b) := by rw [Real.rpow_sub hn0, Real.rpow_one]; ring
  have hLn : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hbφ : 0 < (n : ℝ)^(b+φ) := by positivity
  have hG1n : ((4 : ℝ)^M)^γ ≤ (n : ℝ)^((b+φ)*γ) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by simp only [γ]; linarith)
  have hG2n : ((4 : ℝ)^M)^(ψ-1/2) ≤ (n : ℝ)^((b+φ)*(ψ-1/2)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by linarith)
  have hsplit : ∀ e : ℝ, ((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*(n : ℝ)^e =
      2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+e) := by
    intro e
    rw [← Real.rpow_natCast ((n : ℝ)^ε₁) 8, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 2]
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
    push_cast
    rw [mul_comm ε₁ 8]
    ring
  set R := savedHighSparsePerTrialReadExponent φ+h2EnvSlack with hR
  have hreads : (40305471/10^8 : ℝ) ≤ savedHighSparseReadBudget := by
    norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  have hInc := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget (1/10^13) hφ0
    le_rfl le_rfl
  simp only [savedHighSparseIncidenceExponent] at hInc
  have hE1 : 8*ε₁+(1-b)+2+φ+(b+φ)*γ ≤ R := by
    have h := l2w_root_gap hγ hreads hφ0 hφb
    simp only [hR, b, γ, ε₁, h2EnvSlack] at h hInc ⊢
    linarith
  have hE2 : 8*ε₁+(1-b)+2+φ+(b+φ)*(ψ-1/2) ≤ R := by
    have hψr : ψ ≤ savedHighSparseReadBudget := lowEntropy_le_readBudget
    have hm := mul_le_mul_of_nonneg_left hψr (show 0 ≤ b+φ by linarith)
    simp only [hR, b, ψ, ε₁, h2EnvSlack] at hm hInc hφb ⊢
    linarith
  have hReal : (l2wBankWork x hp plan : ℝ) ≤ K*(n : ℝ)^R := by
    clear_value n sv M k W ℓ L ψ b γ
    have hnR' : ∀ e, e ≤ R → (n : ℝ)^e ≤ (n : ℝ)^R := fun e he =>
      Real.rpow_le_rpow_of_exponent_le hnR he
    calc (l2wBankWork x hp plan : ℝ) ≤ (slabs : ℝ)*((n : ℝ)^2*pv)*((pairC : ℝ)+1)*
          (10^6*(L : ℝ)^8*((4 : ℝ)^M)^γ+10^6*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := hP
      _ = 10^6*((pairC : ℝ)+1)*((L : ℝ)^8*(slabs : ℝ)*((n : ℝ)^2*pv)*
          (((4 : ℝ)^M)^γ+((4 : ℝ)^M)^(ψ-1/2))) := by ring
      _ ≤ 10^6*((pairC : ℝ)+1)*((A*(n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          ((n : ℝ)^((b+φ)*γ)+(n : ℝ)^((b+φ)*(ψ-1/2)))) := by
          rw [← hpφ]; gcongr
      _ = 10^6*((pairC : ℝ)+1)*A^8*(((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*γ)+((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*(ψ-1/2))) := by ring
      _ = 10^6*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+(b+φ)*γ)+
          2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+(b+φ)*(ψ-1/2))) := by rw [hsplit, hsplit]
      _ ≤ 10^6*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^R+2*(n : ℝ)^R) := by
          gcongr
      _ = K*(n : ℝ)^R := by simp only [K, C1]; ring
  have hph : h2Phase (foldedScratchOracleTask.pars x) = φ := rfl
  have hEnv : (n : ℝ)^R ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hph]
    have : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    change (n : ℝ)^R ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+(n : ℝ)^R
    linarith
  have hfin : (l2wBankWork x hp plan : ℝ) ≤
      (⌈K⌉₊ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
    have h1 := hReal.trans (mul_le_mul_of_nonneg_left hEnv hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by positivity
    calc _ ≤ K*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := h1
      _ ≤ (⌈K⌉₊ : ℝ)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := by gcongr
      _ ≤ _ := by gcongr; linarith
  exact_mod_cast hfin

/-- The count with the shift product as a parameter. -/
def l2wBankF (n sv pv sh : ℕ) : ℕ :=
  let M := Nat.clog 4 (sv*pv)
  let k := ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M
  let W := (36*M+24)/25
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := n*oracleUnitSide pv/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  let cells := bands^2*((n+sv-1)/sv)*(2*(M+k)+1)*sh*2*good^2
  let root := 12^(M+k)*(2*(M+k)+1)
  let yates := k*2*(4^(2*k)/2^W+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k))*selectorLowFullFoldCutoff M*(2*k+1)
  cells*(root+yates)

/-- The off-regular clock: the count at the largest shift product `pairC·(log₂n+1)²`. -/
def l2wBankBound (pairC : ℕ) (pars : List ℕ) : ℕ :=
  l2wBankF (parN pars) (parS pars) (parP pars) (pairC*(Nat.log 2 (parN pars)+1)^2)

theorem l2wBankWork_eq (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wBankWork x hp plan = l2wBankF x.n x.s x.p (plan.shiftsL.length*plan.shiftsR.length) := rfl

theorem l2wBankF_mono {n sv pv sh sh' : ℕ} (h : sh ≤ sh') : l2wBankF n sv pv sh ≤ l2wBankF n sv pv sh' := by
  simp only [l2wBankF]
  gcongr

theorem l2wBankWork_le_bound {pairC : ℕ} (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp)
    (hG : PlanGood x hp plan pairC) :
    l2wBankWork x hp plan ≤ l2wBankBound pairC (foldedScratchOracleTask.pars x) := by
  rw [l2wBankWork_eq]
  exact l2wBankF_mono hG.2.2.1

theorem frontierL2W_bankFits_done : type_of% @frontierL2W_bankFits := by
  intro pairC
  obtain ⟨K, N, hK⟩ := l2w_bank_regular pairC
  refine ⟨K, N, l2wBankBound pairC, fun x _ hp plan hG => ?_⟩
  unfold h2Clock
  split_ifs with hR
  · simpa using hK x hp plan hG hR
  · exact (l2wBankWork_le_bound x hp plan hG).trans (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_bankFits_done

end

/-! ### merged from `FrontierL2_Build_WritePanel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_panelFits` (sub-split)

Per group `g` of a good plan `D`, write `R_g`, `C_g` for its rows and columns, `I = l2wInner g`,
`d = l2wDepth g`, `ι = a.inner^d < a.inner·I`, `ρ = a.rows^d ≥ ι^{11/10}` and `κ = a.cols^d`.
The grid conjunct of `L2WPlanGood` and exact cover make the jobs of `g` a product of
`rc ≤ R/ρ+1` row chunks and `cc ≤ C/κ+1` column chunks. When `C_g ≥ κ` (`l2w_cols_wide`):

  `Σ_{j ∈ g} l2wPanelWork ≤ rc·cc·(ρι+ικ)+cc·R+rc·C ≤ 8·a.inner·(R·C+C·I)`.

Summed over the groups this gives `8·a.inner·(entries+Σ_g C_g·I_g)` (`l2w_grid_le`). Then
* `entries ≤ k·l2Packed` (exact cover, `l2w_entries_le`), which fits like `l2Width_main`;
* `Σ_g C_g·I_g ≤ l2wStartupCount 1` (`l2w_inventory`: groups are classes × keys × starts ×
  axes, and `#keys·2^W ≤ 4^{2k}`). This is the Yates line of `l2wBankWork`
  (`l2w_startupCount_le_bank`), so it fits by `frontierL2W_bankFits_done`.

Off the regular set, the crude bound `l2w_panel_crude` (every job is at most
`(a.rows·a.inner·a.cols)^W` and there are at most `entries` jobs) is a function of `pars`.

| part | content | size |
|---|---|---|
| `l2w_entries_le` | `Σ_j |rows_j|·|cols_j| ≤ k·l2Packed` (slots ↔ (request, start)) | S/M |
| `l2w_panel_crude` | `Σ_j l2wPanelWork ≤ E·(2·Q^W+2E)` | S/M |
| `l2w_grid_le` | the grid bound above | M |
| `l2w_cols_wide` | `a.cols^{d_g} ≤ C_g` for `n ≥ N` (`C_g ≥ slabs ≥ n^{1-b}/2`, `κ ≤ (a.inner·2^W)^{11} ≤ n^{0.71}`) | M |
| `l2w_inventory` | `Σ_g C_g·I_g^e ≤ l2wStartupCount e` | M/L |
| `l2w_startupCount_le_bank` | `l2wStartupCount 1 ≤ l2wBankWork` | S |
| `l2w_entriesFits` | `k·l2Packed` fits (`l2Width_main` with one more log) | M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

section Groups

variable {M k : ℕ}

/-- The groups of a plan. -/
def l2wGroupsOf (D : List (L2WJob M k)) : Finset (L2WGroup M k) := (D.map (·.grp)).toFinset

/-- The rows of group `g` in `D`. -/
def l2wGroupRows (D : List (L2WJob M k)) (g : L2WGroup M k) : Finset ℕ :=
  ((D.filter (·.grp = g)).flatMap (·.rows)).toFinset

/-- The columns of group `g` in `D`. -/
def l2wGroupCols (D : List (L2WJob M k)) (g : L2WGroup M k) : Finset (ℕ × ℕ × ℕ) :=
  ((D.filter (·.grp = g)).flatMap (·.cols)).toFinset

/-- The entries of a plan. -/
def l2wEntries (D : List (L2WJob M k)) : ℕ := (D.map fun J => J.rows.length*J.cols.length).sum

end Groups

/-- The startup count with ball exponent `e` (reals): classes × keys × starts × axes × sides ×
runs × slabs × copies × degrees × window volume. -/
def l2wStartupCount (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (e : ℝ) : ℝ :=
  let M := mid x hp
  let k := outer x hp
  let W := l2Win x hp
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  ((bands*good : ℕ) : ℝ)^2*(((4^(2*k)/2^W : ℕ) : ℝ)+1)*((x.n+x.s-1)/x.s : ℕ)*(runs x hp : ℕ)*
    (4*k : ℕ)*((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*(selectorLowFullFoldCutoff M : ℕ)*
    ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      ((2*M).choose a : ℝ)*(binaryBallVolume W ((M-a)/2*W/k) : ℝ)^e

section Parts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- (S/M) Exact cover: the slots biject with (request, start) pairs, and requests are the
ragged cells. -/
theorem l2w_entries_le (h : L2WPlanGood x hp hn source plan hW D) :
    l2wEntries D ≤ outer x hp*l2Packed x hp plan := by
  sorry

/-- (S/M) The crude bound: at most `entries` jobs, each at most `2·Q^W+2·entries`. -/
theorem l2w_panel_crude (h : L2WPlanGood x hp hn source plan hW D) :
    (D.map l2wPanelWork).sum ≤ l2wEntries D*
      (2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+2*l2wEntries D) := by
  sorry

/-- (M) The grid bound, given wide groups. -/
theorem l2w_grid_le (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    (D.map l2wPanelWork).sum ≤ 8*l2wAction.inner*(l2wEntries D+
      ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g) := by
  sorry

/-- (M/L) The group inventory: groups are determined by (class, key, start, axis, side, run,
rem), the columns of a group by (slab, copy of its rem, degree), and `#keys·2^W ≤ 4^{2k}`. The
levels satisfy `a+2·rem ≤ M` (more-used axis). -/
theorem l2w_inventory (h : L2WPlanGood x hp hn source plan hW D) (e : ℝ) (he : 0 ≤ e) :
    ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e ≤
      l2wStartupCount x hp plan e := by
  sorry

end Parts

/-- (M) Groups are wide for large `n`: every group has all `⌈n/s⌉` slabs among its columns,
and `a.cols^d ≤ (a.inner·2^W)^{11} ≤ n^{0.71}`. -/
theorem l2w_cols_wide : ∃ N : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))), h2Regular N (foldedScratchOracleTask.pars x) →
    L2WPlanGood x hp hn source plan hW D →
    ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card := by
  sorry

/-- (S) The startup count with `e = 1` is the Yates line of the bank count. -/
theorem l2w_startupCount_le_bank (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wStartupCount x hp plan 1 ≤ (l2wBankWork x hp plan : ℝ) := by
  have key : ∀ (B G D sl r k sh c S root : ℝ), 0 ≤ B → 0 ≤ G → 0 ≤ D → 0 ≤ sl → 0 ≤ r → 0 ≤ k →
      0 ≤ sh → 0 ≤ c → 0 ≤ S → 0 ≤ root →
      (B*G)^2*(D+1)*sl*r*(4*k)*sh*c*S ≤ B^2*sl*r*sh*2*G^2*(root+k*2*(D+1)*S*c*(2*k+1)) := by
    intro B G D sl r k sh c S root hB hG hD hsl hr hk hsh hc hS hroot
    have h1 : (B*G)^2*(D+1)*sl*r*(4*k)*sh*c*S = B^2*sl*r*sh*2*G^2*(k*2*(D+1)*S*c) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : 0 ≤ k*2*(D+1)*S*c := by positivity
    nlinarith [mul_nonneg ha hk]
  simp only [l2wStartupCount, l2wBankWork, runs, Real.rpow_one]
  push_cast
  exact key _ _ _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)

/-- (M) `k·l2Packed` fits: `l2Width_main` with one more logarithm. -/
theorem l2w_entriesFits (pairC : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    outer x hp*l2Packed x hp plan ≤ h2Clock K N g (foldedScratchOracleTask.pars x) := by
  sorry

/-- The off-regular clock: the crude bound at `entries ≤ k·l2WidthMax`. -/
def l2wPanelCrude (pairC : ℕ) (pars : List ℕ) : ℕ :=
  let Mp := h2Mid pars
  let kp := ⌈(10107/1000 : ℝ)*((Mp : ℕ) : ℝ)⌉₊-Mp
  let Ep := kp*l2WidthMax pairC pars
  Ep*(2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^((36*Mp+24)/25+1)+2*Ep)

/-- (composition, proved) `frontierL2W_panelFits` from the parts. -/
theorem frontierL2W_panelFits_of_parts : type_of% @frontierL2W_panelFits := by
  intro pairC
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits pairC
  obtain ⟨KB,NB,gB,hB⟩ := frontierL2W_bankFits_done pairC
  obtain ⟨Nw,hWide⟩ := l2w_cols_wide
  refine ⟨8*l2wAction.inner*(KE+KB),max (max NE NB) Nw,l2wPanelCrude pairC,?_⟩
  intro x _ hp hn source plan _ hW D hG hD
  have hEnt := l2w_entries_le hD
  unfold h2Clock
  split_ifs with hR
  · have hRE : h2Regular NE (foldedScratchOracleTask.pars x) :=
      h2Regular_mono ((le_max_left _ _).trans (le_max_left _ _)) hR
    have hRB : h2Regular NB (foldedScratchOracleTask.pars x) :=
      h2Regular_mono ((le_max_right _ _).trans (le_max_left _ _)) hR
    have hRw : h2Regular Nw (foldedScratchOracleTask.pars x) := h2Regular_mono (le_max_right _ _) hR
    have h1 := l2w_grid_le hD (hWide x hp hn source plan hW D hRw hD)
    have hInv := l2w_inventory hD 1 zero_le_one
    simp only [Real.rpow_one] at hInv
    have hInvN : ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g ≤
        l2wBankWork x hp plan := by
      have h := hInv.trans (l2w_startupCount_le_bank x hp plan)
      exact_mod_cast h
    have hE' := hE x hp plan hG
    have hB' := hB x hp plan hG
    simp only [h2Clock,hRE,hRB,ite_true,Nat.add_zero] at hE' hB'
    calc (D.map l2wPanelWork).sum ≤ _ := h1
      _ ≤ 8*l2wAction.inner*(KE*(h2Env (foldedScratchOracleTask.pars x)+1)+
          KB*(h2Env (foldedScratchOracleTask.pars x)+1)) := by
          gcongr
          · exact hEnt.trans hE'
          · exact hInvN.trans hB'
      _ = _ := by ring
  · have hc := l2w_panel_crude hD
    have hEp : l2wEntries D ≤ (⌈(10107/1000 : ℝ)*((h2Mid (foldedScratchOracleTask.pars x) : ℕ) : ℝ)⌉₊-
        h2Mid (foldedScratchOracleTask.pars x))*l2WidthMax pairC (foldedScratchOracleTask.pars x) :=
      hEnt.trans (Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG))
    refine hc.trans (le_trans ?_ (Nat.le_add_left _ _))
    unfold l2wPanelCrude
    exact Nat.mul_le_mul hEp (Nat.add_le_add_left (Nat.mul_le_mul_left _ hEp) _)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_panelFits_of_parts

end

/-! ### merged from `FrontierL2_Build_BankCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the cells part `L2WBCells`

`9·|D|+Σ l2wbSize ≤ polyBound` for good plans, from
* `l2w_entries_le` and `l2w_panel_crude` (FrontierL2_Build_WritePanel), with `|D| ≤ entries` and
  `l2wbSize ≤ l2wPanelWork`;
* `l2wb_sizePoly_done` (FrontierL2_Build_BankSize): `k·l2Packed` and `Q^{W+1}` are polynomial.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wb_polyBound_mul (s k : ℕ) (pars : List ℕ) :
    polyBound s k pars*polyBound s k pars = polyBound (2*s) (2*k) pars := by
  unfold polyBound; ring

theorem l2wb_len_le_entries {M k : ℕ} (D : List (L2WJob M k))
    (h : ∀ J ∈ D, 0 < J.rows.length ∧ 0 < J.cols.length) : D.length ≤ l2wEntries D := by
  induction D with
  | nil => simp
  | cons J D ih =>
    have h1 := h J (by simp)
    have h2 := ih fun J' hJ' => h J' (by simp [hJ'])
    have h3 : 1 ≤ J.rows.length*J.cols.length := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    simp only [l2wEntries,List.map_cons,List.sum_cons,List.length_cons] at h2 ⊢
    omega

theorem l2wb_size_le_work {M k : ℕ} (D : List (L2WJob M k)) :
    (D.map l2wbSize).sum ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons]
    have : l2wbSize J ≤ l2wPanelWork J := by unfold l2wbSize l2wPanelWork; omega
    omega

theorem frontierL2WB_cells_done (pairC : ℕ) : L2WBCells pairC := by
  obtain ⟨s,k,hS⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+4,2*k,fun x _ hp hn source plan D hG hOut => ?_⟩
  rcases hOut with ⟨-,rfl⟩|⟨inst,hW,hGood⟩
  · simp
  obtain ⟨hA,hQ⟩ := hS x hp plan hG
  set pars := foldedScratchOracleTask.pars x
  have hE := l2w_entries_le hGood
  have hC := l2w_panel_crude hGood
  have hL := l2wb_len_le_entries D (fun J hJ => by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
    have := (hGood.2.2.1 ⟨j,hj⟩)
    exact ⟨this.2.1,this.2.2.2.1⟩)
  have hSz := l2wb_size_le_work D
  generalize hEd : l2wEntries D = E at hE hC hL
  generalize hAd : polyBound s k pars = A at hA hQ
  generalize hQd : (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) = Q at hQ hC
  have hEA : E ≤ A := hE.trans hA
  have hMul := l2wb_polyBound_mul s k pars
  rw [hAd] at hMul
  have m1 : E*(2*Q+2*E) ≤ A*(2*A+2*A) := Nat.mul_le_mul hEA (by omega)
  have hA1 := h2Q_polyBound_pos s k pars
  rw [hAd] at hA1
  have e1 := h2Q_polyBound_succ (2*s) (2*k) pars
  have e2 := h2Q_polyBound_succ (2*s+1) (2*k) pars
  have e3 := h2Q_polyBound_succ (2*s+2) (2*k) pars
  have e4 := h2Q_polyBound_succ (2*s+3) (2*k) pars
  have hAA : A ≤ A*A := Nat.le_mul_of_pos_right _ hA1
  have h4 : A*(2*A+2*A) = 4*(A*A) := by ring
  calc 9*D.length+(D.map l2wbSize).sum ≤ 9*E+E*(2*Q+2*E) := by omega
    _ ≤ 13*(A*A) := by omega
    _ ≤ polyBound (2*s+4) (2*k) pars := by
        rw [show 2*s+4 = 2*s+3+1 by omega,e4,e3,e2,e1,← hMul]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_RowMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Arithmetic facts for one row of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- The flags of row `i`, as a function on `ℕ`. -/
def lpRowFlag {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (q : ℕ) : Bool :=
  if h : q < W then decide (⟨q, h⟩ ∈ S i) else false

/-- The number of selected positions in `[lo,hi)`. -/
def lpCount {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter fun q => lpRowFlag S i q = true).card

theorem lpRowFlag_comp {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) (i : Fin F) (q : ℕ)
    (hq : q < W) : xor (lpRowFlag S i q) comp = lpRowFlag (locPassSubsets S comp) i q := by
  unfold lpRowFlag locPassSubsets
  rw [dif_pos hq, dif_pos hq]
  cases comp <;> simp

theorem lpTab_flag {W F : ℕ} {μ : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (i : Fin F) (q : ℕ) (hq : q < W) :
    μ (tab+i.val*W+q) = if lpRowFlag S i q then 1 else 0 := by
  have := h i ⟨q, hq⟩
  simp only at this
  rw [this]
  simp [lpRowFlag, hq]

theorem lpCount_range {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ) :
    lpCount S i 0 j = ((List.range j).filter fun q => lpRowFlag S i q).length := by
  unfold lpCount
  rw [← Finset.range_eq_Ico, Finset.card_filter, Finset.sum_range, ← List.countP_eq_length_filter]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.countP_append]
    simp only [Fin.coe_castSucc, Fin.val_last] at ih ⊢
    rw [ih]
    simp [List.countP_cons]

theorem lpTake_filter_length {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ)
    (hj : j ≤ W) :
    (((List.finRange W).take j).filter fun q => decide (q ∈ S i)).length = lpCount S i 0 j := by
  rw [lpCount_range, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have hmap : ((List.finRange W).take j).map Fin.val = List.range j := by
    rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left hj]
  rw [← hmap, List.countP_map]
  congr 1
  funext q
  simp [lpRowFlag, q.isLt]

theorem lpDrop_filter_length {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ) :
    (((List.finRange W).drop (j+1)).filter fun q => decide (q ∈ S i)).length =
      lpCount S i (j+1) W := by
  have hsplit : lpCount S i 0 W = lpCount S i 0 (min (j+1) W) + lpCount S i (min (j+1) W) W := by
    unfold lpCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  have hall := lpTake_filter_length S i W le_rfl
  have hpre := lpTake_filter_length S i (min (j+1) W) (min_le_right _ _)
  rw [List.take_of_length_le (by simp)] at hall
  have htd := List.take_append_drop (j+1) (List.finRange W)
  have hlen : (((List.finRange W).take (j+1)).filter fun q => decide (q ∈ S i)).length +
      (((List.finRange W).drop (j+1)).filter fun q => decide (q ∈ S i)).length =
      ((List.finRange W).filter fun q => decide (q ∈ S i)).length := by
    rw [← List.length_append, ← List.filter_append, htd]
  have htake : (List.finRange W).take (j+1) = (List.finRange W).take (min (j+1) W) := by
    rw [List.take_eq_take_iff]; simp
  rw [htake] at hlen
  have hhi : lpCount S i (min (j+1) W) W = lpCount S i (j+1) W := by
    rcases le_total (j+1) W with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; unfold lpCount; rw [Finset.Ico_eq_empty (by omega),
        Finset.Ico_eq_empty (by omega)]
  omega

theorem lpCount_one {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : Fin W) :
    lpCount S i j.val (j.val+1) = if j ∈ S i then 1 else 0 := by
  unfold lpCount
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  simp [lpRowFlag, j.isLt]
  split <;> simp

/-- The length of the assigned list. -/
theorem lpList_length (d W F : ℕ) (S' : Fin F → Finset (Fin W))
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F) :
    (lpList d W F S' T j a i).length = lpCount S' i j.val (j.val+1) + lpCount S' i 0 j.val := by
  unfold lpList locRowList
  rw [List.length_append, List.length_map, List.length_reverse,
    lpTake_filter_length S' i j.val j.isLt.le, lpCount_one]
  split <;> simp

theorem lpRemain_eq (W F : ℕ) (S' : Fin F → Finset (Fin W)) (j : Fin W) (i : Fin F) :
    locRemain W F S' j i = lpCount S' i (j.val+1) W :=
  lpDrop_filter_length S' i j.val

/-- An independent list has at most `d` vectors. -/
theorem lpIndependent_length {d : ℕ} (L : List (Fin d → ZMod 2)) (h : binaryIndependent L = true) :
    L.length ≤ d := by
  rw [binaryIndependent_correct] at h
  have := h.fintype_card_le_finrank
  simpa using this

/-- The gathered matrix tests the independence of the list. -/
theorem lpGather_independent {d : ℕ} (L : List (Fin d → ZMod 2)) (hL : L.length ≤ d) :
    SelectorLocatorPrefixIndependent (lpGatherMatrix L) L.length ↔ binaryIndependent L = true :=
  selectorLocatorPrefixIndependent_list _ L hL fun c t => by
    simp [lpGatherMatrix, c.isLt]

/-- The numerator vanishes once the list plus the remaining rounds exceed the dimension. -/
theorem lpNumerator_zero (d a r : ℕ) (ok : Bool) (h : d < a+r) (hok : ok = true → a ≤ d) :
    independentScoreNumerator 2 d a r ok = 0 := by
  unfold independentScoreNumerator
  split
  · rename_i hk
    have := hok hk
    apply Finset.prod_eq_zero (i := r-1) (Finset.mem_range.mpr (by omega))
    have : 2^d ≤ 2^(a+(r-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rfl

/-- The row term in the two native cases. -/
theorem lpRowTerm_eq (d W F : ℕ) (S' : Fin F → Finset (Fin W))
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F) :
    lpRowTerm d W F S' T j a i =
      if d < (lpList d W F S' T j a i).length+lpCount S' i (j.val+1) W then 0 else
      independentScoreNumerator 2 d (lpList d W F S' T j a i).length (lpCount S' i (j.val+1) W)
        (binaryIndependent (lpList d W F S' T j a i)) * 2^(d*(W-1-j.val)-d*lpCount S' i (j.val+1) W) := by
  unfold lpRowTerm locRoundTerm
  rw [lpRemain_eq, Nat.shiftLeft_eq]
  split
  · rw [lpNumerator_zero _ _ _ _ (by assumption) (lpIndependent_length _), zero_mul]
  · rfl

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankMObs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill: `h2Q3K_obsZeta`
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3km_obsZeta {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (hC : H2Q3DColOK D hn source plan b hb)
    (z z' : Fin (h2QReqs x hp)) (hr : D.request z = D.request z') (hj : D.job z = D.job z') :
    h2Q3KZeta D hn source plan b hb z = h2Q3KZeta D hn source plan b hb z' := by
  letI := D.fin
  letI := D.ord
  have hobs := hC z z' hr hj
  have hseed : h2Q3KSeed D hn source plan b hb z = h2Q3KSeed D hn source plan b hb z' := by
    have e : ∀ y : Fin (h2QReqs x hp), h2Q3KSeed D hn source plan b hb y =
        alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*mid x hp)) (2*outer x hp) D.anchor
          (selectorLowFullFoldCutoff (mid x hp)) (h2Q3DObs hn source plan b hb D.position y) :=
      fun y => rfl
    rw [e z, e z', hobs]
  funext j
  unfold h2Q3KZeta
  rw [hseed]

theorem h2Q3K_obsZeta_done : type_of% @h2Q3K_obsZeta := @h2q3km_obsZeta

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

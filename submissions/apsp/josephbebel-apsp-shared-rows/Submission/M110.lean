module

public import Submission.M109
public import Submission.M113
public meta import Submission.M3
public import Submission.M34
public import Submission.M35
public import Submission.M39
public import Submission.M40
public import Submission.M51
public import Submission.M54
public import Submission.M66
public import Submission.M70
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Inductive Layer: Light-RAM Native Composition

1. **Unique-Complement Full-Order Lifting (`srLiftCandidatesBody` / `srLiftCandidates_ends`)**:
   Probes `L(v, j)` via `srBinSearchBody` for `T[i, j] - d (mod 2^w)` on deduplicated
   candidate tuples `(v, i, d, j)`, emitting exact `srListSols inst` (by
   `liftCandidates_eq_srListSols`) in `O(nCands * (w + 1) + w + 1)` steps.
2. **Single Adaptive Recovery Round (`srRecoveryRoundBody` / `srRecoveryRound_ends`)**:
   Executes all 7 Light-RAM stages in sequence:
   - `srGreedyBitSelectBody` (`ModSrRecovNative`),
   - `srApplyPoolLayoutBody` (`ModSrRecovNative`),
   - `srMultiPhaseBody` (`ModSrPhaseNative`),
   - `iIP` (`incProdTask` from `ModIncProd`),
   - foreign-pair child-call loop `iChild` (12-argument calling convention matching both
     recursive `srInductiveLayerBody` and base-case `srDirectDictBody` / `srDirectDictSwappedBody`),
   - `srThreeKeySubtractBody` (`ModSrThreeKeyNative` + `finite_summation_gate_sub`),
   - `srTwoMarkPeelBody` (`ModSrRecovNative` + `twoMark_singleton_exact`).
3. **Inductive Layer Driver (`srInductiveLayerBody` / `srInductiveLayer_ends`)**:
   Runs `nRounds = Nat.log 4 M₀ + 1` adaptive recovery rounds (`inductive_layer_recovery_complete`)
   followed by `srLiftCandidatesBody`, proving exact soundness & completeness (`= srListSols inst`)
   and linking the Light-RAM step bound to `listRec_work_recurrence` / `listRec_depth_step`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Unique-Complement Full-Order Lifting (`srLiftCandidatesBody`) -/









/-! ## 2. Single Adaptive Recovery Round (`srRecoveryRoundBody`) -/

/-- Stride (in memory words) of one round descriptor block `RDESC`. -/
def srRoundDescStride : ℕ := 39



/-- Packaged memory/stage contract for one execution of `srRecoveryRoundBody` at descriptor
`RDESC` and cursor `fCur`, chaining all 7 Light-RAM stage specifications cleanly. -/
structure SrRoundSpec (lim : Limits) (P : Program) (dp : ℕ)
    (iBitSel iLayout iPhase iIP iChild iSub iPeel : ℕ) (RDESC fCur : ℕ) (μ : ℕ → ℤ) where
  (tBitSel tLayout tPhase tIP nChild CHILD_DESC tChild tSub tPeel : ℕ)
  desc : Fin srRoundDescStride → ℤ
  hdesc_sp : RDESC + srRoundDescStride ≤ lim.space
  hchild_sp : CHILD_DESC + 12 * nChild ≤ lim.space
  hdesc_mem : ∀ j : Fin srRoundDescStride, μ (RDESC + j.val) = desc j
  hnChild_eq : desc ⟨28, by decide⟩ = (nChild : ℤ)
  hCHILD_DESC_eq : desc ⟨29, by decide⟩ = (CHILD_DESC : ℤ)
  (QBitSel QLayout QPhase QIP QSub : (ℕ → ℤ) → Prop)
  QChild : ℕ → (ℕ → ℤ) → Prop
  QPost : ℤ → (ℕ → ℤ) → Prop
  hBitSel : Meets lim P iBitSel (dp + 1) [desc ⟨0, by decide⟩, desc ⟨1, by decide⟩] μ tBitSel
    fun _ μ1 => QBitSel μ1 ∧ ∀ j : Fin srRoundDescStride, μ1 (RDESC + j.val) = desc j
  hLayout : ∀ μ1, QBitSel μ1 →
    Meets lim P iLayout (dp + 1)
      [desc ⟨2, by decide⟩, desc ⟨3, by decide⟩, desc ⟨4, by decide⟩,
       desc ⟨5, by decide⟩, desc ⟨6, by decide⟩, desc ⟨7, by decide⟩] μ1 tLayout
      fun _ μ2 => QLayout μ2 ∧ ∀ j : Fin srRoundDescStride, μ2 (RDESC + j.val) = desc j
  hPhase : ∀ μ2, QLayout μ2 →
    Meets lim P iPhase (dp + 1)
      [desc ⟨8, by decide⟩, desc ⟨9, by decide⟩, desc ⟨10, by decide⟩,
       desc ⟨11, by decide⟩, 0, desc ⟨12, by decide⟩, desc ⟨13, by decide⟩] μ2 tPhase
      fun _ μ3 => QPhase μ3 ∧ ∀ j : Fin srRoundDescStride, μ3 (RDESC + j.val) = desc j
  hIP : ∀ μ3, QPhase μ3 →
    Meets lim P iIP (dp + 1)
      [desc ⟨14, by decide⟩, desc ⟨15, by decide⟩, desc ⟨16, by decide⟩, desc ⟨17, by decide⟩,
       desc ⟨18, by decide⟩, desc ⟨19, by decide⟩, desc ⟨20, by decide⟩, desc ⟨21, by decide⟩,
       desc ⟨22, by decide⟩, desc ⟨23, by decide⟩, desc ⟨24, by decide⟩, desc ⟨25, by decide⟩,
       desc ⟨26, by decide⟩, desc ⟨27, by decide⟩] μ3 tIP
      fun _ μ4 => QIP μ4 ∧ QChild 0 μ4 ∧ (∀ j : Fin srRoundDescStride, μ4 (RDESC + j.val) = desc j)
  hChild : ∀ k < nChild, ∀ μk, QChild k μk → (∀ j : Fin srRoundDescStride, μk (RDESC + j.val) = desc j) →
    Meets lim P iChild (dp + 1)
      [μk (CHILD_DESC + 12 * k), μk (CHILD_DESC + 12 * k + 1), μk (CHILD_DESC + 12 * k + 2),
       μk (CHILD_DESC + 12 * k + 3), μk (CHILD_DESC + 12 * k + 4), μk (CHILD_DESC + 12 * k + 5),
       μk (CHILD_DESC + 12 * k + 6), μk (CHILD_DESC + 12 * k + 7), μk (CHILD_DESC + 12 * k + 8),
       μk (CHILD_DESC + 12 * k + 9), μk (CHILD_DESC + 12 * k + 10), μk (CHILD_DESC + 12 * k + 11)]
      μk tChild fun _ μk' => QChild (k + 1) μk' ∧ (∀ j : Fin srRoundDescStride, μk' (RDESC + j.val) = desc j)
  hSub : ∀ μ5, QChild nChild μ5 → (∀ j : Fin srRoundDescStride, μ5 (RDESC + j.val) = desc j) →
    Meets lim P iSub (dp + 1)
      [desc ⟨30, by decide⟩, desc ⟨31, by decide⟩, desc ⟨32, by decide⟩, desc ⟨33, by decide⟩, desc ⟨34, by decide⟩]
      μ5 tSub fun _ μ6 => QSub μ6 ∧ ∀ j : Fin srRoundDescStride, μ6 (RDESC + j.val) = desc j
  hPeel : ∀ μ6, QSub μ6 → (∀ j : Fin srRoundDescStride, μ6 (RDESC + j.val) = desc j) →
    Meets lim P iPeel (dp + 1)
      [desc ⟨35, by decide⟩, desc ⟨36, by decide⟩, desc ⟨37, by decide⟩, (fCur : ℤ), desc ⟨38, by decide⟩]
      μ6 tPeel QPost




/-! ## 3. Full Inductive Layer Driver (`srInductiveLayerBody`) -/




/-! ## 4. Work-Recurrence Link to `ModSrListRec` (`listRec_work_recurrence`) -/


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Shared-Rows 6-Family Schedule Driver & Root Modular-Listing Solver (`ModSrScheduleNative`)

1.
2. **Constant-Depth Light-RAM Schedule Program (`srScheduleProg`)**:
   Composes `P_IP` (`incProdTask`), `srDirectDictBody` / `srDirectDictSwappedBody` (leaves),
   `srPow2Body`, `srBinSearchBody`, `srSwapSolsInPlaceBody`, `srLiftCandidatesBody`,
   `srGreedyBitSelectBody`, `srApplyPoolLayoutBody`, `srMultiPhaseBody`,
   `srThreeKeySubtractBody`, `srTwoMarkPeelBody`, and `D = 4` nested inductive layers
   (`srRecoveryRoundBody` + `srInductiveLayerBody`).
3. **Strict Margin Absorption (`sr_polylog_absorb_margin`)**:
   Uses `srContactCert_margin_ok` (`srContactMargin = 8800000 / 10^15 > 0`) to absorb
   all `O((log₂ n + 1)^K)` and `n^{ε}` factors into `C * n ^ (28536759 / 10^7)`.
4. **Root Modular-Listing Theorem (`srContactSchedule_root_solved`)**:
   Solves `srRootListTask` (`SrListInst.ofRoot` at `p = 31840987 / 10^8`) in Light-RAM with
   exact soundness & completeness (`= srListSols`), `PolyNeedN`, and step bound
   `≤ C * n ^ (28536759 / 10^7)`, conditional ONLY on `hZhou` and `hPrimaryPrice`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Exact Discharge of All 44 Non-Primary Price Calls (`ModSrLedger` × `ModSrPriceFan`) -/










/-! ## 2. Constant-Depth Light-RAM 6-Family Schedule Program (`srScheduleProg`) -/
























/-! ## 3. Strict Margin Absorption (`srContactMargin = 8800000 / 10^15`) -/

/-- Any polylogarithmic factor `((Nat.log2 n + 1) : ℝ)^K` is absorbed by any positive power
`n ^ δ` (`δ > 0`) uniformly for all `n ≥ 1`. -/
theorem sr_polylog_le_rpow (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (((Nat.log2 n + 1 : ℕ) : ℝ) ^ K) ≤ C * (n : ℝ) ^ δ := by
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, zero_le_one, fun n hn => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hδK : 0 < δ / K := div_pos hδ hKpos
  have hlo := (isLittleO_log_rpow_atTop hδK).bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨N₀, hN₀⟩ := hlo
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₀ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c1 : ℝ := 1 / Real.log 2 + 2
  have hc1_pos : 0 < c1 := by positivity
  let cSmall : ℝ := (((N + 1 : ℕ) : ℝ) ^ K)
  refine ⟨max (c1 ^ K) cSmall, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_le : ((Nat.log2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.log2_self_le (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  by_cases hlt : n ≤ N
  · have hmono : Nat.log2 n ≤ N :=
      le_trans (le_trans Nat.lt_two_pow_self.le (Nat.log2_self_le (by omega))) hlt
    have hpow_le : (((Nat.log2 n + 1 : ℕ) : ℝ) ^ K) ≤ cSmall := by
      dsimp only [cSmall]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmono 1) K
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
    calc (((Nat.log2 n + 1 : ℕ) : ℝ) ^ K) ≤ cSmall := hpow_le
      _ = cSmall * 1 := (mul_one _).symm
      _ ≤ max (c1 ^ K) cSmall * (n : ℝ) ^ δ :=
          mul_le_mul (le_max_right _ _) hrpow_ge1 zero_le_one (by positivity)
  · have hn_ge_N : N ≤ n := by omega
    have hn_ge_N0 : N₀ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hN) (by exact_mod_cast hn_ge_N)
    have hbd := hN₀ (n : ℝ) hn_ge_N0
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (δ / K) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn, one_mul] at hbd
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / K) := Real.one_le_rpow hn1 hδK.le
    have hlin : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ c1 * (n : ℝ) ^ (δ / K) := by
      push_cast
      have h1 : Real.log (n : ℝ) / Real.log 2 ≤ (1 / Real.log 2) * (n : ℝ) ^ (δ / K) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hbd hlog2_pos.le
      have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ (δ / K) := by linarith
      dsimp only [c1]
      linarith
    have hpowK : (((Nat.log2 n + 1 : ℕ) : ℝ) ^ K) ≤ c1 ^ K * ((n : ℝ) ^ (δ / K)) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin K
    have hrpow_mul : ((n : ℝ) ^ (δ / K)) ^ K = (n : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp [hKpos.ne']
    rw [hrpow_mul] at hpowK
    exact le_trans hpowK (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))


/-! ## 4. Root Unweighted Modular-Listing Task (`srRootListTask`) & 6-Family Schedule Driver -/

/-- Root unweighted modular-listing instance (`SrListInst.ofRoot` at `p = srContactCert.p`)
together with its Light-RAM memory layout and staged 4-level schedule parameters. -/
structure SrRootInst where
  n : ℕ
  w : ℕ
  Z : Fin n → Fin n → ZMod (2 ^ w)
  X : Fin n → Fin n → ZMod (2 ^ w)
  Y : Fin n → Fin n → ZMod (2 ^ w)
  reqMask : Fin n → Fin n → Bool
  enMask : Fin n → Fin n → Bool
  /-- Staged schedule descriptors and output addresses for the root layer (depth `D = 4`). -/
  nRounds : ℕ
  RDESC_ARR : ℕ
  nCands : ℕ
  T_TAB : ℕ
  L_OFF : ℕ
  L_VAL : ℕ
  POW2 : ℕ
  CANDS : ℕ
  SOLS_OUT : ℕ
  roundSteps : ℕ
  cands : List (Fin n × Fin n × ZMod (2 ^ w) × Fin n)









/-! ## 5. Main End-to-End 6-Family Schedule Theorem (`srContactSchedule_root_solved`) -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Row Ledger Soundness: Schedule, Rate-Recurrence & Asymptotic Work Bounds

1. **Asymptotic Rate & Polylog Absorption (`srCeilExp`, `sr_rate_work_bound`,
   `sr_ceilExp_absorb_target`)**: uniform `n ^ (r + ε) ≤ n ^ (target - margin / 2)` and
   polylog absorption into `C' * n ^ (28536759 / 10^7)`.
2. **List-Setup, List-Axes, and Recursive Node Soundness (`srCheckListSetup_sound`,
   `srCheckListAxes_sound`, `srCheckVisibleLast_sound`, `srCheckVisibleInner_sound`,
   `srCheckMaskedInner_sound`, `srCheckFourth_sound`, `srCheckThird_sound`,
   `srCheckSecond_sound`, `srCheckSmall_sound`, `srCheckMiddle_sound`, `srCheckHigh_sound`)**:
   links every computable ledger check to `matrixCurve` (`srDense_eq_matrixCurve`,
   `srRectangular_eq_matrixCurve`), `srPriceAxes`, and the work recurrence of `ModSrListRec`.
3. **Linear Interpolation (`srMix_convex`, `srMix_affine_le_max`)**: convexity of family
   rate interpolation across `[left, right]` for all 6 tuple classes.
4.
-/

namespace APSPResearch
namespace Modular

open Finset SharedRows

/-! ## 1. Asymptotic Rate Ceiling & Polylog Absorption -/

/-- Certified rate ceiling with half-margin headroom: `28536759 / 10^7 - srContactMargin / 2`. -/
noncomputable def srCeilExp : ℝ :=
  (28536759 / 10 ^ 7 : ℝ) - (srContactMargin : ℝ) / 2






/-! ## 2. List-Setup, List-Axes, and Recursive Node Soundness -/











/-! ## 3. Linear Interpolation (`srMix`) & Family Schedule Convexity -/




/-! ## 4. Master Packaged Theorem (`srContactCert_asymptotic_rates`) -/


end Modular
end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Shared-Rows Runtime Parameter & Monotonic Arena Base (`ModSrRuntimePlanBase`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Quantized Dyadic Sizing & Exact Rounding-Loss Bounds -/

/-- Fixed rational quantization scale `10^10` (`1 / srQScale = 10⁻¹⁰ < srContactMargin / 4`). -/
def srQScale : ℕ := 10 ^ 10

/-- Quantized numerator `⌊r · srQScale⌋` for non-negative `r : ℚ`. -/
def srQuantNum (r : ℚ) : ℕ :=
  if 0 ≤ r then (r.num.toNat * srQScale) / r.den else 0

/-- Integer dyadic exponent `⌊L · (srQuantNum r / srQScale)⌋`. -/
def srDyadicExp (L : ℕ) (r : ℚ) : ℕ :=
  (L * srQuantNum r) / srQScale

/-- Concrete power-of-two size `2 ^ srDyadicExp (Nat.log2 n) r`. -/
def srExpSize (n : ℕ) (r : ℚ) : ℕ :=
  2 ^ srDyadicExp (Nat.log2 n) r

/-- Concrete sub-linear scale exponent `⌊(1 - 31/10000) · log₂ n⌋`. -/
def srSubNLog (n : ℕ) : ℕ :=
  (Nat.log2 n * 9969) / 10000

/-- Concrete sub-linear scale `N = 2 ^ ⌊(1 - 31/10000) · log₂ n⌋`. -/
def srSubN (n : ℕ) : ℕ :=
  2 ^ srSubNLog n

/-- Concrete tensor power `t = ⌊L_N · c / M⌋ + 1` for an `incProdTask` call of block size `M`. -/
def srTensorPower (L_N M : ℕ) (c : ℚ) : ℕ :=
  (L_N * srQuantNum c) / (srQScale * max M 1) + 1

lemma srQScale_pos : 0 < srQScale := by decide



lemma srSubNLog_le (n : ℕ) : srSubNLog n ≤ Nat.log2 n := by
  unfold srSubNLog
  exact Nat.div_le_of_le_mul (by omega)


lemma srSubN_log2 (n : ℕ) : Nat.log2 (srSubN n) = srSubNLog n :=
  sr_log2_two_pow (srSubNLog n)

private lemma sr_rpow_two_add_one (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
  push_cast
  rw [pow_succ]

lemma srQuantNum_le_mul {r : ℚ} (hr : 0 ≤ r) :
    ((srQuantNum r : ℕ) : ℝ) / (srQScale : ℝ) ≤ (r : ℝ) := by
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hsc_pos : (0 : ℝ) < (srQScale : ℝ) := by exact_mod_cast srQScale_pos
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hnum_eq : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    have : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast this
  have hq_nat : srQuantNum r * r.den ≤ r.num.toNat * srQScale := by
    unfold srQuantNum; simp only [hr, ↓reduceIte]
    exact Nat.div_mul_le_self _ _
  have hq_R : ((srQuantNum r : ℕ) : ℝ) * (r.den : ℝ) ≤ ((r.num.toNat : ℕ) : ℝ) * (srQScale : ℝ) := by
    exact_mod_cast hq_nat
  rw [hnum_eq] at hq_R
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hr_eq, div_le_div_iff₀ hsc_pos hden_pos]
  exact hq_R


lemma srQuantNum_le_of_le {r : ℚ} {B : ℕ} (hr : 0 ≤ r) (hB : r ≤ B) :
    srQuantNum r ≤ B * srQScale := by
  have h1 := srQuantNum_le_mul hr
  have h2 : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hsc_pos : (0 : ℝ) < (srQScale : ℝ) := by exact_mod_cast srQScale_pos
  have h3 : ((srQuantNum r : ℕ) : ℝ) ≤ (B : ℝ) * (srQScale : ℝ) := by
    rw [div_le_iff₀ hsc_pos] at h1; nlinarith
  exact_mod_cast h3







/-!
`srDyadicExpExact L r = ⌊L · r⌋ = (L · r.num) / r.den` for `r ≥ 0` (and `0` for `r < 0`), with no
`10⁻¹⁰` quantization step. `srExpSizeExact n r = 2 ^ ⌊log₂ n · r⌋ ∈ [n^r / 2^(r+1), n^r]`.
The quantized `srDyadicExp`/`srExpSize` above are kept unchanged for the contact-era (2.8536759)
path; `srExpSize n r ≤ srExpSizeExact n r` (`srExpSize_le_exactSize`). Further boundary lemmas
live in `ModSr2Quant`. -/

/-- Exact integer dyadic exponent `⌊L · r⌋ = (L · r.num) / r.den` (`0` if `r < 0`). -/
def srDyadicExpExact (L : ℕ) (r : ℚ) : ℕ :=
  (L * r.num.toNat) / r.den

/-- Exact power-of-two size `2 ^ ⌊log₂ n · r⌋`. -/
def srExpSizeExact (n : ℕ) (r : ℚ) : ℕ :=
  2 ^ srDyadicExpExact (Nat.log2 n) r

private lemma sr_num_toNat_cast {r : ℚ} (hr : 0 ≤ r) :
    ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
  have : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  exact_mod_cast this

lemma srDyadicExpExact_le_mul (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    ((srDyadicExpExact L r : ℕ) : ℝ) ≤ (L : ℝ) * (r : ℝ) := by
  unfold srDyadicExpExact
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hnat : (L * r.num.toNat) / r.den * r.den ≤ L * r.num.toNat := Nat.div_mul_le_self _ _
  have hR : (((L * r.num.toNat) / r.den : ℕ) : ℝ) * (r.den : ℝ) ≤
      (L : ℝ) * ((r.num.toNat : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Rat.cast_def, ← sr_num_toNat_cast hr, mul_div_assoc']
  exact (le_div_iff₀ hden_pos).mpr hR

lemma srDyadicExpExact_ge_sub (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (L : ℝ) * (r : ℝ) - 1 ≤ ((srDyadicExpExact L r : ℕ) : ℝ) := by
  unfold srDyadicExpExact
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hlt : L * r.num.toNat < ((L * r.num.toNat) / r.den + 1) * r.den := by
    have := Nat.lt_div_mul_add (a := L * r.num.toNat) r.den_pos; linarith
  have hR : (L : ℝ) * ((r.num.toNat : ℕ) : ℝ) ≤
      ((((L * r.num.toNat) / r.den : ℕ) : ℝ) + 1) * (r.den : ℝ) := by exact_mod_cast hlt.le
  rw [Rat.cast_def, ← sr_num_toNat_cast hr, mul_div_assoc']
  have hdiv : (L : ℝ) * ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) ≤
      (((L * r.num.toNat) / r.den : ℕ) : ℝ) + 1 := (div_le_iff₀ hden_pos).mpr hR
  linarith


lemma srExpSizeExact_pos (n : ℕ) (r : ℚ) : 1 ≤ srExpSizeExact n r :=
  Nat.one_le_pow _ 2 (by norm_num)


/-- Exact upper bound: `srExpSizeExact n r ≤ n ^ r` for `n ≥ 1`, `r ≥ 0`. -/
theorem srExpSizeExact_le_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℚ} (hr : 0 ≤ r) :
    (srExpSizeExact n r : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := by
  have h2pow : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h1 : (srExpSizeExact n r : ℝ) = (2 : ℝ) ^ ((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ) := by
    unfold srExpSizeExact; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [h1]
  calc (2 : ℝ) ^ ((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (srDyadicExpExact_le_mul (Nat.log2 n) hr)
    _ = ((2 : ℝ) ^ (Nat.log2 n : ℝ)) ^ (r : ℝ) := by rw [Real.rpow_mul h2pos.le]
    _ = ((2 ^ Nat.log2 n : ℕ) : ℝ) ^ (r : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (n : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow (by positivity) h2pow (by exact_mod_cast hr)

/-- Exact lower bound with no quantization loss: `n ^ r / 2 ^ (r + 1) ≤ srExpSizeExact n r`. -/
theorem srExpSizeExact_ge_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℚ} (hr : 0 ≤ r) :
    (1 / (2 : ℝ) ^ ((r : ℝ) + 1)) * (n : ℝ) ^ (r : ℝ) ≤ (srExpSizeExact n r : ℝ) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hn_lt : (n : ℝ) < ((2 ^ (Nat.log2 n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_log2_self (n := n)
  have hnr : (n : ℝ) ^ (r : ℝ) ≤ (2 : ℝ) ^ (((Nat.log2 n : ℝ) + 1) * (r : ℝ)) := by
    rw [Real.rpow_mul h2pos.le, sr_rpow_two_add_one]
    exact Real.rpow_le_rpow (by positivity) hn_lt.le (by exact_mod_cast hr)
  have hge := srDyadicExpExact_ge_sub (Nat.log2 n) hr
  have h1 : (srExpSizeExact n r : ℝ) = (2 : ℝ) ^ ((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ) := by
    unfold srExpSizeExact; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [h1]
  have hcomb : (1 / (2 : ℝ) ^ ((r : ℝ) + 1)) * (2 : ℝ) ^ (((Nat.log2 n : ℝ) + 1) * (r : ℝ)) =
      (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ) - 1) := by
    rw [one_div, ← Real.rpow_neg h2pos.le, ← Real.rpow_add h2pos]
    congr 1; ring
  calc (1 / (2 : ℝ) ^ ((r : ℝ) + 1)) * (n : ℝ) ^ (r : ℝ)
      ≤ (1 / (2 : ℝ) ^ ((r : ℝ) + 1)) * (2 : ℝ) ^ (((Nat.log2 n : ℝ) + 1) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hnr (by positivity)
    _ = (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ) - 1) := hcomb
    _ ≤ (2 : ℝ) ^ ((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hge


/-! ## 2. Concrete Schedule Dimensions (`SrStageDims`, `SrScheduleParams`) -/

/-- Exact rational exponents of Stage-1 primary call from `srContactCert`. -/
def srPrimaryF : SrMaskEval :=
  srEvalMaskSection srContactCert.primary.masks.prime srContactCert.primary.masks.quotaF
    (srContactCert.primary.masks.weights.map fun (pw, wf, _) => (pw, wf))
    srContactCert.primary.powers

def srPrimaryO : SrMaskEval :=
  srEvalMaskSection srContactCert.primary.masks.prime srContactCert.primary.masks.quotaO
    (srContactCert.primary.masks.weights.map fun (pw, _, wo) => (pw, wo))
    srContactCert.primary.powers

def srPrimaryB : ℚ :=
  srPrimaryF.target + 1 - srContactCert.p - srPrimaryO.source -
    srContactCert.primary.k + srContactCert.primary.k0 + srContactCert.primary.s

def srPrimaryL : ℚ :=
  1 - srContactCert.primary.s - srPrimaryF.target + srPrimaryO.source - srContactCert.primary.k0

def srPrimaryW : ℚ :=
  srContactCert.p + srPrimaryO.source + srContactCert.primary.v +
    (srContactCert.primary.k - srContactCert.primary.v - srContactCert.primary.s -
      srContactCert.primary.k0)

theorem srPrimaryExps_bounds :
    0 ≤ srPrimaryB ∧ srPrimaryB ≤ 3 ∧
    0 ≤ srPrimaryL ∧ srPrimaryL ≤ 3 ∧
    0 ≤ srPrimaryW ∧ srPrimaryW ≤ 3 ∧
    0 ≤ 1 - srContactCert.nu ∧ 1 - srContactCert.nu ≤ 3 ∧
    0 ≤ 1 + srContactCert.J ∧ 1 + srContactCert.J ≤ 3 ∧
    0 ≤ srContactCert.p ∧ srContactCert.p ≤ 3 := by
  decide +kernel

/-- Concrete integer dimensions for one stage or list-problem state of `srContactCert`. -/
structure SrStageDims where
  numBins : ℕ
  numRows : ℕ
  numCols : ℕ
  rowCap  : ℕ
  reqCap  : ℕ
  phaseQ  : ℕ
  orderW' : ℕ
  nRounds : ℕ

/-- Concrete integer dimensions for the Stage-1 primary call of `srContactCert`. -/
def srPrimaryDims (n K : ℕ) : SrStageDims where
  numBins := srExpSize (srSubN n) srPrimaryB
  numRows := srExpSize (srSubN n) srPrimaryL
  numCols := srSubN n
  rowCap  := srExpSize (srSubN n) (1 - srContactCert.nu)
  reqCap  := srExpSize (srSubN n) (1 + srContactCert.J)
  phaseQ  := srExpSize (srSubN n) srContactCert.p
  orderW' := srDyadicExp (srSubNLog n) srPrimaryW + 1
  nRounds := Nat.log 4 (n * n * K + 1) + 1


/-- Complete concrete runtime parameter schedule for `(n, q, K)` and block size `M`. -/
structure SrScheduleParams where
  n : ℕ
  q : ℕ
  K : ℕ
  logN : ℕ
  logSubN : ℕ
  subN : ℕ
  nRounds : ℕ
  primary : SrStageDims
  callPowers : List ℕ

/-- Pure specification of the runtime parameter schedule for `(n, q, K, M)`. -/
def srComputeParams (n q K M : ℕ) : SrScheduleParams where
  n := n
  q := q
  K := K
  logN := Nat.log2 n
  logSubN := srSubNLog n
  subN := srSubN n
  nRounds := Nat.log 4 (n * n * K + 1) + 1
  primary := srPrimaryDims n K
  callPowers := (srPriceCalls srContactCert).map fun _ => srTensorPower (srSubNLog n) M 1


/-! ## 3. Monotonic Polynomial-Size Memory Arena (`SrDriverArena`, `srPlanArena_polyNeed`) -/

/-- A contiguous Light-RAM memory buffer `[base, base + len)`. -/
structure SrBuf where
  base : ℕ
  len  : ℕ

structure SrDriverArena where
  paramBuf   : SrBuf
  rootT      : SrBuf
  rootEOff   : SrBuf
  rootEI     : SrBuf
  rootED     : SrBuf
  rootLOff   : SrBuf
  rootLVal   : SrBuf
  pow2Buf    : SrBuf
  rdescBuf   : SrBuf
  candsBuf   : SrBuf
  solsBuf    : SrBuf
  outLenCell : SrBuf
  ipScratch  : SrBuf
  arenaEnd   : ℕ










end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Shared-Rows Light-RAM Runtime Parameter Planner & Asymptotic Bridge (`ModSrRuntimePlan`)

Implements and verifies the Light-RAM runtime parameter planner (`srPlanParamsBody`,
`srPlanParams_ends`, `srPlanParamsSteps_O_log`) and packages the end-to-end asymptotic
bridge (`srRuntimePlan_asymptotic_bridge`) on top of `ModSrRuntimePlanBase` and
`ModSrSmallNFallback`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Light-RAM Integer Arithmetic Primitives (`O(log n)` steps) -/

/-- `srLog2Body`: computes `Nat.log2 n` from `v 0 = n ≥ 1` in `O(Nat.log2 n + 1)` steps. -/
def srLog2Body : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 2) ;;
  .while (v 2 <' v 0 +' k 1)
    (.set 2 (v 2 +' v 2) ;;
     .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

def srLog2Steps (n : ℕ) : ℕ := 30 * Nat.log2 n + 35

theorem srLog2_meets {lim : Limits} {P : Program} {d p n : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srLog2Body) (hn : 1 ≤ n)
    (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ)] μ (srLog2Steps n) fun r μ' =>
      μ' = μ ∧ r = (Nat.log2 n : ℤ) := by
  refine Meets.of_body hp ?_
  unfold srLog2Body srLog2Steps
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw2 : (2 : ℤ) ≤ lim.word := by omega
  set L := Nat.log2 n
  have hpow_le : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
  have hpow_lt : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have h2L1_le : 2 ^ (L + 1) ≤ 2 * n := by rw [pow_succ]; omega
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen (2 : ℤ) ?_ (sr_gv_const hw2) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ L ∧ σ.mem = μ ∧ σ.loc 0 = (n : ℤ) ∧
    σ.loc 1 = (j : ℤ) ∧ σ.loc 2 = ((2 ^ (j + 1) : ℕ) : ℤ)
  have hW : Ends lim P d
      (.while (v 2 <' v 0 +' k 1) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)))
      ⟨Function.update (Function.update (frame [(n : ℤ)]) 1 0) 2 2, μ⟩
      (L * (5 + 1 + 18) + (5 + 1)) (I L) := by
    refine Ends.whileConst I L 18 ?start ?round ?done (by simp [Cond.cost, Expr.cost])
    case start =>
      refine ⟨Nat.zero_le _, rfl, by simp [frame], by simp, by simp⟩
    case round =>
      intro j ⟨locj, μj⟩ hj ⟨_, hμj, h0j, h1j, h2j⟩
      dsimp only at hμj h0j h1j h2j
      have hle_n : 2 ^ (j + 1) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hj) hpow_le
      have hle_2n : 2 ^ (j + 2) ≤ 2 * n := by rw [pow_succ]; omega
      have h2eq : 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) := by rw [pow_succ]; ring
      have hj_le : j + 1 ≤ n := le_trans (Nat.lt_two_pow_self.le) hle_n
      refine ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h0j) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h2j, h0j]; exact_mod_cast hle_n, ?_⟩
      have h2' : SrGives lim ⟨locj, μj⟩ (v 2 +' v 2) ((2 ^ (j + 2) : ℕ) : ℤ) := by
        have := sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h2j) (sr_gv_var h2j) (by omega)
        simpa [h2eq] using this
      refine sr_setThen ((2 ^ (j + 2) : ℕ) : ℤ) ?_ h2' (by light_time)
      have h1' : SrGives lim ⟨Function.update locj 2 ((2 ^ (j + 2) : ℕ) : ℤ), μj⟩
          (v 1 +' k 1) ((j + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [h1j])) (sr_gv_const (c := 1) hw1) (by omega)
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_ h1' (by light_time)
      exact ⟨hj, hμj, by simp [h0j], by simp, by simp⟩
    case done =>
      intro ⟨locf, μf⟩ hI
      have ⟨_, _, h0f, _, h2f⟩ := hI; dsimp only at h0f h2f
      exact ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locf, μf⟩) (sr_gv_var h0f) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h2f, h0f]; exact_mod_cast (by omega : n + 1 ≤ 2 ^ (L + 1)), hI⟩
  refine sr_next _ hW (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hμf, _, h1f, _⟩ => ?_
  dsimp only at hμf h1f
  refine sr_set (L : ℤ) ?_ (sr_gv_var h1f) (by light_time)
  exact ⟨hμf, by simp⟩

/-- `srLog4Plus1Body`: computes `Nat.log 4 m + 1` from `v 0 = m ≥ 1` in `O(Nat.log 4 m + 1)` steps. -/
def srLog4Plus1Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 4) ;;
  .while (v 2 <' v 0 +' k 1)
    (.set 2 (k 4 *' v 2) ;;
     .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

def srLog4Plus1Steps (m : ℕ) : ℕ := 30 * Nat.log 4 m + 35

theorem srLog4Plus1_meets {lim : Limits} {P : Program} {d p m : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srLog4Plus1Body) (hm : 1 ≤ m)
    (hw : ((4 * m + 4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(m : ℤ)] μ (srLog4Plus1Steps m) fun r μ' =>
      μ' = μ ∧ r = ((Nat.log 4 m + 1 : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold srLog4Plus1Body srLog4Plus1Steps
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw4 : (4 : ℤ) ≤ lim.word := by omega
  set R := Nat.log 4 m
  have hpow_le : 4 ^ R ≤ m := Nat.pow_log_le_self 4 (by omega)
  have hpow_lt : m < 4 ^ (R + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h4R1_le : 4 ^ (R + 1) ≤ 4 * m := by rw [pow_succ]; omega
  refine sr_setThen (1 : ℤ) ?_ (sr_gv_const hw1) (by light_time)
  refine sr_setThen (4 : ℤ) ?_ (sr_gv_const hw4) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ R ∧ σ.mem = μ ∧ σ.loc 0 = (m : ℤ) ∧
    σ.loc 1 = ((j + 1 : ℕ) : ℤ) ∧ σ.loc 2 = ((4 ^ (j + 1) : ℕ) : ℤ)
  have hW : Ends lim P d
      (.while (v 2 <' v 0 +' k 1) (.set 2 (k 4 *' v 2) ;; .set 1 (v 1 +' k 1)))
      ⟨Function.update (Function.update (frame [(m : ℤ)]) 1 1) 2 4, μ⟩
      (R * (5 + 1 + 18) + (5 + 1)) (I R) := by
    refine Ends.whileConst I R 18 ?start ?round ?done (by simp [Cond.cost, Expr.cost])
    case start =>
      refine ⟨Nat.zero_le _, rfl, by simp [frame], by simp, by simp⟩
    case round =>
      intro j ⟨locj, μj⟩ hj ⟨_, hμj, h0j, h1j, h2j⟩
      dsimp only at hμj h0j h1j h2j
      have hle_m : 4 ^ (j + 1) ≤ m := le_trans (Nat.pow_le_pow_right (by norm_num) hj) hpow_le
      have hle_4m : 4 ^ (j + 2) ≤ 4 * m := by rw [pow_succ]; omega
      have h4eq : 4 * 4 ^ (j + 1) = 4 ^ (j + 2) := by rw [pow_succ']; ring
      have hj_le : j + 2 ≤ 4 * m := by
        have hlt4 : j + 2 ≤ 4 ^ (j + 1) := by
          clear * -
          induction j with
          | zero => decide
          | succ k ih => rw [pow_succ]; omega
        omega
      refine ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h0j) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h2j, h0j]; exact_mod_cast hle_m, ?_⟩
      have h2' : SrGives lim ⟨locj, μj⟩ (k 4 *' v 2) ((4 ^ (j + 2) : ℕ) : ℤ) := by
        have := sr_gv_mulN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_const (c := 4) hw4) (sr_gv_var h2j) (by rw [h4eq]; omega)
        simpa [h4eq] using this
      refine sr_setThen ((4 ^ (j + 2) : ℕ) : ℤ) ?_ h2' (by light_time)
      have h1' : SrGives lim ⟨Function.update locj 2 ((4 ^ (j + 2) : ℕ) : ℤ), μj⟩
          (v 1 +' k 1) ((j + 2 : ℕ) : ℤ) := by
        have h := sr_gv_addN (lim := lim) (σ := ⟨Function.update locj 2 ((4 ^ (j + 2) : ℕ) : ℤ), μj⟩)
            (sr_gv_var (i := 1) (w := ((j + 1 : ℕ) : ℤ)) (by simp [h1j])) (sr_gv_const (c := 1) hw1) (by omega)
        rwa [show j + 1 + 1 = j + 2 by omega] at h
      refine sr_set ((j + 2 : ℕ) : ℤ) ?_ h1' (by light_time)
      exact ⟨hj, hμj, by simp [h0j], by simp; omega, by simp⟩
    case done =>
      intro ⟨locf, μf⟩ hI
      have ⟨_, _, h0f, _, h2f⟩ := hI; dsimp only at h0f h2f
      exact ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locf, μf⟩) (sr_gv_var h0f) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h2f, h0f]; exact_mod_cast (by omega : m + 1 ≤ 4 ^ (R + 1)), hI⟩
  refine sr_next _ hW (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hμf, _, h1f, _⟩ => ?_
  dsimp only at hμf h1f
  refine sr_set ((R + 1 : ℕ) : ℤ) ?_ (sr_gv_var h1f) (by light_time)
  exact ⟨hμf, by simp⟩

/-- `srDivNatBody`: computes `a / b` (`b ≥ 1`) in `O(a / b + 1)` steps using addition only. -/
def srDivNatBody : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (v 1) ;;
  .while (v 3 <' v 0 +' k 1)
    (.set 3 (v 3 +' v 1) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

def srDivNatSteps (a b : ℕ) : ℕ := 30 * (a / b) + 35

theorem srDivNat_meets {lim : Limits} {P : Program} {d p a b : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srDivNatBody) (hb : 1 ≤ b)
    (hw : ((a + b + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(a : ℤ), (b : ℤ)] μ (srDivNatSteps a b) fun r μ' =>
      μ' = μ ∧ r = ((a / b : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold srDivNatBody srDivNatSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  set Q := a / b
  have hQb_le : Q * b ≤ a := Nat.div_mul_le_self a b
  have hQb_lt : a < (Q + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) (by omega : 0 < b); dsimp only [Q]; linarith
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen (b : ℤ) ?_ (sr_gv_var (by simp [frame])) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ Q ∧ σ.mem = μ ∧ σ.loc 0 = (a : ℤ) ∧ σ.loc 1 = (b : ℤ) ∧
    σ.loc 2 = (j : ℤ) ∧ σ.loc 3 = (((j + 1) * b : ℕ) : ℤ)
  have hW : Ends lim P d
      (.while (v 3 <' v 0 +' k 1) (.set 3 (v 3 +' v 1) ;; .set 2 (v 2 +' k 1)))
      ⟨Function.update (Function.update (frame [(a : ℤ), (b : ℤ)]) 2 0) 3 b, μ⟩
      (Q * (5 + 1 + 18) + (5 + 1)) (I Q) := by
    refine Ends.whileConst I Q 18 ?start ?round ?done (by simp [Cond.cost, Expr.cost])
    case start =>
      refine ⟨Nat.zero_le _, rfl, by simp [frame], by simp [frame], by simp, by simp⟩
    case round =>
      intro j ⟨locj, μj⟩ hj ⟨_, hμj, h0j, h1j, h2j, h3j⟩
      dsimp only at hμj h0j h1j h2j h3j
      have hjb_le : (j + 1) * b ≤ a := le_trans (Nat.mul_le_mul_right b hj) hQb_le
      have hj2b : (j + 1) * b + b = (j + 2) * b := by ring
      have hj1_le : j + 1 ≤ a := by
        have : j + 1 ≤ (j + 1) * b := Nat.le_mul_of_pos_right _ (by omega); omega
      refine ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h0j) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h3j, h0j]; exact_mod_cast hjb_le, ?_⟩
      have h3' : SrGives lim ⟨locj, μj⟩ (v 3 +' v 1) (((j + 2) * b : ℕ) : ℤ) := by
        have := sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h3j) (sr_gv_var h1j) (by omega)
        simpa [hj2b] using this
      refine sr_setThen (((j + 2) * b : ℕ) : ℤ) ?_ h3' (by light_time)
      have h2' : SrGives lim ⟨Function.update locj 3 (((j + 2) * b : ℕ) : ℤ), μj⟩
          (v 2 +' k 1) ((j + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [h2j])) (sr_gv_const (c := 1) hw1) (by omega)
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_ h2' (by light_time)
      exact ⟨hj, hμj, by simp [h0j], by simp [h1j], by simp, by simp; omega⟩
    case done =>
      intro ⟨locf, μf⟩ hI
      have ⟨_, _, h0f, _, _, h3f⟩ := hI; dsimp only at h0f h3f
      exact ⟨⟨trivial, (sr_gv_addN (lim := lim) (σ := ⟨locf, μf⟩) (sr_gv_var h0f) (sr_gv_const (c := 1) hw1) (by omega)).1⟩,
        by simp [Cond.Holds, Expr.val, Op.eval, h3f, h0f]; exact_mod_cast (by omega : a + 1 ≤ (Q + 1) * b), hI⟩
  refine sr_next _ hW (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hμf, _, _, h2f, _⟩ => ?_
  dsimp only at hμf h2f
  refine sr_set (Q : ℤ) ?_ (sr_gv_var h2f) (by light_time)
  exact ⟨hμf, by simp⟩

/-- `srPow2ScalarBody`: computes `2 ^ e` in `v 0` from `v 0 = e` in `O(e + 1)` steps. -/
def srPow2ScalarBody : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0)
    (.set 1 (v 1 +' v 1) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

def srPow2ScalarSteps (e : ℕ) : ℕ := 30 * e + 35

theorem srPow2Scalar_meets {lim : Limits} {P : Program} {d p e : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srPow2ScalarBody)
    (hw : ((2 ^ e : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (srPow2ScalarSteps e) fun r μ' =>
      μ' = μ ∧ r = ((2 ^ e : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold srPow2ScalarBody srPow2ScalarSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num); omega
  refine sr_setThen (1 : ℤ) ?_ (sr_gv_const hw1) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ e ∧ σ.mem = μ ∧ σ.loc 0 = (e : ℤ) ∧
    σ.loc 1 = ((2 ^ j : ℕ) : ℤ) ∧ σ.loc 2 = (j : ℤ)
  have hW : Ends lim P d
      (.while (v 2 <' v 0) (.set 1 (v 1 +' v 1) ;; .set 2 (v 2 +' k 1)))
      ⟨Function.update (Function.update (frame [(e : ℤ)]) 1 1) 2 0, μ⟩
      (e * (3 + 1 + 18) + (3 + 1)) (I e) := by
    refine Ends.whileConst I e 18 ?start ?round ?done (by simp [Cond.cost, Expr.cost])
    case start =>
      refine ⟨Nat.zero_le _, rfl, by simp [frame], by simp, by simp⟩
    case round =>
      intro j ⟨locj, μj⟩ hj ⟨_, hμj, h0j, h1j, h2j⟩
      dsimp only at hμj h0j h1j h2j
      have hle : 2 ^ (j + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hj
      have h2eq : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have hj1 : j + 1 ≤ 2 ^ e := le_trans Nat.lt_two_pow_self.le hle
      refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h2j, h0j]; omega, ?_⟩
      have h1' : SrGives lim ⟨locj, μj⟩ (v 1 +' v 1) ((2 ^ (j + 1) : ℕ) : ℤ) := by
        have := sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h1j) (sr_gv_var h1j) (by omega)
        simpa [h2eq] using this
      refine sr_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ h1' (by light_time)
      have h2' : SrGives lim ⟨Function.update locj 1 ((2 ^ (j + 1) : ℕ) : ℤ), μj⟩
          (v 2 +' k 1) ((j + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [h2j])) (sr_gv_const hw1) (by omega)
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_ h2' (by light_time)
      exact ⟨hj, hμj, by simp [h0j], by simp, by simp⟩
    case done =>
      intro ⟨locf, μf⟩ hI
      have ⟨_, _, h0f, _, h2f⟩ := hI; dsimp only at h0f h2f
      exact ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h2f, h0f], hI⟩
  refine sr_next _ hW (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hμf, _, h1f, _⟩ => ?_
  dsimp only at hμf h1f
  refine sr_set ((2 ^ e : ℕ) : ℤ) ?_ (sr_gv_var h1f) (by light_time)
  exact ⟨hμf, by simp⟩

/-! ## 2. Light-RAM Runtime Parameter Planner (`srPlanParamsBody`, `srPlanParams_ends`) -/

/-- Helper statement: compute `2 ^ ((v 7 * num) / srQScale)` into local `dst` (clobbering `11, 12`). -/
def srPlanExpPow2Stmt (iDiv iPow2S num dst : ℕ) : Stmt :=
  .set 11 (v 7 *' k num) ;;
  .call iDiv [v 11, k srQScale] 12 ;;
  .call iPow2S [v 12] dst

private lemma srPlanExpPow2_ends {lim : Limits} {P : Program} {dp iDiv iPow2S LN num dst : ℕ}
    {loc μ : ℕ → ℤ}
    (hDiv : P[iDiv]? = some srDivNatBody) (hPow2S : P[iPow2S]? = some srPow2ScalarBody)
    (hdp : dp + 1 < lim.depth) (h7 : loc 7 = (LN : ℤ))
    (_hdst : 13 ≤ dst)
    (hnum_w : ((LN * num + srQScale + 1 : ℕ) : ℤ) ≤ lim.word)
    (hnum_le : (num : ℤ) ≤ lim.word)
    (hpow_w : ((2 ^ ((LN * num) / srQScale) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P dp (srPlanExpPow2Stmt iDiv iPow2S num dst) ⟨loc, μ⟩
      (60 * ((LN * num) / srQScale) + 95) fun σ =>
        σ.mem = μ ∧
        σ.loc dst = ((2 ^ ((LN * num) / srQScale) : ℕ) : ℤ) ∧
        (∀ r, r ≠ 11 → r ≠ 12 → r ≠ dst → σ.loc r = loc r) := by
  unfold srPlanExpPow2Stmt
  refine sr_setThen ((LN * num : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var h7) (sr_gv_const hnum_le) (by omega)) (by light_time)
  set l1 := Function.update loc 11 ((LN * num : ℕ) : ℤ)
  refine Ends.callThen (srDivNat_meets hDiv (a := LN * num) (b := srQScale) srQScale_pos hnum_w) ?_
    (by simp [l1, Expr.Safe, Expr.val]; omega) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps]; omega)
  rintro rE μ1 ⟨hμ1, hrE⟩; subst μ1; subst hrE
  set l2 := Function.update l1 12 (((LN * num) / srQScale : ℕ) : ℤ)
  refine Ends.callLast (srPow2Scalar_meets hPow2S (e := (LN * num) / srQScale) hpow_w) ?_
    (by simp [l2, Expr.Safe, Expr.val]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps, srPow2ScalarSteps]; omega)
  rintro rP μ2 ⟨hμ2, hrP⟩; subst μ2; subst hrP
  refine ⟨rfl, by simp, fun r h11 h12 hne => ?_⟩
  simp [l2, l1, Function.update_of_ne hne, Function.update_of_ne h12, Function.update_of_ne h11]

/-- **Light-RAM Runtime Parameter Planner (`srPlanParamsBody`)**:
computes `(logN, logSubN, subN, nRounds, primary.{numBins, numRows, numCols, rowCap, reqCap,
phaseQ, orderW'}, tPrimary)` into `PARAM_OUT[0..11]` in `O(log₂ n + log₂ K + 1)` steps and
returns `subN` in `v 0`.
Args (`0..4`): `0: n, 1: q, 2: K, 3: M, 4: PARAM_OUT`. -/
def srPlanParamsBody (iLog2 iLog4 iDiv iPow2S : ℕ) : Stmt :=
  .call iLog2 [v 0] 5 ;;
  .set 6 (v 5 *' k 9969) ;;
  .call iDiv [v 6, k 10000] 7 ;;
  .call iPow2S [v 7] 8 ;;
  .set 9 (v 0 *' v 0 *' v 2 +' k 1) ;;
  .call iLog4 [v 9] 10 ;;
  srPlanExpPow2Stmt iDiv iPow2S (srQuantNum srPrimaryB) 13 ;;
  srPlanExpPow2Stmt iDiv iPow2S (srQuantNum srPrimaryL) 14 ;;
  srPlanExpPow2Stmt iDiv iPow2S (srQuantNum (1 - srContactCert.nu)) 15 ;;
  srPlanExpPow2Stmt iDiv iPow2S (srQuantNum (1 + srContactCert.J)) 16 ;;
  srPlanExpPow2Stmt iDiv iPow2S (srQuantNum srContactCert.p) 17 ;;
  .set 11 (v 7 *' k (srQuantNum srPrimaryW)) ;;
  .call iDiv [v 11, k srQScale] 12 ;;
  .set 18 (v 12 +' k 1) ;;
  .set 11 (v 7 *' k (srQuantNum 1)) ;;
  .set 12 (k srQScale *' v 3) ;;
  .call iDiv [v 11, v 12] 19 ;;
  .set 19 (v 19 +' k 1) ;;
  .store (v 4) (v 5) ;;
  .store (v 4 +' k 1) (v 7) ;;
  .store (v 4 +' k 2) (v 8) ;;
  .store (v 4 +' k 3) (v 10) ;;
  .store (v 4 +' k 4) (v 13) ;;
  .store (v 4 +' k 5) (v 14) ;;
  .store (v 4 +' k 6) (v 8) ;;
  .store (v 4 +' k 7) (v 15) ;;
  .store (v 4 +' k 8) (v 16) ;;
  .store (v 4 +' k 9) (v 17) ;;
  .store (v 4 +' k 10) (v 18) ;;
  .store (v 4 +' k 11) (v 19) ;;
  .set 0 (v 8)

/-- Step budget of `srPlanParamsBody`: `O(Nat.log2 n + Nat.log2 K + 1)`. -/
def srPlanParamsSteps (n K : ℕ) : ℕ :=
  1400 * Nat.log2 n + 30 * Nat.log 4 (n * n * K + 1) + 1200


set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Verification of `srPlanParamsBody`**:
stores the exact `srComputeParams n q K M` fields into `PARAM_OUT[0..11]` in
`srPlanParamsSteps n K = O(log₂ n + log₂ K + 1)` steps, preserving all memory outside
`[PARAM_OUT, PARAM_OUT + 12)`, and returns `srSubN n` in `v 0`. -/
theorem srPlanParams_ends {lim : Limits} {P : Program} {dp iLog2 iLog4 iDiv iPow2S : ℕ}
    {n q K M PARAM_OUT : ℕ} {μ : ℕ → ℤ}
    (hLog2 : P[iLog2]? = some srLog2Body)
    (hLog4 : P[iLog4]? = some srLog4Plus1Body)
    (hDiv : P[iDiv]? = some srDivNatBody)
    (hPow2S : P[iPow2S]? = some srPow2ScalarBody)
    (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hdp : dp + 1 < lim.depth)
    (hsp : PARAM_OUT + 12 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwM : ((srQScale * M + 3 * srQScale * (Nat.log2 n + 1) + 4 * (n * n * K + 1) + 2 ^ (3 * Nat.log2 n) + 64 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P dp (srPlanParamsBody iLog2 iLog4 iDiv iPow2S)
      ⟨frame [(n : ℤ), q, K, M, PARAM_OUT], μ⟩
      (srPlanParamsSteps n K) fun σ =>
        let pr := srComputeParams n q K M
        σ.loc 0 = (pr.subN : ℤ) ∧
        σ.mem (PARAM_OUT + 0) = (pr.logN : ℤ) ∧
        σ.mem (PARAM_OUT + 1) = (pr.logSubN : ℤ) ∧
        σ.mem (PARAM_OUT + 2) = (pr.subN : ℤ) ∧
        σ.mem (PARAM_OUT + 3) = (pr.nRounds : ℤ) ∧
        σ.mem (PARAM_OUT + 4) = (pr.primary.numBins : ℤ) ∧
        σ.mem (PARAM_OUT + 5) = (pr.primary.numRows : ℤ) ∧
        σ.mem (PARAM_OUT + 6) = (pr.primary.numCols : ℤ) ∧
        σ.mem (PARAM_OUT + 7) = (pr.primary.rowCap : ℤ) ∧
        σ.mem (PARAM_OUT + 8) = (pr.primary.reqCap : ℤ) ∧
        σ.mem (PARAM_OUT + 9) = (pr.primary.phaseQ : ℤ) ∧
        σ.mem (PARAM_OUT + 10) = (pr.primary.orderW' : ℤ) ∧
        σ.mem (PARAM_OUT + 11) = (srTensorPower pr.logSubN M 1 : ℤ) ∧
        (∀ a, a < PARAM_OUT ∨ PARAM_OUT + 12 ≤ a → σ.mem a = μ a) := by
  have hbds := srPrimaryExps_bounds
  set L := Nat.log2 n
  obtain ⟨W1, hW1⟩ : ∃ W1 : ℕ, W1 = srQScale * M := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : ℕ, W2 = 3 * srQScale * (L + 1) := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W3 : ℕ, W3 = 4 * (n * n * K + 1) := ⟨_, rfl⟩
  obtain ⟨W4, hW4⟩ : ∃ W4 : ℕ, W4 = 2 ^ (3 * L) := ⟨_, rfl⟩
  rw [← hW1, ← hW2, ← hW3, ← hW4] at hwM
  have hleW : ∀ a : ℕ, a ≤ W1 + W2 + W3 + W4 + 64 → (a : ℤ) ≤ lim.word :=
    fun a ha => le_trans (Int.ofNat_le.mpr ha) hwM
  set LN := srSubNLog n
  have hLN_le : LN ≤ L := srSubNLog_le n
  have hsubN_log : Nat.log2 (srSubN n) = LN := srSubN_log2 n
  have hpow_le : ∀ {r : ℚ}, 0 ≤ r → r ≤ 3 → srDyadicExp LN r ≤ 3 * L := by
    intro r hr0 hr3
    have hq := srQuantNum_le_of_le hr0 hr3
    unfold srDyadicExp
    have hmul : LN * srQuantNum r ≤ (3 * L) * srQScale := by
      have : LN * srQuantNum r ≤ L * (3 * srQScale) := Nat.mul_le_mul hLN_le hq
      linarith
    exact Nat.div_le_of_le_mul (by linarith)
  have hqB : srQuantNum srPrimaryB ≤ 3 * srQScale := srQuantNum_le_of_le hbds.1 hbds.2.1
  have hqL : srQuantNum srPrimaryL ≤ 3 * srQScale := srQuantNum_le_of_le hbds.2.2.1 hbds.2.2.2.1
  have hqW : srQuantNum srPrimaryW ≤ 3 * srQScale := srQuantNum_le_of_le hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
  have hqNu : srQuantNum (1 - srContactCert.nu) ≤ 3 * srQScale :=
    srQuantNum_le_of_le hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
  have hqJ : srQuantNum (1 + srContactCert.J) ≤ 3 * srQScale :=
    srQuantNum_le_of_le hbds.2.2.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.2.2.1
  have hqP : srQuantNum srContactCert.p ≤ 3 * srQScale :=
    srQuantNum_le_of_le hbds.2.2.2.2.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.2.2.2.2
  have hq1 : srQuantNum 1 ≤ 3 * srQScale := srQuantNum_le_of_le (by norm_num) (by norm_num)
  have heB : srDyadicExp LN srPrimaryB ≤ 3 * L := hpow_le hbds.1 hbds.2.1
  have heL : srDyadicExp LN srPrimaryL ≤ 3 * L := hpow_le hbds.2.2.1 hbds.2.2.2.1
  have heW : srDyadicExp LN srPrimaryW ≤ 3 * L := hpow_le hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
  have heNu : srDyadicExp LN (1 - srContactCert.nu) ≤ 3 * L :=
    hpow_le hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
  have heJ : srDyadicExp LN (1 + srContactCert.J) ≤ 3 * L :=
    hpow_le hbds.2.2.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.2.2.1
  have heP : srDyadicExp LN srContactCert.p ≤ 3 * L :=
    hpow_le hbds.2.2.2.2.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.2.2.2.2
  have ht_le : (LN * srQuantNum 1) / (srQScale * M) ≤ 3 * L := by
    have hmul : LN * srQuantNum 1 ≤ (3 * L) * (srQScale * M) := by
      have h1 : LN * srQuantNum 1 ≤ L * (3 * srQScale) := Nat.mul_le_mul hLN_le hq1
      have h2 : L * (3 * srQScale) ≤ L * (3 * srQScale) * M := Nat.le_mul_of_pos_right _ (by omega)
      linarith
    exact Nat.div_le_of_le_mul (by linarith)
  have hpow_mono : ∀ e ≤ 3 * L, 2 ^ e ≤ W4 := fun e he => hW4 ▸ Nat.pow_le_pow_right (by norm_num) he
  have h1 : (1 : ℤ) ≤ lim.word := hleW 1 (by omega)
  have hnn_word : ((n * n : ℕ) : ℤ) ≤ lim.word := by
    have hlt : n < 2 ^ (L + 1) := Nat.lt_log2_self
    have hsq : n * n < 2 ^ (2 * L + 2) := by
      have : 2 ^ (L + 1) * 2 ^ (L + 1) = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; ring
      rw [← this]; exact Nat.mul_lt_mul'' hlt hlt
    by_cases hL2 : 2 ≤ L
    · have : 2 ^ (2 * L + 2) ≤ W4 := hW4 ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hleW _ (by omega)
    · have : 2 ^ (2 * L + 2) ≤ 16 := by
        have : 2 * L + 2 ≤ 4 := by omega
        exact le_trans (Nat.pow_le_pow_right (by norm_num) this) (by norm_num)
      exact hleW _ (by omega)
  have h2n_word : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word := by
    have hlt : n < 2 ^ (L + 1) := Nat.lt_log2_self
    have h2 : 2 * n < 2 ^ (L + 2) := by rw [pow_succ]; omega
    by_cases hL2 : 2 ≤ L
    · have : 2 ^ (L + 2) ≤ W4 := hW4 ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hleW _ (by omega)
    · have : 2 ^ (L + 2) ≤ 8 := by
        have : L + 2 ≤ 3 := by omega
        exact le_trans (Nat.pow_le_pow_right (by norm_num) this) (by norm_num)
      exact hleW _ (by omega)
  have hmul_word : ∀ {num : ℕ}, num ≤ 3 * srQScale → ((LN * num + srQScale + 1 : ℕ) : ℤ) ≤ lim.word := by
    intro num hnum
    have h1' : LN * num ≤ W2 := by
      have := Nat.mul_le_mul (le_trans hLN_le (Nat.le_succ L)) hnum
      rw [hW2]; linarith
    have h3' : srQScale ≤ W1 := hW1 ▸ Nat.le_mul_of_pos_right _ (by omega)
    exact hleW _ (by omega)
  have hnum_w : ∀ {num : ℕ}, num ≤ 3 * srQScale → (num : ℤ) ≤ lim.word := by
    intro num hnum
    have h3' : 3 * srQScale ≤ W2 := hW2 ▸ Nat.le_mul_of_pos_right _ (by omega)
    exact hleW _ (by omega)
  have hL9969_w : ((L * 9969 + 10000 + 1 : ℕ) : ℤ) ≤ lim.word := by
    have h9969 : 9969 ≤ srQScale := by norm_num [srQScale]
    have h10001 : 10000 + 1 ≤ srQScale := by norm_num [srQScale]
    have h1' : L * 9969 ≤ L * srQScale := Nat.mul_le_mul_left L h9969
    have h2' : L * srQScale + srQScale ≤ W2 := by rw [hW2]; clear * -; nlinarith
    have h3' : L * 9969 + 10000 + 1 ≤ W2 := by
      have : L * 9969 + 10000 + 1 = L * 9969 + (10000 + 1) := by ring
      rw [this]; exact le_trans (Nat.add_le_add h1' h10001) h2'
    exact hleW _ (le_trans h3' (by clear * -; omega))
  have hsubN_div : (L * 9969) / 10000 = LN := rfl
  have hB_div : (LN * srQuantNum srPrimaryB) / srQScale = srDyadicExp LN srPrimaryB := rfl
  have hL_div : (LN * srQuantNum srPrimaryL) / srQScale = srDyadicExp LN srPrimaryL := rfl
  have hNu_div : (LN * srQuantNum (1 - srContactCert.nu)) / srQScale = srDyadicExp LN (1 - srContactCert.nu) := rfl
  have hJ_div : (LN * srQuantNum (1 + srContactCert.J)) / srQScale = srDyadicExp LN (1 + srContactCert.J) := rfl
  have hP_div : (LN * srQuantNum srContactCert.p) / srQScale = srDyadicExp LN srContactCert.p := rfl
  have hW_div : (LN * srQuantNum srPrimaryW) / srQScale = srDyadicExp LN srPrimaryW := rfl
  unfold srPlanParamsBody srPlanParamsSteps
  -- 0. logN, logSubN, subN
  refine Ends.callThen (srLog2_meets hLog2 hn h2n_word) ?_
    (by simp [frame, Expr.Safe, Expr.val]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps]; clear * -; omega)
  rintro rL μ1 ⟨hμ1, hrL⟩; subst μ1; subst hrL
  set l1 := Function.update (frame [(n : ℤ), q, K, M, PARAM_OUT]) 5 (L : ℤ)
  refine sr_setThen ((L * 9969 : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (by simp [l1]))
      (sr_gv_const (c := 9969) (le_trans (Int.ofNat_le.mpr (le_trans (by norm_num : 9969 ≤ 10000 + 1) (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _))) hL9969_w))
      (le_trans (Int.ofNat_le.mpr (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)) hL9969_w))
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps]; clear * -; omega)
  set l2 := Function.update l1 6 ((L * 9969 : ℕ) : ℤ)
  refine Ends.callThen (srDivNat_meets hDiv (a := L * 9969) (b := 10000) (by norm_num) hL9969_w) ?_
    (by simp [l2, Expr.Safe, Expr.val]; clear * - hL9969_w; omega) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps, srDivNatSteps, hsubN_div]; clear * - hLN_le; omega)
  rintro rLN μ2 ⟨hμ2, hrLN⟩; subst μ2; rw [hsubN_div] at hrLN; subst hrLN
  set l3 := Function.update l2 7 (LN : ℤ)
  refine Ends.callThen (srPow2Scalar_meets hPow2S (e := LN)
      (by have := hpow_mono LN (by omega); clear * - this hwM; omega)) ?_
    (by simp [l3, Expr.Safe, Expr.val]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps, srDivNatSteps, srPow2ScalarSteps, hsubN_div]; clear * - hLN_le; omega)
  rintro rSub μ3 ⟨hμ3, hrSub⟩; subst μ3; change rSub = (srSubN n : ℤ) at hrSub; subst hrSub
  set l4 := Function.update l3 8 ((srSubN n : ℕ) : ℤ)
  -- 1. nRounds
  refine sr_setThen ((n * n * K + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN
      (sr_gv_mulN
        (sr_gv_mulN (sr_gv_var (by simp [l4, l3, l2, l1, frame]))
          (sr_gv_var (by simp [l4, l3, l2, l1, frame])) hnn_word)
        (sr_gv_var (by simp [l4, l3, l2, l1, frame])) (hleW _ (by omega)))
      (sr_gv_const (c := 1) h1) (hleW _ (by omega)))
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps, srDivNatSteps, srPow2ScalarSteps, hsubN_div]; clear * - hLN_le; omega)
  set l5 := Function.update l4 9 ((n * n * K + 1 : ℕ) : ℤ)
  refine Ends.callThen (srLog4Plus1_meets hLog4 (m := n * n * K + 1) (by omega) (hleW _ (by omega))) ?_
    (by simp [l5, Expr.Safe, Expr.val]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps, srDivNatSteps,
      srPow2ScalarSteps, srLog4Plus1Steps, hsubN_div]; clear * - hLN_le; omega)
  rintro rRnd μ4 ⟨hμ4, hrRnd⟩; subst μ4; subst hrRnd
  set l6 := Function.update l5 10 ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℤ)
  refine (?_ : Ends lim P dp _ _ (1200 * L + 900) _).mono
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srLog2Steps, srDivNatSteps,
      srPow2ScalarSteps, srLog4Plus1Steps, hsubN_div]; clear * - hLN_le; omega) (fun _ h => h)
  -- 2a..2e: Stage-1 primary power-of-two dimensions via srPlanExpPow2_ends
  refine sr_next _ (srPlanExpPow2_ends hDiv hPow2S hdp (by simp [l6, l5, l4, l3]) (by omega)
      (hmul_word hqB) (hnum_w hqB) (by have := hpow_mono _ heB; rw [← hB_div] at this; clear * - this hwM; omega))
    (by rw [hB_div]; clear * - heB; omega)
    fun ⟨la, μa⟩ ⟨hμa, h13a, hloca⟩ => ?_
  dsimp only at hμa h13a hloca; subst μa
  refine sr_next _ (srPlanExpPow2_ends hDiv hPow2S hdp (by rw [hloca 7 (by omega) (by omega) (by omega)]; simp [l6, l5, l4, l3])
      (by omega) (hmul_word hqL) (hnum_w hqL) (by have := hpow_mono _ heL; rw [← hL_div] at this; clear * - this hwM; omega))
    (by rw [hB_div, hL_div]; clear * - heB heL; omega)
    fun ⟨lb, μb⟩ ⟨hμb, h14b, hlocb⟩ => ?_
  dsimp only at hμb h14b hlocb; subst μb
  refine sr_next _ (srPlanExpPow2_ends hDiv hPow2S hdp
      (by rw [hlocb 7 (by omega) (by omega) (by omega), hloca 7 (by omega) (by omega) (by omega)]; simp [l6, l5, l4, l3])
      (by omega) (hmul_word hqNu) (hnum_w hqNu) (by have := hpow_mono _ heNu; rw [← hNu_div] at this; clear * - this hwM; omega))
    (by rw [hB_div, hL_div, hNu_div]; clear * - heB heL heNu; omega)
    fun ⟨lc, μc⟩ ⟨hμc, h15c, hlocc⟩ => ?_
  dsimp only at hμc h15c hlocc; subst μc
  refine sr_next _ (srPlanExpPow2_ends hDiv hPow2S hdp
      (by rw [hlocc 7 (by omega) (by omega) (by omega), hlocb 7 (by omega) (by omega) (by omega),
          hloca 7 (by omega) (by omega) (by omega)]; simp [l6, l5, l4, l3])
      (by omega) (hmul_word hqJ) (hnum_w hqJ) (by have := hpow_mono _ heJ; rw [← hJ_div] at this; clear * - this hwM; omega))
    (by rw [hB_div, hL_div, hNu_div, hJ_div]; clear * - heB heL heNu heJ; omega)
    fun ⟨ld, μd⟩ ⟨hμd, h16d, hlocd⟩ => ?_
  dsimp only at hμd h16d hlocd; subst μd
  refine sr_next _ (srPlanExpPow2_ends hDiv hPow2S hdp
      (by rw [hlocd 7 (by omega) (by omega) (by omega), hlocc 7 (by omega) (by omega) (by omega),
          hlocb 7 (by omega) (by omega) (by omega), hloca 7 (by omega) (by omega) (by omega)]; simp [l6, l5, l4, l3])
      (by omega) (hmul_word hqP) (hnum_w hqP) (by have := hpow_mono _ heP; rw [← hP_div] at this; clear * - this hwM; omega))
    (by rw [hB_div, hL_div, hNu_div, hJ_div, hP_div]; clear * - heB heL heNu heJ heP; omega)
    fun ⟨le_, μe⟩ ⟨hμe, h17e, hloce⟩ => ?_
  dsimp only at hμe h17e hloce; subst μe
  refine (?_ : Ends lim P dp _ _ (200 * L + 300) _).mono
    (by rw [hB_div, hL_div, hNu_div, hJ_div, hP_div]; clear * - heB heL heNu heJ heP; omega) (fun _ h => h)
  have hkeep : ∀ r, r ≤ 10 → le_ r = l6 r := fun r hr => by
    rw [hloce r (by omega) (by omega) (by omega), hlocd r (by omega) (by omega) (by omega),
      hlocc r (by omega) (by omega) (by omega), hlocb r (by omega) (by omega) (by omega),
      hloca r (by omega) (by omega) (by omega)]
  have h13e : le_ 13 = ((2 ^ srDyadicExp LN srPrimaryB : ℕ) : ℤ) := by
    rw [hloce 13 (by omega) (by omega) (by omega), hlocd 13 (by omega) (by omega) (by omega),
      hlocc 13 (by omega) (by omega) (by omega), hlocb 13 (by omega) (by omega) (by omega)]; exact h13a
  have h14e : le_ 14 = ((2 ^ srDyadicExp LN srPrimaryL : ℕ) : ℤ) := by
    rw [hloce 14 (by omega) (by omega) (by omega), hlocd 14 (by omega) (by omega) (by omega),
      hlocc 14 (by omega) (by omega) (by omega)]; exact h14b
  have h15e : le_ 15 = ((2 ^ srDyadicExp LN (1 - srContactCert.nu) : ℕ) : ℤ) := by
    rw [hloce 15 (by omega) (by omega) (by omega), hlocd 15 (by omega) (by omega) (by omega)]; exact h15c
  have h16e : le_ 16 = ((2 ^ srDyadicExp LN (1 + srContactCert.J) : ℕ) : ℤ) := by
    rw [hloce 16 (by omega) (by omega) (by omega)]; exact h16d
  -- 2f. primary.orderW' -> v 18
  refine sr_setThen ((LN * srQuantNum srPrimaryW : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (by rw [hkeep 7 (by omega)]; simp [l6, l5, l4, l3]))
      (sr_gv_const (hnum_w hqW)) (by have := hmul_word hqW; clear * - this; omega))
    (by simp only [Expr.cost]; clear * -; omega)
  set lw1 := Function.update le_ 11 ((LN * srQuantNum srPrimaryW : ℕ) : ℤ)
  refine Ends.callThen (srDivNat_meets hDiv (a := LN * srQuantNum srPrimaryW) (b := srQScale)
      srQScale_pos (hmul_word hqW)) ?_
    (by simp [lw1, Expr.Safe, Expr.val]; have := hmul_word hqW; clear * - this; omega) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps, hW_div]; clear * - heW; omega)
  rintro rEW μw ⟨hμw, hrEW⟩; subst μw; rw [hW_div] at hrEW; subst hrEW
  set lw2 := Function.update lw1 12 ((srDyadicExp LN srPrimaryW : ℕ) : ℤ)
  refine sr_setThen ((srDyadicExp LN srPrimaryW + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [lw2])) (sr_gv_const (c := 1) h1)
      (by have hp1 := hpow_mono _ heW; have hp2 := Nat.lt_two_pow_self (n := srDyadicExp LN srPrimaryW); exact hleW _ (by clear * - hp1 hp2; omega)))
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps, hW_div]; clear * - heW; omega)
  set lw3 := Function.update lw2 18 ((srDyadicExp LN srPrimaryW + 1 : ℕ) : ℤ)
  refine (?_ : Ends lim P dp _ _ (100 * L + 200) _).mono
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps, hW_div]; clear * - heW; omega) (fun _ h => h)
  -- 3. Primary tensor power tPrimary -> v 19
  refine sr_setThen ((LN * srQuantNum 1 : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (by simp [lw3, lw2, lw1, hkeep 7 (by omega), l6, l5, l4, l3]))
      (sr_gv_const (hnum_w hq1)) (by have := hmul_word hq1; clear * - this; omega))
    (by light_time)
  set lt1 := Function.update lw3 11 ((LN * srQuantNum 1 : ℕ) : ℤ)
  refine sr_setThen ((srQScale * M : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_const (by have : srQScale ≤ W1 := hW1 ▸ Nat.le_mul_of_pos_right srQScale (by omega); exact hleW _ (by omega)))
      (sr_gv_var (by simp [lt1, lw3, lw2, lw1, hkeep 3 (by omega), l6, l5, l4, l3, l2, l1, frame]))
      (hleW _ (by rw [← hW1]; omega)))
    (by light_time)
  set lt2 := Function.update lt1 12 ((srQScale * M : ℕ) : ℤ)
  have hdivT_word : ((LN * srQuantNum 1 + srQScale * M + 1 : ℕ) : ℤ) ≤ lim.word := by
    have h1' : LN * srQuantNum 1 ≤ W2 := by
      have := Nat.mul_le_mul (le_trans hLN_le (Nat.le_succ L)) hq1; rw [hW2]; linarith
    exact hleW _ (by rw [← hW1]; omega)
  refine Ends.callThen (srDivNat_meets hDiv (a := LN * srQuantNum 1) (b := srQScale * M)
      (Nat.mul_pos srQScale_pos (by omega)) hdivT_word) ?_
    (by simp [lt2, lt1, Expr.Safe, Expr.val]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps]; clear * - ht_le; omega)
  rintro rT μt ⟨hμt, hrT⟩; subst μt; subst hrT
  obtain ⟨Qt, hQt⟩ : ∃ Qt : ℕ, Qt = (LN * srQuantNum 1) / (srQScale * M) := ⟨_, rfl⟩
  rw [← hQt] at ht_le ⊢
  set lt3 := Function.update lt2 19 (Qt : ℤ)
  have ht_eq : Qt + 1 = srTensorPower LN M 1 := by
    rw [hQt]; unfold srTensorPower; rw [Nat.max_eq_left hM]
  refine sr_setThen ((srTensorPower LN M 1 : ℕ) : ℤ) ?_
    (by
      have h := sr_gv_addN (lim := lim) (σ := ⟨lt3, μ⟩)
        (sr_gv_var (i := 19) (w := (Qt : ℤ)) (by simp [lt3]))
        (sr_gv_const (c := 1) h1)
        (by have hp1 := hpow_mono _ ht_le; have hp2 := Nat.lt_two_pow_self (n := Qt); exact hleW _ (by clear * - hp1 hp2; omega))
      rwa [ht_eq] at h)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps]; rw [← hQt]; clear * - ht_le; omega)
  set lf := Function.update lt3 19 ((srTensorPower LN M 1 : ℕ) : ℤ)
  refine (?_ : Ends lim P dp _ _ 100 _).mono
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, srDivNatSteps]; rw [← hQt]; clear * - ht_le; omega) (fun _ h => h)
  -- 4. Store PARAM_OUT[0..11]
  have hv4 : lf 4 = (PARAM_OUT : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, hkeep 4 (by omega), l6, l5, l4, l3, l2, l1, frame]
  have hv5 : lf 5 = (L : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, hkeep 5 (by omega), l6, l5, l4, l3, l2, l1]
  have hv7 : lf 7 = (LN : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, hkeep 7 (by omega), l6, l5, l4, l3]
  have hv8 : lf 8 = ((srSubN n : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, hkeep 8 (by omega), l6, l5, l4]
  have hv10 : lf 10 = ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, hkeep 10 (by omega), l6]
  have hv13 : lf 13 = ((2 ^ srDyadicExp LN srPrimaryB : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, h13e]
  have hv14 : lf 14 = ((2 ^ srDyadicExp LN srPrimaryL : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, h14e]
  have hv15 : lf 15 = ((2 ^ srDyadicExp LN (1 - srContactCert.nu) : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, h15e]
  have hv16 : lf 16 = ((2 ^ srDyadicExp LN (1 + srContactCert.J) : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, h16e]
  have hv17 : lf 17 = ((2 ^ srDyadicExp LN srContactCert.p : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3, lw2, lw1, h17e, hP_div]
  have hv18 : lf 18 = ((srDyadicExp LN srPrimaryW + 1 : ℕ) : ℤ) := by simp [lf, lt3, lt2, lt1, lw3]
  have hv19 : lf 19 = ((srTensorPower LN M 1 : ℕ) : ℤ) := by simp [lf]
  refine sr_storeThen PARAM_OUT (L : ℤ) ?_ ⟨sr_gv_var hv4, sr_gv_var hv5, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 1) (LN : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv7, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 2) ((srSubN n : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv8, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 3) ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv10, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 4) ((2 ^ srDyadicExp LN srPrimaryB : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv13, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 5) ((2 ^ srDyadicExp LN srPrimaryL : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv14, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 6) ((srSubN n : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv8, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 7) ((2 ^ srDyadicExp LN (1 - srContactCert.nu) : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv15, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 8) ((2 ^ srDyadicExp LN (1 + srContactCert.J) : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv16, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 9) ((2 ^ srDyadicExp LN srContactCert.p : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv17, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 10) ((srDyadicExp LN srPrimaryW + 1 : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv18, by omega⟩ (by light_time)
  refine sr_storeThen (PARAM_OUT + 11) ((srTensorPower LN M 1 : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var hv4) (sr_gv_const (by clear * - hsp hsw; omega)) (by clear * - hsp hsw; omega), sr_gv_var hv19, by omega⟩ (by light_time)
  refine sr_set ((srSubN n : ℕ) : ℤ) ?_ (sr_gv_var hv8) (by light_time)
  dsimp only [srComputeParams, srPrimaryDims, srExpSize]
  rw [hsubN_log]
  refine ⟨by simp,
    by simp [Function.update_apply, L],
    by simp [Function.update_apply, LN],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply],
    by simp [Function.update_apply, LN],
    by simp [Function.update_apply, LN],
    fun a ha => by repeat rw [Function.update_of_ne (by omega)]⟩


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root `cut = 31/10000` Slab & Rectangle Decomposition (`ModSrRootSlab`)

1. **Exact Root Slab/Rectangle Accounting (`srRootSlab_rate_identity`, `srFamStops`,
   `srFamThresh`, `srClassifyExchange`)**:
   - Concrete sub-block scale `N = srSubN n ≈ n^{1 - cut}` (`cut = 31/10000`, `c = 9969/10000`),
     `N^{ν_* - ν_0}` slabs, and `N^x = 2^e` rectangles per cut.
   - Quantized integer exchange thresholds `srFamThresh L_N : Fin 6 → ℕ` matching the 6 family
     stops of `srContactCert` (`23/500, 2/25, 13/100, 20471273/10^8, 28303221/10^8, 79/250`) and
     the direct tail (`e > thresh 5`, i.e., `x > 79/250`).
2. **Exact Solution-Partition Theorem (`srRootSlab_solution_partition`)**:
   - Partitioning foreign tuples into the 6 families (`fam < 6`) plus the direct tail (`fam = 6`,
     solved by `srDirectDict`) yields an exact disjoint union of all foreign solutions.
3. **Light-RAM Root Slab/Rectangle Decomposer (`srRootSlabDecompBody` + `srRootSlabDecomp_ends`)**:
   - Classifies every foreign tuple `t < nTuples` by its integer exchange `e` against the 6
     family thresholds `T[0..6)` into `FAM_OF[t] ∈ {0..6}`, accumulates per-family counts
     `FAM_CNT[0..7)`, and invokes `iDict` (`srDirectDictBody`) on every direct-tail sub-instance
     (`fam = 6`), emitting exact duplicate-free `srListSols` for every tail sub-instance in
     `srRootSlabDecompSteps nTuples nTail tailSteps = O(nTuples + nTail * tailSteps)` steps.
4. **Asymptotic Rate Bound (`srRootSlab_asymptotic_bound`)**:
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light








structure SrRootSlabParams (n : ℕ) where
  subN : ℕ
  logSubN : ℕ
  numCuts : ℕ
  numSlabs : ℕ
  thresh : Fin 6 → ℕ




/-! ## 2. Light-RAM Root Slab/Rectangle Decomposer (`srRootSlabDecompBody`) -/









/-! ## 3. Asymptotic Root Slab/Rectangle Bound (`srRootSlab_asymptotic_bound`) -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Light-RAM Foreign-Pair Debit Routing & Candidate Deduplication (`ModSrRuntimeRoute`)

Implements and verifies Deliverables 3 & 4:

1.

2.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Runtime Foreign-Pair Debit Routing (`srRouteDebitsBody`) -/


/-- Step budget for `srRouteDebitsBody`: `O(nAcc) ≤ O(nChildSols)`. -/
def srRouteDebitsSteps (nAcc : ℕ) : ℕ := 140 * nAcc + 50


/-! ## 2. Runtime Candidate Deduplication (`srDedupCandsBody`) -/



















end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Light-RAM Child Materializer & Descriptor Writers (`ModSrRuntimeChildSub`)

1. **Light-RAM `CHILD_DESC` & `RDESC_ARR` Writers (`srWriteChildDescBody`, `srWriteRoundDescBody`)**:
   - `srWriteChildDescBody` / `srWriteChildDesc_ends`: writes a 12-word child descriptor at
     `CHILD_DESC + 12 * k` matching `srRecoveryRoundBody`'s 12-argument `iChild` calling convention.
   - `srWriteRoundDescBody` / `srWriteRoundDesc_ends`: copies a 39-word round descriptor into
     `RDESC_ARR + srRoundDescStride * r` matching `srRecoveryRoundBody` / `srInductiveLayerBody`.
2. **Light-RAM Foreign-Pair Child `SrListCsr` Materializer (`srBuildChildCsrBody` / `srBuildChildCsr_ends`)**:
   - Composes `srDyadicBandBody` → `srTwoCapPackBody` → `srCyclicBalanceBody` → `srRowSplitBody`
     → `srReduceOrderBody` in Light-RAM from a 35-word build descriptor `BDESC`, materializing the
     order-reduced child CSR (`T_OUT, ED_OUT, L_OFF_OUT, L_VAL_OUT`) matching `inst.reduce hw`.
3. **Light-RAM Child → Canonical Transporter → Debit Routing Pipeline (`srChildFilterRouteBody` /
   `srChildFilterRoute_ends`)**:
   - Composes `iChild` → `srCanonicalTransporterBody` → `srRouteDebitsBody` to emit accepted
     foreign-pair debits `[qIdx, 1, s.j]` directly into `DEBIT_IN` at `debCur`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## Local Argument-Evaluation Helpers -/




/-! ## 1. Light-RAM `CHILD_DESC` & `RDESC_ARR` Writers -/







/-! ## 2. Light-RAM Foreign-Pair Child `SrListCsr` Materializer (`srBuildChildCsrBody`) -/

/-- Stride (in memory words) of a child-CSR materialization descriptor `BDESC`:
5 (`srDyadicBandBody`) + 6 (`srTwoCapPackBody`) + 5 (`srCyclicBalanceBody`) +
5 (`srRowSplitBody`) + 14 (`srReduceOrderBody`) = 35 words. -/
def srBuildDescStride : ℕ := 35



/-- Packaged 5-stage contract for `srBuildChildCsrBody` at build descriptor `BDESC`,
chaining `srDyadicBand_ends` → `srTwoCapPack_ends` → `srCyclicBalance_ends` →
`srRowSplit_ends` → `srReduceOrder_ends`. -/
structure SrBuildChildSpec (lim : Limits) (P : Program) (dp : ℕ)
    (iBand iPack iBal iSplit iRed BDESC : ℕ) (μ : ℕ → ℤ) where
  (tBand tPack tBal tSplit tRed : ℕ)
  desc : Fin srBuildDescStride → ℤ
  hdesc_sp : BDESC + srBuildDescStride ≤ lim.space
  hdesc_mem : ∀ j : Fin srBuildDescStride, μ (BDESC + j.val) = desc j
  (QBand QPack QBal QSplit : (ℕ → ℤ) → Prop)
  QPost : ℤ → (ℕ → ℤ) → Prop
  hBand : Meets lim P iBand (dp + 1)
    [desc ⟨0, by decide⟩, desc ⟨1, by decide⟩, desc ⟨2, by decide⟩,
     desc ⟨3, by decide⟩, desc ⟨4, by decide⟩] μ tBand
    fun _ μ1 => QBand μ1 ∧ ∀ j : Fin srBuildDescStride, μ1 (BDESC + j.val) = desc j
  hPack : ∀ μ1, QBand μ1 →
    Meets lim P iPack (dp + 1)
      [desc ⟨5, by decide⟩, desc ⟨6, by decide⟩, desc ⟨7, by decide⟩,
       desc ⟨8, by decide⟩, desc ⟨9, by decide⟩, desc ⟨10, by decide⟩] μ1 tPack
      fun _ μ2 => QPack μ2 ∧ ∀ j : Fin srBuildDescStride, μ2 (BDESC + j.val) = desc j
  hBal : ∀ μ2, QPack μ2 →
    Meets lim P iBal (dp + 1)
      [desc ⟨11, by decide⟩, desc ⟨12, by decide⟩, desc ⟨13, by decide⟩,
       desc ⟨14, by decide⟩, desc ⟨15, by decide⟩] μ2 tBal
      fun _ μ3 => QBal μ3 ∧ ∀ j : Fin srBuildDescStride, μ3 (BDESC + j.val) = desc j
  hSplit : ∀ μ3, QBal μ3 →
    Meets lim P iSplit (dp + 1)
      [desc ⟨16, by decide⟩, desc ⟨17, by decide⟩, desc ⟨18, by decide⟩,
       desc ⟨19, by decide⟩, desc ⟨20, by decide⟩] μ3 tSplit
      fun _ μ4 => QSplit μ4 ∧ ∀ j : Fin srBuildDescStride, μ4 (BDESC + j.val) = desc j
  hRed : ∀ μ4, QSplit μ4 →
    Meets lim P iRed (dp + 1)
      [desc ⟨21, by decide⟩, desc ⟨22, by decide⟩, desc ⟨23, by decide⟩, desc ⟨24, by decide⟩,
       desc ⟨25, by decide⟩, desc ⟨26, by decide⟩, desc ⟨27, by decide⟩, desc ⟨28, by decide⟩,
       desc ⟨29, by decide⟩, desc ⟨30, by decide⟩, desc ⟨31, by decide⟩, desc ⟨32, by decide⟩,
       desc ⟨33, by decide⟩, desc ⟨34, by decide⟩] μ4 tRed QPost


/-! ## 3. Light-RAM Child → Canonical Transporter → Debit Router Pipeline -/

/-- Stride (in memory words) of a child-filter-route pipeline descriptor `PDESC`:
12 (`iChild` args) + 14 (`srCanonicalTransporterBody` args `1..14`) +
8 (`srRouteDebitsBody` args `1, 2, 4..9`) = 34 words. -/
def srChildPipeDescStride : ℕ := 34



/-- Packaged contract for `srChildFilterRouteBody` chaining `iChild` → `srCanonicalTransporterBody`
→ `srRouteDebitsBody`. -/
structure SrChildPipeSpec (lim : Limits) (P : Program) (dp : ℕ)
    (iChild iCanon iRoute PDESC debCur : ℕ) (μ : ℕ → ℤ) where
  (tChild nChildSols nAcc : ℕ)
  desc : Fin srChildPipeDescStride → ℤ
  hdesc_sp : PDESC + srChildPipeDescStride ≤ lim.space
  hdesc_mem : ∀ j : Fin srChildPipeDescStride, μ (PDESC + j.val) = desc j
  (QChild QCanon : (ℕ → ℤ) → Prop)
  QPost : ℤ → (ℕ → ℤ) → Prop
  hChild : Meets lim P iChild (dp + 1)
    [desc ⟨0, by decide⟩, desc ⟨1, by decide⟩, desc ⟨2, by decide⟩, desc ⟨3, by decide⟩,
     desc ⟨4, by decide⟩, desc ⟨5, by decide⟩, desc ⟨6, by decide⟩, desc ⟨7, by decide⟩,
     desc ⟨8, by decide⟩, desc ⟨9, by decide⟩, desc ⟨10, by decide⟩, desc ⟨11, by decide⟩]
    μ tChild fun res μ1 =>
      res = (nChildSols : ℤ) ∧ QChild μ1 ∧ ∀ j : Fin srChildPipeDescStride, μ1 (PDESC + j.val) = desc j
  hCanon : ∀ μ1, QChild μ1 →
    Meets lim P iCanon (dp + 1)
      [(nChildSols : ℤ), desc ⟨12, by decide⟩, desc ⟨13, by decide⟩, desc ⟨14, by decide⟩,
       desc ⟨15, by decide⟩, desc ⟨16, by decide⟩, desc ⟨17, by decide⟩, desc ⟨18, by decide⟩,
       desc ⟨19, by decide⟩, desc ⟨20, by decide⟩, desc ⟨21, by decide⟩, desc ⟨22, by decide⟩,
       desc ⟨23, by decide⟩, desc ⟨24, by decide⟩, desc ⟨25, by decide⟩]
      μ1 (srCanonicalTransporterSteps nChildSols) fun res μ2 =>
        res = (nAcc : ℤ) ∧ QCanon μ2 ∧ ∀ j : Fin srChildPipeDescStride, μ2 (PDESC + j.val) = desc j
  hRoute : ∀ μ2, QCanon μ2 →
    Meets lim P iRoute (dp + 1)
      [(nAcc : ℤ), desc ⟨26, by decide⟩, desc ⟨27, by decide⟩, (debCur : ℤ),
       desc ⟨28, by decide⟩, desc ⟨29, by decide⟩, desc ⟨30, by decide⟩,
       desc ⟨31, by decide⟩, desc ⟨32, by decide⟩, desc ⟨33, by decide⟩]
      μ2 (srRouteDebitsSteps nAcc) QPost


/-! ## 4. Concrete 5-Stage Child-CSR Materialization (`srBuildChildCsr_materialized_ends`) -/

/-- Memory/disjointness bundle for materializing a foreign-pair child CSR via the 5 verified
Light-RAM builders (`srDyadicBandBody`, `srTwoCapPackBody`, `srCyclicBalanceBody`,
`srRowSplitBody`, `srReduceOrderBody`) from a 35-word descriptor `BDESC`. -/
structure SrChildMaterializeInput {numR numI numJ w' w : ℕ} (hw : w' ≤ w)
    (inst : SrListInst numR numI numJ w) (lim : Limits) (BDESC : ℕ) (μ : ℕ → ℤ) where
  csr : SrListCsr inst μ
  (nReqs maxB DEG BAND BAND_CNT : ℕ)
  deg : ℕ → ℕ
  (rowCap reqCap ROW_REQS ROW_GRP GRP_OFF : ℕ)
  rowReqs : ℕ → ℕ
  (nItems mBal WT BUCKET_OF LOAD : ℕ)
  wt : ℕ → ℕ
  (capSplit ORIG_ROW NEW_L_OFF : ℕ)
  (MOD_TAB T_OUT ED_OUT L_OFF_OUT L_VAL_OUT SEEN : ℕ)
  desc : Fin srBuildDescStride → ℤ
  hdesc_sp : BDESC + srBuildDescStride ≤ lim.space
  hdesc_mem : ∀ j : Fin srBuildDescStride, μ (BDESC + j.val) = desc j
  hdesc_vals :
    desc ⟨0, by decide⟩ = (nReqs : ℤ) ∧ desc ⟨1, by decide⟩ = (maxB : ℤ) ∧
    desc ⟨2, by decide⟩ = (DEG : ℤ) ∧ desc ⟨3, by decide⟩ = (BAND : ℤ) ∧
    desc ⟨4, by decide⟩ = (BAND_CNT : ℤ) ∧
    desc ⟨5, by decide⟩ = (numR : ℤ) ∧ desc ⟨6, by decide⟩ = (rowCap : ℤ) ∧
    desc ⟨7, by decide⟩ = (reqCap : ℤ) ∧ desc ⟨8, by decide⟩ = (ROW_REQS : ℤ) ∧
    desc ⟨9, by decide⟩ = (ROW_GRP : ℤ) ∧ desc ⟨10, by decide⟩ = (GRP_OFF : ℤ) ∧
    desc ⟨11, by decide⟩ = (nItems : ℤ) ∧ desc ⟨12, by decide⟩ = (mBal : ℤ) ∧
    desc ⟨13, by decide⟩ = (WT : ℤ) ∧ desc ⟨14, by decide⟩ = (BUCKET_OF : ℤ) ∧
    desc ⟨15, by decide⟩ = (LOAD : ℤ) ∧
    desc ⟨16, by decide⟩ = ((numR * numJ : ℕ) : ℤ) ∧ desc ⟨17, by decide⟩ = (capSplit : ℤ) ∧
    desc ⟨18, by decide⟩ = (csr.L_OFF : ℤ) ∧ desc ⟨19, by decide⟩ = (ORIG_ROW : ℤ) ∧
    desc ⟨20, by decide⟩ = (NEW_L_OFF : ℤ) ∧
    desc ⟨21, by decide⟩ = ((numI * numJ : ℕ) : ℤ) ∧ desc ⟨22, by decide⟩ = (csr.eOff numR : ℤ) ∧
    desc ⟨23, by decide⟩ = ((numR * numJ : ℕ) : ℤ) ∧ desc ⟨24, by decide⟩ = ((2 ^ w' : ℕ) : ℤ) ∧
    desc ⟨25, by decide⟩ = (MOD_TAB : ℤ) ∧ desc ⟨26, by decide⟩ = (csr.T_TAB : ℤ) ∧
    desc ⟨27, by decide⟩ = (T_OUT : ℤ) ∧ desc ⟨28, by decide⟩ = (csr.E_D : ℤ) ∧
    desc ⟨29, by decide⟩ = (ED_OUT : ℤ) ∧ desc ⟨30, by decide⟩ = (csr.L_OFF : ℤ) ∧
    desc ⟨31, by decide⟩ = (csr.L_VAL : ℤ) ∧ desc ⟨32, by decide⟩ = (L_OFF_OUT : ℤ) ∧
    desc ⟨33, by decide⟩ = (L_VAL_OUT : ℤ) ∧ desc ⟨34, by decide⟩ = (SEEN : ℤ)
  hdeg_mem : ∀ r < nReqs, μ (DEG + r) = (deg r : ℤ)
  hdeg_lt : ∀ r < nReqs, deg r < 2 ^ maxB
  hrowCap : 0 < rowCap
  hreqCap : 0 < reqCap
  hreqs_mem : ∀ row < numR, μ (ROW_REQS + row) = (rowReqs row : ℤ)
  hmBal : 0 < mBal
  hwt_mem : ∀ idx < nItems, μ (WT + idx) = (wt idx : ℤ)
  hcapSplit : 0 < capSplit
  hmod_mem : ∀ x < 2 ^ w, μ (MOD_TAB + x) = ((x % 2 ^ w' : ℕ) : ℤ)
  hSeen_zero : ∀ r < 2 ^ w', μ (SEEN + r) = 0
  hLv_lt : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ (μ (csr.L_VAL + p)).toNat < 2 ^ w
  hsp :
    DEG + nReqs ≤ lim.space ∧ BAND + nReqs ≤ lim.space ∧ BAND_CNT + maxB + 1 ≤ lim.space ∧
    ROW_REQS + numR ≤ lim.space ∧ ROW_GRP + numR ≤ lim.space ∧ GRP_OFF + numR + 1 ≤ lim.space ∧
    WT + nItems ≤ lim.space ∧ BUCKET_OF + nItems ≤ lim.space ∧ LOAD + mBal ≤ lim.space ∧
    csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
    ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ lim.space ∧
    NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ lim.space ∧
    MOD_TAB + 2 ^ w ≤ lim.space ∧ csr.T_TAB + numI * numJ ≤ lim.space ∧
    T_OUT + numI * numJ ≤ lim.space ∧ csr.E_D + csr.eOff numR ≤ lim.space ∧
    ED_OUT + csr.eOff numR ≤ lim.space ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space ∧
    L_OFF_OUT + numR * numJ + 1 ≤ lim.space ∧ L_VAL_OUT + csr.lOff (numR * numJ) ≤ lim.space ∧
    SEEN + 2 ^ w' ≤ lim.space
  hwords :
    ((2 ^ (maxB + 1) : ℕ) : ℤ) ≤ lim.word ∧
    ((∑ row ∈ Finset.range numR, rowReqs row : ℕ) : ℤ) ≤ lim.word ∧
    ((∑ idx ∈ Finset.range nItems, wt idx : ℕ) : ℤ) ≤ lim.word ∧
    ((csr.lOff (numR * numJ) + capSplit : ℕ) : ℤ) ≤ lim.word
  hdisj :
    let w1 (a : ℕ) := (BAND ≤ a ∧ a < BAND + nReqs) ∨ (BAND_CNT ≤ a ∧ a < BAND_CNT + maxB + 1)
    let w2 (a : ℕ) := (ROW_GRP ≤ a ∧ a < ROW_GRP + numR) ∨ (GRP_OFF ≤ a ∧ a < GRP_OFF + numR + 1)
    let w3 (a : ℕ) := (BUCKET_OF ≤ a ∧ a < BUCKET_OF + nItems) ∨ (LOAD ≤ a ∧ a < LOAD + mBal)
    let w4 (a : ℕ) :=
      (ORIG_ROW ≤ a ∧ a < ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ))) ∨
      (NEW_L_OFF ≤ a ∧ a < NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1)
    let rKeep (a : ℕ) :=
      (BDESC ≤ a ∧ a < BDESC + srBuildDescStride) ∨
      (DEG ≤ a ∧ a < DEG + nReqs) ∨ (ROW_REQS ≤ a ∧ a < ROW_REQS + numR) ∨
      (WT ≤ a ∧ a < WT + nItems) ∨ (csr.T_TAB ≤ a ∧ a < csr.T_TAB + numI * numJ) ∨
      (csr.E_OFF ≤ a ∧ a < csr.E_OFF + numR + 1) ∨
      (csr.E_I ≤ a ∧ a < csr.E_I + csr.eOff numR) ∨
      (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff numR) ∨
      (csr.L_OFF ≤ a ∧ a < csr.L_OFF + numR * numJ + 1) ∨
      (csr.L_VAL ≤ a ∧ a < csr.L_VAL + csr.lOff (numR * numJ)) ∨
      (MOD_TAB ≤ a ∧ a < MOD_TAB + 2 ^ w)
    let rT (a : ℕ) := T_OUT ≤ a ∧ a < T_OUT + numI * numJ
    let rE (a : ℕ) := ED_OUT ≤ a ∧ a < ED_OUT + csr.eOff numR
    let rLo (a : ℕ) := L_OFF_OUT ≤ a ∧ a < L_OFF_OUT + numR * numJ + 1
    let rLv (a : ℕ) := L_VAL_OUT ≤ a ∧ a < L_VAL_OUT + csr.lOff (numR * numJ)
    let rS (a : ℕ) := SEEN ≤ a ∧ a < SEEN + 2 ^ w'
    (DEG + nReqs ≤ BAND ∨ BAND + nReqs ≤ DEG) ∧
    (DEG + nReqs ≤ BAND_CNT ∨ BAND_CNT + maxB + 1 ≤ DEG) ∧
    (BAND + nReqs ≤ BAND_CNT ∨ BAND_CNT + maxB + 1 ≤ BAND) ∧
    (ROW_REQS + numR ≤ ROW_GRP ∨ ROW_GRP + numR ≤ ROW_REQS) ∧
    (ROW_REQS + numR ≤ GRP_OFF ∨ GRP_OFF + numR + 1 ≤ ROW_REQS) ∧
    (ROW_GRP + numR ≤ GRP_OFF ∨ GRP_OFF + numR + 1 ≤ ROW_GRP) ∧
    (WT + nItems ≤ BUCKET_OF ∨ BUCKET_OF + nItems ≤ WT) ∧
    (WT + nItems ≤ LOAD ∨ LOAD + mBal ≤ WT) ∧
    (BUCKET_OF + nItems ≤ LOAD ∨ LOAD + mBal ≤ BUCKET_OF) ∧
    (csr.L_OFF + numR * numJ + 1 ≤ ORIG_ROW ∨ ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ csr.L_OFF) ∧
    (csr.L_OFF + numR * numJ + 1 ≤ NEW_L_OFF ∨ NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ csr.L_OFF) ∧
    (ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ NEW_L_OFF ∨
     NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ ORIG_ROW) ∧
    ∀ a,
      ¬ (rKeep a ∧ (w1 a ∨ w2 a ∨ w3 a ∨ w4 a ∨ rT a ∨ rE a ∨ rLo a ∨ rLv a ∨ rS a)) ∧
      ¬ (w1 a ∧ rS a) ∧ ¬ (w2 a ∧ rS a) ∧ ¬ (w3 a ∧ rS a) ∧ ¬ (w4 a ∧ rS a) ∧
      ¬ (rT a ∧ (rE a ∨ rLo a ∨ rLv a ∨ rS a)) ∧
      ¬ (rE a ∧ (rLo a ∨ rLv a ∨ rS a)) ∧
      ¬ (rLo a ∧ (rLv a ∨ rS a)) ∧
      ¬ (rLv a ∧ rS a)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Non-Root List-Layer Pipeline (`ModSrNonRootLayer`)

1.
   1.
   2. `iBand` (`srDyadicBandBody`): dyadic degree banding,
   3. `iPack` (`srTwoCapPackBody`): two-cap greedy row packing,
   4. `iRotPhase` (`srMultiPhaseBody`): group rotation phase selection,
   5.
   6.
   7. `iReduce` (`srReduceOrderBody`): order reduction modulo `2^w'`,
   8. `iTestPhase` (`srMultiPhaseBody`): multi-test phase selection bounding `I_w / N^{F - w}`,
   9. `iRecov`: oracle-free recovery solver (with child calls `iChild`),
   10. `iLift` (`srLiftCandidatesBody`): unique-complement full-order lifting emitting exact
       duplicate-free `srListSols inst` into `SOLS_OUT`.
2.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. 10-Stage Non-Root List-Layer Driver (`srNonRootLayerBody`) -/

/-- Stride of the non-root layer descriptor `NDESC` (67 words: offsets `0..66`). -/
def srNonRootDescStride : ℕ := 67






/-- Helper: extract a contiguous slice of `desc` as `List ℤ`. -/
def srDescSlice (desc : Fin srNonRootDescStride → ℤ) (base len : ℕ) : List ℤ :=
  (List.range len).map fun j =>
    if hj : base + j < srNonRootDescStride then desc ⟨base + j, hj⟩ else 0

/-! ## 2. Exact Pipeline Specification (`SrNonRootLayerSpec` & `srNonRootLayer_ends`) -/

structure SrNonRootLayerSpec (lim : Limits) (Prog : Program)
    (dp iDenseMM iBand iPack iRotPhase iBal iSplit iReduce iTestPhase iRecov iLift : ℕ)
    {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (NDESC : ℕ) (μ : ℕ → ℤ) where
  tHist : ℕ
  tBand : ℕ
  tPack : ℕ
  tRot : ℕ
  tBal : ℕ
  tSplit : ℕ
  tRed : ℕ
  tTest : ℕ
  tRecov : ℕ
  nCands : ℕ
  POW2 : ℕ
  CANDS : ℕ
  SOLS_OUT : ℕ
  desc : Fin srNonRootDescStride → ℤ
  cands : List (Fin numR × Fin numI × ZMod (2 ^ w) × Fin numJ)
  hdesc_sp : NDESC + srNonRootDescStride ≤ lim.space
  hdesc_mem : ∀ j : Fin srNonRootDescStride, μ (NDESC + j.val) = desc j
  QHist : (ℕ → ℤ) → Prop
  QBand : (ℕ → ℤ) → Prop
  QPack : (ℕ → ℤ) → Prop
  QRot : (ℕ → ℤ) → Prop
  QBal : (ℕ → ℤ) → Prop
  QSplit : (ℕ → ℤ) → Prop
  QRed : (ℕ → ℤ) → Prop
  QTest : (ℕ → ℤ) → Prop
  hHist : Meets lim Prog iDenseMM (dp + 1) (srDescSlice desc 0 6) μ tHist
    fun _ μ1 => QHist μ1 ∧ ∀ j : Fin srNonRootDescStride, μ1 (NDESC + j.val) = desc j
  hBand : ∀ μ1, QHist μ1 → (∀ j : Fin srNonRootDescStride, μ1 (NDESC + j.val) = desc j) →
    Meets lim Prog iBand (dp + 1) (srDescSlice desc 6 5) μ1 tBand
      fun _ μ2 => QBand μ2 ∧ ∀ j : Fin srNonRootDescStride, μ2 (NDESC + j.val) = desc j
  hPack : ∀ μ2, QBand μ2 → (∀ j : Fin srNonRootDescStride, μ2 (NDESC + j.val) = desc j) →
    Meets lim Prog iPack (dp + 1) (srDescSlice desc 11 6) μ2 tPack
      fun _ μ3 => QPack μ3 ∧ ∀ j : Fin srNonRootDescStride, μ3 (NDESC + j.val) = desc j
  hRot : ∀ μ3, QPack μ3 → (∀ j : Fin srNonRootDescStride, μ3 (NDESC + j.val) = desc j) →
    Meets lim Prog iRotPhase (dp + 1) (srDescSlice desc 17 6) μ3 tRot
      fun _ μ4 => QRot μ4 ∧ ∀ j : Fin srNonRootDescStride, μ4 (NDESC + j.val) = desc j
  hBal : ∀ μ4, QRot μ4 → (∀ j : Fin srNonRootDescStride, μ4 (NDESC + j.val) = desc j) →
    Meets lim Prog iBal (dp + 1) (srDescSlice desc 23 5) μ4 tBal
      fun _ μ5 => QBal μ5 ∧ ∀ j : Fin srNonRootDescStride, μ5 (NDESC + j.val) = desc j
  hSplit : ∀ μ5, QBal μ5 → (∀ j : Fin srNonRootDescStride, μ5 (NDESC + j.val) = desc j) →
    Meets lim Prog iSplit (dp + 1) (srDescSlice desc 28 5) μ5 tSplit
      fun _ μ6 => QSplit μ6 ∧ ∀ j : Fin srNonRootDescStride, μ6 (NDESC + j.val) = desc j
  hRed : ∀ μ6, QSplit μ6 → (∀ j : Fin srNonRootDescStride, μ6 (NDESC + j.val) = desc j) →
    Meets lim Prog iReduce (dp + 1) (srDescSlice desc 33 14) μ6 tRed
      fun _ μ7 => QRed μ7 ∧ ∀ j : Fin srNonRootDescStride, μ7 (NDESC + j.val) = desc j
  hTest : ∀ μ7, QRed μ7 → (∀ j : Fin srNonRootDescStride, μ7 (NDESC + j.val) = desc j) →
    Meets lim Prog iTestPhase (dp + 1) (srDescSlice desc 47 6) μ7 tTest
      fun _ μ8 => QTest μ8 ∧ ∀ j : Fin srNonRootDescStride, μ8 (NDESC + j.val) = desc j
  hRecov : ∀ μ8, QTest μ8 → (∀ j : Fin srNonRootDescStride, μ8 (NDESC + j.val) = desc j) →
    Meets lim Prog iRecov (dp + 1) (srDescSlice desc 53 5) μ8 tRecov
      fun res μ9 =>
        res = (nCands : ℤ) ∧
        (∀ j : Fin srNonRootDescStride, μ9 (NDESC + j.val) = desc j) ∧
        ∃ csr : SrListCsr inst μ9,
          cands.length = nCands ∧ cands.Nodup ∧
          (∀ c ∈ cands, c.2.2.1 ∈ inst.E c.1 c.2.1) ∧
          (∀ s ∈ srListSols inst, (s.v, s.i, s.d, s.j) ∈ cands) ∧
          srDescSlice desc 58 9 =
            [(numJ : ℤ), (2 ^ w : ℕ), (w + 1 : ℕ), csr.T_TAB, csr.L_OFF, csr.L_VAL,
             POW2, CANDS, SOLS_OUT] ∧
          (∀ k (hk : k < cands.length),
            μ9 (CANDS + 4 * k) = ((cands[k]'hk).1.val : ℤ) ∧
            μ9 (CANDS + 4 * k + 1) = ((cands[k]'hk).2.1.val : ℤ) ∧
            μ9 (CANDS + 4 * k + 2) = ((cands[k]'hk).2.2.1.val : ℤ) ∧
            μ9 (CANDS + 4 * k + 3) = ((cands[k]'hk).2.2.2.val : ℤ)) ∧
          csr.T_TAB + numI * numJ ≤ lim.space ∧
          csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
          csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space ∧
          POW2 + (w + 1) ≤ lim.space ∧
          CANDS + 4 * cands.length ≤ lim.space ∧
          SOLS_OUT + 5 * cands.length ≤ lim.space ∧
          (∀ a, POW2 ≤ a → a < POW2 + (w + 1) →
            (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
            (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
            (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
            (a < CANDS ∨ CANDS + 4 * cands.length ≤ a) ∧
            (a < SOLS_OUT ∨ SOLS_OUT + 5 * cands.length ≤ a)) ∧
          (∀ a, SOLS_OUT ≤ a → a < SOLS_OUT + 5 * cands.length →
            (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
            (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
            (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
            (a < CANDS ∨ CANDS + 4 * cands.length ≤ a))


/-! ## 3. Exact `listRec_work_recurrence` & `listRec_depth_step` Step-Bound Bridge -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows 6-Family / 12-Anchor / 102-List-State Recursive Schedule Dispatcher (`ModSrScheduleTree`)

1. **6-Family / 12-Anchor / 102-List-State Structure (`srFamilyMaxDepth`, `srFamilyIsSwapped`,
   `srContactCert_schedule_summary`)**:
   - Fam 0 (`srContactFam1`, `[0, 23/500]`): `small` depth-4 swapped (`masked` + `visible`),
   - Fam 1 (`srContactFam2`, `(23/500, 2/25]`): `small` terminal,
   - Fam 2 (`srContactFam3`, `(2/25, 13/100]`): `small` terminal,
   - Fam 3 (`srContactFam4`, `(13/100, 20471273/10^8]`): `middle` 5-vertex branch,
   - Fam 4 (`srContactFam5`, `(20471273/10^8, 28303221/10^8]`): `grouped` `inside` + `outside`,
   - Fam 5 (`srContactFam6`, `(28303221/10^8, 79/250]`): `individual`,
   - Tail 6 (`> 79/250`): direct tail (`srDirectDictBody`, depth 0).
2. **Concrete Depth-`4 → 3 → 2 → 1 → 0` Light-RAM Dispatcher (`srDepthDispatchBody`,
   `srDepthDispatch_ends`)**:
   Dispatches depth `0` to `srDirectDictBody` / `srDirectDictSwappedBody` and depths `1..4` to
   `srNonRootLayerBody`, proving exact duplicate-free `srListSols inst` recovery at every depth.
3. **Concrete 6-Family + Direct-Tail Light-RAM Dispatcher (`srFamilyDispatchBody`,
   `srFamilyDispatch_ends`, `srRootScheduleBody`, `srRootSchedule_ends`)**:
   Composes `srRootSlabDecompBody` (root slab/rectangle classification + direct-tail dispatch)
   with `srFamilyDispatchBody` across all non-tail tuples of all 6 families.
4. **End-to-End Rate & Asymptotic Bound (`SrParallelDeps`, `srScheduleTree_asymptotic_bound`)**:
   Combines `srContactCert_asymptotic_rates`, `srRootSlab_asymptotic_bound`, and
   `srNonRootLayer_depth_step` (depths `4 → 3 → 2 → 1 → 0`) modulo the parallel-module hypotheses
   (`SrParallelDeps`: unified `IncProdRate`, oracle-free recovery, derandomized mask layout) to
   prove total step count `≤ C * (Real.log n + 1)^K * n ^ srCeilExp` and absorption into
   `C' * n ^ (28536759 / 10^7 : ℝ)` for all `n ≥ 1`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. 6-Family / 12-Anchor / 102-List-State Schedule Metadata -/




/-! ## 2. Depth-`4 → 3 → 2 → 1 → 0` Light-RAM Dispatcher (`srDepthDispatchBody`) -/







/-! ## 3. 6-Family + Direct-Tail Light-RAM Dispatcher & Root Schedule Driver -/




/-- **Top-Level Root Schedule Driver (`srRootScheduleBody`)**:
1. Calls `iRootDecomp` (`srRootSlabDecompBody`) to classify all `nTuples` foreign tuples into
   `FAM_OF[0..nTuples)` (`0..6`) and solve all `nTail` direct-tail sub-instances via `srDirectDictBody`.
2. Loops over `t = 0 .. nTuples - 1`: whenever `FAM_OF[t] < 6`, calls `iFamDispatch`
   (`srFamilyDispatchBody`) on `(FAM_OF[t], TUP_DESC[t])` and accumulates total emitted solutions.
Args (`0..8`):
`0: nTuples, 1: THRESH, 2: TUP_EXCH, 3: FAM_OF, 4: FAM_CNT, 5: nTail, 6: TAIL_DESC, 7: TAIL_CNT, 8: TUP_DESC`. -/
def srRootScheduleBody (iRootDecomp iFamDispatch : ℕ) : Stmt :=
  .call iRootDecomp [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 9 ;;
  .set 10 (k 0) ;;
  .while (v 10 <' v 0)
    (.set 11 (M (v 3 +' v 10)) ;;
     .ite (v 11 <' k 6)
       (.set 12 (M (v 8 +' v 10)) ;;
        .call iFamDispatch [v 11, v 12] 13 ;;
        .set 9 (v 9 +' v 13))
       .skip ;;
     .set 10 (v 10 +' k 1)) ;;
  .set 0 (v 9)



/-! ## 4. End-to-End Rate & Asymptotic Bound (`SrParallelDeps` + `srScheduleTree_asymptotic_bound`) -/

/-- Modular interface bundling the three parallel-module rate obligations
(`ModSrDenseMenu` / `IncProdRate`, `ModSrOracleFreeRecov`, `ModSrMomentDerand`):
each component work (primary + setup + 6 interpolated families + direct tail) satisfies its
certified `srContactCert` rate bound with slack `ε ≤ srContactMargin / 2` and polylog overhead
`C * (Real.log n + 1)^K`. -/
structure SrParallelDeps (C ε : ℝ) (K : ℕ) where
  hC : 0 ≤ C
  hε : ε ≤ (srContactMargin : ℝ) / 2
  primaryWork : ℝ → ℝ
  familyWork : Fin 6 → ℝ → ℝ
  tailWork : ℝ → ℝ
  hPrimary : ∀ n : ℝ, 1 ≤ n →
    primaryWork n ≤ C * (Real.log n + 1) ^ K * n ^ srCeilExp
  hFamilies : ∀ f : Fin 6, ∀ n : ℝ, 1 ≤ n →
    familyWork f n ≤ C * (Real.log n + 1) ^ K * n ^ srCeilExp
  hTail : ∀ n : ℝ, 1 ≤ n →
    tailWork n ≤ C * (Real.log n + 1) ^ K * n ^ srCeilExp


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Shared-Rows Root Pipeline (`ModSrRootPipeline`)

1.
2.
3.
4. `iSolve` (`SrRootSolverSpec`): fast sub-cubic root CSR solver (root `cut = 31/10000`
   sub-blocking + primary oracle-free recovery + 6-family recursive schedule) emitting duplicate-free
   `EY`-filtered `SrSol` records into `SOLS_OUT` (at most `n^2 * K` solutions by `x.cap`) while
   preserving `[0, fr)`.
5.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Filtered Root Solution Cardinality Bound (`≤ n^2 * K`) -/

/-- Filtered root solution set: `SrSol`s of `rootInstOfListInst x w` with `EY[s.j, s.i] = 1`. -/
def srFilteredRootSols (x : ListInst) (w : ℕ) : Finset (SrSol x.n x.n x.n w) :=
  (srListSols (rootInstOfListInst x w)).filter fun s =>
    mget x.EY x.n s.j.val s.i.val = 1

lemma srDecodeTriples_mem_iff_of_filtered {x : ListInst} {w : ℕ} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) {L : List (SrSol x.n x.n x.n w)}
    (hcov : ∀ s, s ∈ L ↔ s ∈ srFilteredRootSols x w) :
    ∀ t, t ∈ srDecodeTriples x L ↔ t ∈ listSols x := by
  intro t
  have hcov_all : ∀ s, s ∈ L → s ∈ srListSols (rootInstOfListInst x w) := fun s hs =>
    (Finset.mem_filter.mp ((hcov s).mp hs)).1
  unfold srDecodeTriples
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hsL, hsEq⟩
    split_ifs at hsEq with hmask
    · injection hsEq with hEq
      subst hEq
      have hsRoot := hcov_all s hsL
      have hsr := (mem_srListSols_ofRoot _ _ _ _ _ s).mp hsRoot
      rw [listSols, Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr s.v.isLt,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr s.i.isLt, Finset.mem_range.mpr s.j.isLt⟩⟩,
        hmask.2.2, hmask.1, hmask.2.1, ?_⟩
      have hXnn := (rootCodec_mget_in hpre.lenX hpre.inX s.v.isLt s.j.isLt).1
      have hYnn := (rootCodec_mget_in hpre.lenY hpre.inY s.j.isLt s.i.isLt).1
      have hZnn := (rootCodec_mget_in hpre.lenZ hpre.inZ s.v.isLt s.i.isLt).1
      have hsum := hsr.2.2.2.2
      simp only [hmask.2.1, ↓reduceIte] at hsum
      rw [rootCodec_zmod_eq_iff_mod] at hsum
      rw [Int.toNat_of_nonneg hXnn, Int.toNat_of_nonneg hYnn, Int.toNat_of_nonneg hZnn] at hsum
      exact hq ▸ hsum
  · intro ht
    have ht' := ht
    rw [listSols, Finset.mem_filter] at ht'
    rcases ht' with ⟨hmem, hRQ, hEX, hEY, hmod⟩
    rcases Finset.mem_product.mp hmem with ⟨hv_m, hmem2⟩
    rcases Finset.mem_product.mp hmem2 with ⟨hi_m, hj_m⟩
    have hv : t.1 < x.n := Finset.mem_range.mp hv_m
    have hi : t.2.1 < x.n := Finset.mem_range.mp hi_m
    have hj : t.2.2 < x.n := Finset.mem_range.mp hj_m
    let vF : Fin x.n := ⟨t.1, hv⟩
    let iF : Fin x.n := ⟨t.2.1, hi⟩
    let jF : Fin x.n := ⟨t.2.2, hj⟩
    let dV : ZMod (2 ^ w) := ((mget x.Z x.n t.1 t.2.1).toNat : ZMod (2 ^ w))
    let lV : ZMod (2 ^ w) := -((mget x.X x.n t.1 t.2.2).toNat : ZMod (2 ^ w))
    let s : SrSol x.n x.n x.n w := ⟨vF, iF, dV, jF, lV⟩
    have hsRoot : s ∈ srListSols (rootInstOfListInst x w) := by
      have hXnn := (rootCodec_mget_in hpre.lenX hpre.inX hv hj).1
      have hYnn := (rootCodec_mget_in hpre.lenY hpre.inY hj hi).1
      have hZnn := (rootCodec_mget_in hpre.lenZ hpre.inZ hv hi).1
      have hsum : (((mget x.X x.n t.1 t.2.2).toNat : ZMod (2 ^ w)) +
          ((mget x.Y x.n t.2.2 t.2.1).toNat : ZMod (2 ^ w)) =
          ((mget x.Z x.n t.1 t.2.1).toNat : ZMod (2 ^ w))) := by
        rw [rootCodec_zmod_eq_iff_mod, Int.toNat_of_nonneg hXnn, Int.toNat_of_nonneg hYnn,
          Int.toNat_of_nonneg hZnn]
        exact hq ▸ hmod
      unfold rootInstOfListInst
      rw [mem_srListSols_ofRoot]
      refine ⟨by simp [s, vF, iF, hRQ], rfl, by simp [s, vF, jF, hEX], rfl, ?_⟩
      simpa [s, vF, iF, jF, hEY] using hsum
    have hsL : s ∈ L := (hcov s).mpr (Finset.mem_filter.mpr ⟨hsRoot, hEY⟩)
    refine ⟨s, hsL, ?_⟩
    simp [s, vF, iF, jF, hEX, hEY, hRQ]

lemma sr_card_listSols_le_n2K {x : ListInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    (listSols x).card ≤ x.n * x.n * x.K := by
  have hpart : (listSols x).card =
      ∑ p ∈ (Finset.range x.n) ×ˢ (Finset.range x.n),
        ((listSols x).filter fun t => t.1 = p.1 ∧ t.2.1 = p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        have hm := (Finset.mem_filter.mp ht).1
        rcases Finset.mem_product.mp hm with ⟨h1, hm2⟩
        rcases Finset.mem_product.mp hm2 with ⟨h2, _⟩
        exact ⟨(t.1, t.2.1), ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩, ht, rfl, rfl⟩
      · rintro ⟨_, _, ht, _, _⟩; exact ht
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  rw [hpart]
  calc ∑ p ∈ (Finset.range x.n) ×ˢ (Finset.range x.n),
        ((listSols x).filter fun t => t.1 = p.1 ∧ t.2.1 = p.2).card
      ≤ ∑ _p ∈ (Finset.range x.n) ×ˢ (Finset.range x.n), x.K := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have hi : p.1 < x.n := Finset.mem_range.mp h1
        have hj : p.2 < x.n := Finset.mem_range.mp h2
        by_cases hrq : mget x.RQ x.n p.1 p.2 = 1
        · exact hpre.cap p.1 hi p.2 hj hrq
        · have hemp : ((listSols x).filter fun t => t.1 = p.1 ∧ t.2.1 = p.2) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro t ht
            obtain ⟨htL, ht1, ht2⟩ := Finset.mem_filter.mp ht
            have hrq_t := (Finset.mem_filter.mp htL).2.1
            rw [ht1, ht2] at hrq_t
            exact hrq hrq_t
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    _ = x.n * x.n * x.K := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]

lemma sr_filteredRootSols_length_eq_card {x : ListInst} {w : ℕ} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) {L : List (SrSol x.n x.n x.n w)}
    (hnd : L.Nodup) (hcov : ∀ s, s ∈ L ↔ s ∈ srFilteredRootSols x w) :
    L.length = (listSols x).card := by
  have hdec_len : (srDecodeTriples x L).length = L.length := by
    unfold srDecodeTriples
    have hall : ∀ s ∈ L, mget x.EX x.n s.v.val s.j.val = 1 ∧
        mget x.EY x.n s.j.val s.i.val = 1 ∧ mget x.RQ x.n s.v.val s.i.val = 1 := by
      intro s hs
      obtain ⟨hsRoot, hEY⟩ := Finset.mem_filter.mp ((hcov s).mp hs)
      have hsr := (mem_srListSols_ofRoot _ _ _ _ _ s).mp hsRoot
      refine ⟨?_, hEY, ?_⟩
      · simpa using hsr.2.2.1
      · simpa using hsr.1
    clear hcov hnd hpre hq
    induction L with
    | nil => simp
    | cons s tl ih =>
      simp only [List.filterMap_cons, List.length_cons]
      have hs := hall s (by simp)
      simp only [hs, and_self, ↓reduceIte, List.length_cons]
      exact congrArg Nat.succ (ih fun a ha => hall a (by simp [ha]))
  have hndD : (srDecodeTriples x L).Nodup :=
    srDecodeTriples_nodup hnd fun s hs => (Finset.mem_filter.mp ((hcov s).mp hs)).1
  have hfin : (srDecodeTriples x L).toFinset = listSols x := by
    ext t; rw [List.mem_toFinset]
    exact srDecodeTriples_mem_iff_of_filtered hpre hq hcov t
  rw [← hdec_len, ← List.toFinset_card_of_nodup hndD, hfin]

/-! ## 2. Concrete Light-RAM Root Pipeline (`srRootPipelineBody`) -/

/-- **Root Pipeline Light-RAM Body (`srRootPipelineBody`)**:
Composes `srLog2Pow2Stmt` → `srPlanParamsBody` (`iPlan`) → `srEncodeRootCsrBody` (`iEnc`) →
fast root CSR solver (`iSolve`) → `srDecodeSolsToListTaskBody` (`iDec`) on a monotonic scratch
arena above `fr`.
Entry locals (`listTask.args x ++ [fr]`):
`0: n, 1: q, 2: K, 3: x, 4: y, 5: z, 6: ex, 7: ey, 8: rq, 9: out, 10: outLen, 11: fr`. -/
def srRootPipelineBody (M iPlan iEnc iSolve iDec : ℕ) : Stmt :=
  srLog2Pow2Stmt ;;
  .set 13 (v 0 *' v 0) ;;
  .set 14 (v 11) ;;
  .set 15 (v 14 +' k 64) ;;
  .set 16 (v 15 +' v 13) ;;
  .set 17 (v 16 +' v 0 +' k 1) ;;
  .set 18 (v 17 +' v 13) ;;
  .set 19 (v 18 +' v 13) ;;
  .set 20 (v 19 +' v 13 +' k 1) ;;
  .set 21 (v 20 +' v 13 *' v 1 +' v 1 +' v 1) ;;
  .set 22 (v 21 +' v 12) ;;
  .set 23 (v 22 +' k 5 *' v 13 *' v 2) ;;
  .set 24 (v 23 +' k 1) ;;
  .call iPlan [v 0, v 1, v 2, k M, v 14] 25 ;;
  .call iEnc [v 0, v 1, v 3, v 4, v 5, v 6, v 7, v 8, v 15, v 16, v 17, v 18, v 19, v 20] 26 ;;
  .call iSolve [v 0, v 1, v 2, v 12, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 24, v 7] 27 ;;
  .call iDec [v 0, v 6, v 7, v 8, v 22, v 27, v 9, v 23] 0

/-- Base scratch cells above `fr` used by `srRootPipelineBody` before `SCRATCH` (`v 24`). -/
def srRootPipelineBaseCells (n q K : ℕ) : ℕ :=
  5 * n * n * K + 4 * n * n + n * n * q + n + 3 * q + 80

/-- Total step budget of `srRootPipelineBody`: `O(log q + log n + n^2 + solveSteps + n^2 * K)`. -/
def srRootPipelineSteps (n q K solveSteps : ℕ) : ℕ :=
  25 * Nat.log2 q + srPlanParamsSteps n K + srEncodeRootCsrSteps n +
    solveSteps + srDecodeSolsToListTaskSteps (n * n * K) + 320

/-- Modular contract for the fast root CSR solver `iSolve` invoked inside `srRootPipelineBody`:
given the planned parameters `PARAM_OUT[0..11] = srComputeParams x.n x.q x.K M`, a valid
`SrListCsr (rootInstOfListInst x w)`, `POW2` buffer `[POW2, POW2 + w + 1)`, `SOLS_OUT` buffer
`[SOLS_OUT, SOLS_OUT + 5 * n^2 * K)`, and free scratch pointer `SCRATCH ≥ OUT_LEN_CELL + 1`,
`iSolve` emits the exact duplicate-free `EY`-filtered solution list `srFilteredRootSols x w` into
`SOLS_OUT`, returning its length and preserving all memory below `fr`. -/
def SrRootSolverSpec (lim : Limits) (P : Program) (dp iSolve : ℕ)
    (x : ListInst) (w fr PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH solveSteps : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  Meets lim P iSolve (dp + 1)
    [(x.n : ℤ), x.q, x.K, ((w + 1 : ℕ) : ℤ), PARAM_OUT, T_TAB, E_OFF, E_I, E_D,
     L_OFF, L_VAL, POW2, SOLS_OUT, SCRATCH, x.ey]
    μ solveSteps fun res μ' =>
      ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧
        (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        res = (outList.length : ℤ) ∧
        Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, μ' a = μ a)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Exact quantization boundary for the 2.8532298 target (`ModSr2Quant`)

All sizes of the new schedule are exact dyadic floors `2 ^ ⌊log₂ N · r⌋`
(`srExpSizeExact`, `srDyadicExpExact`, defined in `ModSrRuntimePlanBase`), so
`n^r / 2^(r+1) ≤ srExpSizeExact n r ≤ n^r` with **no** `η = 10⁻¹⁰` loss, and the 3-step boundary
argument of the handoff (option B) is not needed.

Contents:
1. Arithmetic of `srDyadicExpExact`: characterisation, monotonicity, super/sub-additivity,
   `⌊L·r⌋` for `r = num/den` literals, comparison with the quantized exponent.
2. Child base `N = 2^⌊c ⌊log₂ n⌋⌋` at `c = 199401/200000` (`srSubN2`, C15) and its bounds.
3. Child-order divisibility at the new `p`: `⌊log₂ N · w⌋ ≤ w_parent` whenever `w ≤ w_max` (C22).
4. Absorption lemmas: into the target under the bill margin, and into a local bound under
   `srLocalSlack` (the C16 rebasing of the quarter-margin lemma).
5. Light-RAM: `srExactPow2Stmt` computes `2 ^ ((LN · num) / den)` for literal `num, den`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Arithmetic of the exact dyadic exponent -/

/-- `k ≤ ⌊L · r⌋ ↔ k ≤ L · r` (for `r ≥ 0`). -/
theorem srDyadicExpExact_ge_iff (L k : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    k ≤ srDyadicExpExact L r ↔ (k : ℝ) ≤ (L : ℝ) * (r : ℝ) := by
  constructor
  · intro hk
    exact le_trans (by exact_mod_cast hk) (srDyadicExpExact_le_mul L hr)
  · intro hk
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
      exact_mod_cast this
    have hmul : (k : ℝ) * (r.den : ℝ) ≤ (L : ℝ) * ((r.num.toNat : ℕ) : ℝ) := by
      rw [Rat.cast_def, ← hnum, mul_div_assoc'] at hk
      exact (le_div_iff₀ hden_pos).mp hk
    have hnat : k * r.den ≤ L * r.num.toNat := by exact_mod_cast hmul
    unfold srDyadicExpExact
    exact (Nat.le_div_iff_mul_le r.den_pos).mpr hnat

/-- `⌊L · r⌋ < k + 1` whenever `L · r < k + 1`. -/
theorem srDyadicExpExact_lt_of_lt (L k : ℕ) {r : ℚ} (hr : 0 ≤ r)
    (h : (L : ℝ) * (r : ℝ) < (k : ℝ) + 1) : srDyadicExpExact L r ≤ k := by
  have h1 := srDyadicExpExact_le_mul L hr
  have : ((srDyadicExpExact L r : ℕ) : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt h1 h
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-- Strict floor bound `L · r < ⌊L · r⌋ + 1`. -/
theorem srDyadicExpExact_lt_succ (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (L : ℝ) * (r : ℝ) < ((srDyadicExpExact L r : ℕ) : ℝ) + 1 := by
  by_contra h
  rw [not_lt] at h
  have := (srDyadicExpExact_ge_iff L (srDyadicExpExact L r + 1) hr).mpr (by push_cast; exact h)
  omega

theorem srDyadicExpExact_mono (L : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    srDyadicExpExact L a ≤ srDyadicExpExact L b := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [srDyadicExpExact_ge_iff L _ hb]
  refine le_trans (srDyadicExpExact_le_mul L ha) ?_
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg L)

theorem srDyadicExpExact_add_le (L : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    srDyadicExpExact L a + srDyadicExpExact L b ≤ srDyadicExpExact L (a + b) := by
  rw [srDyadicExpExact_ge_iff L _ (add_nonneg ha hb)]
  have h1 := srDyadicExpExact_le_mul L ha
  have h2 := srDyadicExpExact_le_mul L hb
  push_cast; nlinarith

theorem srDyadicExpExact_add_le_succ (L : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    srDyadicExpExact L (a + b) ≤ srDyadicExpExact L a + srDyadicExpExact L b + 1 := by
  apply srDyadicExpExact_lt_of_lt L _ (add_nonneg ha hb)
  have h1 := srDyadicExpExact_lt_succ L ha
  have h2 := srDyadicExpExact_lt_succ L hb
  have h3 : (L : ℝ) * ((a + b : ℚ) : ℝ) = (L : ℝ) * (a : ℝ) + (L : ℝ) * (b : ℝ) := by
    push_cast; ring
  rw [h3]; push_cast; linarith

theorem srDyadicExpExact_zero (L : ℕ) : srDyadicExpExact L 0 = 0 := by
  simp [srDyadicExpExact]

theorem srDyadicExpExact_one (L : ℕ) : srDyadicExpExact L 1 = L := by
  simp [srDyadicExpExact]

theorem srDyadicExpExact_of_nonpos (L : ℕ) {r : ℚ} (hr : r ≤ 0) : srDyadicExpExact L r = 0 := by
  unfold srDyadicExpExact
  have : r.num.toNat = 0 := Int.toNat_eq_zero.mpr (Rat.num_nonpos.mpr hr)
  simp [this]

/-- For a literal `num/den` in lowest terms, `⌊L · num/den⌋ = L · num / den` (computable form). -/
theorem srDyadicExpExact_of_num_den (L : ℕ) {r : ℚ} {num den : ℕ}
    (hnum : r.num = num) (hden : r.den = den) :
    srDyadicExpExact L r = L * num / den := by
  unfold srDyadicExpExact; rw [hnum, hden]; rfl

/-- Product of exact sizes is at most the exact size of the sum of exponents. -/
theorem srExpSizeExact_mul_le (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    srExpSizeExact n a * srExpSizeExact n b ≤ srExpSizeExact n (a + b) := by
  unfold srExpSizeExact
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (srDyadicExpExact_add_le _ ha hb)

theorem srExpSizeExact_le_two_mul (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    srExpSizeExact n (a + b) ≤ 2 * (srExpSizeExact n a * srExpSizeExact n b) := by
  unfold srExpSizeExact
  rw [← pow_add, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by have := srDyadicExpExact_add_le_succ (Nat.log2 n) ha hb; omega)

theorem srExpSizeExact_mono (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    srExpSizeExact n a ≤ srExpSizeExact n b :=
  Nat.pow_le_pow_right (by norm_num) (srDyadicExpExact_mono _ ha hab)



/-! ## 2. Child base `N = 2^⌊c ⌊log₂ n⌋⌋` at `c = 199401/200000` (C15) -/












/-! ## 3. Child-order divisibility at the new `p` (C22) -/


/-! ## 4. Absorption lemmas -/




/-! ## 5. Light-RAM: exact `2 ^ ((LN · num) / den)` -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, class tests: monotonicity in the space (`ModSr2LayAffineKindRamQNXs`)

Prefix `sr2lakqnx`. A run within limits of a smaller space is a run within limits of a larger space
with the same word and depth. So a `Meets` proved for a small `space` holds for every larger one.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakqnx_safe_mono {lim lim' : Limits} (hw : lim'.word = lim.word)
    (hs : lim'.space ≤ lim.space) {σ : State} :
    ∀ e : Expr, e.Safe lim' σ → e.Safe lim σ
  | .const n, h => by simpa [Expr.Safe, hw] using h
  | .var _, _ => trivial
  | .op o a b, ⟨h1, h2, h3⟩ =>
    ⟨sr2lakqnx_safe_mono hw hs a h1, sr2lakqnx_safe_mono hw hs b h2, by simpa [hw] using h3⟩
  | .load a, ⟨h1, h2⟩ =>
    ⟨sr2lakqnx_safe_mono hw hs a h1, h2.1, lt_of_lt_of_le h2.2 (by exact_mod_cast hs)⟩

theorem sr2lakqnx_cond_mono {lim lim' : Limits} (hw : lim'.word = lim.word)
    (hs : lim'.space ≤ lim.space) {σ : State} (c : Cond) (h : c.Safe lim' σ) : c.Safe lim σ := by
  cases c <;> exact ⟨sr2lakqnx_safe_mono hw hs _ h.1, sr2lakqnx_safe_mono hw hs _ h.2⟩

theorem sr2lakqnx_exec_mono {lim lim' : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' : State}
    {c : ℕ} (h : Exec lim' P d s σ σ' c) (hw : lim'.word = lim.word)
    (hdp : lim'.depth = lim.depth) (hs : lim'.space ≤ lim.space) : Exec lim P d s σ σ' c := by
  induction h with
  | skip => exact .skip
  | set h => exact .set (sr2lakqnx_safe_mono hw hs _ h)
  | store h₁ h₂ h₃ =>
    exact .store (sr2lakqnx_safe_mono hw hs _ h₁) (sr2lakqnx_safe_mono hw hs _ h₂)
      ⟨h₃.1, lt_of_lt_of_le h₃.2 (by exact_mod_cast hs)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue (sr2lakqnx_cond_mono hw hs _ h₁) h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse (sr2lakqnx_cond_mono hw hs _ h₁) h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse (sr2lakqnx_cond_mono hw hs _ h₁) h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue (sr2lakqnx_cond_mono hw hs _ h₁) h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih =>
    exact .call (fun e he => sr2lakqnx_safe_mono hw hs _ (h₁ e he)) h₂ (by rw [← hdp]; exact h₃) ih

/-- **A `Meets` for a smaller space holds for every larger space.** -/
theorem sr2lakqnx_meets_mono {lim lim' : Limits} {P : Program} {p d : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim' P p d vals μ T R)
    (hw : lim'.word = lim.word) (hdp : lim'.depth = lim.depth) (hs : lim'.space ≤ lim.space) :
    Meets lim P p d vals μ T R := by
  obtain ⟨body, hp, σ', c, he, hc, hq⟩ := h
  exact ⟨body, hp, σ', c, sr2lakqnx_exec_mono he hw hdp hs, hc, hq⟩

end APSPResearch.Modular.SharedRows

end
end

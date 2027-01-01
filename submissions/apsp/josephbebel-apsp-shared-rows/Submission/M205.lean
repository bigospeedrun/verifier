module

public import Submission.M202
public meta import Submission.M3
public import Submission.M57
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 §4–§5 (first half): the cubic angular estimate (5) and the plane (6) (ModSr2CapSound4)

* `sr2Ang_arcsin_ge`: `x + x³/6 ≤ arcsin x` on `[0, 1]`.
* `sr2Ang_bounds` (**(5)**, with `I_+ = I`, i.e. no `sum_clip`): for a contact with lengths
  `l₀, l₁, l₂`, offset `z`, `S` the original `s₁`, `m_* ≤ l₀, l₂`, `S < 2 m_*`,
  `I = √(1 − S²/(4m_*²))`, `u = |y|/l₁`, `y = l₀ − l₂` and any `0 ≤ F₀ ≤ (z/S)²`:
  `sign φ = sign y`, `z·(2I/π)(1 + F₀/6)(u + (I²/6)u³) ≤ |φ|` and `|φ| ≤ z u / I`.
* `sr2Pl_case` (§5, the two threshold cases): with `F(u) = U u` (`u ≤ 0`), `u + α u³` (`u ≥ 0`)
  and `0 < c ≤ z b`, either `Y ≥ c (F(−y/q) − d₀)` (plus case, `ζ ≥ −z b d₀`) or
  `Y ≥ c (F(y/q) + d₀)` (minus case).
* `sr2Pl_plane` (**(6)**): from `Y ≥ 0`, `Y ≥ c (F(u) − d)` and a tangent point `h ≥ 0` with
  `A ≤ 1 + 3αh²`, `B ≥ 2αh³`, `D ≥ (d+B)/A`, `D ≥ d/U`, `0 < C ≤ cA` we get `Y ≥ C (u − D)`.
-/

namespace APSPResearch
namespace Modular

open Classical MeasureTheory Set Filter Topology

section Sr2Angular

/-- `θ − sin θ − sin³ θ / 6` is monotone on `[0, π/2]`. -/
private theorem sr2Ang_aux_mono :
    MonotoneOn (fun θ : ℝ => θ - Real.sin θ - Real.sin θ ^ 3 / 6) (Set.Icc 0 (Real.pi / 2)) := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => θ - Real.sin θ - Real.sin θ ^ 3 / 6)
      (1 - Real.cos θ - (3 * Real.sin θ ^ 2 * Real.cos θ) / 6) θ := by
    intro θ
    have h1 : HasDerivAt (fun x => Real.sin x ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have := (Real.hasDerivAt_sin θ).fun_pow 3
      simpa using this
    have := ((hasDerivAt_id' θ).sub (Real.hasDerivAt_sin θ)).sub (h1.div_const 6)
    exact this
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (Continuous.continuousOn (by fun_prop))
  · intro θ _; exact (hd θ).differentiableAt.differentiableWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by rw [Real.sin_sq]
    rw [hs]
    nlinarith [mul_nonneg (sq_nonneg (1 - Real.cos θ)) (by linarith : (0 : ℝ) ≤ Real.cos θ + 2)]

/-- `x + x³/6 ≤ arcsin x` for `0 ≤ x ≤ 1`. -/
theorem sr2Ang_arcsin_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + x ^ 3 / 6 ≤ Real.arcsin x := by
  have hθ0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
  have hθ1 : Real.arcsin x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  have h := sr2Ang_aux_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ0, hθ1⟩ hθ0
  simp only [Real.sin_zero] at h
  rw [Real.sin_arcsin (by linarith) hx1] at h
  linarith

/-- `1/√(1−w) ≥ 1 + w/2` in the multiplied form used below. -/
private theorem sr2Ang_J_le (l1 J w : ℝ) (hl1 : 0 < l1) (hJ : 0 ≤ J) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hJ2 : J ^ 2 = l1 ^ 2 * (1 - w)) : J * (1 + w / 2) ≤ l1 := by
  have h1 : (J * (1 + w / 2)) ^ 2 ≤ l1 ^ 2 := by
    rw [mul_pow, hJ2]
    have : (1 - w) * (1 + w / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg w, mul_nonneg hw0 (sq_nonneg w)]
    nlinarith [sq_nonneg l1]
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h hl1.le two_ne_zero
  linarith

/-- Algebra for the cubic term: with `g = a(1+w)`, `2a(1+a²/6)(1+w) ≤ 2(g + g³/6)`. -/
private theorem sr2Ang_cubic_alg (a w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    2 * (a * (1 + a ^ 2 / 6)) * (1 + w) ≤ 2 * (a * (1 + w) + (a * (1 + w)) ^ 3 / 6) := by
  have h1 : (1 + w) ≤ (1 + w) ^ 3 := by nlinarith [mul_nonneg hw (sq_nonneg w), sq_nonneg w]
  have h2 : a ^ 3 * (1 + w) ≤ a ^ 3 * (1 + w) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [h2]

set_option maxHeartbeats 800000 in
/-- Pointwise cubic lower bound on the angle difference at a height `t ∈ (0,1)`, for any
`0 < I` below the half-angle root (generic in how that root is bounded). -/
private theorem sr2Ang_pointwiseG
    (l0 l1 l2 z S F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI : 0 < I) (hu_def : u = |l0 - l2| / l1)
    (hrad_ge : I ≤ Real.sqrt (1 - (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) ^ 2) /
      (4 * Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)))) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  set lb := 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) with hlb_def
  set y := l0 - l2
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hl0 : 0 < l0 := by linarith
  have hl2 : 0 < l2 := by linarith
  set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
  have hzS2 : t ^ 2 * z ^ 2 < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l0) ^ 2 := pow_le_pow_left₀ hS.le hl0h 2
    nlinarith
  have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l2) ^ 2 := pow_le_pow_left₀ hS.le hl2h 2
    nlinarith
  have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
    have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
    linarith
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  have hJ : 0 < Jt := Real.sqrt_pos.mpr hJ2
  have hsign := sr_angle_sign At Bt Jt hA hB hJ ht1 ht2'
  have hA_le_l0 : At ≤ l0 := Real.sqrt_le_iff.mpr ⟨hl0.le, by nlinarith⟩
  have hB_le_l2 : Bt ≤ l2 := Real.sqrt_le_iff.mpr ⟨hl2.le, by nlinarith⟩
  have hAB_id : (At - Bt) * (At + Bt) = y * (l0 + l2) := by
    have : At ^ 2 - Bt ^ 2 = l0 ^ 2 - l2 ^ 2 := by
      rw [Real.sq_sqrt hA2.le, Real.sq_sqrt hB2.le]; ring
    nlinarith
  have hAB_ge : |y| ≤ |At - Bt| := by
    have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
      have := congrArg abs hAB_id
      rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
    nlinarith [abs_nonneg (At - Bt)]
  have hhalf := sr_half_angle_sin At Bt Jt hA hB hJ ht1 ht2'
  -- `Jt (1 + F0 t²/2) ≤ l1`
  set w := t ^ 2 * z ^ 2 / l1 ^ 2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hl1]
  have hJw : Jt ^ 2 = l1 ^ 2 * (1 - w) := by
    rw [Real.sq_sqrt hJ2.le]; simp only [w]; field_simp
  have hJle := sr2Ang_J_le l1 Jt w hl1 hJ.le hw0 hw1 hJw
  have hFw : F0 * t ^ 2 ≤ w := by
    simp only [w]; rw [le_div_iff₀ (by positivity)]
    have h1 : F0 * l1 ^ 2 ≤ F0 * S ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl1.le hl1S 2) hF0
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hF0z) ht2_nn
    linarith only [h2]
  have hJle' : Jt * (1 + F0 * t ^ 2 / 2) ≤ l1 := by
    have : Jt * (1 + F0 * t ^ 2 / 2) ≤ Jt * (1 + w / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFw]) hJ.le
    linarith only [this, hJle]
  -- the sine lower bound `g ≤ sin(|f|/2)`
  set g := I * u * (1 + F0 * t ^ 2 / 2)
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hg0 : 0 ≤ g := by positivity
  set sv := Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2)
  have hsv_ge : g ≤ sv := by
    have h1 : u * (1 + F0 * t ^ 2 / 2) ≤ |At - Bt| / Jt := by
      rw [le_div_iff₀ hJ]
      have h3 := mul_le_mul_of_nonneg_left hJle' hu0
      have hu : u * l1 = |y| := by rw [hu_def]; field_simp
      calc u * (1 + F0 * t ^ 2 / 2) * Jt = u * (Jt * (1 + F0 * t ^ 2 / 2)) := by ring
        _ ≤ u * l1 := h3
        _ = |y| := hu
        _ ≤ |At - Bt| := hAB_ge
    have h2 : g ≤ (|At - Bt| / Jt) * I := by
      show I * u * (1 + F0 * t ^ 2 / 2) ≤ _
      calc I * u * (1 + F0 * t ^ 2 / 2) = (u * (1 + F0 * t ^ 2 / 2)) * I := by ring
        _ ≤ (|At - Bt| / Jt) * I := mul_le_mul_of_nonneg_right h1 hI.le
    calc g ≤ (|At - Bt| / Jt) * I := h2
      _ ≤ (|At - Bt| / Jt) * Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) :=
          mul_le_mul_of_nonneg_left hrad_ge (by positivity)
      _ = sv := hhalf.symm
  have hsv1 : sv ≤ 1 := Real.sin_le_one _
  have hf_le_pi : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤ Real.pi / 2 := by
    have h0 := srAngle_mem_Icc At Bt Jt
    have h2 := srAngle_mem_Icc Bt At Jt
    have : |srAngle At Bt Jt - srAngle Bt At Jt| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
    linarith only [this]
  have hasin : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 = Real.arcsin sv :=
    (Real.arcsin_sin (by linarith [abs_nonneg (srAngle At Bt Jt - srAngle Bt At Jt), Real.pi_pos])
      hf_le_pi).symm
  have hcub : g + g ^ 3 / 6 ≤ |srAngle At Bt Jt - srAngle Bt At Jt| / 2 := by
    rw [hasin]
    exact (sr2Ang_arcsin_ge hg0 (hsv_ge.trans hsv1)).trans
      (Real.arcsin_le_arcsin hsv_ge)
  have hlb_abs : lb ≤ |srAngle At Bt Jt - srAngle Bt At Jt| := by
    have h := sr2Ang_cubic_alg (I * u) (F0 * t ^ 2 / 2) (by positivity) (by positivity)
    have e1 : lb = 2 * (I * u * (1 + (I * u) ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) := by
      rw [hlb_def]; ring
    have e2 : g = I * u * (1 + F0 * t ^ 2 / 2) := rfl
    rw [e1]; rw [e2] at hcub; linarith
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hBA : Bt ≤ At := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.2 hBA
    rw [← abs_of_nonneg (by linarith : 0 ≤ srAngle At Bt Jt - srAngle Bt At Jt)]; exact hlb_abs
  · have hAB : At ≤ Bt := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.1 hAB
    rw [← abs_of_nonpos (by linarith : srAngle At Bt Jt - srAngle Bt At Jt ≤ 0)]; exact hlb_abs

set_option maxHeartbeats 800000 in
/-- Pointwise cubic lower bound on the angle difference at a height `t ∈ (0,1)` (`I` from `m_*`). -/
private theorem sr2Ang_pointwise
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hl0 : 0 < l0 := lt_of_lt_of_le hm hm0
  have hl2 : 0 < l2 := lt_of_lt_of_le hm hm2
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
  have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm0, hSm, hzl1, hl1S, hzt]
  have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm2, hSm, hzl1, hl1S, hzt]
  have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
    have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
    linarith
  refine sr2Ang_pointwiseG l0 l1 l2 z S F0 hz hzl1 hl1S (by linarith) (by linarith) hF0 hF0z t ht
    ht1 ht2' I u hI hu_def ?_
  set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  show I ≤ Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt))
  rw [hI_def]
  have h4AB : 4 * m_ ^ 2 - t ^ 2 * z ^ 2 ≤ 4 * At * Bt := by
    have h1 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
    have h2 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
    have h3 : 0 < m_ ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hSm, hzl1, hl1S, ht2]
    have h4 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ At := Real.sqrt_le_sqrt h1
    have h5 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ Bt := Real.sqrt_le_sqrt h2
    have h6 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ At * Bt := by
      calc m_ ^ 2 - t ^ 2 * z ^ 2 / 4
          = Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) :=
            (Real.mul_self_sqrt h3.le).symm
        _ ≤ At * Bt := mul_le_mul h4 h5 (Real.sqrt_nonneg _) hA.le
    linarith
  have hJt2 : Jt ^ 2 ≤ S ^ 2 - t ^ 2 * z ^ 2 := by rw [Real.sq_sqrt hJ2.le]; nlinarith
  have hquot : Jt ^ 2 / (4 * At * Bt) ≤ S ^ 2 / (4 * m_ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hgap : 0 ≤ (4 * m_ ^ 2 - S ^ 2) * (t ^ 2 * z ^ 2) :=
      mul_nonneg (by nlinarith [hSm, hS, hm]) (mul_nonneg ht2_nn (sq_nonneg z))
    have hstep : (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) ≤ S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) := by
      linarith
    have h1 : Jt ^ 2 * (4 * m_ ^ 2) ≤ (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) :=
      mul_le_mul_of_nonneg_right hJt2 (by positivity)
    have h2 : S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) ≤ S ^ 2 * (4 * At * Bt) :=
      mul_le_mul_of_nonneg_left h4AB (sq_nonneg S)
    linarith only [h1, hstep, h2]
  have hsub : 1 - S ^ 2 / (4 * m_ ^ 2) ≤ 1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
    have : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (4 * At * Bt) :=
      div_le_div_of_nonneg_right (by linarith only [sq_nonneg (At - Bt)]) (by positivity)
    linarith only [hquot, this]
  exact Real.sqrt_le_sqrt hsub

set_option maxHeartbeats 800000 in
private theorem sr2Ang_pointwiseS
    (l0 l1 l2 z S Sg F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2) (hSg : S < Sg) (hSgl : Sg ≤ l0 + l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / Sg ^ 2)) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hSg0 : 0 < Sg := by linarith
  have hl0 : 0 < l0 := by linarith
  have hl2 : 0 < l2 := by linarith
  have hI2 : 0 < 1 - S ^ 2 / Sg ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hSg hS.le two_ne_zero
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  refine sr2Ang_pointwiseG l0 l1 l2 z S F0 hz hzl1 hl1S hl0h hl2h hF0 hF0z t ht
    ht1 ht2' I u hI hu_def ?_
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  set w := t ^ 2 * z ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hzS2 : w < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hS4 : S ^ 2 ≤ 4 * l0 ^ 2 := by nlinarith
  have hS4' : S ^ 2 ≤ 4 * l2 ^ 2 := by nlinarith
  have hA2 : 0 < l0 ^ 2 - w / 4 := by nlinarith
  have hB2 : 0 < l2 ^ 2 - w / 4 := by nlinarith
  have hJ2 : 0 ≤ l1 ^ 2 - w := by
    have : t ^ 2 * l1 ^ 2 ≤ l1 ^ 2 := by nlinarith [sq_nonneg l1]
    have : w ≤ t ^ 2 * l1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzl1 2) ht2_nn
    linarith
  set At := Real.sqrt (l0 ^ 2 - w / 4) with hAt
  set Bt := Real.sqrt (l2 ^ 2 - w / 4) with hBt
  set Jt := Real.sqrt (l1 ^ 2 - w) with hJt
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  have hA' : At ^ 2 = l0 ^ 2 - w / 4 := Real.sq_sqrt hA2.le
  have hB' : Bt ^ 2 = l2 ^ 2 - w / 4 := Real.sq_sqrt hB2.le
  have hJ' : Jt ^ 2 = l1 ^ 2 - w := Real.sq_sqrt hJ2
  -- `ρ = 1 − w/S²`: `A² ≥ l₀²ρ`, `B² ≥ l₂²ρ`, hence `AB ≥ l₀l₂ρ` and `(A+B)² ≥ ρ(l₀+l₂)² ≥ ρΣ²`
  set ρ := 1 - w / S ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by positivity)]; exact hzS2.le
  have hρS : ρ * S ^ 2 = S ^ 2 - w := by rw [hρ]; field_simp
  have hAρ : l0 ^ 2 * ρ ≤ At ^ 2 := by
    rw [hA']
    have : l0 ^ 2 * ρ * S ^ 2 ≤ (l0 ^ 2 - w / 4) * S ^ 2 := by
      have e : l0 ^ 2 * ρ * S ^ 2 = l0 ^ 2 * (S ^ 2 - w) := by rw [mul_assoc, hρS]
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hBρ : l2 ^ 2 * ρ ≤ Bt ^ 2 := by
    rw [hB']
    have : l2 ^ 2 * ρ * S ^ 2 ≤ (l2 ^ 2 - w / 4) * S ^ 2 := by
      have e : l2 ^ 2 * ρ * S ^ 2 = l2 ^ 2 * (S ^ 2 - w) := by rw [mul_assoc, hρS]
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hAB : l0 * l2 * ρ ≤ At * Bt := by
    have h1 : (l0 * l2 * ρ) ^ 2 ≤ (At * Bt) ^ 2 := by
      have : (l0 * l2 * ρ) ^ 2 = (l0 ^ 2 * ρ) * (l2 ^ 2 * ρ) := by ring
      rw [this, mul_pow]
      exact mul_le_mul hAρ hBρ (by positivity) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hsum : Sg ^ 2 * ρ ≤ (At + Bt) ^ 2 := by
    have h1 : Sg ^ 2 ≤ (l0 + l2) ^ 2 := pow_le_pow_left₀ hSg0.le hSgl 2
    have h2 : Sg ^ 2 * ρ ≤ (l0 + l2) ^ 2 * ρ := mul_le_mul_of_nonneg_right h1 hρ0
    nlinarith
  -- `J² Σ² ≤ S² (A+B)²`
  have hJS : Jt ^ 2 * Sg ^ 2 ≤ S ^ 2 * (At + Bt) ^ 2 := by
    have h1 : Jt ^ 2 ≤ S ^ 2 - w := by
      rw [hJ']; have := pow_le_pow_left₀ hl1.le hl1S 2; linarith
    have h2 : Jt ^ 2 * Sg ^ 2 ≤ (S ^ 2 - w) * Sg ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : (S ^ 2 - w) * Sg ^ 2 = S ^ 2 * (Sg ^ 2 * ρ) := by rw [← hρS]; ring
    have h4 : S ^ 2 * (Sg ^ 2 * ρ) ≤ S ^ 2 * (At + Bt) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    linarith
  -- `(J² − (A−B)²)/(4AB) ≤ J²/(A+B)² ≤ S²/Σ²`
  have hJAB : Jt ^ 2 ≤ (At + Bt) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht2' 2
  have hP : 0 < (At + Bt) ^ 2 := by positivity
  have hq1 : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (At + Bt) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hP]
    have e : 4 * At * Bt = (At + Bt) ^ 2 - (At - Bt) ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (At - Bt)) (sub_nonneg.mpr hJAB)]
  have hq2 : Jt ^ 2 / (At + Bt) ^ 2 ≤ S ^ 2 / Sg ^ 2 := by
    rw [div_le_div_iff₀ hP (by positivity)]; linarith
  rw [hI_def]
  exact Real.sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 800000 in
/-- The integral step of (5): a pointwise cubic bound on `(0, 1)` gives
`z · (2I/π)(1 + F₀/6) · (u + (I²/6) u³) ≤ |φ|`. -/
private theorem sr2Ang_lowerG (l0 l1 l2 z F0 I u : ℝ) (hz : 0 < z)
    (hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
          srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
      (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
          -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))))) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| := by
  set K := 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) with hK
  set f : ℝ → ℝ := fun t =>
    srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
    srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) with hf
  have hphi : srPhi l0 l1 l2 z = (z / Real.pi) * ∫ t in (0 : ℝ)..1, f t := rfl
  have hmeas_f : Measurable f := by
    have h1 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    have h2 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    exact h1.sub h2
  have hint_f : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := measure_Ioc_lt_top.ne))
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h0 := srAngle_mem_Icc (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    have h2 := srAngle_mem_Icc (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne0.and hne1)] with t ht h01
    exact ⟨lt_of_le_of_ne ht.1 h01.1.symm, lt_of_le_of_ne ht.2 h01.2⟩
  have hint_lb : IntervalIntegrable (fun t : ℝ => K * (1 + F0 * t ^ 2 / 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hlb_val : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) = K * (1 + F0 / 6) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have e : (fun t : ℝ => 1 + F0 * t ^ 2 / 2) = fun t => 1 + (F0 / 2) * t ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have htarget : z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) =
      (z / Real.pi) * (K * (1 + F0 / 6)) := by
    rw [hK]; field_simp
  rw [htarget]
  have hzpi : 0 ≤ z / Real.pi := div_nonneg hz.le Real.pi_pos.le
  rcases le_total 0 (l0 - l2) with hy | hy
  · have hmono : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..1, f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
    rw [hlb_val] at hmono
    calc (z / Real.pi) * (K * (1 + F0 / 6)) ≤ (z / Real.pi) * ∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = srPhi l0 l1 l2 z := hphi.symm
      _ ≤ |srPhi l0 l1 l2 z| := le_abs_self _
  · have hmono : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..1, -f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f.neg (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2 hy)
    rw [hlb_val, intervalIntegral.integral_neg] at hmono
    calc (z / Real.pi) * (K * (1 + F0 / 6)) ≤ (z / Real.pi) * -∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = -srPhi l0 l1 l2 z := by rw [hphi]; ring
      _ ≤ |srPhi l0 l1 l2 z| := neg_le_abs _

theorem sr2Ang_lower
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| :=
  sr2Ang_lowerG l0 l1 l2 z F0 I u hz fun t ht =>
    sr2Ang_pointwise l0 l1 l2 z S m_ F0 hz hzl1 hl1S hm0 hm2 hSm hF0 hF0z t ht
      (htri t ht).1 (htri t ht).2 I u hI_def hu_def

theorem sr2Ang_lowerS
    (l0 l1 l2 z S Sg F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2) (hSg : S < Sg) (hSgl : Sg ≤ l0 + l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / Sg ^ 2)) (hu_def : u = |l0 - l2| / l1) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| :=
  sr2Ang_lowerG l0 l1 l2 z F0 I u hz fun t ht =>
    sr2Ang_pointwiseS l0 l1 l2 z S Sg F0 hz hzl1 hl1S hl0h hl2h hSg hSgl hF0 hF0z t ht
      (htri t ht).1 (htri t ht).2 I u hI_def hu_def

theorem sr2Ang_bounds
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 0 ≤ srPhi l0 l1 l2 z) ∧ (l0 - l2 ≤ 0 → srPhi l0 l1 l2 z ≤ 0) ∧
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| ∧
    |srPhi l0 l1 l2 z| ≤ z * u / I ∧ 0 < I := by
  have hold := sr_angular_relaxation l0 l1 l2 z S m_ hz hzl1 hl1S hm0 hm2 hSm htri
  simp only at hold
  obtain ⟨h1, h2, _, h4⟩ := hold
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  refine ⟨h1, h2, sr2Ang_lower l0 l1 l2 z S m_ F0 hz hzl1 hl1S hm0 hm2 hSm hF0 hF0z htri I u
    hI_def hu_def, ?_, hI⟩
  rw [← hI_def] at h4
  have e : Real.pi / (2 * I ^ 2) * (2 * z * I / (Real.pi * S)) * |l0 - l2| =
      (l1 / S) * (z * u / I) := by
    rw [hu_def]; field_simp
  rw [e] at h4
  exact le_of_mul_le_mul_left h4 (div_pos hl1 hS)

end Sr2Angular

section Sr2Plane

noncomputable def sr2PlF (U α u : ℝ) : ℝ := if u ≤ 0 then U * u else u + α * u ^ 3

/-- **The two threshold cases of §5** (normalized units: `Y, φ, ζ, y, q` divided by `s₁`,
`zb = (z/s₁)·b`): plus case `Y ≥ c(F(−y/q) − d₀)`, minus case `Y ≥ c(F(y/q) + d₀)`. -/
theorem sr2Pl_case (Y φ ζ y q zb α U c d0 : ℝ)
    (hY0 : 0 ≤ Y) (hY : |φ - ζ| ≤ Y) (hq : 0 < q) (hzb : 0 < zb) (hc0 : 0 < c) (hc : c ≤ zb)
    (hsP : 0 ≤ y → 0 ≤ φ) (hsN : y ≤ 0 → φ ≤ 0)
    (hlo : zb * (|y| / q + α * (|y| / q) ^ 3) ≤ |φ|) (hhi : |φ| ≤ zb * U * (|y| / q)) :
    (-zb * d0 ≤ ζ → c * (sr2PlF U α (-y / q) - d0) ≤ Y) ∧
    (ζ < -zb * d0 → c * (sr2PlF U α (y / q) + d0) ≤ Y) := by
  have hY1 := (le_abs_self (φ - ζ)).trans hY
  have hY2 := (neg_le_abs (φ - ζ)).trans hY
  constructor
  · intro hζ
    rcases le_or_gt (sr2PlF U α (-y / q) - d0) 0 with hneg | hpos
    · nlinarith
    · suffices h : zb * (sr2PlF U α (-y / q) - d0) ≤ Y by
        nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
      rcases le_or_gt y 0 with hy | hy
      · have hu : ¬ (-y / q ≤ 0) ∨ -y / q = 0 := by
          by_cases h0 : y = 0
          · right; simp [h0]
          · left; push Not; exact div_pos (by push Not at h0; exact neg_pos.mpr (lt_of_le_of_ne hy h0)) hq
        have hφ := hsN hy
        have habsy : |y| / q = -y / q := by rw [abs_of_nonpos hy, neg_div]
        rw [abs_of_nonpos hφ, habsy] at hlo
        have hF : sr2PlF U α (-y / q) = -y / q + α * (-y / q) ^ 3 := by
          unfold sr2PlF
          rcases hu with hu | hu
          · rw [if_neg hu]
          · rw [hu]; simp
        rw [hF]; nlinarith
      · have hφ := hsP hy.le
        have hu : -y / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
        have habsy : |y| / q = -(-y / q) := by rw [abs_of_pos hy]; ring
        rw [abs_of_nonneg hφ, habsy] at hhi
        unfold sr2PlF; rw [if_pos hu]
        nlinarith
  · intro hζ
    rcases le_or_gt (sr2PlF U α (y / q) + d0) 0 with hneg | hpos
    · nlinarith
    · suffices h : zb * (sr2PlF U α (y / q) + d0) ≤ Y by
        nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
      rcases le_or_gt 0 y with hy | hy
      · have hφ := hsP hy
        have habsy : |y| / q = y / q := by rw [abs_of_nonneg hy]
        rw [abs_of_nonneg hφ, habsy] at hlo
        have hF : sr2PlF U α (y / q) = y / q + α * (y / q) ^ 3 := by
          unfold sr2PlF
          by_cases hu : y / q ≤ 0
          · have : y / q = 0 := le_antisymm hu (div_nonneg hy hq.le)
            rw [if_pos hu, this]; simp
          · rw [if_neg hu]
        rw [hF]; nlinarith
      · have hφ := hsN hy.le
        have hu : y / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le hq.le
        have habsy : |y| / q = -(y / q) := by rw [abs_of_neg hy]; ring
        rw [abs_of_nonpos hφ, habsy] at hhi
        unfold sr2PlF; rw [if_pos hu]
        nlinarith

/-- **The plane (6)**: from `Y ≥ 0` and `Y ≥ c(F(u) − d)`, any tangent data
`A ≤ 1 + 3αh²`, `B ≥ 2αh³` (`h ≥ 0`), `D ≥ (d+B)/A`, `D ≥ d/U`, `0 < C ≤ cA` give
`Y ≥ C(u − D)`. -/
theorem sr2Pl_plane (Y u c d U α h A B C D : ℝ)
    (hY0 : 0 ≤ Y) (hYF : c * (sr2PlF U α u - d) ≤ Y) (hc0 : 0 < c) (hU : 0 < U)
    (hα : 0 ≤ α) (hh : 0 ≤ h) (hA0 : 0 < A) (hA : A ≤ 1 + 3 * α * h ^ 2) (hB : 2 * α * h ^ 3 ≤ B)
    (hD1 : (d + B) / A ≤ D) (hD2 : d / U ≤ D) (hC0 : 0 < C) (hC : C ≤ c * A) :
    C * (u - D) ≤ Y := by
  rcases le_or_gt (u - D) 0 with hneg | hpos
  · nlinarith
  · have hdB : d + B ≤ A * D := by rwa [div_le_iff₀ hA0, mul_comm] at hD1
    have hdU : d ≤ U * D := by rwa [div_le_iff₀ hU, mul_comm] at hD2
    have key : A * (u - D) ≤ sr2PlF U α u - d := by
      unfold sr2PlF
      split_ifs with hu
      · -- `D < u ≤ 0`: affine in `u`, holds at both ends
        have h1 : A * (0 - D) ≤ U * 0 - d := by nlinarith [mul_nonneg hα (mul_nonneg hh hh)]
        have h2 : A * (D - D) ≤ U * D - d := by nlinarith
        -- convex combination `u = λ·0 + (1-λ)·D`
        have hD : D < 0 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ u - D),
          mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ -u)]
      · push Not at hu
        have htan : α * u ^ 3 ≥ 3 * α * h ^ 2 * u - 2 * α * h ^ 3 := by
          have : 0 ≤ α * ((u - h) ^ 2 * (u + 2 * h)) :=
            mul_nonneg hα (mul_nonneg (sq_nonneg _) (by linarith))
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hA hu.le]
    have := mul_le_mul_of_nonneg_left key hc0.le
    nlinarith [mul_le_mul_of_nonneg_right hC hpos.le]

end Sr2Plane

end Modular
end APSPResearch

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
# W21 §5 (second half): the lower polyhedron and the finite corners (ModSr2CapSound5)

* `sr2Poly_simplex` (abstract): a concave `ψ` on the standard 2-simplex that is `≥ 1` at the
  vertices with `gᵢ ≥ 1` and at the edge points with `g·λ = 1` is `≥ 1` on `{g·λ ≥ 1}`.
* `sr2Poly_two_planes` (**the vertex reduction of §5**): for `Φ(x) = Σ (1−Wᵢ) Fᵢ(xᵢ)` (`Fᵢ = srF`,
  concave nondecreasing, `Wᵢ ≤ 1`) and two planes `a·x ≥ 1`, `b·x ≥ 1` with positive
  coefficients, `Φ ≥ 1` on the polyhedron as soon as it holds on the axis points of the
  polyhedron and at the points of a coordinate face where both planes are tight.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Poly

/-- The standard 2-simplex. -/
def sr2PolyD : Set (Fin 3 → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

/-- The vertex `e_i`. -/
def sr2PolyE (i : Fin 3) : Fin 3 → ℝ := fun m => if m = i then 1 else 0

private theorem sr2Poly_sum_E (g : Fin 3 → ℝ) (i : Fin 3) :
    ∑ m, g m * sr2PolyE i m = g i := by
  simp [sr2PolyE]

private theorem sr2Poly_E_nonneg (i m : Fin 3) : 0 ≤ sr2PolyE i m := by
  unfold sr2PolyE; split_ifs <;> norm_num

private theorem sr2Poly_comb_mem (a b : Fin 3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) ∈ sr2PolyD := by
  refine ⟨fun m => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg h0 (sr2Poly_E_nonneg _ _))
      (mul_nonneg (by linarith) (sr2Poly_E_nonneg _ _))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [sr2PolyE]

private theorem sr2Poly_E_mem (i : Fin 3) : sr2PolyE i ∈ sr2PolyD := by
  refine ⟨fun m => ?_, ?_⟩
  · unfold sr2PolyE; split_ifs <;> norm_num
  · simp [sr2PolyE]

/-- Concavity on the simplex, two points. -/
private theorem sr2Poly_conc2 {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ)
    {x y : Fin 3 → ℝ} (hx : x ∈ sr2PolyD) (hy : y ∈ sr2PolyD) (hx1 : 1 ≤ ψ x) (hy1 : 1 ≤ ψ y)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 ≤ ψ (fun m => θ * x m + (1 - θ) * y m) := by
  have h := hψ.2 hx hy hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ) (by ring)
  have e : θ • x + (1 - θ) • y = fun m => θ * x m + (1 - θ) * y m := by
    funext m; simp [smul_eq_mul]
  rw [e] at h
  simp only [smul_eq_mul] at h
  nlinarith

/-- Edge case: points of the edge `[e_i, e_j]`. -/
private theorem sr2Poly_edge {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : 1 ≤ p * g i + (1 - p) * g j) :
    1 ≤ ψ (fun m => p * sr2PolyE i m + (1 - p) * sr2PolyE j m) := by
  -- the crossing point `θ e_a + (1−θ) e_b` with `θ g_a + (1−θ) g_b = 1`
  have cross : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      θ * g a + (1 - θ) * g b = 1 →
      1 ≤ ψ (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) := by
    intro a b hab hak hbk θ h0 h1 hg1
    apply hC _ (sr2Poly_comb_mem a b h0 h1)
    · exact ⟨k, by simp [sr2PolyE, Ne.symm hak, Ne.symm hbk]⟩
    · have : ∑ m, g m * (θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) =
          θ * (∑ m, g m * sr2PolyE a m) + (1 - θ) * ∑ m, g m * sr2PolyE b m := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [this, sr2Poly_sum_E, sr2Poly_sum_E]; exact hg1
  -- general reduction: `p e_a + (1−p) e_b` with `g_b < 1 ≤ ...`
  have half : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      1 ≤ p * g a + (1 - p) * g b → g b < 1 →
      1 ≤ ψ (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) := by
    intro a b hab hak hbk p h0 h1 hg hb
    have hga : 1 ≤ g a := by
      by_contra hc; push Not at hc
      rcases eq_or_lt_of_le h0 with hp | hp
      · rw [← hp] at hg; linarith
      · nlinarith [mul_pos hp (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb.le)]
    set θ := (1 - g b) / (g a - g b)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hθg : θ * g a + (1 - θ) * g b = 1 := by
      have : θ * (g a - g b) = 1 - g b := div_mul_cancel₀ _ (by linarith)
      linarith
    have hpθ : θ ≤ p := by
      simp only [θ]; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hw := cross a b hab hak hbk θ hθ0.le hθ1 hθg
    rcases eq_or_lt_of_le hθ1 with heq | hlt
    · have hp : p = 1 := by linarith
      have : (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) =
          (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) := by rw [hp, heq]
      rw [this]; exact hw
    · set α := (p - θ) / (1 - θ)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hva := hV a hga
      have hmemw := sr2Poly_comb_mem a b hθ0.le hθ1
      have h := sr2Poly_conc2 hψ (sr2Poly_E_mem a) hmemw hva hw hα0 hα1
      have e : (fun m => α * sr2PolyE a m + (1 - α) * (θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m))
          = (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) := by
        funext m
        have h1θ : (1 - θ) ≠ 0 := by linarith
        simp only [α]; field_simp; ring
      rw [e] at h; exact h
  by_cases hgi : 1 ≤ g i
  · by_cases hgj : 1 ≤ g j
    · have h := sr2Poly_conc2 hψ (sr2Poly_E_mem i) (sr2Poly_E_mem j) (hV i hgi) (hV j hgj) hp0 hp1
      exact h
    · push Not at hgj; exact half i j hij hik hjk p hp0 hp1 hg hgj
  · push Not at hgi
    have h := half j i (Ne.symm hij) hjk hik (1 - p) (by linarith) (by linarith)
      (by linarith) hgi
    have e : (fun m => (1 - p) * sr2PolyE j m + (1 - (1 - p)) * sr2PolyE i m) =
        (fun m => p * sr2PolyE i m + (1 - p) * sr2PolyE j m) := by funext m; ring
    rw [e] at h; exact h

/-- Edge case in coordinates: a simplex point with a zero coordinate. -/
private theorem sr2Poly_edge' {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (l : Fin 3 → ℝ) (hl : l ∈ sr2PolyD) (hz : ∃ k, l k = 0) (hg : 1 ≤ ∑ m, g m * l m) :
    1 ≤ ψ l := by
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨k, hk⟩ := hz
  simp only [Fin.sum_univ_three] at hl1 hg
  have key : ∀ i j : Fin 3, i ≠ j → i ≠ k → j ≠ k → l i + l j = 1 →
      1 ≤ l i * g i + (1 - l i) * g j →
      l = (fun m => l i * sr2PolyE i m + (1 - l i) * sr2PolyE j m) →
      1 ≤ ψ l := by
    intro i j hij hik hjk _ hg' hl'
    rw [hl']
    exact sr2Poly_edge hψ g hV hC i j k hij hik hjk (l i) (hl0 i) (by linarith [hl0 j]) hg'
  fin_cases k
  · refine key 1 2 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 1 = l 2 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith
  · refine key 0 2 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 0 = l 2 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith
  · refine key 0 1 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 0 = l 1 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith

/-- **Abstract vertex reduction on the simplex.** -/
theorem sr2Poly_simplex {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (l : Fin 3 → ℝ) (hl : l ∈ sr2PolyD) (hg : 1 ≤ ∑ m, g m * l m) : 1 ≤ ψ l := by
  by_cases hz : ∃ k, l k = 0
  · exact sr2Poly_edge' hψ g hV hC l hl hz hg
  push Not at hz
  have hpos : ∀ m, 0 < l m := fun m => lt_of_le_of_ne (hl.1 m) (Ne.symm (hz m))
  set d : Fin 3 → ℝ := ![g 1 - g 2, g 2 - g 0, g 0 - g 1] with hd
  have hdsum : ∑ m, d m = 0 := by simp [d, Fin.sum_univ_three]
  have hdg : ∑ m, g m * d m = 0 := by simp [d, Fin.sum_univ_three]; ring
  by_cases hd0 : ∀ m, d m = 0
  · -- all `g` equal: every vertex is good
    have h01 : g 0 = g 1 := by have := hd0 2; simp [d] at this; linarith
    have h12 : g 1 = g 2 := by have := hd0 0; simp [d] at this; linarith
    have hl1 := hl.2; simp only [Fin.sum_univ_three] at hl1 hg
    have hc : 1 ≤ g 0 := by
      rw [← h12, ← h01] at hg
      have : g 0 * l 0 + g 0 * l 1 + g 0 * l 2 = g 0 := by
        rw [← mul_add, ← mul_add, hl1, mul_one]
      linarith
    -- `l = l0 e0 + (1-l0) m` with `m` on the opposite edge
    have hp1 : l 0 < 1 := by have := hpos 1; have := hpos 2; linarith
    have hne : 1 - l 0 ≠ 0 := by linarith
    set mm : Fin 3 → ℝ := ![0, l 1 / (1 - l 0), l 2 / (1 - l 0)]
    have hmsum : l 1 / (1 - l 0) + l 2 / (1 - l 0) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; linarith
    have hmm : mm ∈ sr2PolyD := by
      refine ⟨fun m => ?_, ?_⟩
      · fin_cases m <;> simp [mm] <;> exact div_nonneg (hl.1 _) (by linarith)
      · simp only [Fin.sum_univ_three, mm]; simp; exact hmsum
    have hmm1 : 1 ≤ ψ mm := by
      apply sr2Poly_edge' hψ g hV hC mm hmm ⟨0, by simp [mm]⟩
      simp only [Fin.sum_univ_three, mm]; simp
      rw [← h12, ← h01]
      have : g 0 * (l 1 / (1 - l 0)) + g 0 * (l 2 / (1 - l 0)) = g 0 := by
        rw [← mul_add, hmsum, mul_one]
      linarith
    have h := sr2Poly_conc2 hψ (sr2Poly_E_mem 0) hmm (hV 0 hc) hmm1 (hl.1 0) hp1.le
    have e : (fun m => l 0 * sr2PolyE 0 m + (1 - l 0) * mm m) = l := by
      funext m
      fin_cases m
      · simp [mm, sr2PolyE]
      · simp [mm, sr2PolyE]; field_simp
      · simp [mm, sr2PolyE]; field_simp
    rw [e] at h; exact h
  push Not at hd0
  obtain ⟨m0, hm0⟩ := hd0
  -- `d` has a negative and a positive coordinate
  have hneg : ∃ m, d m < 0 := by
    by_contra h; push Not at h
    rcases lt_or_gt_of_ne hm0 with h1 | h1
    · linarith [h m0]
    · have : 0 < ∑ m, d m := Finset.sum_pos' (fun m _ => h m) ⟨m0, Finset.mem_univ _, h1⟩
      linarith
  have hposd : ∃ m, 0 < d m := by
    by_contra h; push Not at h
    rcases lt_or_gt_of_ne hm0 with h1 | h1
    · have : ∑ m, d m < 0 := Finset.sum_neg' (fun m _ => h m) ⟨m0, Finset.mem_univ _, h1⟩
      linarith
    · linarith [h m0]
  -- the two exit times
  set Sn := Finset.univ.filter (fun m => d m < 0)
  set Sp := Finset.univ.filter (fun m => 0 < d m)
  have hSn : Sn.Nonempty := by
    obtain ⟨m, hm⟩ := hneg; exact ⟨m, by simp [Sn, hm]⟩
  have hSp : Sp.Nonempty := by
    obtain ⟨m, hm⟩ := hposd; exact ⟨m, by simp [Sp, hm]⟩
  obtain ⟨mτ, hmτ, hτeq⟩ := Finset.exists_mem_eq_inf' hSn (fun m => l m / (-d m))
  obtain ⟨mσ, hmσ, hσeq⟩ := Finset.exists_mem_eq_inf' hSp (fun m => l m / d m)
  set τ := Sn.inf' hSn (fun m => l m / (-d m))
  set σ := Sp.inf' hSp (fun m => l m / d m)
  have hmτ' : d mτ < 0 := by simpa [Sn] using hmτ
  have hmσ' : 0 < d mσ := by simpa [Sp] using hmσ
  have hτpos : 0 < τ := by
    rw [hτeq]; exact div_pos (hpos _) (by linarith)
  have hσpos : 0 < σ := by
    rw [hσeq]; exact div_pos (hpos _) hmσ'
  set up : Fin 3 → ℝ := fun m => l m + τ * d m
  set um : Fin 3 → ℝ := fun m => l m - σ * d m
  have hup : up ∈ sr2PolyD := by
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ l m + τ * d m
      rcases le_or_gt 0 (d m) with h | h
      · nlinarith [hpos m]
      · have hle : τ ≤ l m / (-d m) := Finset.inf'_le _ (by simp [Sn, h])
        rw [le_div_iff₀ (by linarith)] at hle; linarith
    · simp only [up, Finset.sum_add_distrib, ← Finset.mul_sum, hdsum, hl.2]; ring
  have hum : um ∈ sr2PolyD := by
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ l m - σ * d m
      rcases le_or_gt (d m) 0 with h | h
      · nlinarith [hpos m]
      · have hle : σ ≤ l m / d m := Finset.inf'_le _ (by simp [Sp, h])
        rw [le_div_iff₀ h] at hle; linarith
    · simp only [um, Finset.sum_sub_distrib, ← Finset.mul_sum, hdsum, hl.2]; ring
  have hgup : ∑ m, g m * up m = ∑ m, g m * l m := by
    simp only [up, mul_add, Finset.sum_add_distrib]
    have : ∑ m, g m * (τ * d m) = τ * ∑ m, g m * d m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hdg]; ring
  have hgum : ∑ m, g m * um m = ∑ m, g m * l m := by
    simp only [um, mul_sub, Finset.sum_sub_distrib]
    have : ∑ m, g m * (σ * d m) = σ * ∑ m, g m * d m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hdg]; ring
  have hup0 : up mτ = 0 := by
    show l mτ + τ * d mτ = 0
    rw [hτeq, div_neg, neg_mul, div_mul_cancel₀ _ hmτ'.ne]; ring
  have hum0 : um mσ = 0 := by
    show l mσ - σ * d mσ = 0
    rw [hσeq, div_mul_cancel₀ _ hmσ'.ne']; ring
  have h1 := sr2Poly_edge' hψ g hV hC up hup ⟨mτ, hup0⟩ (hgup ▸ hg)
  have h2 := sr2Poly_edge' hψ g hV hC um hum ⟨mσ, hum0⟩ (hgum ▸ hg)
  set θ := σ / (σ + τ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h := sr2Poly_conc2 hψ hup hum h1 h2 hθ0 hθ1
  have e : (fun m => θ * up m + (1 - θ) * um m) = l := by
    funext m
    simp only [θ, up, um]
    field_simp
    ring
  rw [e] at h; exact h

/-- The weighted objective `Φ(x) = Σ (1 − Wᵢ) Fᵢ(xᵢ)` of (7). -/
noncomputable def sr2Phi (s t W : Fin 3 → ℝ) (e : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (1 - W i) * srF (s i) e (t i) (x i)

theorem sr2Phi_mono (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (ht : ∀ i, 0 < t i)
    (hW : ∀ i, W i ≤ 1) {x y : Fin 3 → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) :
    sr2Phi s t W e y ≤ sr2Phi s t W e x := by
  unfold sr2Phi
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (srF_monoOn he (ht i) (hy0 i) ((hy0 i).trans (hyx i)) (hyx i)) (by linarith [hW i])

private theorem sr2PolyD_convex : Convex ℝ sr2PolyD := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    linarith

private theorem sr2Poly_psi_concave (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ConcaveOn ℝ sr2PolyD (fun l => sr2Phi s t W e (fun i => l i / a i)) := by
  refine ⟨sr2PolyD_convex, fun x hx y hy α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul, sr2Phi, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hc := (srF_concaveOn (s := s i) he (ht i)).2
    (show x i / a i ∈ Set.Ici (0 : ℝ) from div_nonneg (hx.1 i) (ha i).le)
    (show y i / a i ∈ Set.Ici (0 : ℝ) from div_nonneg (hy.1 i) (ha i).le) hα hβ hαβ
  simp only [smul_eq_mul] at hc
  have e1 : (α • x + β • y) i / a i = α * (x i / a i) + β * (y i / a i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1]
  have h1W : 0 ≤ 1 - W i := by linarith [hW i]
  nlinarith [mul_le_mul_of_nonneg_left hc h1W]

private theorem sr2Poly_core (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hax : ∀ i (r : ℝ), 0 ≤ r → 1 ≤ a i * r → 1 ≤ b i * r → 1 ≤ (1 - W i) * srF (s i) e (t i) r)
    (hface : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → (∃ k, y k = 0) → ∑ i, a i * y i = 1 →
      ∑ i, b i * y i = 1 → 1 ≤ sr2Phi s t W e y)
    (y : Fin 3 → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hya : ∑ i, a i * y i = 1) (hyb : 1 ≤ ∑ i, b i * y i) :
    1 ≤ sr2Phi s t W e y := by
  set ψ : (Fin 3 → ℝ) → ℝ := fun l => sr2Phi s t W e (fun i => l i / a i)
  have hψ := sr2Poly_psi_concave s t W e he ht hW a ha
  set g : Fin 3 → ℝ := fun i => b i / a i
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => by
    unfold srF; rw [min_eq_left (hs i)]; ring
  have hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i) := by
    intro i hgi
    have hpt : (fun m => sr2PolyE i m / a m) = fun m => if m = i then 1 / a i else 0 := by
      funext m; unfold sr2PolyE; split_ifs with h <;> simp [h]
    show 1 ≤ sr2Phi s t W e (fun m => sr2PolyE i m / a m)
    rw [hpt]
    have hsum : sr2Phi s t W e (fun m => if m = i then 1 / a i else 0) =
        (1 - W i) * srF (s i) e (t i) (1 / a i) := by
      unfold sr2Phi
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [hm, hF0]
      · simp
    rw [hsum]
    apply hax i (1 / a i) (by have := ha i; positivity)
    · rw [mul_one_div_cancel (ha i).ne']
    · have : b i * (1 / a i) = g i := by simp [g]; ring
      linarith
  have hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l := by
    intro l hl hz hgl
    apply hface (fun i => l i / a i) (fun i => div_nonneg (hl.1 i) (ha i).le)
    · obtain ⟨k, hk⟩ := hz; exact ⟨k, by simp [hk]⟩
    · rw [← hl.2]; exact Finset.sum_congr rfl fun i _ => by field_simp [(ha i).ne']
    · rw [← hgl]; exact Finset.sum_congr rfl fun i _ => by simp only [g]; field_simp [(ha i).ne']
  have hl : (fun i => a i * y i) ∈ sr2PolyD :=
    ⟨fun i => mul_nonneg (ha i).le (hy0 i), hya⟩
  have hgl : 1 ≤ ∑ m, g m * (a m * y m) := by
    rw [show ∑ m, g m * (a m * y m) = ∑ m, b m * y m from
      Finset.sum_congr rfl fun m _ => by simp only [g]; field_simp [(ha m).ne']]
    exact hyb
  have h := sr2Poly_simplex hψ g hV hC _ hl hgl
  have e : (fun i => a i * y i / a i) = y := by funext i; field_simp [(ha i).ne']
  simpa [ψ, e] using h

theorem sr2Poly_two_planes (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i)
    (hax : ∀ i (r : ℝ), 0 ≤ r → 1 ≤ a i * r → 1 ≤ b i * r → 1 ≤ (1 - W i) * srF (s i) e (t i) r)
    (hface : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → (∃ k, y k = 0) → ∑ i, a i * y i = 1 →
      ∑ i, b i * y i = 1 → 1 ≤ sr2Phi s t W e y)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxa : 1 ≤ ∑ i, a i * x i) (hxb : 1 ≤ ∑ i, b i * x i) :
    1 ≤ sr2Phi s t W e x := by
  set μ := min (∑ i, a i * x i) (∑ i, b i * x i)
  have hμ1 : 1 ≤ μ := le_min hxa hxb
  have hμ0 : 0 < μ := by linarith
  set y : Fin 3 → ℝ := fun i => x i / μ
  have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx0 i) hμ0.le
  have hyx : ∀ i, y i ≤ x i := fun i => div_le_self (hx0 i) hμ1
  have hya : ∑ i, a i * y i = (∑ i, a i * x i) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  have hyb : ∑ i, b i * y i = (∑ i, b i * x i) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  refine le_trans ?_ (sr2Phi_mono s t W e he ht hW hy0 hyx)
  rcases le_total (∑ i, a i * x i) (∑ i, b i * x i) with h | h
  · have hμ : μ = ∑ i, a i * x i := min_eq_left h
    apply sr2Poly_core s t W e he hs ht hW a b ha hax hface y hy0
    · rw [hya, hμ, div_self (by linarith)]
    · rw [hyb, le_div_iff₀ hμ0, one_mul, hμ]; exact h
  · have hμ : μ = ∑ i, b i * x i := min_eq_right h
    apply sr2Poly_core s t W e he hs ht hW b a hb (fun i r h0 h1 h2 => hax i r h0 h2 h1)
      (fun y h0 hk h1 h2 => hface y h0 hk h2 h1) y hy0
    · rw [hyb, hμ, div_self (by linarith)]
    · rw [hya, le_div_iff₀ hμ0, one_mul, hμ]; exact h

end Sr2Poly

section Sr2Corner

theorem sr2Fin3_cases {a b : Fin 3} (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (k : Fin 3) :
    k = a ∨ k = b ∨ k = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all

theorem sr2Fin3_sum {a b : Fin 3} (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (f : Fin 3 → ℝ) :
    ∑ i, f i = f a + f b + f 1 := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp_all <;> ring

/-- `srF` dominates the unclipped quadratic. -/
theorem sr2F_ge_poly (s e t x : ℝ) (het : 0 < e * t) :
    x * (2 * s - x) / (e * t) ≤ srF s e t x := by
  unfold srF
  apply div_le_div_of_nonneg_right _ het.le
  rcases le_total x s with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; nlinarith [sq_nonneg (x - s)]

theorem sr2F_zero (s e t : ℝ) (hs : 0 ≤ s) : srF s e t 0 = 0 := by
  unfold srF; rw [min_eq_left hs]; ring

/-- `F(e) = 1` when `t = 2s − e` and `e ≤ s`. -/
theorem sr2F_e (s e t : ℝ) (he : 0 < e) (ht : t = 2 * s - e) (hes : e ≤ s) :
    srF s e t e = 1 := by
  rw [srF_eq_of_le hes, ht, div_self]; have : 0 < 2 * s - e := by linarith
  positivity

theorem sr2Corner_axis (s e t z W : ℝ) (he : 0 < e) (ht : t = 2 * s - e) (hte : 0 < t)
    (hz : 0 ≤ z) (hv : 0 ≤ z * (t - e - z) / (e * t))
    (hW : W ≤ (z * (t - e - z) / (e * t)) / (1 + z * (t - e - z) / (e * t))) :
    1 ≤ (1 - W) * srF s e t (e + z) := by
  set v := z * (t - e - z) / (e * t)
  have het : 0 < e * t := mul_pos he hte
  have hF : 1 + v ≤ srF s e t (e + z) := by
    refine le_trans (le_of_eq ?_) (sr2F_ge_poly s e t (e + z) het)
    have hnum : (e + z) * (2 * s - (e + z)) = e * t + z * (t - e - z) := by rw [ht]; ring
    rw [hnum, add_div, div_self het.ne']
  have h1W : 1 ≤ (1 - W) * (1 + v) := by
    have : v / (1 + v) * (1 + v) = v := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hW1 : W ≤ 1 := by
    have : v / (1 + v) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hF (by linarith : (0:ℝ) ≤ 1 - W)]

theorem sr2Corner_mixed (si sj e ti tj x Wi Wj : ℝ) (he : 0 < e) (hti : ti = 2 * si - e)
    (htj : tj = 2 * sj - e) (hti0 : 0 < ti) (htj0 : 0 < tj) (hx0 : 0 < x) (hxe : x < e)
    (hWi : Wi ≤ 1) (hWj1 : Wj ≤ 1)
    (hWj : Wj ≤ (x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) / (1 + x / tj)) :
    1 ≤ (1 - Wi) * srF si e ti x + (1 - Wj) * srF sj e tj (e - x) := by
  have hi := sr2F_ge_poly si e ti x (mul_pos he hti0)
  have hj := sr2F_ge_poly sj e tj (e - x) (mul_pos he htj0)
  have hden : 0 < 1 + x / tj := by positivity
  rw [le_div_iff₀ hden] at hWj
  have hex : 0 < e - x := by linarith
  -- exact identity for the unclipped values
  have key : 1 ≤ (1 - Wi) * (x * (2 * si - x) / (e * ti)) +
      (1 - Wj) * ((e - x) * (2 * sj - (e - x)) / (e * tj)) := by
    have e1 : 2 * si = ti + e := by linarith
    have e2 : 2 * sj = tj + e := by linarith
    rw [e1, e2]
    have h' : Wj * (1 + x / tj) * (e - x) ≤
        (x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) :=
      mul_le_mul_of_nonneg_right hWj hex.le
    have expand : (1 - Wi) * (x * (ti + e - x) / (e * ti)) +
        (1 - Wj) * ((e - x) * (tj + e - (e - x)) / (e * tj)) - 1 =
        ((x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) -
          Wj * (1 + x / tj) * (e - x)) / e := by
      field_simp; ring
    have : 0 ≤ ((x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) -
          Wj * (1 + x / tj) * (e - x)) / e := div_nonneg (by linarith) he.le
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (by linarith : (0:ℝ) ≤ 1 - Wi),
    mul_le_mul_of_nonneg_left hj (by linarith : (0:ℝ) ≤ 1 - Wj)]

set_option maxHeartbeats 1600000 in
/-- Here `T = X + D`, `B₀ = T − D e`. -/
theorem sr2Corner_basic (s t W : Fin 3 → ℝ) (e X C D : ℝ) {a b : Fin 3}
    (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (he : 0 < e) (hs : ∀ i, e < s i) (ht : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i ≤ 1)
    (hC0 : 0 < C) (hC1 : C < 1) (hD0 : -1 < D) (hD1 : D < 1)
    (hT0 : -e < X + D) (hT1 : X + D < e)
    (haxA : 1 ≤ (1 - W a) * srF (s a) e (t a) (e + C * (e - (X + D)) / (1 - C)))
    (haxB : W b ≤ 0)
    (hax1p : 0 < X + D - D * e → W 1 ≤ 0)
    (hax1n : X + D - D * e ≤ 0 →
      1 ≤ (1 - W 1) * srF (s 1) e (t 1) (e + C * (D * e - (X + D)) / (1 - C * D)))
    (hmix : 1 ≤ (1 - W a) * srF (s a) e (t a) ((e + (X + D)) / 2) +
      (1 - W b) * srF (s b) e (t b) ((e - (X + D)) / 2))
    (hmixA : 0 < X + D - D * e →
      1 ≤ (1 - W a) * srF (s a) e (t a) ((X + D - D * e) / (1 - D)) +
        (1 - W 1) * srF (s 1) e (t 1) (e - (X + D - D * e) / (1 - D)))
    (hmixB : X + D - D * e ≤ 0 →
      1 ≤ (1 - W b) * srF (s b) e (t b) ((D * e - (X + D)) / (1 + D)) +
        (1 - W 1) * srF (s 1) e (t 1) (e - (D * e - (X + D)) / (1 + D)))
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hY : e ≤ x 0 + x 1 + x 2)
    (hpl : C * (x a - x b - X - D * (1 - x 1)) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  set T := X + D with hTdef
  set κ := e - C * T with hκ
  have hκ0 : 0 < κ := by
    rcases le_total 0 T with h | h
    · nlinarith
    · nlinarith
  have hs0 : ∀ i, 0 ≤ s i := fun i => (he.trans (hs i)).le
  have ht0 : ∀ i, 0 < t i := fun i => by rw [ht i]; linarith [hs i]
  have hsum := sr2Fin3_sum hab ha1 hb1
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => sr2F_zero _ _ _ (hs0 i)
  have hFe : ∀ i, srF (s i) e (t i) e = 1 := fun i => sr2F_e _ _ _ he (ht i) (hs i).le
  have hmono : ∀ i (u v : ℝ), 0 ≤ u → u ≤ v → srF (s i) e (t i) u ≤ srF (s i) e (t i) v :=
    fun i u v hu huv => srF_monoOn he (ht0 i) hu (hu.trans huv) huv
  set A : Fin 3 → ℝ := fun _ => 1 / e
  set Bv : Fin 3 → ℝ := fun i =>
    (if i = a then 1 - C else if i = b then 1 + C else 1 - C * D) / κ
  have hBa : Bv a = (1 - C) / κ := by simp [Bv]
  have hBb : Bv b = (1 + C) / κ := by simp [Bv, Ne.symm hab]
  have hB1 : Bv 1 = (1 - C * D) / κ := by simp [Bv, Ne.symm ha1, Ne.symm hb1]
  have hA_sum : ∀ y : Fin 3 → ℝ, ∑ i, A i * y i = (y a + y b + y 1) / e := fun y => by
    rw [hsum (fun i => A i * y i)]; simp only [A]; ring
  have hB_sum : ∀ y : Fin 3 → ℝ, ∑ i, Bv i * y i =
      ((1 - C) * y a + (1 + C) * y b + (1 - C * D) * y 1) / κ := fun y => by
    rw [hsum (fun i => Bv i * y i), hBa, hBb, hB1]; ring
  have hy012 : ∀ y : Fin 3 → ℝ, y 0 + y 1 + y 2 = y a + y b + y 1 := fun y => by
    have := hsum y; rw [Fin.sum_univ_three] at this; linarith
  have hCD : 0 < 1 - C * D := by nlinarith
  have hPhi : ∀ y : Fin 3 → ℝ, sr2Phi s t W e y =
      (1 - W a) * srF (s a) e (t a) (y a) + (1 - W b) * srF (s b) e (t b) (y b) +
        (1 - W 1) * srF (s 1) e (t 1) (y 1) := fun y => by
    unfold sr2Phi; rw [hsum (fun i => (1 - W i) * srF (s i) e (t i) (y i))]
  have hFnn : ∀ i (u : ℝ), 0 ≤ u → 0 ≤ (1 - W i) * srF (s i) e (t i) u := fun i u hu =>
    mul_nonneg (by linarith [hW i]) (by rw [← hF0 i]; exact hmono i 0 u le_rfl hu)
  apply sr2Poly_two_planes s t W e he hs0 ht0 hW A Bv (fun _ => by positivity)
    (fun i => by
      rcases sr2Fin3_cases hab ha1 hb1 i with h | h | h <;> subst h
      · rw [hBa]; exact div_pos (by linarith) hκ0
      · rw [hBb]; exact div_pos (by linarith) hκ0
      · rw [hB1]; exact div_pos hCD hκ0)
  · -- axis points
    intro i r hr hra hrb
    have hre : e ≤ r := by simp only [A] at hra; rwa [one_div_mul_eq_div, one_le_div he] at hra
    rcases sr2Fin3_cases hab ha1 hb1 i with h | h | h <;> subst h
    · rw [hBa, div_mul_eq_mul_div, one_le_div hκ0] at hrb
      have hr' : e + C * (e - T) / (1 - C) ≤ r := by
        have : e + C * (e - T) / (1 - C) = κ / (1 - C) := by
          have h1C : (1 - C) ≠ 0 := by linarith
          rw [hκ]; field_simp; ring
        rw [this, div_le_iff₀ (by linarith)]; linarith
      have hz : 0 ≤ e + C * (e - T) / (1 - C) := by
        have : 0 ≤ C * (e - T) / (1 - C) := div_nonneg (by nlinarith) (by linarith)
        linarith
      exact haxA.trans (mul_le_mul_of_nonneg_left (hmono _ _ _ hz hr') (by linarith [hW i]))
    · have h1 := hmono i e r he.le hre
      rw [hFe] at h1
      nlinarith [hW i]
    · by_cases hB0 : 0 < T - D * e
      · have h1 := hmono 1 e r he.le hre
        rw [hFe] at h1
        nlinarith [hax1p hB0, hW 1]
      · push Not at hB0
        rw [hB1, div_mul_eq_mul_div, one_le_div hκ0] at hrb
        have hr' : e + C * (D * e - T) / (1 - C * D) ≤ r := by
          have : e + C * (D * e - T) / (1 - C * D) = κ / (1 - C * D) := by
            have h1C : (1 - C * D) ≠ 0 := hCD.ne'
            rw [hκ]; field_simp; ring
          rw [this, div_le_iff₀ hCD]; linarith
        have hz : 0 ≤ e + C * (D * e - T) / (1 - C * D) := by
          have : 0 ≤ C * (D * e - T) / (1 - C * D) := div_nonneg (by nlinarith) hCD.le
          linarith
        exact (hax1n hB0).trans
          (mul_le_mul_of_nonneg_left (hmono _ _ _ hz hr') (by linarith [hW 1]))
  · -- face points
    intro y hy0 hk hya hyb
    rw [hA_sum, div_eq_one_iff_eq he.ne'] at hya
    rw [hB_sum, div_eq_one_iff_eq hκ0.ne'] at hyb
    rw [hPhi]
    obtain ⟨k, hk⟩ := hk
    rcases sr2Fin3_cases hab ha1 hb1 k with h | h | h <;> subst h
    · -- `y_a = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0, mul_zero, zero_add]
      have hyb' : y b = (D * e - T) / (1 + D) := by
        rw [eq_div_iff (by linarith)]
        have : C * (y b * (1 + D)) = C * (D * e - T) := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      by_cases hB0 : 0 < T - D * e
      · exfalso
        have : (D * e - T) / (1 + D) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith [hy0 b]
      · push Not at hB0
        have hy1 : y 1 = e - (D * e - T) / (1 + D) := by linarith
        rw [hyb', hy1]; exact hmixB hB0
    · -- `y_b = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0 k, mul_zero, add_zero]
      have hya' : y a = (T - D * e) / (1 - D) := by
        rw [eq_div_iff (by linarith)]
        have : C * (y a * (1 - D)) = C * (T - D * e) := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      by_cases hB0 : 0 < T - D * e
      · have hy1 : y 1 = e - (T - D * e) / (1 - D) := by linarith
        rw [hya', hy1]; exact hmixA hB0
      · push Not at hB0
        have hya0 : y a = 0 := by
          have : (T - D * e) / (1 - D) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (by linarith)
          linarith [hy0 a]
        have hB00 : T - D * e = 0 := by
          rw [hya0, eq_comm, div_eq_zero_iff] at hya'
          rcases hya' with h | h
          · exact h
          · exfalso; linarith
        have hy1 : y 1 = e := by linarith
        rw [hya0, hF0, mul_zero, zero_add, hy1]
        have := hax1n hB0
        have e0 : e + C * (D * e - T) / (1 - C * D) = e := by
          rw [show D * e - T = 0 by linarith]; simp
        rwa [e0] at this
    · -- `y_1 = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0, mul_zero, add_zero]
      have hdiff : y a - y b = T := by
        have : C * (y a - y b) = C * T := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      have hya' : y a = (e + T) / 2 := by linarith
      have hyb' : y b = (e - T) / 2 := by linarith
      rw [hya', hyb']; exact hmix
  · exact hx0
  · rw [hA_sum, le_div_iff₀ he, one_mul, ← hy012]; exact hY
  · rw [hB_sum, le_div_iff₀ hκ0, one_mul]
    have := hy012 x
    nlinarith

end Sr2Corner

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
# W21 §6: the final three rows and the dual contradictions (ModSr2CapSound6)

* `sr2M`, `sr2b`: the matrix `M(N)` and right side `b(N)` of (8), rows cyclic `(k, k+1, k+2)`
  exactly as in W20's `planes`.
* `sr2Rows_of_retained`: (8) from the contact-era `sr_retained_side` (chord + (7)), one row per
  cyclic `k`.
* `sr2Dual_core`: a nonnegative multiplier with `uᵀM ≤ a` and `uᵀb > T` contradicts `My ≥ b`,
  `a·y ≤ T`, `y ≥ 0`.
* `sr2Dual_direct`: the direct choice `(N, w)`, constant multiplier, endpoint checks only
  (diagonal maxima of a linear-fractional function, affine `uᵀb(N)`, convex `T*`).
* `sr2Dual_inter`: the interchanged choice `(w, N)`, linearly interpolated multipliers.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Rows

/-- The matrix `M(N)` of (8): row `k` with `(i, j) = (k+1, k+2)`. -/
noncomputable def sr2M (W N : Fin 3 → ℝ) (k c : Fin 3) : ℝ :=
  if c = k then max (2 - W (k + 1) - W (k + 2))
      (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k)
  else if c = k + 1 then W (k + 2) - W (k + 1) else W (k + 1) - W (k + 2)

/-- The right side `b(N)` of (8). -/
def sr2b (W N : Fin 3 → ℝ) (k : Fin 3) : ℝ := W (k + 1) * N (k + 2) + W (k + 2) * N (k + 1)

theorem sr2M_row (W N Y : Fin 3 → ℝ) (k : Fin 3) :
    ∑ c, sr2M W N k c * Y c =
      max (2 - W (k + 1) - W (k + 2))
        (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k) * Y k +
      (W (k + 1) - W (k + 2)) * (Y (k + 2) - Y (k + 1)) := by
  fin_cases k <;> simp [sr2M, Fin.sum_univ_three] <;> ring

/-- (8) from the retained-side chord bound of each cyclic row (`sr_retained_side`). -/
theorem sr2Rows_of_retained (W N Y : Fin 3 → ℝ) (G : ℝ)
    (h : ∀ k : Fin 3, G * (W (k + 1) * N (k + 2) + W (k + 2) * N (k + 1)) ≤
      max (2 - W (k + 1) - W (k + 2))
        (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k) * Y k +
      (W (k + 1) - W (k + 2)) * (Y (k + 2) - Y (k + 1))) (k : Fin 3) :
    G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c := by
  rw [sr2M_row]; exact h k

/-- The same, as instantiated by the contact-era `sr_retained_side` (whose conclusion is stated
for an arbitrary triple `(k, i, j)`). -/
theorem sr2Rows_of_retained' (W N Y : Fin 3 → ℝ) (G : ℝ)
    (h : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j → G * (W i * N j + W j * N i) ≤
      max (2 - W i - W j) (((W i - W k) * N j + (W j - W k) * N i) / N k) * Y k +
        (W i - W j) * (Y j - Y i)) (k : Fin 3) :
    G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c := by
  apply sr2Rows_of_retained
  intro k
  exact h k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide)

/-- **The dual contradiction.** -/
theorem sr2Dual_core (M : Fin 3 → Fin 3 → ℝ) (a b y u : Fin 3 → ℝ) (T : ℝ)
    (hy : ∀ c, 0 ≤ y c) (hu : ∀ r, 0 ≤ u r)
    (hMy : ∀ r, b r ≤ ∑ c, M r c * y c) (hay : ∑ c, a c * y c ≤ T)
    (hcol : ∀ c, ∑ r, u r * M r c ≤ a c) (hval : T < ∑ r, u r * b r) : False := by
  have h1 : ∑ r, u r * b r ≤ ∑ r, u r * ∑ c, M r c * y c :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hMy r) (hu r)
  have h2 : ∑ r, u r * ∑ c, M r c * y c = ∑ c, (∑ r, u r * M r c) * y c := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
  have h3 : ∑ c, (∑ r, u r * M r c) * y c ≤ ∑ c, a c * y c :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hcol c) (hy c)
  linarith

/-- A linear-fractional function is at most the larger endpoint value. -/
theorem sr2Ratio_le_max {p0 p1 q0 q1 l : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    ((1 - l) * p0 + l * p1) / ((1 - l) * q0 + l * q1) ≤ max (p0 / q0) (p1 / q1) := by
  have hq : 0 < (1 - l) * q0 + l * q1 := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [hq0]
    · nlinarith
  rw [div_le_iff₀ hq]
  have a0 : p0 ≤ max (p0 / q0) (p1 / q1) * q0 := by
    rw [← div_le_iff₀ hq0]; exact le_max_left _ _
  have a1 : p1 ≤ max (p0 / q0) (p1 / q1) * q1 := by
    rw [← div_le_iff₀ hq1]; exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left a0 (by linarith : (0:ℝ) ≤ 1 - l),
    mul_le_mul_of_nonneg_left a1 hl0]

/-- The convex combination of two vectors. -/
def sr2Mix (l : ℝ) (N0 N1 : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (1 - l) * N0 i + l * N1 i

/-- On a segment of positive weights each column of `M(N)` is dominated entrywise by the same
column at one endpoint. -/
theorem sr2M_col_endpoint (W N0 N1 : Fin 3 → ℝ) (hN0 : ∀ i, 0 < N0 i) (hN1 : ∀ i, 0 < N1 i)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (c : Fin 3) :
    (∀ r, sr2M W (sr2Mix l N0 N1) r c ≤ sr2M W N0 r c) ∨
      (∀ r, sr2M W (sr2Mix l N0 N1) r c ≤ sr2M W N1 r c) := by
  have hdiag : sr2M W (sr2Mix l N0 N1) c c ≤ max (sr2M W N0 c c) (sr2M W N1 c c) := by
    simp only [sr2M, ite_true, sr2Mix]
    set A := 2 - W (c + 1) - W (c + 2)
    set α := W (c + 1) - W c
    set β := W (c + 2) - W c
    have hr := sr2Ratio_le_max (p0 := α * N0 (c + 2) + β * N0 (c + 1))
      (p1 := α * N1 (c + 2) + β * N1 (c + 1)) (hN0 c) (hN1 c) hl0 hl1
    have e : α * ((1 - l) * N0 (c + 2) + l * N1 (c + 2)) + β * ((1 - l) * N0 (c + 1) +
        l * N1 (c + 1)) = (1 - l) * (α * N0 (c + 2) + β * N0 (c + 1)) +
        l * (α * N1 (c + 2) + β * N1 (c + 1)) := by ring
    rw [e]
    apply max_le
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · refine hr.trans (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
  have hoff : ∀ N N' : Fin 3 → ℝ, ∀ r, r ≠ c → sr2M W N r c = sr2M W N' r c := by
    intro N N' r hr; simp [sr2M, hr.symm]
  rcases le_total (sr2M W N1 c c) (sr2M W N0 c c) with h | h
  · left; intro r
    by_cases hr : r = c
    · subst hr; exact hdiag.trans (max_le le_rfl h)
    · exact (hoff _ _ r hr).le
  · right; intro r
    by_cases hr : r = c
    · subst hr; exact hdiag.trans (max_le h le_rfl)
    · exact (hoff _ _ r hr).le

theorem sr2b_mix (W N0 N1 u : Fin 3 → ℝ) (l : ℝ) :
    ∑ r, u r * sr2b W (sr2Mix l N0 N1) r =
      (1 - l) * ∑ r, u r * sr2b W N0 r + l * ∑ r, u r * sr2b W N1 r := by
  simp only [sr2b, sr2Mix, Fin.sum_univ_three]; ring

/-- **The direct choice `(a, b) = (N, w)`** with one multiplier `u` for the interval: the
endpoint checks at `N₀ = N(lo)`, `N₁ = N(hi)` and convexity of `T*` exclude every
`N = (1 − λ)N₀ + λN₁`. -/
theorem sr2Dual_direct (W N0 N1 w u y : Fin 3 → ℝ) (T0 T1 T l : ℝ)
    (hN0 : ∀ i, 0 < N0 i) (hN1 : ∀ i, 0 < N1 i) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hu : ∀ r, 0 ≤ u r)
    (hcol0 : ∀ c, ∑ r, u r * sr2M W N0 r c ≤ w c)
    (hcol1 : ∀ c, ∑ r, u r * sr2M W N1 r c ≤ w c)
    (hval0 : T0 < ∑ r, u r * sr2b W N0 r) (hval1 : T1 < ∑ r, u r * sr2b W N1 r)
    (hT : T ≤ (1 - l) * T0 + l * T1)
    (hy : ∀ c, 0 ≤ y c) (hMy : ∀ r, sr2b W (sr2Mix l N0 N1) r ≤
      ∑ c, sr2M W (sr2Mix l N0 N1) r c * y c)
    (hwy : ∑ c, w c * y c ≤ T) : False := by
  refine sr2Dual_core (sr2M W (sr2Mix l N0 N1)) w (sr2b W (sr2Mix l N0 N1)) y u T hy hu hMy hwy
    (fun c => ?_) ?_
  · rcases sr2M_col_endpoint W N0 N1 hN0 hN1 hl0 hl1 c with h | h
    · exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hu r)).trans (hcol0 c)
    · exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hu r)).trans (hcol1 c)
  · rw [sr2b_mix]
    nlinarith [mul_le_mul_of_nonneg_left hval0.le (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left hval1.le hl0]

/-- **The interchanged choice `(a, b) = (w, N)`**: constant matrix `M(w)`, multipliers
interpolated linearly between the endpoint multipliers `u₀`, `u₁`. -/
theorem sr2Dual_inter (W w N0 N1 u0 u1 y : Fin 3 → ℝ) (T0 T1 T l : ℝ)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hu0 : ∀ r, 0 ≤ u0 r) (hu1 : ∀ r, 0 ≤ u1 r)
    (hcol0 : ∀ c, ∑ r, u0 r * sr2M W w r c ≤ N0 c)
    (hcol1 : ∀ c, ∑ r, u1 r * sr2M W w r c ≤ N1 c)
    (hval0 : T0 < ∑ r, u0 r * sr2b W w r) (hval1 : T1 < ∑ r, u1 r * sr2b W w r)
    (hT : T ≤ (1 - l) * T0 + l * T1)
    (hy : ∀ c, 0 ≤ y c) (hMy : ∀ r, sr2b W w r ≤ ∑ c, sr2M W w r c * y c)
    (hNy : ∑ c, sr2Mix l N0 N1 c * y c ≤ T) : False := by
  refine sr2Dual_core (sr2M W w) (sr2Mix l N0 N1) (sr2b W w) y (sr2Mix l u0 u1) T hy
    (fun r => by
      simp only [sr2Mix]
      exact add_nonneg (mul_nonneg (by linarith) (hu0 r)) (mul_nonneg hl0 (hu1 r)))
    hMy hNy (fun c => ?_) ?_
  · have e : ∑ r, sr2Mix l u0 u1 r * sr2M W w r c =
        (1 - l) * ∑ r, u0 r * sr2M W w r c + l * ∑ r, u1 r * sr2M W w r c := by
      simp only [sr2Mix, Fin.sum_univ_three]; ring
    rw [e]; simp only [sr2Mix]
    nlinarith [mul_le_mul_of_nonneg_left (hcol0 c) (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left (hcol1 c) hl0]
  · have e : ∑ r, sr2Mix l u0 u1 r * sr2b W w r =
        (1 - l) * ∑ r, u0 r * sr2b W w r + l * ∑ r, u1 r * sr2b W w r := by
      simp only [sr2Mix, Fin.sum_univ_three]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hval0.le (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left hval1.le hl0]

noncomputable def sr2Tstar (C θ h credit : ℝ) (verts : List (ℝ × ℝ × ℝ)) (v : ℝ) : ℝ :=
  C * (verts.map fun x => x.1 + v * x.2.1 + θ * x.2.2).foldr max 0 - θ * h * v - credit

private theorem sr2Fold_convex (L : List (ℝ × ℝ × ℝ)) (θ v0 v1 l : ℝ) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    (L.map fun x => x.1 + ((1 - l) * v0 + l * v1) * x.2.1 + θ * x.2.2).foldr max 0 ≤
      (1 - l) * (L.map fun x => x.1 + v0 * x.2.1 + θ * x.2.2).foldr max 0 +
      l * (L.map fun x => x.1 + v1 * x.2.1 + θ * x.2.2).foldr max 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.foldr_cons]
    set m0 := (L.map fun x => x.1 + v0 * x.2.1 + θ * x.2.2).foldr max 0
    set m1 := (L.map fun x => x.1 + v1 * x.2.1 + θ * x.2.2).foldr max 0
    have h1l : 0 ≤ 1 - l := by linarith
    apply max_le
    · have a0 := mul_le_mul_of_nonneg_left (le_max_left (x.1 + v0 * x.2.1 + θ * x.2.2) m0) h1l
      have a1 := mul_le_mul_of_nonneg_left (le_max_left (x.1 + v1 * x.2.1 + θ * x.2.2) m1) hl0
      nlinarith
    · have a0 := mul_le_mul_of_nonneg_left (le_max_right (x.1 + v0 * x.2.1 + θ * x.2.2) m0) h1l
      have a1 := mul_le_mul_of_nonneg_left (le_max_right (x.1 + v1 * x.2.1 + θ * x.2.2) m1) hl0
      linarith

/-- `T*` is convex (only the inequality at a convex combination is needed). -/
theorem sr2Tstar_convex (C θ h credit : ℝ) (verts : List (ℝ × ℝ × ℝ)) (hC : 0 ≤ C)
    (v0 v1 l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    sr2Tstar C θ h credit verts ((1 - l) * v0 + l * v1) ≤
      (1 - l) * sr2Tstar C θ h credit verts v0 + l * sr2Tstar C θ h credit verts v1 := by
  unfold sr2Tstar
  have := mul_le_mul_of_nonneg_left (sr2Fold_convex verts θ v0 v1 l hl0 hl1) hC
  nlinarith

end Sr2Rows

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
# W21 bridge: interval soundness of W20's `planes` / `valid` (ModSr2CapDualSound)

`sr2DS_valid_sound`: if `planes nI WI = some M` and `valid wI M cap v₀ v₁ v₂ = true`, then for
every real `W ∈ WI`, `N ∈ nI` (with `N > 0`), `w ≥ wI.lo`, `T* ≤ cap.hi` the multiplier
`u = v/unitZ` is nonnegative, satisfies `uᵀM(N) ≤ w` columnwise (`sr2M`) and
`T* < uᵀb(N)` (`sr2b`).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2DualSound

/-- A real triple in a `V3` of intervals. -/
def sr2DSmem (I : V3) (x : Fin 3 → ℝ) : Prop := I.i0.mem (x 0) ∧ I.i1.mem (x 1) ∧ I.i2.mem (x 2)

private theorem sr2DS_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2DS_mem_isub {n : ℤ} {I : SrIval} {x : ℝ} (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := by
  obtain ⟨h1, h2⟩ := h
  simp only [isub, mem]; push_cast
  constructor <;> nlinarith

/-- One row of `planes`: upper bounds on the entries, lower bound on the right side. -/
theorem sr2DS_planeRow {Wk Wi Wj nk ni nj : SrIval} {wk wi wj xk xi xj : ℝ}
    (hWk : Wk.mem wk) (hWi : Wi.mem wi) (hWj : Wj.mem wj) (hnk : nk.mem xk) (hni : ni.mem xi)
    (hnj : nj.mem xj) {r : ℤ × ℤ × ℤ × ℤ} (h : planeRow Wk Wi Wj nk ni nj = some r) :
    max (2 - wi - wj) (((wi - wk) * xj + (wj - wk) * xi) / xk) * (srTick : ℝ) ≤ (r.1 : ℝ) ∧
    (wj - wi) * (srTick : ℝ) ≤ (r.2.1 : ℝ) ∧ (wi - wj) * (srTick : ℝ) ≤ (r.2.2.1 : ℝ) ∧
    (r.2.2.2 : ℝ) ≤ (wi * xj + wj * xi) * (srTick : ℝ) := by
  unfold planeRow at h
  set x := add (mul (sub Wi Wk) nj) (mul (sub Wj Wk) ni)
  have hx : x.mem ((wi - wk) * xj + (wj - wk) * xi) :=
    mem_add (mem_mul (mem_sub hWi hWk) hnj) (mem_mul (mem_sub hWj hWk) hni)
  cases hd : div x nk with
  | none => simp [hd] at h
  | some K =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
    have h' := Option.some.inj h
    subst h'
    obtain ⟨-, hK⟩ := mem_div hx hnk hd
    have h2 : (sub (isub 2 Wi) Wj).mem (2 - wi - wj) := by
      have := mem_sub (sr2DS_mem_isub (n := 2) hWi) hWj; push_cast at this; exact this
    refine ⟨?_, (mem_sub hWj hWi).2, (mem_sub hWi hWj).2,
      (mem_add (mem_mul hWi hnj) (mem_mul hWj hni)).1⟩
    simp only
    push_cast
    rw [max_mul_of_nonneg _ _ sr2DS_T.le]
    exact max_le_max h2.2 hK.2

/-- Column step of `valid`. -/
theorem sr2DS_col {U T v0 v1 v2 e0 e1 e2 m0 m1 m2 L wc : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (h0 : e0 * T ≤ m0) (h1 : e1 * T ≤ m1)
    (h2 : e2 * T ≤ m2) (hc : v0 * m0 + v1 * m1 + v2 * m2 ≤ U * L) (hL : L ≤ wc * T) :
    ∑ r : Fin 3, ![v0 / U, v1 / U, v2 / U] r * ![e0, e1, e2] r ≤ wc := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_le_mul_iff_of_pos_right (mul_pos hU hT)]
  have e : (v0 / U * e0 + v1 / U * e1 + v2 / U * e2) * (U * T) =
      v0 * (e0 * T) + v1 * (e1 * T) + v2 * (e2 * T) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h0 hv0, mul_le_mul_of_nonneg_left h1 hv1,
    mul_le_mul_of_nonneg_left h2 hv2, mul_le_mul_of_nonneg_left hL hU.le]

/-- Right-side step of `valid`. -/
theorem sr2DS_rhs {U T v0 v1 v2 e0 e1 e2 m0 m1 m2 capHi Ts : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (h0 : m0 ≤ e0 * T) (h1 : m1 ≤ e1 * T)
    (h2 : m2 ≤ e2 * T) (hc : U * capHi < v0 * m0 + v1 * m1 + v2 * m2) (hTs : Ts * T ≤ capHi) :
    Ts < ∑ r : Fin 3, ![v0 / U, v1 / U, v2 / U] r * ![e0, e1, e2] r := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_lt_mul_iff_of_pos_right (mul_pos hU hT)]
  have e : (v0 / U * e0 + v1 / U * e1 + v2 / U * e2) * (U * T) =
      v0 * (e0 * T) + v1 * (e1 * T) + v2 * (e2 * T) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h0 hv0, mul_le_mul_of_nonneg_left h1 hv1,
    mul_le_mul_of_nonneg_left h2 hv2, mul_le_mul_of_nonneg_left hTs hU.le]

set_option maxHeartbeats 1600000 in
/-- **Soundness of `planes` + `valid`.** -/
theorem sr2DS_valid_sound {nI WI wI : V3} {M : Rows} {cap : SrIval} {v0 v1 v2 : ℤ}
    {N W w : Fin 3 → ℝ} {Ts : ℝ}
    (hN : sr2DSmem nI N) (hW : sr2DSmem WI W)
    (hw : (wI.i0.lo : ℝ) ≤ w 0 * srTick ∧ (wI.i1.lo : ℝ) ≤ w 1 * srTick ∧
      (wI.i2.lo : ℝ) ≤ w 2 * srTick)
    (hTs : Ts * srTick ≤ (cap.hi : ℝ))
    (hM : planes nI WI = some M) (hv : valid wI M cap v0 v1 v2 = true) :
    let u : Fin 3 → ℝ := ![(v0 : ℝ) / unitZ, (v1 : ℝ) / unitZ, (v2 : ℝ) / unitZ]
    (∀ r, 0 ≤ u r) ∧ (∀ c, ∑ r, u r * sr2M W N r c ≤ w c) ∧ Ts < ∑ r, u r * sr2b W N r := by
  intro u
  obtain ⟨hN0, hN1, hN2⟩ := hN
  obtain ⟨hW0, hW1, hW2⟩ := hW
  unfold planes at hM
  cases h0 : planeRow WI.i0 WI.i1 WI.i2 nI.i0 nI.i1 nI.i2 with
  | none => simp [h0] at hM
  | some ra =>
  cases h1 : planeRow WI.i1 WI.i2 WI.i0 nI.i1 nI.i2 nI.i0 with
  | none => simp [h0, h1] at hM
  | some rb =>
  cases h2 : planeRow WI.i2 WI.i0 WI.i1 nI.i2 nI.i0 nI.i1 with
  | none => simp [h0, h1, h2] at hM
  | some rc =>
  simp only [h0, h1, h2, Option.bind_eq_bind, Option.bind_some] at hM
  have hM' := Option.some.inj hM
  subst hM'
  obtain ⟨a0, a1, a2, ar⟩ := sr2DS_planeRow hW0 hW1 hW2 hN0 hN1 hN2 h0
  obtain ⟨b1, b2, b0, br⟩ := sr2DS_planeRow hW1 hW2 hW0 hN1 hN2 hN0 h1
  obtain ⟨c2, c0, c1, cr⟩ := sr2DS_planeRow hW2 hW0 hW1 hN2 hN0 hN1 h2
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hc0⟩, hc1⟩, hc2⟩, hcap⟩ := hv
  have hU : (0 : ℝ) < unitZ := by norm_num [unitZ]
  have hT := sr2DS_T
  have hv0' : (0 : ℝ) ≤ v0 := by exact_mod_cast hv0
  have hv1' : (0 : ℝ) ≤ v1 := by exact_mod_cast hv1
  have hv2' : (0 : ℝ) ≤ v2 := by exact_mod_cast hv2
  have hc0' : (v0 : ℝ) * ra.1 + v1 * rb.2.2.1 + v2 * rc.2.1 ≤ unitZ * wI.i0.lo := by
    exact_mod_cast hc0
  have hc1' : (v0 : ℝ) * ra.2.1 + v1 * rb.1 + v2 * rc.2.2.1 ≤ unitZ * wI.i1.lo := by
    exact_mod_cast hc1
  have hc2' : (v0 : ℝ) * ra.2.2.1 + v1 * rb.2.1 + v2 * rc.1 ≤ unitZ * wI.i2.lo := by
    exact_mod_cast hc2
  have hcap' : (unitZ : ℝ) * cap.hi < v0 * ra.2.2.2 + v1 * rb.2.2.2 + v2 * rc.2.2.2 := by
    exact_mod_cast hcap
  obtain ⟨hw0, hw1, hw2⟩ := hw
  refine ⟨fun r => by fin_cases r <;> simp [u] <;> positivity, fun c => ?_, ?_⟩
  · fin_cases c
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a0) (by simpa [sr2M] using b0)
        (by simpa [sr2M] using c0) hc0' hw0
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a1) (by simpa [sr2M] using b1)
        (by simpa [sr2M] using c1) hc1' hw1
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a2) (by simpa [sr2M] using b2)
        (by simpa [sr2M] using c2) hc2' hw2
  · exact sr2DS_rhs hU hT hv0' hv1' hv2' (by simpa [sr2b] using ar) (by simpa [sr2b] using br)
      (by simpa [sr2b] using cr) hcap' hTs

end Sr2DualSound

end Modular
end APSPResearch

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
# W21 §3: hull cover, the interval `[v₋, v₊]` and bound (4) (ModSr2CapSound3)

* `sr2Sector_cover`: in a sector `t ∈ [t_j, t_k]` of the simplex (ratio of the last two
  coordinates) a point lies in the hull of the two cut points and the two edge points, or in
  the hull of the two cut points and the axis point (stated for linear functionals).
* `sr2Hull_lin`: a linear functional bounded at the vertices of a convex combination.
* `sr2Perp_minus` / `sr2Perp_plus`: the perpendicular projection `hv − h_vec·(L − K)` is `≤ 0`
  at `v ≤ v₋` and `≥ 0` at `v ≥ v₊` (vertex form of the endpoint tests).
* `sr2Perp_zero`: the intermediate zero (continuity, IVT).
* `sr2Bound4_Q`, `sr2Bound4_z`: bound (4), `ε P_{P*}/(G b*) ≥ uR − F` and `z² ≥ f`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Hull

/-- The simplex point with first coordinate `p` and ratio `t` of the last two coordinates. -/
def sr2V (t p : ℝ) : Fin 3 → ℝ := ![p, (1 - p) * t, (1 - p) * (1 - t)]

/-- The linear functional `a·x`. -/
def sr2Dot (a x : Fin 3 → ℝ) : ℝ := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

theorem sr2Dot_V (a : Fin 3 → ℝ) (t p : ℝ) :
    sr2Dot a (sr2V t p) = a 0 * p + a 1 * ((1 - p) * t) + a 2 * ((1 - p) * (1 - t)) := by
  simp [sr2Dot, sr2V]

/-- Two-point convex combination bound. -/
private theorem sr2_cc {x y c θ : ℝ} (hx : x ≤ c) (hy : y ≤ c) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ * x + (1 - θ) * y ≤ c := by nlinarith

set_option maxHeartbeats 800000 in
theorem sr2Sector_cover {tj tk cj ck t l0 : ℝ} (htj : tj < tk) (hcj0 : 0 ≤ cj) (hcj1 : cj < 1)
    (hck0 : 0 ≤ ck) (hck1 : ck < 1) (ht0 : tj ≤ t) (ht1 : t ≤ tk) (hl0 : 0 ≤ l0) (hl1 : l0 ≤ 1) :
    (∀ (a : Fin 3 → ℝ) (c : ℝ), sr2Dot a (sr2V tj cj) ≤ c → sr2Dot a (sr2V tk ck) ≤ c →
        sr2Dot a (sr2V tj 0) ≤ c → sr2Dot a (sr2V tk 0) ≤ c → sr2Dot a (sr2V t l0) ≤ c) ∨
    (∀ (a : Fin 3 → ℝ) (c : ℝ), sr2Dot a (sr2V tj cj) ≤ c → sr2Dot a (sr2V tk ck) ≤ c →
        sr2Dot a ![1, 0, 0] ≤ c → sr2Dot a (sr2V t l0) ≤ c) := by
  -- the crossing point `Q = ν V(t_j, c_j) + (1 − ν) V(t_k, c_k)` has ratio `t`
  set α := (1 - cj) * (t - tj)
  set β := (1 - ck) * (tk - t)
  have hα : 0 ≤ α := mul_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ β := mul_nonneg (by linarith) (by linarith)
  have hαβ : 0 < α + β := by
    rcases eq_or_lt_of_le hα with h | h
    · have : t = tj ∨ cj = 1 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · right; linarith
        · left; linarith
      rcases this with h' | h'
      · simp only [β, h']; nlinarith
      · exact absurd h' hcj1.ne
    · linarith
  set ν := β / (α + β)
  have hν0 : 0 ≤ ν := div_nonneg hβ hαβ.le
  have hν1 : ν ≤ 1 := by rw [div_le_one hαβ]; linarith
  set q0 := ν * cj + (1 - ν) * ck
  have hq0 : 0 ≤ q0 := by positivity
  have hq1 : q0 < 1 := by
    have : q0 ≤ max cj ck := by
      have := le_max_left cj ck; have := le_max_right cj ck; nlinarith
    exact this.trans_lt (max_lt hcj1 hck1)
  -- the ratio condition `ν(1−c_j)(t_j − t) + (1−ν)(1−c_k)(t_k − t) = 0`
  have hrat : ν * (1 - cj) * (tj - t) + (1 - ν) * (1 - ck) * (tk - t) = 0 := by
    have h1ν : 1 - ν = α / (α + β) := by simp only [ν]; field_simp; ring
    rw [h1ν]; simp only [ν, α, β]; field_simp; ring
  -- `a·Q` as a combination
  have hQ : ∀ a : Fin 3 → ℝ, ν * sr2Dot a (sr2V tj cj) + (1 - ν) * sr2Dot a (sr2V tk ck) =
      q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) := by
    intro a; simp only [sr2Dot_V, q0]
    have : ν * (1 - cj) * tj + (1 - ν) * (1 - ck) * tk =
        (ν * (1 - cj) + (1 - ν) * (1 - ck)) * t := by linarith
    linear_combination (a 1 - a 2) * this
  -- the edge point `V(t, 0)` as a combination
  set μ := (tk - t) / (tk - tj)
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
  have hμ1 : μ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hE : ∀ a : Fin 3 → ℝ, μ * sr2Dot a (sr2V tj 0) + (1 - μ) * sr2Dot a (sr2V tk 0) =
      a 1 * t + a 2 * (1 - t) := by
    intro a; have : tk - tj ≠ 0 := by linarith
    simp only [sr2Dot_V, μ]; field_simp; ring
  have hL : ∀ a : Fin 3 → ℝ, sr2Dot a (sr2V t l0) = l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) := by
    intro a; rw [sr2Dot_V]; ring
  rcases le_total l0 q0 with hlq | hlq
  · left
    intro a c h1 h2 h3 h4
    have hQc : q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) ≤ c := by
      rw [← hQ]; exact sr2_cc h1 h2 hν0 hν1
    have hEc : a 1 * t + a 2 * (1 - t) ≤ c := by rw [← hE]; exact sr2_cc h3 h4 hμ0 hμ1
    rw [hL]
    rcases eq_or_lt_of_le hq0 with hq | hq
    · have : l0 = 0 := le_antisymm (hq ▸ hlq) hl0
      rw [this]; linarith
    · -- `ℓ = (l0/q0) Q + (1 − l0/q0) V(t,0)`
      set θ := l0 / q0
      have hθ0 : 0 ≤ θ := div_nonneg hl0 hq.le
      have hθ1 : θ ≤ 1 := by rw [div_le_one hq]; exact hlq
      have e : l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) =
          θ * (q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t))) +
          (1 - θ) * (a 1 * t + a 2 * (1 - t)) := by
        simp only [θ]; field_simp; ring
      rw [e]; exact sr2_cc hQc hEc hθ0 hθ1
  · right
    intro a c h1 h2 h3
    have hQc : q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) ≤ c := by
      rw [← hQ]; exact sr2_cc h1 h2 hν0 hν1
    have h3' : a 0 ≤ c := by simpa [sr2Dot] using h3
    rw [hL]
    -- `ℓ = θ E₀ + (1 − θ) Q` with `θ = (l0 − q0)/(1 − q0)`
    set θ := (l0 - q0) / (1 - q0)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have e : l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) =
        θ * a 0 + (1 - θ) * (q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t))) := by
      have : (1 - q0) ≠ 0 := by linarith
      simp only [θ]; field_simp; ring
    rw [e]; exact sr2_cc h3' hQc hθ0 hθ1


end Sr2Hull

section Sr2Perp

/-- `Λ q ≤ max(0, C q)`-type step: `hv + Λq ≤ 0` from the two ends `Λ = 0`, `Λ = C`. -/
theorem sr2Lam_affine {a q Λ C : ℝ} (h0 : a ≤ 0) (hC : a + C * q ≤ 0) (hΛ0 : 0 ≤ Λ)
    (hΛC : Λ ≤ C) : a + Λ * q ≤ 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith
  · nlinarith

/-- With `L = Λx`, `K ≥ 0`, `∑K ≤ Λ(A + vZ*)`, `h_i ≤ M`,
`M ≥ 0`, `0 ≤ Λ ≤ C`, `h ≥ 0` and the vertex test `hv + C(−T + M(A + vZ*)) ≤ 0` at `v ≤ 0`,
the projection `hv − h_vec·(L − K)` is `≤ 0`. -/
theorem sr2Perp_minus (hvec x K : Fin 3 → ℝ) (h v Λ C M A Z : ℝ) (hh : 0 ≤ h) (hv : v ≤ 0)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z)) (hM0 : 0 ≤ M)
    (hM : ∀ i, hvec i ≤ M) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ C)
    (htest : h * v + C * (-sr2Dot hvec x + M * (A + v * Z)) ≤ 0) :
    h * v - (sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K) ≤ 0 := by
  have hK' : sr2Dot hvec K ≤ M * (K 0 + K 1 + K 2) := by
    simp only [sr2Dot]
    nlinarith [mul_le_mul_of_nonneg_right (hM 0) (hK 0), mul_le_mul_of_nonneg_right (hM 1) (hK 1),
      mul_le_mul_of_nonneg_right (hM 2) (hK 2)]
  have hL : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have := sr2Lam_affine (a := h * v) (q := -sr2Dot hvec x + M * (A + v * Z)) (by nlinarith)
    htest hΛ0 hΛC
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left hKs hM0]

/-- **The endpoint `v₊`**: with `−h_i ≤ r`, `r ≥ 0` and the vertex test
`hv − C(T + r(A + vZ*)) ≥ 0` at `v ≥ 0`, the projection is `≥ 0`. -/
theorem sr2Perp_plus (hvec x K : Fin 3 → ℝ) (h v Λ C r A Z : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z)) (hr0 : 0 ≤ r)
    (hr : ∀ i, -hvec i ≤ r) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ C)
    (htest : 0 ≤ h * v - C * (sr2Dot hvec x + r * (A + v * Z))) :
    0 ≤ h * v - (sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K) := by
  have hK' : -(r * (K 0 + K 1 + K 2)) ≤ sr2Dot hvec K := by
    simp only [sr2Dot]
    nlinarith [mul_le_mul_of_nonneg_right (hr 0) (hK 0), mul_le_mul_of_nonneg_right (hr 1) (hK 1),
      mul_le_mul_of_nonneg_right (hr 2) (hK 2)]
  have hL : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have := sr2Lam_affine (a := -(h * v)) (q := sr2Dot hvec x + r * (A + v * Z)) (by nlinarith)
    (by linarith) hΛ0 hΛC
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left hKs hr0]

/-- The vertex form of the `v₋` test: `v (h + CMZ*) ≤ C(T − MA)` with a positive denominator. -/
theorem sr2Vminus_test {h v C M A Z T : ℝ} (hd : 0 < h + C * M * Z)
    (hv : v ≤ C * (T - M * A) / (h + C * M * Z)) :
    h * v + C * (-T + M * (A + v * Z)) ≤ 0 := by
  rw [le_div_iff₀ hd] at hv; nlinarith

/-- The vertex form of the `v₊` test. -/
theorem sr2Vplus_test {h v C r A Z T : ℝ} (hd : 0 < h - C * r * Z)
    (hv : C * (T + r * A) / (h - C * r * Z) ≤ v) :
    0 ≤ h * v - C * (T + r * (A + v * Z)) := by
  rw [div_le_iff₀ hd] at hv; nlinarith

/-- **The intermediate zero** of a continuous projection with the endpoint signs. -/
theorem sr2Perp_zero {φ : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi) (hc : ContinuousOn φ (Set.Icc lo hi))
    (hlo : φ lo ≤ 0) (hhi : 0 ≤ φ hi) : ∃ v ∈ Set.Icc lo hi, φ v = 0 :=
  intermediate_value_Icc hle hc ⟨hlo, hhi⟩


/-- **Bound (4), second half**: `z² ≥ f` for `z = |P_{P*}|/(s₁|P|)`. -/
theorem sr2Bound4_z {pp Pn2 ε bs u G s1 R F f : ℝ} (hPn : 0 < Pn2) (hbs : 0 < bs) (hu : 0 < u)
    (hG : 0 < G) (hs1 : 0 < s1) (hε : ε = 1 ∨ ε = -1)
    (hP : Pn2 ≤ bs * (ε * u * pp)) (hQ : u * R - F ≤ ε * pp / (G * bs))
    (hf : f ≤ G / s1 ^ 2 * (R - F / u)) (hf0 : 0 < f) :
    f ≤ pp ^ 2 / (s1 ^ 2 * Pn2) := by
  have hεpp : bs * u * s1 ^ 2 * f ≤ ε * pp := by
    have h1 : G * bs * (u * R - F) ≤ ε * pp := by
      rw [le_div_iff₀ (by positivity)] at hQ; linarith
    have h2 : s1 ^ 2 * f ≤ G * (R - F / u) := by
      have : G / s1 ^ 2 * (R - F / u) * s1 ^ 2 = G * (R - F / u) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ s1 ^ 2)]
    have h3 : u * (R - F / u) = u * R - F := by field_simp
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ bs * u)
    calc bs * u * s1 ^ 2 * f = bs * u * (s1 ^ 2 * f) := by ring
      _ ≤ bs * u * (G * (R - F / u)) := this
      _ = G * bs * (u * (R - F / u)) := by ring
      _ = G * bs * (u * R - F) := by rw [h3]
      _ ≤ ε * pp := h1
  have hεpp0 : 0 < ε * pp := lt_of_lt_of_le (by positivity) hεpp
  have hsq : pp ^ 2 = (ε * pp) ^ 2 := by rcases hε with h | h <;> rw [h] <;> ring
  rw [le_div_iff₀ (by positivity), hsq]
  have : Pn2 * (s1 ^ 2 * f) ≤ bs * (ε * u * pp) * (s1 ^ 2 * f) :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  nlinarith
end Sr2Perp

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
# W21 interval soundness, part B: helpers, `region` and `tangent` (ModSr2CapIvBBase)

* Membership helpers for the `Sr2Cap` interval operations (prefix `sr2IvB_`).
* `sr2IvHull xs x`: `x` lies in every closed half space `a·y ≤ c` containing the real points
  `xs` (the form produced by `sr2Sector_cover` and `sr2Hull_lin`).
* `sr2IvB_region`: the intervals of `region cuts sign a b` enclose the real points
  `sr2IvRegion cuts sign a b`: the cut vertices `sr2V (j/n) (cut_j/1000)` for `j = a..b`,
  followed by `sr2V (a/n) 0, sr2V (b/n) 0` (`sign = 1`) or `![1,0,0]` (otherwise).
* `sr2IvB_tangent`: `tangent box du dv pts = some (box', pts')` changes only `B` and `C`;
  with `δ_i = (du/1000)·pd_i + (dv/1000)·hd_i` it encloses `B_i + δ_i > 0`,
  `ω_i = (B_i − δ_i)/(B_i + δ_i) > 0`, the new `C ≥ C + (du/1000)²R + (dv/1000)²h` (a point),
  and the vertices `x_i / ω_i`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBBase

theorem sr2IvB_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2IvB_mem_ofQ {a b : ℤ} (hb : 0 < b) : (ofQ a b).mem ((a : ℝ) / (b : ℝ)) :=
  mem_ofDiv hb

theorem sr2IvB_mem_ofI (n : ℤ) : (ofI n).mem (n : ℝ) := mem_ofInt n

theorem sr2IvB_mem_addI {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (addI I n).mem (x + n) := by
  obtain ⟨h1, h2⟩ := h
  simp only [addI, mem]; push_cast
  constructor <;> nlinarith

theorem sr2IvB_mem_isub {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := sr2DS_mem_isub h

theorem sr2IvB_mem_divN {I : SrIval} {x : ℝ} {b : ℤ} (hb : 0 < b) (h : I.mem x) :
    (divN I b).mem (x / b) := by
  have := mem_divInt (J := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩) (b := b) h
    (by simp [divInt, hb])
  exact this.2


/-- The value of a point interval at its lower end. -/
theorem sr2IvB_mem_loVal {I : SrIval} (h : I.lo = I.hi) : I.mem I.loVal := by
  simp only [mem, loVal, div_mul_cancel₀ _ sr2IvB_T.ne', le_refl, true_and]
  exact_mod_cast h.le

theorem sr2IvB_loVal_le {I : SrIval} {x : ℝ} (h : I.mem x) : I.loVal ≤ x := mem_loVal_le h
theorem sr2IvB_le_hiVal {I : SrIval} {x : ℝ} (h : I.mem x) : x ≤ I.hiVal := mem_le_hiVal h

theorem sr2IvB_loVal_mul (I : SrIval) : I.loVal * srTick = I.lo := by
  simp only [loVal, div_mul_cancel₀ _ sr2IvB_T.ne']


/-- `x ≤ y` through `x·T ≤ m ≤ y·T`. -/
theorem sr2IvB_le_of_tick {x y : ℝ} {m : ℝ} (h1 : x * srTick ≤ m) (h2 : m ≤ y * srTick) :
    x ≤ y := le_of_mul_le_mul_right (h1.trans h2) sr2IvB_T


private theorem sr2IvB_foldl_max_ge (Is : List SrIval) (m : ℤ) :
    m ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem sr2IvB_foldl_max_mem (Is : List SrIval) (m : ℤ) {J : SrIval} (hJ : J ∈ Is) :
    J.hi ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h; exact (le_max_right _ _).trans (sr2IvB_foldl_max_ge _ _)
    · exact ih _ h

theorem sr2IvB_posMaxL_nonneg (Is : List SrIval) : 0 ≤ (posMaxL Is).loVal := by
  have : (0 : ℤ) ≤ (posMaxL Is).lo := sr2IvB_foldl_max_ge Is 0
  exact div_nonneg (by exact_mod_cast this) sr2IvB_T.le

theorem sr2IvB_posMaxL_ge {Is : List SrIval} {J : SrIval} (hJ : J ∈ Is) {x : ℝ} (hx : J.mem x) :
    x ≤ (posMaxL Is).loVal := by
  have h1 : J.hi ≤ (posMaxL Is).lo := sr2IvB_foldl_max_mem Is 0 hJ
  have h2 : (J.hi : ℝ) ≤ (posMaxL Is).lo := by exact_mod_cast h1
  exact sr2IvB_le_of_tick hx.2 (by rw [sr2IvB_loVal_mul]; exact h2)

/-- Values of `minLo`: a point below every lower end. -/
private theorem sr2IvB_foldl_min_le (Is : List SrIval) (m : ℤ) :
    Is.foldl (fun m I => min m I.lo) m ≤ m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

private theorem sr2IvB_foldl_min_mem (Is : List SrIval) (m : ℤ) {J : SrIval} (hJ : J ∈ Is) :
    Is.foldl (fun m I => min m I.lo) m ≤ J.lo := by
  induction Is generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h; exact (sr2IvB_foldl_min_le _ _).trans (min_le_right _ _)
    · exact ih _ h

theorem sr2IvB_minLo_pt (a : SrIval) (l : List SrIval) : (minLo a l).lo = (minLo a l).hi := rfl

theorem sr2IvB_minLo_le_a (a : SrIval) (l : List SrIval) : (minLo a l).lo ≤ a.lo :=
  sr2IvB_foldl_min_le l a.lo

theorem sr2IvB_minLo_le_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    (minLo a l).lo ≤ J.lo := sr2IvB_foldl_min_mem l a.lo hJ

/-- A real above the lower end of an interval is above `(minLo a l).loVal`. -/
theorem sr2IvB_minLo_le {a : SrIval} {l : List SrIval} {x : ℝ} (hx : a.mem x) :
    (minLo a l).loVal ≤ x := by
  have h1 : ((minLo a l).lo : ℝ) ≤ a.lo := by exact_mod_cast sr2IvB_minLo_le_a a l
  exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hx.1

theorem sr2IvB_minLo_le' {a : SrIval} {l : List SrIval} {J : SrIval} (hJ : J ∈ l) {x : ℝ}
    (hx : J.mem x) : (minLo a l).loVal ≤ x := by
  have h1 : ((minLo a l).lo : ℝ) ≤ J.lo := by exact_mod_cast sr2IvB_minLo_le_mem a l hJ
  exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hx.1

/-- `lower I` encloses its own lower end and lies below every enclosed real. -/
theorem sr2IvB_lower_le {I : SrIval} {x : ℝ} (hx : I.mem x) : (lower I).loVal ≤ x :=
  show I.loVal ≤ x from mem_loVal_le hx

theorem sr2IvB_lower_mem (I : SrIval) : (lower I).mem (lower I).loVal :=
  sr2IvB_mem_loVal rfl

theorem sr2IvB_upper_ge {I : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (upper I).loVal :=
  show x ≤ I.hiVal from mem_le_hiVal hx

/-! ## Convex hulls in half-space form -/

/-- `x` lies in every closed half space containing the points `xs`. -/
def sr2IvHull (xs : List (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Prop :=
  ∀ (a : Fin 3 → ℝ) (c : ℝ), (∀ y ∈ xs, sr2Dot a y ≤ c) → sr2Dot a x ≤ c



/-- Coordinatewise scaling maps hulls to hulls. -/
theorem sr2IvHull_scale {xs : List (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : sr2IvHull xs x)
    (w : Fin 3 → ℝ) :
    sr2IvHull (xs.map fun y i => y i / w i) (fun i => x i / w i) := by
  intro a c h
  have e : ∀ y : Fin 3 → ℝ, sr2Dot a (fun i => y i / w i) = sr2Dot (fun i => a i / w i) y := by
    intro y; simp only [sr2Dot]; ring
  rw [e]
  refine hx _ c fun y hy => ?_
  rw [← e]
  exact h _ (List.mem_map.mpr ⟨y, hy, rfl⟩)

/-- Enclosed real vertices: `sr2DSmem` pointwise along the two lists. -/
abbrev sr2IvPts (Is : List V3) (xs : List (Fin 3 → ℝ)) : Prop := List.Forall₂ sr2DSmem Is xs

/-! ## `region` -/

/-- The real vertices of `region cuts sign a b`. -/
noncomputable def sr2IvRegion (cuts : List ℤ) (sign : ℤ) (a b : ℕ) : List (Fin 3 → ℝ) :=
  (List.range (b + 1 - a)).map (fun k =>
      sr2V (((a + k : ℕ) : ℝ) / ((cuts.length : ℝ) - 1)) ((cuts.getD (a + k) 0 : ℝ) / 1000)) ++
    (if sign = 1 then [sr2V ((a : ℝ) / ((cuts.length : ℝ) - 1)) 0,
        sr2V ((b : ℝ) / ((cuts.length : ℝ) - 1)) 0]
      else [![1, 0, 0]])

theorem sr2IvB_vertex_mem {p t : SrIval} {pr tr : ℝ} (hp : p.mem pr) (ht : t.mem tr) :
    sr2DSmem ⟨p, mul (isub 1 p) t, mul (isub 1 p) (isub 1 t)⟩ (sr2V tr pr) := by
  have h1 := sr2IvB_mem_isub 1 hp
  have h2 := sr2IvB_mem_isub 1 ht
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simpa [sr2V] using hp
  · simpa [sr2V] using mem_mul h1 ht
  · simpa [sr2V] using mem_mul h1 h2

theorem sr2IvB_region (cuts : List ℤ) (sign : ℤ) (a b : ℕ) (hlen : 2 ≤ cuts.length) :
    sr2IvPts (region cuts sign a b) (sr2IvRegion cuts sign a b) := by
  have hn : (0 : ℤ) < (cuts.length : ℤ) - 1 := by omega
  have hnr : (((cuts.length : ℤ) - 1 : ℤ) : ℝ) = (cuts.length : ℝ) - 1 := by push_cast; ring
  have ht : ∀ j : ℕ, (ofQ (j : ℤ) ((cuts.length : ℤ) - 1)).mem ((j : ℝ) / ((cuts.length : ℝ) - 1)) := by
    intro j
    have := sr2IvB_mem_ofQ (a := (j : ℤ)) hn
    rw [hnr] at this; exact_mod_cast this
  unfold region sr2IvRegion
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro k _
    have hc := sr2IvB_mem_ofQ (a := cuts.getD (a + k) 0) (b := 1000) (by norm_num)
    push_cast at hc
    have := sr2IvB_vertex_mem hc (ht (a + k))
    push_cast at this ⊢
    exact this
  · split_ifs
    · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · have := sr2IvB_vertex_mem (sr2IvB_mem_ofI 0) (ht a); push_cast at this; exact this
      · have := sr2IvB_vertex_mem (sr2IvB_mem_ofI 0) (ht b); push_cast at this; exact this
    · refine List.Forall₂.cons ⟨?_, ?_, ?_⟩ List.Forall₂.nil
      · simpa using sr2IvB_mem_ofI 1
      · simpa using sr2IvB_mem_ofI 0
      · simpa using sr2IvB_mem_ofI 0

end Sr2IvBBase

end Modular
end APSPResearch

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
# W22 — Hemisphere comparison across independent further centers (ModSr2Hemi)

## Form consumed by W21 (cap soundness)

Fix the *base* data: a CAT(0) cone `W` (`T : ConeData W`, `hW : CATZero W`) with prices
`H : SpectralPlacementPrices ℂ W`, a unit opposite pair `(up, um)` (the horizontal line), a parallel
triple `w` with horizontal coordinates `(-z/2, 0, z/2)` relative to `w 1` (`hcoord`), `z > 0`, and
`H.diagonal (2·w) ≤ 2` (`hscale2`, supplied by `sr_zt_logPrices_scale` when `W` is a tangent cone).

* `Sr2HemiDom T hW H up um w z F` — a flat triangle `F : Fin 3 → ℝ³` with `F 1 = 0`,
  `F 0 0 = -z/2`, `F 2 0 = z/2` is *dominated by the base*: for all horizontal shifts `σ, δ`,
  `meanWidth (F ∪ {δ e₀}) ≤ H.diagonal (shift_σ w ∪ {shift_{σ+δ} (w 1)})`.
* `sr2Hemi_zeta` (**main result**): there is ONE `ζ : ℝ` such that **every** dominated
  triangle `F` satisfies `|srPhi l₀ l₁ l₂ z - ζ| ≤ 2 - (l₀ + l₁ + l₂)` with
  `l₀ = dist (F 1) (F 2)`, `l₁ = dist (F 0) (F 2)`, `l₂ = dist (F 0) (F 1)`.
  No nonemptiness hypothesis; the quantifier is over all dominated triangles at once, so contacts
  from different routes / different further centers share the same `ζ`.
* Sources of dominated triangles:
  - `sr2Hemi_dom_chord`: a chord contact at a differentiability point of `[w i, w j]` inside `W`
    (the contact of the existing `sr_hemisphere_pair_bound`), with side lengths the log distances.
  - `sr2Hemi_dom_log` (**further logarithms**): for any parallel center `p` of `W` and any price
    `Hp` on `TangentCone hW p` dominated by `H` under `log p` (e.g. from `zt_logPrices` /
    `sr_zt_logPrices_scale`), a triangle dominated by the *logged* base data
    `(Tp, Hp, ep, em, log p ∘ w)` — with `ep/em = log p (shift_{±1} p)` — is dominated by the
    original base data.  `sr2Hemi_log_setup` supplies all the hypotheses (opposite unit pair,
    parallel triple, same `hcoord`) at the new level, so this composes to any finite chain of
    centers, and different contacts may use different chains.
  - `sr2Hemi_dom_chord_log`: the one-step composite (recentre at a parallel `p`, then chord
    contact in the new cone), i.e. the §6 second route.
* `sr2Hemi_pair`: the pair bound `w₊(F) + w₋(G) ≤ 1` for any two dominated triangles
  (generalizes `sr_hemisphere_pair_bound`); `sr2Hemi_pair_len`: its side-length form.
* `sr2Hemi_zeta_routes`: the two-route corollary in pure side-length form (first-route chord
  contacts in `W` and second-route chord contacts after recentring at any parallel `p`).
* `sr2Hemi_tri_ineq`: the scaled triangle inequalities and `z ≤ l₁` for any triangle with the
  coordinate normalisation (generalizes `sr_contact_tri_ineq`), for `sr_angular_relaxation`.

The iterated tangent-cone laws (germs `h/t`, joint convexity in the limit) are supplied by the
library: `zt_logPrices` produces a full `SpectralPlacementPrices` on every tangent cone, and
`TangentCone.catZero` makes each tangent cone a CAT(0) cone again, so no new analysis is needed
for them. The baseline/increment argument (`B, B', P±`, `d → ∞`) is the proof of
`sr2Hemi_pair_core` (with `L` in place of `d` and `√L` as the far offset).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section Sr2Hemi

/-- A flat triangle `F` in `ℝ³` with horizontal coordinates `(-z/2, 0, z/2)` (and `F 1 = 0`)
whose shifted mean widths are dominated by the base prices of the shifted triples. -/
def Sr2HemiDom {W : Type} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (H : SpectralPlacementPrices ℂ W) (up um : W) (w : Fin 3 → W) (z : ℝ)
    (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  F 1 = 0 ∧ F 0 0 = -z / 2 ∧ F 2 0 = z / 2 ∧
    ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({F 0, F 1, F 2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)}

/-- Side lengths of a flat triangle: `l₀` opposite vertex 0, etc. -/
noncomputable def sr2HemiL0 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 1) (F 2)
noncomputable def sr2HemiL1 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 0) (F 2)
noncomputable def sr2HemiL2 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 0) (F 1)

set_option maxHeartbeats 1200000 in
theorem sr2Hemi_pair_core
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    (p0 p1 p2 q0 q1 q2 : EuclideanSpace ℝ (Fin 3)) (hp1 : p1 = 0) (hq1 : q1 = 0)
    (hmw1 : ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)})
    (hmw2 : ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)}) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _) ≤ 1 := by
  -- Bound the sum of shifted mean widths for all large `L` with `R = √L`, then let `L → ∞`.
  let fLHS : ℝ → ℝ := fun L =>
    (meanWidth (insert (-(2 * L) • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
        (Finset.insert_nonempty _ _) - 2 * L) +
    (meanWidth (insert ((2 * L + Real.sqrt L) • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
        (Finset.insert_nonempty _ _) - (2 * L + Real.sqrt L))
  have hlim_LHS : Tendsto fLHS atTop
      (𝓝 (srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
          srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _))) := by
    have h2L : Tendsto (fun L : ℝ => 2 * L) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have h2LR : Tendsto (fun L : ℝ => 2 * L + Real.sqrt L) atTop atTop :=
      h2L.atTop_add_atTop (Real.tendsto_sqrt_atTop)
    have hp1_lim : Tendsto (fun L : ℝ =>
        meanWidth (insert (-(2 * L) • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
          (Finset.insert_nonempty _ _) - 2 * L) atTop
        (𝓝 (srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _))) := by
      have h0p : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({p0, p1, p2} : Finset _) := by simp [hp1]
      have h := (sr_tendsto_halfWidthPos (T := {p0, p1, p2}) h0p).comp h2L
      refine h.congr fun L => ?_
      simp only [Function.comp_apply, srE0, neg_smul]
    have hp2_lim : Tendsto (fun L : ℝ =>
        meanWidth (insert ((2 * L + Real.sqrt L) • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
          (Finset.insert_nonempty _ _) - (2 * L + Real.sqrt L)) atTop
        (𝓝 (srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _))) := by
      have h0q : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({q0, q1, q2} : Finset _) := by simp [hq1]
      have h := (sr_tendsto_halfWidthNeg (T := {q0, q1, q2}) h0q).comp h2LR
      refine h.congr fun L => ?_
      simp only [Function.comp_apply, srE0]
    exact hp1_lim.add hp2_lim
  set Dmax := max (dist (w 0) (w 1) ^ 2) (dist (w 2) (w 1) ^ 2) + 1
  have hDmax : 0 < Dmax := by positivity
  let fRHS : ℝ → ℝ := fun L => 1 + 3 * Dmax / (2 * (Real.sqrt L - z / 2))
  have hlim_RHS : Tendsto fRHS atTop (𝓝 1) := by
    have hden : Tendsto (fun L : ℝ => 2 * (Real.sqrt L - z / 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun L : ℝ => 3 * Dmax / (2 * (Real.sqrt L - z / 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hlim_LHS hlim_RHS ?_
  filter_upwards [eventually_ge_atTop (max 1 ((z / 2 + 1) ^ 2))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set R := Real.sqrt L
  have hR_gt : z / 2 + 1 ≤ R := by
    have h1 : (z / 2 + 1) ^ 2 ≤ L := (le_max_right _ _).trans hL
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hRz : 0 < R - z / 2 := by linarith
  have hR2L : R ≤ 2 * L := by
    have hsq : R ^ 2 ≤ (2 * L) ^ 2 := by rw [Real.sq_sqrt hL0.le]; nlinarith
    nlinarith [Real.sqrt_nonneg L]
  -- Define the shifted point sets `Ap`, `Am`, `bm`, `bp'`.
  set Ap : Finset W := {srShift T hW up um L (w 0), srShift T hW up um L (w 1), srShift T hW up um L (w 2)}
  set Am : Finset W := {srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1), srShift T hW up um (-L) (w 2)}
  set bm : W := srShift T hW up um (-L) (w 1)
  set bp' : W := srShift T hW up um (L + R) (w 1)
  -- Step 1: Convexity at `t = 1/2` gives `H.diagonal (Ap ∪ Am) ≤ 2 * L + 1`.
  have hstep1 : H.diagonal (Ap ∪ Am) ≤ 2 * L + 1 := by
    let p : Fin 3 × Bool → W := fun ⟨a, _⟩ => T.scale 2 (w a)
    let q : Fin 3 × Bool → W := fun ⟨_, b⟩ => if b then T.scale (2 * L) up else T.scale (2 * L) um
    have hseg : ∀ x : Fin 3 × Bool,
        CATZero.segment hW (p x) (q x) (1 / 2) =
          if x.2 then srShift T hW up um L (w x.1) else srShift T hW up um (-L) (w x.1) := by
      rintro ⟨a, b⟩
      rw [T.segment_eq_add_scale hW _ _ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, T.scale_mul (by norm_num) (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, T.scale_one]
      cases b <;> simp only [q, ↓reduceIte, Bool.false_eq_true, srShift, ztHP, ConeData.translate]
      · rw [if_neg (by linarith : ¬ 0 ≤ -L), neg_neg, T.scale_one,
          T.scale_mul (by norm_num) (by linarith), show (1 / 2 : ℝ) * (2 * L) = L by ring]
      · rw [if_pos hL0.le, T.scale_one,
          T.scale_mul (by norm_num) (by linarith), show (1 / 2 : ℝ) * (2 * L) = L by ring]
    have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
      (SiteTensor.rawDiagonalJointConvexity ℂ) p (fun x => CATZero.segment hW (p x) (q x) (1 / 2)) q
      (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (fun x => by rw [dist_comm]; exact CATZero.segment_left hW (p x) (q x) (by norm_num))
      (fun x => CATZero.segment_right hW (p x) (q x) (by norm_num))
    rw [H.price_binaryDiagonal_eq, H.price_binaryDiagonal_eq, H.price_binaryDiagonal_eq] at hconv
    have himg_mid : Finset.univ.image (fun x => CATZero.segment hW (p x) (q x) (1 / 2)) = Ap ∪ Am := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, hseg, Finset.mem_union, Ap, Am,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; cases b <;> fin_cases a <;> simp
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
        · exact ⟨⟨0, true⟩, rfl⟩
        · exact ⟨⟨1, true⟩, rfl⟩
        · exact ⟨⟨2, true⟩, rfl⟩
        · exact ⟨⟨0, false⟩, rfl⟩
        · exact ⟨⟨1, false⟩, rfl⟩
        · exact ⟨⟨2, false⟩, rfl⟩
    have himg_p : Finset.univ.image p = {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, p, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, _⟩, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl | rfl) <;> exact ⟨⟨_, true⟩, rfl⟩
    have himg_q : Finset.univ.image q = {T.scale (2 * L) up, T.scale (2 * L) um} := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, q, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, b⟩, rfl⟩; cases b <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨0, true⟩, rfl⟩
        · exact ⟨⟨0, false⟩, rfl⟩
    have hdq : H.diagonal {T.scale (2 * L) up, T.scale (2 * L) um} = 4 * L := by
      rw [H.diagonal_pair]
      have hsq : dist (T.scale (2 * L) up) (T.scale (2 * L) um) ^ 2 = (4 * L) ^ 2 := by
        rw [T.dist_sq, T.normSq_scale (by linarith), T.normSq_scale (by linarith),
          T.pairing_scale (by linarith) (by linarith), hop.2, ← hop.1, hu1]; ring
      exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    rw [himg_mid, himg_p, himg_q, hdq] at hconv
    linarith
  -- Step 2: Triangle bound + intersecting submodularity on `Ap ∪ {bm, bp'}`.
  have hstep2 : H.diagonal (Ap ∪ {bm, bp'}) ≤ 2 * L + R + 3 * Dmax / (2 * (R - z / 2)) := by
    have hdb : dist bm bp' = 2 * L + R := by
      have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw 1) (hw 1) (-L) (L + R)
      rw [dist_self] at h
      have hsq : dist bm bp' ^ 2 = (2 * L + R) ^ 2 := by linarith
      exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    have htri : ∀ a : Fin 3,
        H.diagonal {bm, bp', srShift T hW up um L (w a)} ≤
          2 * L + R + Dmax / (2 * (R - z / 2)) := by
      intro a
      set δ := T.pairing up (w a) - T.pairing up (w 1)
      have hδ_le : |δ| ≤ z / 2 := by
        fin_cases a <;> simp only [δ, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · rw [hcoord.1, neg_div, abs_neg, abs_of_pos (by positivity)]
        · simp; positivity
        · rw [hcoord.2, abs_of_pos (by positivity)]
      have hda_le : dist (w a) (w 1) ^ 2 ≤ Dmax := by
        fin_cases a <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · exact (le_max_left _ _).trans (by linarith)
        · simp [dist_self]; positivity
        · exact (le_max_right _ _).trans (by linarith)
      have hu1_pos : 0 < 2 * L + δ := by linarith [(abs_le.mp hδ_le).1, hRz, hR2L]
      have hu2_pos : 0 < R - δ := by linarith [(abs_le.mp hδ_le).2, hRz]
      have hsq1 : dist (srShift T hW up um L (w a)) bm ≤ (2 * L + δ) + Dmax / (2 * (2 * L + δ)) := by
        have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw a) (hw 1) L (-L)
        have hle : dist (srShift T hW up um L (w a)) bm ^ 2 ≤ ((2 * L + δ) + Dmax / (2 * (2 * L + δ))) ^ 2 := by
          have hcross : 2 * (2 * L + δ) * (Dmax / (2 * (2 * L + δ))) = Dmax := by
            field_simp [hu1_pos.ne']
          have hsq_nn : 0 ≤ (Dmax / (2 * (2 * L + δ))) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg δ]
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hle
      have hsq2 : dist (srShift T hW up um L (w a)) bp' ≤ (R - δ) + Dmax / (2 * (R - δ)) := by
        have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw a) (hw 1) L (L + R)
        have hle : dist (srShift T hW up um L (w a)) bp' ^ 2 ≤ ((R - δ) + Dmax / (2 * (R - δ))) ^ 2 := by
          have hcross : 2 * (R - δ) * (Dmax / (2 * (R - δ))) = Dmax := by
            field_simp [hu2_pos.ne']
          have hsq_nn : 0 ≤ (Dmax / (2 * (R - δ))) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg δ]
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hle
      have hdiv1 : Dmax / (2 * (2 * L + δ)) ≤ Dmax / (2 * (R - z / 2)) :=
        div_le_div_of_nonneg_left hDmax.le (by positivity) (by linarith [(abs_le.mp hδ_le).1, hR2L])
      have hdiv2 : Dmax / (2 * (R - δ)) ≤ Dmax / (2 * (R - z / 2)) :=
        div_le_div_of_nonneg_left hDmax.le (by positivity) (by linarith [(abs_le.mp hδ_le).2])
      have ht := H.diagonal_triangle_le_half_perimeter bm bp' (srShift T hW up um L (w a))
      rw [hdb, dist_comm bp'] at ht
      linarith [ht, hsq1, hsq2, hdiv1, hdiv2]
    -- Combine the 3 triangles via intersecting submodularity on `{bm, bp'}`.
    set s0 := srShift T hW up um L (w 0)
    set s1 := srShift T hW up um L (w 1)
    set s2 := srShift T hW up um L (w 2)
    have hbase : H.diagonal {bm, bp'} = 2 * L + R := by rw [H.diagonal_pair, hdb]
    have hs1 : H.diagonal {bm, bp', s0, s1} + H.diagonal {bm, bp'} ≤
        H.diagonal {bm, bp', s0} + H.diagonal {bm, bp', s1} := by
      have hsub := H.intersectingSubmodular (A := {bm, bp', s0}) (B := {bm, bp', s1}) ⟨bm, by simp⟩
      have hu : ({bm, bp', s0} : Finset W) ∪ {bm, bp', s1} = {bm, bp', s0, s1} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp,
               fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
      have hi : ({bm, bp'} : Finset W) ⊆ {bm, bp', s0} ∩ {bm, bp', s1} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      rw [hu] at hsub
      linarith [H.diagonal_mono hi]
    have hs2 : H.diagonal (Ap ∪ {bm, bp'}) + H.diagonal {bm, bp'} ≤
        H.diagonal {bm, bp', s0, s1} + H.diagonal {bm, bp', s2} := by
      have hsub := H.intersectingSubmodular (A := {bm, bp', s0, s1}) (B := {bm, bp', s2}) ⟨bm, by simp⟩
      have hu : ({bm, bp', s0, s1} : Finset W) ∪ {bm, bp', s2} = Ap ∪ {bm, bp'} := by
        ext x; simp only [Ap, s0, s1, s2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp,
               fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
      have hi : ({bm, bp'} : Finset W) ⊆ {bm, bp', s0, s1} ∩ {bm, bp', s2} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      rw [hu] at hsub
      linarith [H.diagonal_mono hi]
    have ht0 : H.diagonal {bm, bp', s0} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 0
    have ht1 : H.diagonal {bm, bp', s1} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 1
    have ht2 : H.diagonal {bm, bp', s2} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 2
    have h3d : 3 * (Dmax / (2 * (R - z / 2))) = 3 * Dmax / (2 * (R - z / 2)) := by ring
    linarith
  -- Step 3: Intersecting submodularity + monotonicity splits `Ap ∪ {bm}` and `Am ∪ {bp'}`.
  have hstep3 : H.diagonal {srShift T hW up um L (w 0), srShift T hW up um L (w 1),
        srShift T hW up um L (w 2), srShift T hW up um (L + -(2 * L)) (w 1)} +
      H.diagonal {srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1),
        srShift T hW up um (-L) (w 2), srShift T hW up um (-L + (2 * L + R)) (w 1)} ≤
      H.diagonal (Ap ∪ Am) + H.diagonal (Ap ∪ {bm, bp'}) := by
    have hsub := H.intersectingSubmodular (A := Ap ∪ Am) (B := Ap ∪ {bm, bp'})
      ⟨srShift T hW up um L (w 0), by simp [Ap]⟩
    have hbm_eq : srShift T hW up um (L + -(2 * L)) (w 1) = bm := by
      simp only [bm, show L + -(2 * L) = -L by ring]
    have hbp_eq : srShift T hW up um (-L + (2 * L + R)) (w 1) = bp' := by
      simp only [bp', show -L + (2 * L + R) = L + R by ring]
    rw [hbm_eq, hbp_eq]
    have h1 : ({srShift T hW up um L (w 0), srShift T hW up um L (w 1),
        srShift T hW up um L (w 2), bm} : Finset W) ⊆
        (Ap ∪ Am) ∩ (Ap ∪ {bm, bp'}) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union, Ap, Am, bm, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have h2 : ({srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1),
        srShift T hW up um (-L) (w 2), bp'} : Finset W) ⊆
        (Ap ∪ Am) ∪ (Ap ∪ {bm, bp'}) := by
      intro x hx
      simp only [Finset.mem_union, Ap, Am, bp', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    linarith [H.diagonal_mono h1, H.diagonal_mono h2]
  -- Step 4: Combine with `hmw1` and `hmw2`!
  have hlb1 := hmw1 L (-(2 * L))
  have hlb2 := hmw2 (-L) (2 * L + R)
  simp only [fLHS, fRHS]
  linarith


/-- **Pair bound for dominated triangles** (generalizes `sr_hemisphere_pair_bound`). -/
theorem sr2Hemi_pair
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {F G : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom T hW H up um w z F) (hG : Sr2HemiDom T hW H up um w z G) :
    srHalfWidthPos {F 0, F 1, F 2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {G 0, G 1, G 2} (Finset.insert_nonempty _ _) ≤ 1 :=
  sr2Hemi_pair_core H hop hu1 w hw hscale2 hz hcoord _ _ _ _ _ _ hF.1 hG.1 hF.2.2.2 hG.2.2.2

/-- **Pair bound, side-length form**: `(Σl(F) + φ(F))/4 + (Σl(G) - φ(G))/4 ≤ 1`. -/
theorem sr2Hemi_pair_len
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {F G : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom T hW H up um w z F) (hG : Sr2HemiDom T hW H up um w z G) :
    (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F +
        srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z) / 4 +
      (sr2HemiL0 G + sr2HemiL1 G + sr2HemiL2 G -
        srPhi (sr2HemiL0 G) (sr2HemiL1 G) (sr2HemiL2 G) z) / 4 ≤ 1 := by
  have h := sr2Hemi_pair H hop hu1 w hw hscale2 hz hcoord hF hG
  have hs1 := sr_halfWidth_add (F 0) (F 1) (F 2)
  have hd1 := sr_halfWidth_sub (F 0) (F 1) (F 2) hz hF.2.1 (by simp [hF.1]) hF.2.2.1
  have hs2 := sr_halfWidth_add (G 0) (G 1) (G 2)
  have hd2 := sr_halfWidth_sub (G 0) (G 1) (G 2) hz hG.2.1 (by simp [hG.1]) hG.2.2.1
  unfold sr2HemiL0 sr2HemiL1 sr2HemiL2
  linarith

theorem sr2Hemi_zeta
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2) :
    ∃ ζ : ℝ, ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F →
      |srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z - ζ| ≤
        2 - (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F) := by
  by_cases hne : Nonempty {F : Fin 3 → EuclideanSpace ℝ (Fin 3) // Sr2HemiDom T hW H up um w z F}
  · obtain ⟨ζ, hζ⟩ := sr_zeta_of_hemisphere_pair
      (fun c : {F : Fin 3 → EuclideanSpace ℝ (Fin 3) // Sr2HemiDom T hW H up um w z F} => sr2HemiL0 c.1)
      (fun c => sr2HemiL1 c.1) (fun c => sr2HemiL2 c.1)
      (fun c => srPhi (sr2HemiL0 c.1) (sr2HemiL1 c.1) (sr2HemiL2 c.1) z)
      (fun c1 c2 => sr2Hemi_pair_len H hop hu1 w hw hscale2 hz hcoord c1.2 c2.2)
    exact ⟨ζ, fun F hF => hζ ⟨F, hF⟩⟩
  · exact ⟨0, fun F hF => absurd ⟨⟨F, hF⟩⟩ hne⟩

private theorem sr2Hemi_image_fin4 {α : Type*} (g : Fin 4 → α) :
    Finset.univ.image g = {g 0, g 1, g 2, g 3} := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- **Setup after a further logarithm**: at a parallel center `p`, the logged line
`ep/em = log p (shift_{±1} p)` is a unit opposite pair, the logged triple is parallel to it and has
the same horizontal coordinates. These are all the base hypotheses at the next level except
`hscale2`, which is not needed there. -/
theorem sr2Hemi_log_setup {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a)) {z : ℝ}
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {p : W} (hp : T.Parallel up um p) :
    (TangentCone.coneData hW p).Opposite (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) ∧
      (TangentCone.coneData hW p).normSq (TangentCone.log hW p (srShift T hW up um 1 p)) = 1 ∧
      (∀ a, (TangentCone.coneData hW p).Parallel (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) (TangentCone.log hW p (w a))) ∧
      ((TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 0)) -
        (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 1)) = -z / 2 ∧
       (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 2)) -
        (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 1)) = z / 2) := by
  have h := fun a => sr_log_shift (hW := hW) hop hu1 hp (hw a)
  refine ⟨(h 0).1, (h 0).2.1, fun a => (h a).2.2.1, ?_, ?_⟩
  · have e0 := (h 0).2.2.2.1; have e1 := (h 1).2.2.2.1
    rw [e0, e1]; linarith [hcoord.1]
  · have e2 := (h 2).2.2.2.1; have e1 := (h 1).2.2.2.1
    rw [e2, e1]; linarith [hcoord.2]

theorem sr2Hemi_dom_log {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a)) {p : W} (hp : T.Parallel up um p)
    (Hp : SpectralPlacementPrices ℂ (TangentCone hW p))
    (hHp : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → W),
      Hp.diagonal (Finset.univ.image fun a => TangentCone.log hW p (x a)) ≤
        H.diagonal (Finset.univ.image x))
    {z : ℝ} {F : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom (TangentCone.coneData hW p) (TangentCone.catZero hW p) Hp
      (TangentCone.log hW p (srShift T hW up um 1 p))
      (TangentCone.log hW p (srShift T hW up um (-1) p))
      (fun a => TangentCone.log hW p (w a)) z F) :
    Sr2HemiDom T hW H up um w z F := by
  obtain ⟨h1, h0, h2, hmw⟩ := hF
  refine ⟨h1, h0, h2, fun σ δ => (hmw σ δ).trans ?_⟩
  have hl : ∀ a s, TangentCone.log hW p (srShift T hW up um s (w a)) =
      srShift (TangentCone.coneData hW p) (TangentCone.catZero hW p)
        (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) s (TangentCone.log hW p (w a)) :=
    fun a s => (sr_log_shift (hW := hW) hop hu1 hp (hw a)).2.2.2.2 s
  simp only [← hl]
  have h4 := hHp ![srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
    srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)]
  rw [sr2Hemi_image_fin4, sr2Hemi_image_fin4] at h4
  simpa using h4

/-- **Chord contacts are dominated** (from `sr_contact_shifted_meanWidth`). -/
theorem sr2Hemi_dom_chord
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l) :
    ∃ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F ∧
      sr2HemiL0 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      sr2HemiL1 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      sr2HemiL2 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1)) := by
  obtain ⟨p0, p1, p2, hp0, hp1, hp2, hd12, hd02, hd01, hmw⟩ :=
    sr_contact_shifted_meanWidth H hop hu1 w hw hcoord hij hik hjk hl0 hl1 hf
  exact ⟨![p0, p1, p2], ⟨hp1, hp0, hp2, hmw⟩, hd12, hd02, hd01⟩

/-- The resulting flat triangle is dominated by the ORIGINAL base data, so
it shares the `ζ` of `sr2Hemi_zeta` with the first-route contacts. -/
theorem sr2Hemi_dom_chord_log
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {p : W} (hp : T.Parallel up um p)
    (Hp : SpectralPlacementPrices ℂ (TangentCone hW p))
    (hHp : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → W),
      Hp.diagonal (Finset.univ.image fun a => TangentCone.log hW p (x a)) ≤
        H.diagonal (Finset.univ.image x))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (TangentCone.log hW p (w k))
      (CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
        (TangentCone.log hW p (w j)) μ) ^ 2) f' l) :
    let Q := CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
      (TangentCone.log hW p (w j)) l
    let lg := fun a => TangentCone.log (TangentCone.catZero hW p) Q (TangentCone.log hW p (w a))
    ∃ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F ∧
      sr2HemiL0 F = dist (lg 1) (lg 2) ∧ sr2HemiL1 F = dist (lg 0) (lg 2) ∧
      sr2HemiL2 F = dist (lg 0) (lg 1) := by
  intro Q lg
  obtain ⟨hopP, hu1P, hwP, hcoordP⟩ := sr2Hemi_log_setup (hW := hW) hop hu1 w hw hcoord hp
  obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord (T := TangentCone.coneData hW p)
    (hW := TangentCone.catZero hW p) Hp hopP hu1P (fun a => TangentCone.log hW p (w a)) hwP
    hcoordP hij hik hjk hl0 hl1 hf
  exact ⟨F, sr2Hemi_dom_log H hop hu1 w hw hp Hp hHp hF, h0, h1, h2⟩

/-- **Scaled triangle inequalities for any normalised flat triangle** (generalizes
`sr_contact_tri_ineq`): input to `sr_angular_relaxation`. -/
theorem sr2Hemi_tri_ineq (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : 0 < z)
    (hp1_ : F 1 = 0) (hp0_ : F 0 0 = -z / 2) (hp2_ : F 2 0 = z / 2) :
    let l0 := sr2HemiL0 F
    let l1 := sr2HemiL1 F
    let l2 := sr2HemiL2 F
    z ≤ l1 ∧ ∀ τ ∈ Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
  intro l0 l1 l2
  set p0_ := F 0
  set p1_ := F 1
  set p2_ := F 2
  have hd12 : dist p1_ p2_ = l0 := rfl
  have hd02 : dist p0_ p2_ = l1 := rfl
  have hd01 : dist p0_ p1_ = l2 := rfl
  refine ⟨?_, fun τ hτ => ?_⟩
  · have h1 : |p2_ 0 - p0_ 0| ≤ ‖p2_ - p0_‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p2_ - p0_) (0 : Fin 3)
    rw [hp2_, hp0_, show z / 2 - -z / 2 = z by ring, abs_of_pos hz, ← dist_eq_norm, dist_comm] at h1
    exact h1.trans_eq hd02
  · have h1τ : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    let sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
      WithLp.toLp 2 ![Real.sqrt (1 - τ ^ 2) * u 0, u 1, u 2]
    have hdist_sc : ∀ u v : EuclideanSpace ℝ (Fin 3),
        dist (sc u) (sc v) ^ 2 = dist u v ^ 2 - τ ^ 2 * (u 0 - v 0) ^ 2 := fun u v => by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, sc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      rw [← mul_sub, mul_pow, Real.sq_sqrt h1τ]; ring
    have hdA : dist (sc p1_) (sc p2_) = Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd12, hp1_, hp2_]; congr 1; simp; ring
    have hdB : dist (sc p0_) (sc p1_) = Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd01, hp0_, hp1_]; congr 1; simp; ring
    have hdJ : dist (sc p0_) (sc p2_) = Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd02, hp0_, hp2_]; congr 1; ring
    rw [← hdA, ← hdB, ← hdJ]
    exact ⟨by rw [abs_le]; constructor <;> linarith [dist_triangle (sc p1_) (sc p0_) (sc p2_),
        dist_triangle (sc p1_) (sc p2_) (sc p0_), dist_comm (sc p0_) (sc p1_), dist_comm (sc p0_) (sc p2_)],
      by linarith [dist_triangle (sc p0_) (sc p1_) (sc p2_)]⟩

/-- Cone addition with a fixed second argument is `1`-Lipschitz (CAT(0) quadrilateral). -/
theorem sr2Hemi_add_lip {W : Type} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (x y z : W) : dist (T.add hW x z) (T.add hW y z) ≤ dist x y := by
  have hq := CATZero.quadrilateral hW x y z z
  have hs := T.radial_metric 2 2 (by norm_num) (by norm_num) (CATZero.mid hW x z) (CATZero.mid hW y z)
  have h4 : dist (T.add hW x z) (T.add hW y z) ^ 2 ≤ dist x y ^ 2 := by
    unfold ConeData.add; rw [hs]; rw [dist_self] at hq; rw [dist_comm z x] at hq; norm_num; nlinarith
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp h4

/-- **Recentring stays on the horizontal factor**: in a CAT(0) cone with a unit opposite pair
`(up, um)`, a weighted barycenter (global minimizer of `Σ mₐ d(·, vₐ)²`, `mₐ > 0`) of parallel
points is parallel. Proof: `R = translate um 1 ∘ translate up 1` is `1`-Lipschitz and fixes the
parallel set, so `R q` is again a minimizer, hence `R q = q` by strict convexity; the norm and
axis-pairing identities of the two translations then force `⟨up,q⟩ + ⟨um,q⟩ = 0`. -/
theorem sr2Hemi_bary_parallel {W : Type} [MetricSpace W] {T : ConeData W} (hW : CATZero W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → W) (hv : ∀ a, T.Parallel up um (v a))
    (m : ι → ℝ) (hm : ∀ a, 0 < m a) {q : W}
    (hq : ∀ y : W, ∑ a, m a * dist q (v a) ^ 2 ≤ ∑ a, m a * dist y (v a) ^ 2) :
    T.Parallel up um q := by
  set y := T.translate hW up 1 q
  set q' := T.translate hW um 1 y
  have hd : ∀ a, dist q' (v a) ≤ dist q (v a) := by
    intro a
    have hinv := T.translate_inverse hW hop (hv a) (t := 1) zero_le_one
    calc dist q' (v a) = dist (T.translate hW um 1 y)
          (T.translate hW um 1 (T.translate hW up 1 (v a))) := by rw [hinv]
      _ ≤ dist y (T.translate hW up 1 (v a)) := sr2Hemi_add_lip T hW _ _ _
      _ ≤ dist q (v a) := sr2Hemi_add_lip T hW _ _ _
  have hsum' : ∑ a, m a * dist q' (v a) ^ 2 ≤ ∑ a, m a * dist q (v a) ^ 2 :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hd a) 2) (hm a).le
  -- uniqueness of the minimizer via the CN inequality at the midpoint
  have hmid := hq (CATZero.mid hW q q')
  have hcn : ∑ a, m a * dist (CATZero.mid hW q q') (v a) ^ 2 ≤
      ∑ a, ((m a * dist q (v a) ^ 2 + m a * dist q' (v a) ^ 2) / 2 - m a * dist q q' ^ 2 / 4) :=
    Finset.sum_le_sum fun a _ => by
      have h := CATZero.mid_cn hW q q' (v a)
      rw [dist_comm (v a), dist_comm (v a), dist_comm (v a)] at h
      nlinarith [hm a]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hcn
  have hM : 0 < ∑ a, m a := Finset.sum_pos (fun a _ => hm a) Finset.univ_nonempty
  have hqq : dist q q' = 0 := by
    have : (∑ a, m a) * dist q q' ^ 2 ≤ 0 := by nlinarith
    have h2 : dist q q' ^ 2 ≤ 0 := by
      by_contra hc; rw [not_le] at hc; nlinarith [mul_pos hM hc]
    nlinarith [dist_nonneg (x := q) (y := q')]
  have hqe : q' = q := (dist_eq_zero.mp hqq).symm
  have hum1 : T.normSq um = 1 := by rw [← hop.1, hu1]
  have hn1 := T.normSq_translate hW up q (t := 1) zero_le_one
  have hn2 := T.normSq_translate hW um y (t := 1) zero_le_one
  have hax := T.pairing_translate_axis hW um y (t := 1) zero_le_one
  change T.normSq q' = _ at hn2
  change T.pairing um q' = _ at hax
  change T.normSq y = _ at hn1
  rw [hqe] at hn2 hax
  rw [hu1] at hn1; rw [hum1] at hn2 hax
  unfold ConeData.Parallel
  nlinarith


end Sr2Hemi

end Modular
end APSPResearch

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
# W21 CapSound2 (part 1): the rows (8) at one barycenter level (ModSr2CapSound2Rows)

`sr2CS2_rows`: at a barycenter `p0` (masses `n`) of a triple `v` in a CAT(0) space `Y` with prices
`H` (`H.diagonal v ≤ 1`), if (7) holds at **every** differentiability chord contact of the logged
triple `w = log_{p0} v` (hypothesis `h7`), then the divided loss vector `Y'` of the level satisfies
`Y' ≥ 0` and (8): `G·b(N) ≤ M(N)·Y'` for `N = β(n)`, `G = e t₀ t₁ t₂` (`sr2b`, `sr2M` of
ModSr2CapSound6).

The level is generic: route 1 of §6 applies it at the second barycenter `p0` of the original
triple in `T_O X`, route 2 one level higher (the recentred barycenter in `T_{p0}(T_O X)`). The
hypothesis `h7` is supplied by the angular/plane/corner algebra (`ModSr2CapSound2Seven`) from the
common `ζ` of `sr2Hemi_zeta_routes`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Rows

/-- The side lengths of the logged triple at a chord contact `c` (opposite vertices 0, 1, 2). -/
noncomputable def sr2CS2_cl {W : Type} [MetricSpace W] (hW : CATZero W) (w : Fin 3 → W)
    (c : SrDiffContact hW w) (a : Fin 3) : ℝ :=
  let P := CATZero.segment hW (w c.i) (w c.j) c.l
  match a with
  | 0 => dist (TangentCone.log hW P (w 1)) (TangentCone.log hW P (w 2))
  | 1 => dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 2))
  | 2 => dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 1))

set_option maxHeartbeats 1600000 in
/-- **(8) at one level.** -/
theorem sr2CS2_rows {Y : Type} [MetricSpace Y] (hY : CATZero Y)
    (H : SpectralPlacementPrices ℂ Y) (v : Fin 3 → Y) (hdiag : H.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : Y) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : Y, ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (s t W : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a) (hW1 : ∀ a, W a < 1)
    (hd'_le_s : dist (TangentCone.log hY p0 (v 1)) (TangentCone.log hY p0 (v 2)) ≤ s 0 ∧
                dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 2)) ≤ s 1 ∧
                dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 1)) ≤ s 2)
    (h7 : ∀ c : SrDiffContact (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)),
      1 ≤ (1 - W 0) * srF (s 0) e (t 0)
            (s 0 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 0) +
          (1 - W 1) * srF (s 1) e (t 1)
            (s 1 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 1) +
          (1 - W 2) * srF (s 2) e (t 2)
            (s 2 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 2)) :
    let r' : Fin 3 → ℝ := fun a => dist p0 (v a)
    let d' : Fin 3 → ℝ := ![dist (TangentCone.log hY p0 (v 1)) (TangentCone.log hY p0 (v 2)),
                            dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 2)),
                            dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 1))]
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    (∀ k, 0 ≤ Y' k) ∧
      ∀ k, (e * t 0 * t 1 * t 2) * sr2b W (srBeta t n) k ≤ ∑ c, sr2M W (srBeta t n) k c * Y' c := by
  intro r' d' Y'
  set hY2 := TangentCone.catZero hY p0 with hY2def
  set w : Fin 3 → TangentCone hY p0 := fun a => TangentCone.log hY p0 (v a)
  set D' := zbD n r' d'
  obtain ⟨_, hlam, hY0⟩ := sr_barycenter_divLoss_nonneg hY H v hdiag p0 n hn0 hn1 hmin
    s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le_s
  refine ⟨hY0, ?_⟩
  -- For each distinct `(k, i, j)`, pass `(B.1)` and `(7)` to a compactness limit along `sr_diff_seq`.
  have hch : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d' j ∧ 0 ≤ q ∧ q ≤ d' i ∧
        ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
        ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
        ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2 ∧
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
            (1 - W j) * srF (s j) e (t j) (s j - p) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := by
    intro k i j hki hkj hij
    set wi := (1 - W j) / t j
    set wj := (1 - W i) / t i
    have hwi : 0 < wi := div_pos (by linarith [hW1 j]) (ht0 j)
    have hwj : 0 < wj := div_pos (by linarith [hW1 i]) (ht0 i)
    set l := wj / (wi + wj)
    have hl0 : 0 < l := div_pos hwj (by linarith)
    have hl1 : l < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨μ, f', hμ, hμ_lim, hfd⟩ := sr_diff_seq hY2 (w i) (w j) (w k) hl0 hl1
    have hd_pair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → dist (w a) (w b) = d' c := by
      intro a b c hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        simp only [d', w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
    have hd_ik : dist (w i) (w k) = d' j := hd_pair i k j hki.symm hij hkj
    have hd_jk : dist (w j) (w k) = d' i := hd_pair j k i hkj.symm hij.symm hki
    have hd_ij : dist (w i) (w j) = d' k := hd_pair i j k hij hki.symm hkj.symm
    let cn : ℕ → SrDiffContact hY2 w := fun m =>
      ⟨i, j, k, hij, hki.symm, hkj.symm, μ m, f' m, (hμ m).1, (hμ m).2, hfd m⟩
    let cP : SrDiffContact hY2 w → TangentCone hY p0 := fun c =>
      CATZero.segment hY2 (w c.i) (w c.j) c.l
    let pn : ℕ → ℝ := fun m =>
      dist (TangentCone.log hY2 (cP (cn m)) (w i)) (TangentCone.log hY2 (cP (cn m)) (w k))
    let qn : ℕ → ℝ := fun m =>
      dist (TangentCone.log hY2 (cP (cn m)) (w j)) (TangentCone.log hY2 (cP (cn m)) (w k))
    have hpn_bd : ∀ m, 0 ≤ pn m ∧ pn m ≤ d' j := fun m =>
      ⟨dist_nonneg, (TangentCone.dist_log_le hY2 (cP (cn m)) (w i) (w k)).trans_eq hd_ik⟩
    have hqn_bd : ∀ m, 0 ≤ qn m ∧ qn m ≤ d' i := fun m =>
      ⟨dist_nonneg, (TangentCone.dist_log_le hY2 (cP (cn m)) (w j) (w k)).trans_eq hd_jk⟩
    have hchord_n : ∀ m,
        (1 - μ m) * dist (cP (cn m)) (w i) ^ 2 + μ m * dist (cP (cn m)) (w j) ^ 2 +
          dist (cP (cn m)) (w k) ^ 2 ≤ (1 - μ m) * pn m ^ 2 + μ m * qn m ^ 2 :=
      fun m => sr_contact_chord_le hY2 (w i) (w j) (w k) (hμ m).1 (hμ m).2
    have h5_n : ∀ m,
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - qn m) +
            (1 - W j) * srF (s j) e (t j) (s j - pn m) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := fun m => by
      have h5m := h7 (cn m)
      have hdk_eq : dist (TangentCone.log hY2 (cP (cn m)) (w i))
          (TangentCone.log hY2 (cP (cn m)) (w j)) = d' k := by
        have e := TangentCone.log_dist_on_segment hY2 (w i) (w j) (v := μ m) (s := 0) (u := 1)
          ⟨(hμ m).1.le, (hμ m).2.le⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        rw [(CATZero.segment_spec hY2 (w i) (w j)).1,
          (CATZero.segment_spec hY2 (w i) (w j)).2.1] at e
        exact e.trans hd_ij
      have e0 : sr2CS2_cl hY2 w (cn m) 0 = dist (TangentCone.log hY2 (cP (cn m)) (w 1))
          (TangentCone.log hY2 (cP (cn m)) (w 2)) := rfl
      have e1 : sr2CS2_cl hY2 w (cn m) 1 = dist (TangentCone.log hY2 (cP (cn m)) (w 0))
          (TangentCone.log hY2 (cP (cn m)) (w 2)) := rfl
      have e2 : sr2CS2_cl hY2 w (cn m) 2 = dist (TangentCone.log hY2 (cP (cn m)) (w 0))
          (TangentCone.log hY2 (cP (cn m)) (w 1)) := rfl
      rw [e0, e1, e2] at h5m
      have hsym : ∀ a b : Fin 3,
          dist (TangentCone.log hY2 (cP (cn m)) (w a)) (TangentCone.log hY2 (cP (cn m)) (w b)) =
          dist (TangentCone.log hY2 (cP (cn m)) (w b)) (TangentCone.log hY2 (cP (cn m)) (w a)) :=
        fun _ _ => dist_comm _ _
      have s01 := hsym 0 1
      have s02 := hsym 0 2
      have s12 := hsym 1 2
      simp only [pn, qn]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h5m hdk_eq s01 s02 s12 ⊢ <;>
        (try rw [← s01] at hdk_eq) <;> (try rw [← s02] at hdk_eq) <;> (try rw [← s12] at hdk_eq) <;>
        (try rw [← s01]) <;> (try rw [← s02]) <;> (try rw [← s12]) <;>
        (try rw [hdk_eq] at h5m) <;> linarith
    obtain ⟨⟨p, q⟩, ⟨⟨hp0, hq0⟩, ⟨hp1, hq1⟩⟩, φ, hφ, hlim⟩ :=
      (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (d' j, d' i))).tendsto_subseq
        (x := fun m => (pn m, qn m))
        (fun m => ⟨⟨(hpn_bd m).1, (hqn_bd m).1⟩, ⟨(hpn_bd m).2, (hqn_bd m).2⟩⟩)
    have hplim : Tendsto (fun m => pn (φ m)) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
    have hqlim : Tendsto (fun m => qn (φ m)) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hlim
    have hμ_sub : Tendsto (fun m => μ (φ m)) atTop (𝓝 l) := hμ_lim.comp hφ.tendsto_atTop
    have hseg_lim : Tendsto (fun m => cP (cn (φ m))) atTop
        (𝓝 (CATZero.segment hY2 (w i) (w j) l)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ_sub (ε / (dist (w i) (w j) + 1)) (by positivity)
      refine ⟨N, fun m hm => ?_⟩
      have h1 := (CATZero.segment_spec hY2 (w i) (w j)).2.2 (μ (φ m))
        ⟨(hμ (φ m)).1.le, (hμ (φ m)).2.le⟩ l ⟨hl0.le, hl1.le⟩
      have h2 := hN m hm; rw [Real.dist_eq] at h2
      calc dist (cP (cn (φ m))) (CATZero.segment hY2 (w i) (w j) l)
          = |μ (φ m) - l| * dist (w i) (w j) := h1
        _ ≤ |μ (φ m) - l| * (dist (w i) (w j) + 1) := by nlinarith [abs_nonneg (μ (φ m) - l)]
        _ < (ε / (dist (w i) (w j) + 1)) * (dist (w i) (w j) + 1) :=
            mul_lt_mul_of_pos_right h2 (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hchord_lim :
        (1 - l) * dist (CATZero.segment hY2 (w i) (w j) l) (w i) ^ 2 +
          l * dist (CATZero.segment hY2 (w i) (w j) l) (w j) ^ 2 +
          dist (CATZero.segment hY2 (w i) (w j) l) (w k) ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 :=
      le_of_tendsto_of_tendsto
        ((((tendsto_const_nhds.sub hμ_sub).mul ((hseg_lim.dist tendsto_const_nhds).pow 2)).add
          (hμ_sub.mul ((hseg_lim.dist tendsto_const_nhds).pow 2))).add
          ((hseg_lim.dist tendsto_const_nhds).pow 2))
        (((tendsto_const_nhds.sub hμ_sub).mul (hplim.pow 2)).add (hμ_sub.mul (hqlim.pow 2)))
        (Eventually.of_forall fun m => hchord_n (φ m))
    have h5_lim :
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
            (1 - W j) * srF (s j) e (t j) (s j - p) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := by
      have hcontF : ∀ a : Fin 3, Continuous (fun x : ℝ => srF (s a) e (t a) x) := fun a => by
        unfold srF; fun_prop
      exact ge_of_tendsto
        (((tendsto_const_nhds.mul ((hcontF i).tendsto _ |>.comp (tendsto_const_nhds.sub hqlim))).add
          (tendsto_const_nhds.mul ((hcontF j).tendsto _ |>.comp (tendsto_const_nhds.sub hplim)))).add
          tendsto_const_nhds)
        (Eventually.of_forall fun m => h5_n (φ m))
    exact ⟨p, q, hp0, hp1, hq0, hq1,
      sr_B1_from_chord hY v p0 n hn0 hmin hki hkj hij hwi hwj hchord_lim, h5_lim⟩
  have hd'0 : ∀ a, 0 ≤ d' a := fun a => by fin_cases a <;> exact dist_nonneg
  have hd's : ∀ a, d' a ≤ s a := fun a => by
    fin_cases a; exact hd'_le_s.1; exact hd'_le_s.2.1; exact hd'_le_s.2.2
  refine sr2Rows_of_retained' W (srBeta t n) Y' _ fun k i j hki hkj hij => ?_
  obtain ⟨p, q, hp0, hp, hq0, hq, hB1, h5⟩ := hch k i j hki hkj hij
  exact sr_retained_side s t n D' (fun a => s a ^ 2 - d' a ^ 2) d' W e p q k i j hki hkj hij
    he0 ht0 hN0 hW1 (fun _ => rfl) hd'0 hd's hp0 hp hq0 hq (hlam k i j hki hkj hij) hB1 h5

end Sr2CS2Rows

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
# W21 CapSound2 (part 2): (7) at every contact from `ζ`, (5), (6) and the corners
(ModSr2CapSound2Seven)

* `Sr2CornerReal s t W e X c U α d0 plus` (normalized units `s₁ = 1`): the **real content of a
  passing `corners` call** — (7) `Σ(1 − W_i)F_i(x_i) ≥ 1` at every contact loss vector `x` that
  obeys the angular alternative of the sign (`Y ≥ c(F(H/q) − d)` with `H = x_a − x_b − X`,
  `(a, b, d) = (0, 2, d₀)` for `plus`, `(2, 0, −d₀)` otherwise), whenever both long losses are
  below the clip `.724`. It is what `sr2Corner_basic` / `Sr2EdHyp.main` (with the clip tests of
  `corners`) yield.
-/

namespace APSPResearch
namespace Modular

open Classical Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Seven

/-- The real content of a passing `corners` call (normalized units, `s 1 = 1`). -/
def Sr2CornerReal (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ s i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    (x 0 < 724 / 1000 → x 2 < 724 / 1000 →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) →
    1 ≤ sr2Phi s t W e x

/-- `m_* = min(s₀, s₂) − .724 s₁` (actual units). -/
noncomputable def sr2CS2_m (s : Fin 3 → ℝ) : ℝ := min (s 0) (s 2) - 724 / 1000 * s 1

/-- `I = √(1 − s₁²/(4 m_*²))` (scale invariant). -/
noncomputable def sr2CS2_I (s : Fin 3 → ℝ) : ℝ := Real.sqrt (1 - s 1 ^ 2 / (4 * sr2CS2_m s ^ 2))

/-- `b = (2I/π)(1 + f/6)`. -/
noncomputable def sr2CS2_b (s : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  2 * sr2CS2_I s / Real.pi * (1 + f / 6)

def Sr2CornerRealS (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ s i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    (x 0 + x 2 < 724 / 1000 →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) →
    1 ≤ sr2Phi s t W e x

/-- The corner predicate of a group with `sum_clip = k`. -/
def Sr2CornerRealK : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ →
    Bool → Prop
  | false, s, t, W, e, X, c, U, α, d0, plus => Sr2CornerReal s t W e X c U α d0 plus
  | true, s, t, W, e, X, c, U, α, d0, plus => Sr2CornerRealS s t W e X c U α d0 plus

/-- `I₊ = √(1 − s₁²/Σ²)`, `Σ = s₀ + s₂ − .724 s₁` (the `sum_clip` root, scale invariant). -/
noncomputable def sr2CS2_Is (s : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 - s 1 ^ 2 / (s 0 + s 2 - 724 / 1000 * s 1) ^ 2)

/-- The root of the lower half of (5): `I` (`k = false`) or `I₊` (`sum_clip`). -/
noncomputable def sr2CS2_Ip : Bool → (Fin 3 → ℝ) → ℝ
  | false, s => sr2CS2_I s
  | true, s => sr2CS2_Is s

/-- `b = (2I₊/π)(1 + f/6)`. -/
noncomputable def sr2CS2_bp (k : Bool) (s : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  2 * sr2CS2_Ip k s / Real.pi * (1 + f / 6)

/-- Both corner predicates in one shape: the angular alternative may use `x₀, x₂ < .724` and,
with `sum_clip`, `x₀ + x₂ < .724`. -/
theorem sr2CornerK_apply {k : Bool} {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (h : Sr2CornerRealK k s t W e X c U α d0 plus) (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hxs : ∀ i, x i ≤ s i) (hx1 : x 1 < 1) (hex : e ≤ x 0 + x 1 + x 2)
    (hang : x 0 < 724 / 1000 → x 2 < 724 / 1000 → (k = true → x 0 + x 2 < 724 / 1000) →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  cases k with
  | false => exact h x hx0 hxs hx1 hex fun h0 h2 => hang h0 h2 (fun hk => absurd hk (by simp))
  | true =>
    refine h x hx0 hxs hx1 hex fun hs => hang ?_ ?_ fun _ => hs
    · have := hx0 2; linarith
    · have := hx0 0; linarith

/-- `0 < I₊`. -/
theorem sr2CS2_Ip_pos (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : s 1 < 2 * sr2CS2_m s) :
    0 < sr2CS2_Ip k s := by
  have hm0 : 0 < sr2CS2_m s := by linarith
  cases k with
  | false =>
    show 0 < Real.sqrt (1 - s 1 ^ 2 / (4 * sr2CS2_m s ^ 2))
    apply Real.sqrt_pos.mpr
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  | true =>
    show 0 < Real.sqrt (1 - s 1 ^ 2 / (s 0 + s 2 - 724 / 1000 * s 1) ^ 2)
    have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
      have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
      have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have hS : s 1 < s 0 + s 2 - 724 / 1000 * s 1 := by linarith
    apply Real.sqrt_pos.mpr
    rw [sub_pos, div_lt_one (by nlinarith)]
    exact pow_lt_pow_left₀ hS hs1.le two_ne_zero

/-- **(5) for a group with `sum_clip = k`** at one contact: the sign of `φ`, the cubic lower
bound with `I₊` (needs `Σ ≤ l₀ + l₂` when `k`), and `|φ| ≤ z u / I`. -/
theorem sr2CS2_angK (k : Bool) (s : Fin 3 → ℝ) (l0 l1 l2 z f : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1 : l1 ≤ s 1)
    (hm0 : sr2CS2_m s ≤ l0) (hm2 : sr2CS2_m s ≤ l2) (hm : s 1 < 2 * sr2CS2_m s)
    (hsum : k = true → s 0 + s 2 - 724 / 1000 * s 1 ≤ l0 + l2)
    (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) :
    (0 ≤ l0 - l2 → 0 ≤ srPhi l0 l1 l2 z) ∧ (l0 - l2 ≤ 0 → srPhi l0 l1 l2 z ≤ 0) ∧
    z * (2 * sr2CS2_Ip k s / Real.pi) * (1 + f / 6) *
      (|l0 - l2| / l1 + sr2CS2_Ip k s ^ 2 / 6 * (|l0 - l2| / l1) ^ 3) ≤ |srPhi l0 l1 l2 z| ∧
    |srPhi l0 l1 l2 z| ≤ z * (|l0 - l2| / l1) / sr2CS2_I s ∧ 0 < sr2CS2_I s := by
  obtain ⟨hsP, hsN, hlo, hhi, hI⟩ := sr2Ang_bounds l0 l1 l2 z (s 1) (sr2CS2_m s) f hz hzl1 hl1
    hm0 hm2 hm hf hfz htri (sr2CS2_I s) (|l0 - l2| / l1) rfl rfl
  refine ⟨hsP, hsN, ?_, hhi, hI⟩
  cases k with
  | false => exact hlo
  | true =>
    have hs1 : 0 < s 1 := lt_of_lt_of_le (lt_of_lt_of_le hz hzl1) hl1
    have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
      have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
      have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
    exact sr2Ang_lowerS l0 l1 l2 z (s 1) (s 0 + s 2 - 724 / 1000 * s 1) f hz hzl1 hl1
      (by linarith) (by linarith) (by linarith) (hsum rfl) hf hfz htri (sr2CS2_Is s)
      (|l0 - l2| / l1) rfl rfl

theorem sr2CS2_srF_scale (s e t x k : ℝ) (hk : 0 < k) (he : e ≠ 0) (ht : t ≠ 0) :
    srF (s / k) (e / k) (t / k) (x / k) = srF s e t x := by
  unfold srF
  rw [min_div_div_right hk.le]
  field_simp

set_option maxHeartbeats 1600000 in
/-- **(7) at one contact** (actual units). -/
theorem sr2CS2_sevenK (k : Bool) (s t W : Fin 3 → ℝ) (e X c U α d0 z f ζ : ℝ) (plus : Bool)
    (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e) (hs : ∀ a, 0 < s a) (ht0 : ∀ a, 0 < t a)
    (hX : X = (s 0 - s 2) / s 1)
    (hz : 0 < z) (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2)
    (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsign : (plus = true ∧ -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1) ∨
      (plus = false ∧ ζ / s 1 < -(z / s 1 * sr2CS2_bp k s f) * d0))
    (hW : Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) X c U α d0 plus)
    (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hF1 : F 1 = 0) (hF0 : F 0 0 = -z / 2)
    (hF2 : F 2 0 = z / 2)
    (hl0 : sr2HemiL0 F ≤ s 0) (hl1 : sr2HemiL1 F ≤ s 1) (hl2 : sr2HemiL2 F ≤ s 2)
    (hζ : |srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z - ζ| ≤
      2 - (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F)) :
    1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2HemiL0 F) +
      (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2HemiL1 F) +
      (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2HemiL2 F) := by
  obtain ⟨hzl1, htri⟩ := sr2Hemi_tri_ineq F hz hF1 hF0 hF2
  set l0 := sr2HemiL0 F with hl0d
  set l1 := sr2HemiL1 F with hl1d
  set l2 := sr2HemiL2 F with hl2d
  have hl0n : 0 ≤ l0 := dist_nonneg
  have hl2n : 0 ≤ l2 := dist_nonneg
  have hs1 := hs 1
  set x : Fin 3 → ℝ := ![(s 0 - l0) / s 1, (s 1 - l1) / s 1, (s 2 - l2) / s 1] with hx
  have hx0 : x 0 = (s 0 - l0) / s 1 := rfl
  have hx1 : x 1 = (s 1 - l1) / s 1 := rfl
  have hx2 : x 2 = (s 2 - l2) / s 1 := rfl
  have hl1p : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hY0 : 0 ≤ 2 - (l0 + l1 + l2) := (abs_nonneg _).trans hζ
  have hsumx : x 0 + x 1 + x 2 - e / s 1 = (2 - (l0 + l1 + l2)) / s 1 := by
    rw [hx0, hx1, hx2]; field_simp; linarith
  -- the corner predicate at `x`
  have key : 1 ≤ sr2Phi (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) x := by
    refine sr2CornerK_apply hW x ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> apply div_nonneg _ hs1.le <;> linarith
    · intro i; fin_cases i <;> simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> apply div_le_div_of_nonneg_right _ hs1.le <;> linarith
    · rw [hx1, div_lt_one hs1]; linarith
    · have : 0 ≤ (2 - (l0 + l1 + l2)) / s 1 := div_nonneg hY0 hs1.le
      linarith
    · intro hc0 hc2 hk
      set m := sr2CS2_m s with hmd
      have hm0 : m ≤ l0 := by
        have h1 : (s 0 - l0) < 724 / 1000 * s 1 := by
          rw [hx0, div_lt_iff₀ hs1] at hc0; linarith
        have := min_le_left (s 0) (s 2); simp only [hmd, sr2CS2_m]; linarith
      have hm2 : m ≤ l2 := by
        have h1 : (s 2 - l2) < 724 / 1000 * s 1 := by
          rw [hx2, div_lt_iff₀ hs1] at hc2; linarith
        have := min_le_right (s 0) (s 2); simp only [hmd, sr2CS2_m]; linarith
      have hsum : k = true → s 0 + s 2 - 724 / 1000 * s 1 ≤ l0 + l2 := by
        intro hk'
        have h1 := hk hk'
        rw [hx0, hx2, ← add_div, div_lt_iff₀ hs1] at h1
        linarith
      obtain ⟨hsP, hsN, hlo, hhi, hI⟩ := sr2CS2_angK k s l0 l1 l2 z f hz hzl1 hl1 hm0 hm2
        hm hsum hf hfz htri
      have hIp : 0 < sr2CS2_Ip k s := sr2CS2_Ip_pos k s hs1 hm
      set Ip := sr2CS2_Ip k s with hIpd
      set I := sr2CS2_I s with hId
      set B := sr2CS2_bp k s f with hBd
      have hB : B = 2 * Ip / Real.pi * (1 + f / 6) := rfl
      have hBp : 0 < B := by rw [hB]; have := Real.pi_pos; positivity
      have hsqf : Real.sqrt f ≤ z / s 1 := by
        rw [le_div_iff₀ hs1]
        have : Real.sqrt f * s 1 = Real.sqrt (f * s 1 ^ 2) := by
          rw [Real.sqrt_mul hf, Real.sqrt_sq hs1.le]
        rw [this]; calc Real.sqrt (f * s 1 ^ 2) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt hfz
          _ = z := Real.sqrt_sq hz.le
      have hzb : c ≤ z / s 1 * B := hcb.trans (mul_le_mul_of_nonneg_right hsqf hBp.le)
      set u := |l0 - l2| / l1 with hu
      have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hl1p.le
      have hφs : |srPhi l0 l1 l2 z / s 1| = |srPhi l0 l1 l2 z| / s 1 := by
        rw [abs_div, abs_of_pos hs1]
      have hyq : |(l0 - l2) / s 1| / (l1 / s 1) = u := by
        rw [abs_div, abs_of_pos hs1, hu]; field_simp
      have hcase := sr2Pl_case (x 0 + x 1 + x 2 - e / s 1) (srPhi l0 l1 l2 z / s 1) (ζ / s 1)
        ((l0 - l2) / s 1) (l1 / s 1) (z / s 1 * B) α U c d0
        (by rw [hsumx]; exact div_nonneg hY0 hs1.le)
        (by rw [hsumx, ← sub_div, abs_div, abs_of_pos hs1]
            exact div_le_div_of_nonneg_right hζ hs1.le)
        (div_pos hl1p hs1) (by positivity) hc hzb
        (fun hy => div_nonneg (hsP (by
            have := (div_nonneg_iff.mp hy); rcases this with h | h
            · exact h.1
            · linarith [h.2])) hs1.le)
        (fun hy => div_nonpos_of_nonpos_of_nonneg (hsN (by
            rw [div_nonpos_iff] at hy; rcases hy with h | h
            · linarith [h.2]
            · exact h.1)) hs1.le)
        (by
          rw [hyq, hφs, le_div_iff₀ hs1]
          have h1 : z / s 1 * B * (u + α * u ^ 3) * s 1 = z * B * (u + α * u ^ 3) := by
            field_simp
          rw [h1]
          have h2 : z * B * (u + α * u ^ 3) ≤ z * B * (u + Ip ^ 2 / 6 * u ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [pow_nonneg hu0 3]
          refine h2.trans (le_of_eq_of_le ?_ hlo)
          rw [hB]; ring)
        (by
          rw [hyq, hφs, div_le_iff₀ hs1]
          have h1 : z / s 1 * B * U * u * s 1 = z * B * U * u := by field_simp
          rw [h1]
          refine hhi.trans ?_
          have hBU : 1 / I ≤ B * U := by
            rw [div_le_iff₀ (mul_pos hBp hI)] at hU
            rw [div_le_iff₀ hI]; nlinarith
          have : z * u / I = z * u * (1 / I) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hBU (by positivity : 0 ≤ z * u)
          linarith)
      have hplus : x 0 - x 2 - X = -((l0 - l2) / s 1) := by
        rw [hx0, hx2, hX]; field_simp; ring
      have hminus : x 2 - x 0 + X = (l0 - l2) / s 1 := by
        rw [hx0, hx2, hX]; field_simp; ring
      have hq : 1 - x 1 = l1 / s 1 := by rw [hx1]; field_simp; ring
      rcases hsign with ⟨hp, hs'⟩ | ⟨hp, hs'⟩
      · subst hp
        simp only [↓reduceIte]
        rw [hplus, hq]
        exact hcase.1 hs'
      · subst hp
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hminus, hq, sub_neg_eq_add]
        exact hcase.2 hs'
  -- back to actual units
  have hsc : ∀ a : Fin 3, srF (s a / s 1) (e / s 1) (t a / s 1) (x a) =
      srF (s a) e (t a) (s a - ![l0, l1, l2] a) := by
    intro a
    have : x a = (s a - ![l0, l1, l2] a) / s 1 := by
      fin_cases a <;> rfl
    rw [this]; exact sr2CS2_srF_scale _ _ _ _ _ hs1 he0.ne' (ht0 a).ne'
  have hk := key
  simp only [sr2Phi, Fin.sum_univ_three, hsc] at hk
  simpa using hk

end Sr2CS2Seven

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
# W21 CapSound2 (part 3): the contradiction in a radially split second cone (ModSr2CapSound2Cone)

At the second barycenter `p0` (masses `n`) in `Y1 = T_O X`, with the horizontal line split off
(`up`, `um`, coordinates `(−z/2, 0, z/2)`), `sr2CS2_cone` derives `False` from:

* the hemisphere `ζ` (`sr2Hemi_zeta`, W22) — one scalar for **all** contacts of both routes;
* the angular data of the leaf (`f s₁² ≤ z²`, `c ≤ √f·b`, `U ≥ 1/(bI)`, `α ≤ I²/6`) and, for
  each sign, coefficients `W` with the corner predicate `Sr2CornerRealK k` (`k`: `sum_clip`) and one of the two
  dual exclusions `Sr2CS2Excl` (route 1: `(N, w)`; route 2: `(w, N)` after recentring at the
  `w`-masses `n2` in `T_{p0} Y1` and taking logarithms again);
* the cost bound `Σ β(n2)·Y' ≤ G b*² T*` at the second center (from §3, (3) and the zero of the
  horizontal projection; `Y'` the divided loss vector of the level).

`sr2CS2_level_Y` is the divided loss vector of a barycenter level.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Cone

/-- The divided loss vector `Y'` at the barycenter `p` (masses `n`) of the triple `v`. -/
noncomputable def sr2CS2_level_Y {Y : Type} [MetricSpace Y] (hY : CATZero Y) (v : Fin 3 → Y)
    (p : Y) (s t n : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  srDivLoss t n (zbD n (fun a => dist p (v a))
    ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))])
    (fun k => s k ^ 2 - ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))] k ^ 2) e

/-- The two dual exclusions of §6 for coefficients `W`, scaled masses `N` (second center) and
`w` (tilted center), and cost `T*`: route 1 `(a, b) = (N, w)` or route 2 `(a, b) = (w, N)`.
This is the real content of a passing `dual` (ModSr2CapIvADual `sr2IvA_dual_direct` /
`sr2IvA_dual_inter`). -/
def Sr2CS2Excl (W N w : Fin 3 → ℝ) (Ts : ℝ) : Prop :=
  (∀ y : Fin 3 → ℝ, (∀ c, 0 ≤ y c) → (∀ r, sr2b W N r ≤ ∑ c, sr2M W N r c * y c) →
      ∑ c, w c * y c ≤ Ts → False) ∨
  (∀ y : Fin 3 → ℝ, (∀ c, 0 ≤ y c) → (∀ r, sr2b W w r ≤ ∑ c, sr2M W w r c * y c) →
      ∑ c, N c * y c ≤ Ts → False)

theorem sr2CS2_M_scale (W N : Fin 3 → ℝ) (k : ℝ) (hk : 0 < k) (hN : ∀ i, 0 < N i) (r c : Fin 3) :
    sr2M W (fun i => N i / k) r c = sr2M W N r c := by
  unfold sr2M
  split_ifs
  · congr 1
    have := hN r
    field_simp
  · rfl
  · rfl

theorem sr2CS2_b_scale (W N : Fin 3 → ℝ) (k : ℝ) (r : Fin 3) :
    sr2b W (fun i => N i / k) r = sr2b W N r / k := by
  unfold sr2b; ring

/-- (8) for the unscaled divided loss gives (8) for the scaled one `y = Y'/(G b*)`. -/
theorem sr2CS2_rows_scaled (W N Y : Fin 3 → ℝ) (G bs : ℝ) (hG : 0 < G) (hbs : 0 < bs)
    (hN : ∀ i, 0 < N i) (h : ∀ k, G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c) (r : Fin 3) :
    sr2b W (fun i => N i / bs) r ≤
      ∑ c, sr2M W (fun i => N i / bs) r c * (Y c / (G * bs)) := by
  rw [sr2CS2_b_scale]
  simp only [sr2CS2_M_scale W N bs hbs hN]
  have e : ∑ c, sr2M W N r c * (Y c / (G * bs)) = (∑ c, sr2M W N r c * Y c) / (G * bs) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e, div_le_div_iff₀ hbs (by positivity)]
  have := h r
  nlinarith

theorem sr2CS2_sum_scale (a y : Fin 3 → ℝ) (G bs : ℝ) :
    ∑ c, a c / bs * (y c / (G * bs)) = (∑ c, a c * y c) / (G * bs ^ 2) := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring

set_option maxHeartbeats 3200000 in
theorem sr2CS2_cone {Y1 : Type} [MetricSpace Y1] (hY1 : CATZero Y1)
    (H1 : SpectralPlacementPrices ℂ Y1) (v : Fin 3 → Y1) (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : Y1) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : Y1, ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (up um : TangentCone hY1 p0)
    (hop : (TangentCone.coneData hY1 p0).Opposite up um)
    (hu1 : (TangentCone.coneData hY1 p0).normSq up = 1)
    (hw_par : ∀ a, (TangentCone.coneData hY1 p0).Parallel up um (TangentCone.log hY1 p0 (v a)))
    (z : ℝ) (hz : 0 < z)
    (hcoord : (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 0)) -
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = -z / 2 ∧
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 2)) -
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = z / 2)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a)
    (hd'_le_s : dist (TangentCone.log hY1 p0 (v 1)) (TangentCone.log hY1 p0 (v 2)) ≤ s 0 ∧
                dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 2)) ≤ s 1 ∧
                dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 1)) ≤ s 2)
    (bs : ℝ) (hbs : 0 < bs) (n2 : ℝ → Fin 3 → ℝ) (Tst : ℝ → ℝ)
    (hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ)
    (k : Bool) (X c U α d0 f : ℝ) (hX : X = (s 0 - s 2) / s 1)
    (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2) (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsgn : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) X c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ)) :
    False := by
  set hW := TangentCone.catZero hY1 p0 with hWdef
  set T2 := TangentCone.coneData hY1 p0 with hT2def
  set w : Fin 3 → TangentCone hY1 p0 := fun a => TangentCone.log hY1 p0 (v a) with hwdef
  have hG : 0 < e * t 0 * t 1 * t 2 := by have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨H2, hH2_1, hH2_2⟩ := sr_zt_logPrices_scale H1 hY1 p0
  have hdiag2 : H2.diagonal {w 0, w 1, w 2} ≤ 1 := by
    have h := hH2_1 v; rw [zt_image_fin3, zt_image_fin3] at h; exact h.trans hdiag1
  have hscale2 : H2.diagonal {T2.scale 2 (w 0), T2.scale 2 (w 1), T2.scale 2 (w 2)} ≤ 2 := by
    have h := hH2_2 v; rw [zt_image_fin3, zt_image_fin3] at h; linarith
  obtain ⟨ζ, hζ⟩ := sr2Hemi_zeta (hW := hW) H2 hop hu1 w hw_par hscale2 hz hcoord
  have hrun : ∀ (plus : Bool),
      ((plus = true ∧ -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1) ∨
        (plus = false ∧ ζ / s 1 < -(z / s 1 * sr2CS2_bp k s f) * d0)) → False := by
    intro plus hsign
    obtain ⟨W, θ, hW1, hcor, hw0, hex⟩ := hsgn plus
    obtain ⟨hn20, hn21, hwy⟩ := hn2 θ hw0
    set Ts := Tst θ with hTs
    -- (7) at every contact of a chord, from a dominated triangle
    have h7F : ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T2 hW H2 up um w z F →
        sr2HemiL0 F ≤ s 0 → sr2HemiL1 F ≤ s 1 → sr2HemiL2 F ≤ s 2 →
        1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2HemiL0 F) +
          (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2HemiL1 F) +
          (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2HemiL2 F) := by
      intro F hF hl0 hl1 hl2
      exact sr2CS2_sevenK k s t W e X c U α d0 z f ζ plus he he0 hs0 ht0 hX hz hf hfz hm hc hcb hU
        hα0 hα hsign hcor F hF.1 hF.2.1 hF.2.2.1 hl0 hl1 hl2 (hζ F hF)
    -- route 1 level: contacts in `T_{p0} Y1`
    have h7 : ∀ c : SrDiffContact hW w,
        1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2CS2_cl hW w c 0) +
          (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2CS2_cl hW w c 1) +
          (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2CS2_cl hW w c 2) := by
      intro c
      obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord H2 hop hu1 w hw_par hcoord c.hij c.hik c.hjk
        c.hl0 c.hl1 c.hf
      have e0 : sr2CS2_cl hW w c 0 = sr2HemiL0 F := h0.symm
      have e1 : sr2CS2_cl hW w c 1 = sr2HemiL1 F := h1.symm
      have e2 : sr2CS2_cl hW w c 2 = sr2HemiL2 F := h2.symm
      rw [e0, e1, e2]
      refine h7F F hF ?_ ?_ ?_
      · rw [h0]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.1
      · rw [h1]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.1
      · rw [h2]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.2
    obtain ⟨hY0, h8⟩ := sr2CS2_rows hY1 H1 v hdiag1 p0 n hn0 hn1 hmin s t W e he he0 hs0 hs1 ht
      ht0 hN0 hW1 hd'_le_s h7
    set Y' := sr2CS2_level_Y hY1 v p0 s t n e with hY'def
    rcases hex with r1 | r2
    · refine r1 (fun c => Y' c / ((e * t 0 * t 1 * t 2) * bs)) (fun c => div_nonneg (hY0 c)
        (by positivity)) (sr2CS2_rows_scaled W (srBeta t n) Y' _ bs hG hbs hN0 h8) ?_
      rw [sr2CS2_sum_scale, div_le_iff₀ (by positivity)]
      linarith
    · -- route 2: recentre at the `w`-masses `n2` in `T_{p0} Y1` and take logarithms again
      obtain ⟨p2, hp2min, -⟩ := sr_cat0_barycenter hW (by norm_num) w (n2 θ) hn20
      have hp2par := sr2Hemi_bary_parallel hW hop hu1 w hw_par (n2 θ) hn20 hp2min
      obtain ⟨Hp, hHp, -⟩ := sr_zt_logPrices_scale H2 hW p2
      set hW2 := TangentCone.catZero hW p2 with hW2def
      have hd2 : dist (TangentCone.log hW p2 (w 1)) (TangentCone.log hW p2 (w 2)) ≤ s 0 ∧
          dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 2)) ≤ s 1 ∧
          dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 1)) ≤ s 2 :=
        ⟨(TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.1,
         (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.1,
         (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.2⟩
      have h7' : ∀ c : SrDiffContact hW2 (fun a => TangentCone.log hW p2 (w a)),
          1 ≤ (1 - W 0) * srF (s 0) e (t 0)
                (s 0 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 0) +
            (1 - W 1) * srF (s 1) e (t 1)
                (s 1 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 1) +
            (1 - W 2) * srF (s 2) e (t 2)
                (s 2 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 2) := by
        intro c
        obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord_log H2 hop hu1 w hw_par hcoord hp2par Hp
          hHp c.hij c.hik c.hjk c.hl0 c.hl1 c.hf
        have e0 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 0 = sr2HemiL0 F := h0.symm
        have e1 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 1 = sr2HemiL1 F := h1.symm
        have e2 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 2 = sr2HemiL2 F := h2.symm
        rw [e0, e1, e2]
        refine h7F F hF ?_ ?_ ?_
        · rw [h0]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.1
        · rw [h1]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.2.1
        · rw [h2]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.2.2
      obtain ⟨hYb0, h8b⟩ := sr2CS2_rows hW H2 w hdiag2 p2 (n2 θ) hn20 hn21 hp2min s t W e he he0 hs0
        hs1 ht ht0 hw0 hW1 hd2 h7'
      set Yb := sr2CS2_level_Y hW w p2 s t (n2 θ) e with hYbdef
      -- (3): `β(n)·Ȳ ≤ β(n2)·Y'`
      have h3 : ∑ k, srBeta t n k * Yb k ≤ ∑ k, srBeta t (n2 θ) k * Y' k := by
        have hr' : ∀ i, dist p2 (w i) ^ 2 =
            dist p0 (v i) ^ 2 - 2 * T2.pairing p2 (w i) + T2.normSq p2 := by
          intro i
          have h := T2.dist_sq p2 (w i)
          rw [hwdef, TangentCone.normSq_log] at h
          simp only [hwdef]; linarith
        have hPn : ∑ i : Fin 3, n2 θ i * T2.pairing p2 (w i) = T2.normSq p2 := by
          have h := sr_radial_stationarity T2 w (n2 θ) (by simpa [Fin.sum_univ_three] using hn21) p2
            hp2min
          rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [T2.pairing_comm]
        have hPm : ∑ i : Fin 3, n i * T2.pairing p2 (w i) ≤ 0 :=
          zb_wpairing_cone hY1 p0 v n (fun i => (hn0 i).le) hmin p2
        have := sr_secondBary_sumK_le s t n (n2 θ) (fun a => dist p0 (v a)) (fun a => dist p2 (w a))
          ![dist (w 1) (w 2), dist (w 0) (w 2), dist (w 0) (w 1)]
          ![dist (TangentCone.log hW p2 (w 1)) (TangentCone.log hW p2 (w 2)),
            dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 2)),
            dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 1))]
          e (fun i => T2.pairing p2 (w i)) (T2.normSq p2) he (ht 0) (ht 1) (ht 2)
          (ht0 0).ne' (ht0 1).ne' (ht0 2).ne' hn1 hn21 hr' hPn hPm
        exact this
      refine r2 (fun c => Yb c / ((e * t 0 * t 1 * t 2) * bs)) (fun c => div_nonneg (hYb0 c)
        (by positivity)) (sr2CS2_rows_scaled W (srBeta t (n2 θ)) Yb _ bs hG hbs hw0 h8b) ?_
      rw [sr2CS2_sum_scale, div_le_iff₀ (by positivity)]
      linarith
  by_cases hcase : -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1
  · exact hrun true (Or.inl ⟨rfl, hcase⟩)
  · exact hrun false (Or.inr ⟨rfl, lt_of_not_ge hcase⟩)

end Sr2CS2Cone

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
# W21 CapSound2 (part 4): identity (2) and the radial split (ModSr2CapSound2Split)

* `sr2CS2_eq2`: the change-of-center identity behind (2):
  `Σ μ_i r_i² = V(μ) + 𝒰(μ − m, μ − m) − (2β(μ) − β(m))·Y` (from (1) at `m` and at `q = μ − m`).
* `sr2CS2_split`: the radial split at a point `p0 ≠ o` of a CAT(0) cone (contact-era step 4 of
  `sr_contact_cell_exists`): a unit opposite pair `up, um` in `T_{p0}` with every logged site
  parallel and `⟨up, log v_k⟩ = (⟨p0, v_k⟩ − |p0|²)/|p0|`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Split

theorem sr2CS2_eq2 (s t μ m r d : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hμ : μ 0 + μ 1 + μ 2 = 1) (hm : m 0 + m 1 + m 2 = 1) :
    ∑ i : Fin 3, μ i * r i ^ 2 = srV s t e μ + srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) -
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) *
        srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := by
  have h1 := sr_sum_loss_eq s t m r d e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
  have h2 := sr_zeroSum_radSq s t m r d (fun i => μ i - m i) e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
    (by linarith)
  simp only at h1 h2
  have hβ : ∀ k, srBeta t (fun i => μ i - m i) k = srBeta t μ k - srBeta t m k :=
    fun k => srBeta_sub t μ m k
  simp only [hβ] at h2
  have hV : srV s t e μ = srV s t e m +
      (∑ i : Fin 3, ∑ j : Fin 3, (μ i - m i) * srUEntry s t e i j * m j) +
      (∑ i : Fin 3, (μ i - m i) * srYSq t e i) -
      srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) := by
    have hs : ∀ i j, srUEntry s t e i j = srUEntry s t e j i := srUEntry_symm s t e
    simp only [srV, srUForm, Fin.sum_univ_three]
    rw [hs 1 0, hs 2 0, hs 2 1]
    ring
  have hL : ∑ k : Fin 3, srLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k =
      ∑ k : Fin 3, srBeta t m k * srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := rfl
  have hsplit : ∑ i : Fin 3, μ i * r i ^ 2 =
      ∑ i : Fin 3, m i * r i ^ 2 + ∑ i : Fin 3, (μ i - m i) * r i ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [hsplit, h2]
  simp only [Fin.sum_univ_three] at h1 hL hV ⊢
  rw [hL] at h1
  nlinarith [h1, hV]

set_option maxHeartbeats 800000 in
/-- **The radial split** at `p0 ≠ o` in a CAT(0) cone. -/
theorem sr2CS2_split {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (p0 : TangentCone hX O)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0) :
    ∃ up um : TangentCone (TangentCone.catZero hX O) p0,
      (TangentCone.coneData (TangentCone.catZero hX O) p0).Opposite up um ∧
      (TangentCone.coneData (TangentCone.catZero hX O) p0).normSq up = 1 ∧
      (∀ k, (TangentCone.coneData (TangentCone.catZero hX O) p0).Parallel up um
        (TangentCone.log (TangentCone.catZero hX O) p0 (v k))) ∧
      ∀ k, (TangentCone.coneData (TangentCone.catZero hX O) p0).pairing up
        (TangentCone.log (TangentCone.catZero hX O) p0 (v k)) =
        ((TangentCone.coneData hX O).pairing p0 (v k) -
          dist (TangentCone.coneData hX O).vertex p0 ^ 2) /
          dist (TangentCone.coneData hX O).vertex p0 := by
  set hY1 := TangentCone.catZero hX O
  set T1 := TangentCone.coneData hX O
  set np0 := dist T1.vertex p0 with hnp
  set q0 := T1.vertex; set q2 := T1.scale 2 p0
  have hd_q0q2 : dist q0 q2 = 2 * np0 := by
    have h := T1.radial_metric 0 2 le_rfl (by norm_num) p0 p0; rw [T1.scale_zero, dist_self] at h
    exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp
      (by simp only [q0, q2, np0]; linarith)
  have hd_p0q2 : dist p0 q2 = np0 := by
    have h := T1.radial_metric 1 2 zero_le_one (by norm_num) p0 p0; rw [T1.scale_one, dist_self] at h
    exact (pow_left_inj₀ dist_nonneg hnp0.le (by norm_num : 2 ≠ 0)).mp
      (by simp only [q2, np0]; linarith)
  have hmid : CATZero.mid hY1 q0 q2 = p0 :=
    (CATZero.eq_segment_of_dist hY1 (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by rw [hd_q0q2]; ring) (by rw [hd_p0q2, hd_q0q2]; ring)).symm
  set T2 := TangentCone.coneData hY1 p0
  set up := T2.scale (1 / np0) (TangentCone.log hY1 p0 q2)
  set um := T2.scale (1 / np0) (TangentCone.log hY1 p0 q0)
  have hmid_eq : ∀ x : TangentCone hX O,
      dist x (CATZero.mid hY1 q0 q2) ^ 2 =
        (dist x q0 ^ 2 + dist x q2 ^ 2) / 2 - dist q0 q2 ^ 2 / 4 := by
    intro x; rw [hmid, dist_comm x q0]
    have h1 := T1.radial_metric 1 2 zero_le_one (by norm_num) x p0; rw [T1.scale_one] at h1
    have h2 := T1.radial_metric 0 2 le_rfl (by norm_num) p0 p0; rw [T1.scale_zero, dist_self] at h2
    simp only [q0, q2]; linarith
  have hop_raw : T2.Opposite (TangentCone.log hY1 p0 q2) (TangentCone.log hY1 p0 q0) := by
    have h := (TangentCone.opposite_mid_logs hY1 q0 q2).symm; rwa [hmid] at h
  have hnq2 : T2.normSq (TangentCone.log hY1 p0 q2) = np0 ^ 2 := by
    rw [TangentCone.normSq_log, hd_p0q2]
  have hop_u : T2.Opposite up um :=
    ⟨by rw [T2.normSq_scale (by positivity), T2.normSq_scale (by positivity), hop_raw.1],
     by rw [T2.pairing_scale (by positivity) (by positivity), hop_raw.2,
       T2.normSq_scale (by positivity)]; ring⟩
  have hu1 : T2.normSq up = 1 := by
    rw [T2.normSq_scale (by positivity), hnq2]; field_simp [hnp0.ne']
  refine ⟨up, um, hop_u, hu1, fun k => ?_, fun k => ?_⟩
  · have hm := (TangentCone.midpoint_equality_parallel hY1 (v k) q0 q2 (hmid_eq (v k))).1
    rw [hmid] at hm
    unfold ConeData.Parallel at hm ⊢
    rw [T2.pairing_scale_left (by positivity), T2.pairing_scale_left (by positivity), ← mul_add,
      add_comm, hm, mul_zero]
  · have hm := TangentCone.midpoint_equality_parallel hY1 (v k) q0 q2 (hmid_eq (v k))
    rw [hmid] at hm
    rw [T2.pairing_scale_left (by positivity)]
    unfold ConeData.pairing
    rw [hnq2, TangentCone.normSq_log, dist_comm (TangentCone.log hY1 p0 q2), hm.2.2]
    have h1 := T1.radial_metric 1 2 zero_le_one (by norm_num) (v k) p0
    rw [T1.scale_one] at h1
    have hP := T1.dist_sq p0 (v k)
    rw [dist_comm (v k) p0] at h1
    simp only [q2, np0, ConeData.normSq] at h1 hP ⊢
    have hnum : (dist T1.vertex p0 ^ 2 + dist p0 (v k) ^ 2 - dist (v k) (T1.scale 2 p0) ^ 2) / 2 =
        T1.pairing p0 (v k) - dist T1.vertex p0 ^ 2 := by
      have : dist (v k) (T1.scale 2 p0) ^ 2 =
          2 * dist p0 (v k) ^ 2 - dist T1.vertex (v k) ^ 2 + 2 * dist T1.vertex p0 ^ 2 := by
        linarith
      linarith
    have hP2 : T1.pairing p0 (v k) =
        (dist T1.vertex p0 ^ 2 + dist T1.vertex (v k) ^ 2 - dist p0 (v k) ^ 2) / 2 := by
      linarith
    rw [hnum, hP2]; ring

end Sr2CS2Split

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
# W21 box ↔ geometry identities, part 2 (ModSr2CapGeomIdA)

* group 1: `gRat₁ k = τ_k / τ₀`; with `μ_k = t_k(τ_i+τ_j)/Σ_l t_l(τ_m+τ_n)`:
  `μ > 0`, `Σ μ = 1`, `srBeta t μ i / srBeta t μ 0 = τ_i / τ₀`, `srBeta t μ 0 > 0`;
* group 2: `s_k/s₁`, `e/s₁`, `t_k/s₁`, `X = (s₀ − s₂)/s₁`;
* group 3: `hd_i = srBeta t Hst i` (`Hst = t₁ · srHvec`), `gRat₃ 3, 4 = srBeta t srZ 0, 1`;
* group 4: `L = G / s₁²`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIA

/-! ## Evaluation of the atoms -/

theorem sr2GI_evS0 (z : ℕ → ℝ) : (Sr2Cap.fS 0).eval z = sr2GI_S z 0 := rfl
theorem sr2GI_evS1 (z : ℕ → ℝ) : (Sr2Cap.fS 1).eval z = sr2GI_S z 1 := rfl
theorem sr2GI_evS2 (z : ℕ → ℝ) : (Sr2Cap.fS 2).eval z = sr2GI_S z 2 := rfl
theorem sr2GI_evT0 (z : ℕ → ℝ) : (Sr2Cap.fT 0).eval z = sr2GI_T z 0 := rfl
theorem sr2GI_evT1 (z : ℕ → ℝ) : (Sr2Cap.fT 1).eval z = sr2GI_T z 1 := rfl
theorem sr2GI_evT2 (z : ℕ → ℝ) : (Sr2Cap.fT 2).eval z = sr2GI_T z 2 := rfl
theorem sr2GI_evE (z : ℕ → ℝ) : Sr2Cap.fE.eval z = sr2GI_E z := rfl
theorem sr2GI_evD (z : ℕ → ℝ) : Sr2Cap.fDelta.eval z = sr2GI_D z := rfl

/-- The simp set turning a form into an expression in the atoms. -/
macro "sr2GI_ev" : tactic => `(tactic| simp only [Sr2Cap.eK, Sr2Cap.eAdd, Sr2Cap.eSub,
  Sr2Cap.eMul, Sr2Cap.eSq, Sr2Cap.eSc, Sr2Cap.eSum3, Sr2Cap.fa0, Sr2Cap.fa1, Sr2Cap.fa2,
  Sr2Cap.fTriples, Sr2Cap.fA0, Sr2Cap.fA1, Sr2Cap.fA2, Sr2Cap.fA, Sr2Cap.fH, Sr2Cap.fG2,
  Ck.E.eval, sr2GI_evS0, sr2GI_evS1, sr2GI_evS2, sr2GI_evT0, sr2GI_evT1, sr2GI_evT2, sr2GI_evE,
  sr2GI_evD, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_add,
  Int.cast_sub, Int.cast_pow])

/-! ## Abstract identities -/

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem Sr2GIAt.s_ratio (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : s k / s 1 = S k / S 1 := by
  rw [A.hs, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.e_ratio (A : Sr2GIAt s t e S T E δ) : e / s 1 = E / S 1 := by
  rw [A.he, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.t_ratio (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : t k / s 1 = T k / S 1 := by
  rw [A.ht, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.X_ratio (A : Sr2GIAt s t e S T E δ) :
    (s 0 - s 2) / s 1 = (S 0 - S 2) / S 1 := by
  rw [A.hs, A.hs, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.L_ratio (A : Sr2GIAt s t e S T E δ) :
    E * (T 0 * T 1 * T 2) / (δ ^ 2 * S 1 ^ 2) = e * t 0 * t 1 * t 2 / s 1 ^ 2 := by
  rw [A.he, A.ht, A.ht, A.ht, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.e_pos (A : Sr2GIAt s t e S T E δ) : 0 < e := by
  rw [A.he]; exact div_pos A.Epos A.δpos

theorem Sr2GIAt.t_pos (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : 0 < t k := by
  rw [A.ht]; exact div_pos (A.Tpos k) A.δpos

theorem Sr2GIAt.s_pos (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : 0 < s k := by
  rw [A.hs]; exact div_pos (A.Spos k) A.δpos

/-- `Hst = t₁ · H`. -/
noncomputable def sr2GI_Hst (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => t 1 * srHvec i

theorem Sr2GIAt.hd0 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 0 = (T 1 * T 2 + 2 * (T 0 * T 2) - T 0 * T 1) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.hd1 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 1 =
      (-1 : ℝ) * (T 1 * T 2 + 2 * (T 0 * T 2) + T 0 * T 1) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.hd2 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 2 = (T 0 * T 1 + 2 * (T 0 * T 2) - T 1 * T 2) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ0 (A : Sr2GIAt s t e S T E δ) :
    srBeta t srZ 0 = 2 * δ * (T 2 + T 0) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ1 (A : Sr2GIAt s t e S T E δ) :
    srBeta t srZ 1 = 2 * δ * (T 0 - T 2) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ2 (_A : Sr2GIAt s t e S T E δ) : srBeta t srZ 2 = -srBeta t srZ 0 := by
  simp only [srBeta, srZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ## The masses of the stronger test -/

/-- `mass_k = τ_i + τ_j` for cyclic `(k, i, j)`. -/
def sr2GI_mass (τ : Fin 3 → ℝ) (k : Fin 3) : ℝ := τ (k + 1) + τ (k + 2)

/-- `Σ_l t_l mass_l`. -/
noncomputable def sr2GI_msum (t τ : Fin 3 → ℝ) : ℝ :=
  t 0 * sr2GI_mass τ 0 + t 1 * sr2GI_mass τ 1 + t 2 * sr2GI_mass τ 2

/-- `μ_k = t_k mass_k / Σ_l t_l mass_l`. -/
noncomputable def sr2GI_mu (t τ : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  t k * sr2GI_mass τ k / sr2GI_msum t τ

theorem sr2GI_msum_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    0 < sr2GI_msum t τ := by
  have := ht 0; have := ht 1; have := ht 2; have := hτ 0; have := hτ 1; have := hτ 2
  unfold sr2GI_msum sr2GI_mass
  simp only [Fin.isValue, Fin.reduceAdd]
  positivity

theorem sr2GI_mu_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (k : Fin 3) :
    0 < sr2GI_mu t τ k := by
  unfold sr2GI_mu
  have := sr2GI_msum_pos ht hτ
  have : 0 < sr2GI_mass τ k := by unfold sr2GI_mass; linarith [hτ (k + 1), hτ (k + 2)]
  have := ht k
  positivity

theorem sr2GI_mu_sum {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    sr2GI_mu t τ 0 + sr2GI_mu t τ 1 + sr2GI_mu t τ 2 = 1 := by
  have := sr2GI_msum_pos ht hτ
  unfold sr2GI_mu
  rw [← add_div, ← add_div, div_eq_one_iff_eq this.ne']
  rfl

/-- `β_i(μ) = τ_i / Σ_l t_l mass_l`. -/
theorem sr2GI_beta_mu {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (i : Fin 3) :
    srBeta t (sr2GI_mu t τ) i = τ i / sr2GI_msum t τ := by
  have := sr2GI_msum_pos ht hτ
  have := ht 0; have := ht 1; have := ht 2
  fin_cases i <;>
  · simp only [srBeta, sr2GI_mu, sr2GI_mass, Fin.isValue, Fin.reduceAdd, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    field_simp; ring

theorem sr2GI_bs_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    0 < srBeta t (sr2GI_mu t τ) 0 := by
  rw [sr2GI_beta_mu ht hτ]; exact div_pos (hτ 0) (sr2GI_msum_pos ht hτ)

theorem sr2GI_beta_ratio {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (i : Fin 3) :
    srBeta t (sr2GI_mu t τ) i / srBeta t (sr2GI_mu t τ) 0 = τ i / τ 0 := by
  rw [sr2GI_beta_mu ht hτ, sr2GI_beta_mu ht hτ]
  have := sr2GI_msum_pos ht hτ; have := hτ 0
  field_simp

/-! ## The ratios of `gs` at `z = C.zpt u` -/

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

/-- The integer scales as a real triple. -/
noncomputable def sr2GI_tau (τ0 τ1 τ2 : ℤ) : Fin 3 → ℝ := ![(τ0 : ℝ), (τ1 : ℝ), (τ2 : ℝ)]

theorem sr2GI_g1 (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 1 (0, [])) C u k = sr2GI_tau τ0 τ1 τ2 k / sr2GI_tau τ0 τ1 τ2 0 := by
  rw [sr2GI_gRat hwf hgs 1 k (by norm_num)]
  fin_cases k <;> rfl

/-- Group 1 at a positive point: the box `B_i` encloses `β_i(μ)/β_0(μ)`. -/
theorem sr2GI_g1_beta (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) {t : Fin 3 → ℝ} (ht : ∀ k, 0 < t k)
    (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 1 (0, [])) C u k =
      srBeta t (sr2GI_mu t (sr2GI_tau τ0 τ1 τ2)) k /
        srBeta t (sr2GI_mu t (sr2GI_tau τ0 τ1 τ2)) 0 := by
  rw [sr2GI_g1 hwf hgs, sr2GI_beta_ratio ht hτ]

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

theorem sr2GI_g2_s (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u k = sr2GI_s (C.zpt u) k / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 k (by norm_num), (sr2GI_at _ hz0 hz1 hz2).s_ratio]
  fin_cases k <;> rfl

theorem sr2GI_g2_e :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u 3 = sr2GI_e (C.zpt u) / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 3 (by norm_num), (sr2GI_at _ hz0 hz1 hz2).e_ratio]; rfl

theorem sr2GI_g2_t (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u (k + 4) =
      sr2GI_t (C.zpt u) k / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 (k + 4) (by omega), (sr2GI_at _ hz0 hz1 hz2).t_ratio]
  fin_cases k <;> rfl

theorem sr2GI_g2_X :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u 7 =
      (sr2GI_s (C.zpt u) 0 - sr2GI_s (C.zpt u) 2) / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 7 (by norm_num), (sr2GI_at _ hz0 hz1 hz2).X_ratio]
  rfl

theorem sr2GI_g4_L :
    Sr2Cap.gRat (gs.getD 4 (0, [])) C u 0 =
      sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 * sr2GI_t (C.zpt u) 2 /
        sr2GI_s (C.zpt u) 1 ^ 2 := by
  rw [sr2GI_gRat hwf hgs 4 0 (by norm_num), ← (sr2GI_at _ hz0 hz1 hz2).L_ratio]
  show Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fE Sr2Cap.fTriples) /
    Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSq Sr2Cap.fDelta) (Sr2Cap.eSq (Sr2Cap.fS 1))) = _
  sr2GI_ev
  ring

theorem sr2GI_g3_hd (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u k = srBeta (sr2GI_t (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) k := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 k (by omega)]
  fin_cases k
  · show Ck.E.eval _ (Sr2Cap.eSub (Sr2Cap.eAdd Sr2Cap.fa0 (Sr2Cap.eSc 2 Sr2Cap.fa1))
      Sr2Cap.fa2) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ _ 0
    rw [A.hd0]; sr2GI_ev
  · show Ck.E.eval _ (Sr2Cap.eSc (-1) (Sr2Cap.eAdd (Sr2Cap.eAdd Sr2Cap.fa0
      (Sr2Cap.eSc 2 Sr2Cap.fa1)) Sr2Cap.fa2)) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) =
      srBeta _ _ 1
    rw [A.hd1]; sr2GI_ev
  · show Ck.E.eval _ (Sr2Cap.eSub (Sr2Cap.eAdd Sr2Cap.fa2 (Sr2Cap.eSc 2 Sr2Cap.fa1))
      Sr2Cap.fa0) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ _ 2
    rw [A.hd2]; sr2GI_ev

theorem sr2GI_g3_pZ0 :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 = srBeta (sr2GI_t (C.zpt u)) srZ 0 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 3 (by omega)]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 2 Sr2Cap.fDelta) (Sr2Cap.eAdd (Sr2Cap.fT 2)
      (Sr2Cap.fT 0))) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ srZ 0
  rw [A.pZ0]; sr2GI_ev

theorem sr2GI_g3_pZ1 :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 4 = srBeta (sr2GI_t (C.zpt u)) srZ 1 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 4 (by omega)]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 2 Sr2Cap.fDelta) (Sr2Cap.eSub (Sr2Cap.fT 0)
      (Sr2Cap.fT 2))) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ srZ 1
  rw [A.pZ1]; sr2GI_ev

end AtZ

end Sr2GIA

end Modular
end APSPResearch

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
# W21 box ↔ geometry identities, part 3: the `U` forms (ModSr2CapGeomIdU)

Actual units at `z = C.zpt u` (`z_i > 0`), `s, e, t` as in ModSr2CapGeomId,
`G = e t₀ t₁ t₂`, `Hst = t₁ · srHvec`, `a = U(Hst, Z)/U(Hst, Hst)`, `Pst = Z − a·Hst`:

* `Sr2GIAt.uform`: `U(a, b)` in the atoms, with `U_ij = A_k / (4 T_i T_j δ²)`;
* `sr2GI_g7_a`: `gRat₇ 0 = a`; `sr2GI_g5_h`: `gRat₅ 0 = U(Hst, Hst)/G`;
  `sr2GI_g6_ZZ`: `gRat₆ 0 = U(Z, Z)/G`;
* `sr2GI_R`: `gRat₆ 0 − gRat₇ 0² · gRat₅ 0 = U(Pst, Pst)/G` (when `U(Hst, Hst) ≠ 0`, e.g. from the
  box: `sr2GI_h_ne`); `sr2GI_perp`: `U(Hst, Pst) = 0`;
* `sr2GI_pd`: `gRat₃ 3 − gRat₇ 0 · gRat₃ 0 = β₀(Pst)` etc. (the three `BoxSem.pd` values).
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIU

/-- `A_k = 4 S_k² T_i T_j − E T_k (T_i + T_j)²`. -/
def sr2GI_A (S T : Fin 3 → ℝ) (E : ℝ) (k i j : Fin 3) : ℝ :=
  4 * S k ^ 2 * T i * T j - E * T k * (T i + T j) ^ 2

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem Sr2GIAt.two_sub (A : Sr2GIAt s t e S T E δ) (k i j : Fin 3)
    (hk : S i + S j + S k = S 0 + S 1 + S 2) :
    2 - s k = (T i + T j) / (2 * δ) := by
  have := A.δpos
  rw [A.hs, A.hT, A.hT]
  field_simp
  linarith [A.hsum]

theorem Sr2GIAt.entry (A : Sr2GIAt s t e S T E δ) (k i j : Fin 3)
    (hk : S i + S j + S k = S 0 + S 1 + S 2) :
    s k ^ 2 - e * t k * (2 - s k) ^ 2 / (t i * t j) =
      sr2GI_A S T E k i j / (4 * T i * T j * δ ^ 2) := by
  have := A.δpos; have := A.Tpos i; have := A.Tpos j
  rw [A.two_sub k i j hk, A.hs, A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_A
  field_simp
  ring

/-- `U(a, b)` in the atoms. -/
theorem Sr2GIAt.uform (A : Sr2GIAt s t e S T E δ) (a b : Fin 3 → ℝ) :
    srUForm s t e a b =
      -((a 0 * b 1 + a 1 * b 0) * (sr2GI_A S T E 2 0 1 / (4 * T 0 * T 1 * δ ^ 2)) +
        (a 0 * b 2 + a 2 * b 0) * (sr2GI_A S T E 1 0 2 / (4 * T 0 * T 2 * δ ^ 2)) +
        (a 1 * b 2 + a 2 * b 1) * (sr2GI_A S T E 0 1 2 / (4 * T 1 * T 2 * δ ^ 2))) / 2 := by
  have e01 := A.entry 2 0 1 (by ring)
  have e02 := A.entry 1 0 2 (by ring)
  have e12 := A.entry 0 1 2 (by ring)
  have e10 := A.entry 2 1 0 (by ring)
  have e20 := A.entry 1 2 0 (by ring)
  have e21 := A.entry 0 2 1 (by ring)
  have s10 : sr2GI_A S T E 2 1 0 / (4 * T 1 * T 0 * δ ^ 2) =
      sr2GI_A S T E 2 0 1 / (4 * T 0 * T 1 * δ ^ 2) := by unfold sr2GI_A; ring
  have s20 : sr2GI_A S T E 1 2 0 / (4 * T 2 * T 0 * δ ^ 2) =
      sr2GI_A S T E 1 0 2 / (4 * T 0 * T 2 * δ ^ 2) := by unfold sr2GI_A; ring
  have s21 : sr2GI_A S T E 0 2 1 / (4 * T 2 * T 1 * δ ^ 2) =
      sr2GI_A S T E 0 1 2 / (4 * T 1 * T 2 * δ ^ 2) := by unfold sr2GI_A; ring
  unfold srUForm srUEntry
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false,
    show zbThird 0 1 = 2 from rfl, show zbThird 0 2 = 1 from rfl,
    show zbThird 1 0 = 2 from rfl, show zbThird 1 2 = 0 from rfl,
    show zbThird 2 0 = 1 from rfl, show zbThird 2 1 = 0 from rfl]
  rw [e01, e02, e12, e10, e20, e21, s10, s20, s21]
  ring

/-- `hform = 2T₀A₀ + 2T₂A₂ − T₁A₁`. -/
def sr2GI_hf (S T : Fin 3 → ℝ) (E : ℝ) : ℝ :=
  2 * T 0 * sr2GI_A S T E 0 1 2 + 2 * T 2 * sr2GI_A S T E 2 0 1 - T 1 * sr2GI_A S T E 1 2 0

/-- `g₂ = 2(T₂A₂ − T₀A₀)`. -/
def sr2GI_g2f (S T : Fin 3 → ℝ) (E : ℝ) : ℝ :=
  2 * (T 2 * sr2GI_A S T E 2 0 1 - T 0 * sr2GI_A S T E 0 1 2)

theorem Sr2GIAt.uHH (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) =
      sr2GI_hf S T E * T 1 / (16 * T 0 * T 2 * δ ^ 4) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_hf, sr2GI_A]
  field_simp
  ring

theorem Sr2GIAt.uHZ (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) srZ = sr2GI_g2f S T E * δ / (16 * T 0 * T 2 * δ ^ 4) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [sr2GI_Hst, srHvec, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_g2f, sr2GI_A]
  field_simp
  ring

theorem Sr2GIAt.uZZ (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e srZ srZ = sr2GI_A S T E 1 2 0 / (4 * T 0 * T 2 * δ ^ 2) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [srZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_A]
  field_simp
  ring

/-- `a = U(Hst, Z)/U(Hst, Hst) = g₂ δ/(hform T₁)` (both sides `0` if `hform = 0`). -/
theorem Sr2GIAt.a_eq (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) =
      sr2GI_g2f S T E * δ / (sr2GI_hf S T E * T 1) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 2
  rw [A.uHZ, A.uHH, div_div_div_cancel_right₀ (by positivity)]

/-- `Pst = Z − a·Hst`. -/
noncomputable def sr2GI_Pst (s t : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ := fun i =>
  srZ i - srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) *
    sr2GI_Hst t i

theorem sr2GI_perp_gen (s t : Fin 3 → ℝ) (e : ℝ)
    (hh : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0) :
    srUForm s t e (sr2GI_Hst t) (sr2GI_Pst s t e) = 0 := by
  have : sr2GI_Pst s t e = fun i => 1 * srZ i +
      (-(srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t))) *
        sr2GI_Hst t i := by
    funext i; unfold sr2GI_Pst; ring
  rw [this, srUForm_add_right, srUForm_smul_right, srUForm_smul_right]
  field_simp
  ring

theorem sr2GI_PP_gen (s t : Fin 3 → ℝ) (e : ℝ)
    (hh : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0) :
    srUForm s t e (sr2GI_Pst s t e) (sr2GI_Pst s t e) =
      srUForm s t e srZ srZ -
        (srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t)) ^ 2 *
          srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) := by
  set a := srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t)
  have hP : sr2GI_Pst s t e = fun i => 1 * srZ i + (-a) * sr2GI_Hst t i := by
    funext i; unfold sr2GI_Pst; ring
  have hperp := sr2GI_perp_gen s t e hh
  rw [hP] at hperp ⊢
  rw [srUForm_add_left, srUForm_smul_left, srUForm_smul_left, hperp,
    srUForm_add_right, srUForm_smul_right, srUForm_smul_right,
    srUForm_symm s t e srZ (sr2GI_Hst t)]
  have : a * srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) = srUForm s t e (sr2GI_Hst t) srZ := by
    simp only [a]; field_simp
  linear_combination a * this

theorem sr2GI_betaP (s t : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) :
    srBeta t (sr2GI_Pst s t e) i = srBeta t srZ i -
      srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) *
        srBeta t (sr2GI_Hst t) i := by
  unfold sr2GI_Pst srBeta; ring


/-! ## The ratios of `gs` at `z = C.zpt u` -/

theorem sr2GI_mem_pos {I : SrIval} {x : ℝ} (h : I.mem x) (hlo : 0 < I.lo) : 0 < x := by
  have h1 := h.1
  have hT := srTick_real_pos
  have : (0 : ℝ) < x * (srTick : ℝ) := lt_of_lt_of_le (by exact_mod_cast hlo) h1
  exact pos_of_mul_pos_left this hT.le

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

/-- Group 5: `h = U(Hst, Hst)/G`. -/
theorem sr2GI_g5_h :
    Sr2Cap.gRat (gs.getD 5 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 5 0 (by norm_num), A.uHH]
  show Ck.E.eval _ Sr2Cap.fH / Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 16 Sr2Cap.fE)
    (Sr2Cap.eSq Sr2Cap.fa1)) = _
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.Epos
  sr2GI_ev
  rw [A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_hf sr2GI_A
  field_simp

/-- Group 6: `gRat₆ 0 = U(Z, Z)/G`. -/
theorem sr2GI_g6_ZZ :
    Sr2Cap.gRat (gs.getD 6 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u)) srZ srZ /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 6 0 (by norm_num), A.uZZ]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSq Sr2Cap.fDelta) Sr2Cap.fA1) /
    Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 4 (Sr2Cap.eMul Sr2Cap.fE Sr2Cap.fTriples)) Sr2Cap.fa1) = _
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.Epos
  sr2GI_ev
  rw [A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_A
  field_simp

/-- Group 7: `gRat₇ 0 = a = U(Hst, Z)/U(Hst, Hst)`. -/
theorem sr2GI_g7_a :
    Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) srZ /
        srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 7 0 (by norm_num), A.a_eq]
  show Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fG2 Sr2Cap.fDelta) /
    Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fH (Sr2Cap.fT 1)) = _
  sr2GI_ev
  unfold sr2GI_g2f sr2GI_hf sr2GI_A
  congr 1 <;> ring

/-- `R = gRat₆ 0 − gRat₇ 0² · gRat₅ 0 = U(Pst, Pst)/G` (needs `U(Hst, Hst) ≠ 0`). -/
theorem sr2GI_R
    (hh : srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) ≠ 0) :
    Sr2Cap.gRat (gs.getD 6 (0, [])) C u 0 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 ^ 2 * Sr2Cap.gRat (gs.getD 5 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u)))
          (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))) /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  rw [sr2GI_g6_ZZ hwf hgs C u hz0 hz1 hz2, sr2GI_g7_a hwf hgs C u hz0 hz1 hz2,
    sr2GI_g5_h hwf hgs C u hz0 hz1 hz2, sr2GI_PP_gen _ _ _ hh]
  ring

/-- `U(Hst, Hst) ≠ 0` from the box (`0 < h.lo`). -/
theorem sr2GI_h_ne {B : Sr2Cap.Box} (hB : Sr2Cap.BoxSem gs C u B) :
    srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) ≠ 0 := by
  have hp := sr2GI_mem_pos hB.h hB.pos.2.2.2.1
  rw [sr2GI_g5_h hwf hgs C u hz0 hz1 hz2] at hp
  intro h0; rw [h0, zero_div] at hp; exact lt_irrefl _ hp

/-- The `pd` values of `BoxSem`: `β_i(Pst)`. -/
theorem sr2GI_pd :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 0 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 0 ∧
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 4 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 1 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 1 ∧
    -Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 2 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 2 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  have h0 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 0
  have h1 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 1
  have h2 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [sr2GI_g3_pZ0 hwf hgs C u hz0 hz1 hz2, sr2GI_g3_pZ1 hwf hgs C u hz0 hz1 hz2,
    sr2GI_g7_a hwf hgs C u hz0 hz1 hz2, h0, h1, h2, sr2GI_betaP, sr2GI_betaP, sr2GI_betaP,
    A.pZ2]
  exact ⟨rfl, rfl, rfl⟩

end AtZ

end Sr2GIU

end Modular
end APSPResearch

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
# W21 box ↔ geometry identities, part 4: the ordinary slack `C` (ModSr2CapGeomIdC)

Actual units at `z = C.zpt u` (`z_i > 0`).

Pairing (contact era, `zb_share_at_O`; sites `A, C, B` = `0, 1, 2`): `s₀ = d(B,C)`, `s₁ = d(A,B)`,
`s₂ = d(A,C)`, `b = (1, w − p, l − q)`, `g = (a.t, a.q, a.p) = ((r+m−d)/2, (r+d)/2, m/2)`
paired with `r₀ = d(O,A)`, `r₁ = d(O,C)`, `r₂ = d(O,B)`. The checker's primitive integer axes
are these times `c` (`Sr2GIAxes`): `fJ ax = 2c·δ·J`, `g_int = 2c·g`.

* `sr2GI_g0_C`: `−gRat₀ 0 = (srV s t e μ − J²/Q)/(G b_*²)` with
  `J = price − (s₀ + (w−p)s₁ + (l−q)s₂)`, `Q = Σ g_i²/μ_i`, `μ = sr2GI_mu t τ`,
  `b_* = srBeta t μ 0`; hence `BoxSem.C_ge` gives `(V(μ) − J²/Q)/(G b_*²) ≤ C.lo / 10¹⁴`.
* `sr2GI_J_nonneg`: `formsOK ⇒ J ≥ 0` at every positive point.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIC

/-- `H_f = Σ mass_k T_k`. -/
def sr2GI_Hf (T τ : Fin 3 → ℝ) : ℝ :=
  sr2GI_mass τ 0 * T 0 + sr2GI_mass τ 1 * T 1 + sr2GI_mass τ 2 * T 2

/-- `V_f = Σ_cyc mass_i mass_j T_i T_j S_k² − q E T₀T₁T₂`, `q = Σ_cyc τ_i τ_j`. -/
def sr2GI_Vf (S T : Fin 3 → ℝ) (E : ℝ) (τ : Fin 3 → ℝ) : ℝ :=
  sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 1 * T 2) * S 0 ^ 2 +
    sr2GI_mass τ 2 * sr2GI_mass τ 0 * (T 2 * T 0) * S 1 ^ 2 +
    sr2GI_mass τ 0 * sr2GI_mass τ 1 * (T 0 * T 1) * S 2 ^ 2 -
    (τ 0 * τ 1 + τ 1 * τ 2 + τ 2 * τ 0) * E * (T 0 * T 1 * T 2)

/-- `G_f = Σ_cyc g_k² mass_i mass_j T_i T_j`. -/
def sr2GI_Gf (T τ g : Fin 3 → ℝ) : ℝ :=
  g 0 ^ 2 * sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 1 * T 2) +
    g 1 ^ 2 * sr2GI_mass τ 2 * sr2GI_mass τ 0 * (T 2 * T 0) +
    g 2 ^ 2 * sr2GI_mass τ 0 * sr2GI_mass τ 1 * (T 0 * T 1)

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem sr2GI_mass_pos {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) (k : Fin 3) : 0 < sr2GI_mass τ k := by
  unfold sr2GI_mass; linarith [hτ (k + 1), hτ (k + 2)]

theorem Sr2GIAt.msum_eq (A : Sr2GIAt s t e S T E δ) (τ : Fin 3 → ℝ) :
    sr2GI_msum t τ = sr2GI_Hf T τ / δ := by
  have := A.δpos
  unfold sr2GI_msum sr2GI_Hf; rw [A.ht, A.ht, A.ht]; field_simp

theorem Sr2GIAt.Hf_pos (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) :
    0 < sr2GI_Hf T τ := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := sr2GI_mass_pos hτ 0; have := sr2GI_mass_pos hτ 1; have := sr2GI_mass_pos hτ 2
  unfold sr2GI_Hf; positivity

theorem Sr2GIAt.mu_eq (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k)
    (k : Fin 3) : sr2GI_mu t τ k = T k * sr2GI_mass τ k / sr2GI_Hf T τ := by
  have := A.δpos; have := A.Hf_pos hτ
  unfold sr2GI_mu; rw [A.msum_eq, A.ht]; field_simp

/-- `V(μ) = V_f / (δ² H_f²)`. -/
theorem Sr2GIAt.V_mu (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) :
    srV s t e (sr2GI_mu t τ) = sr2GI_Vf S T E τ / (δ ^ 2 * sr2GI_Hf T τ ^ 2) := by
  have hV : srV s t e (sr2GI_mu t τ) = -srUForm s t e (sr2GI_mu t τ) (sr2GI_mu t τ) +
      ∑ i : Fin 3, sr2GI_mu t τ i * srYSq t e i := by
    unfold srV srUForm; ring
  rw [hV, A.uform]
  have := A.δpos; have := A.Hf_pos hτ; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := A.Epos
  simp only [Fin.sum_univ_three, srYSq, A.mu_eq hτ, A.he, A.ht, sr2GI_Vf, sr2GI_A, sr2GI_Hf]
  unfold sr2GI_mass at *
  simp only [Fin.isValue, Fin.reduceAdd] at *
  field_simp
  ring

/-- **The ordinary slack identity** (abstract form). `Jz = κ δ J`, `gz = κ g`. -/
theorem Sr2GIAt.C_eq (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k)
    (J Jz κ : ℝ) (g gz : Fin 3 → ℝ) (hκ : 0 < κ) (hg : ∀ k, 0 < g k)
    (hJz : Jz = κ * δ * J) (hgz : ∀ k, gz k = κ * g k) :
    (srV s t e (sr2GI_mu t τ) -
        J ^ 2 / (g 0 ^ 2 / sr2GI_mu t τ 0 + g 1 ^ 2 / sr2GI_mu t τ 1 + g 2 ^ 2 / sr2GI_mu t τ 2)) /
      (e * t 0 * t 1 * t 2 * srBeta t (sr2GI_mu t τ) 0 ^ 2) =
    -((Jz ^ 2 * sr2GI_Hf T τ *
          (sr2GI_mass τ 0 * sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 0 * T 1 * T 2)) -
        sr2GI_Vf S T E τ * sr2GI_Gf T τ gz) /
      (sr2GI_Gf T τ gz * (τ 0 ^ 2 * (E * (T 0 * T 1 * T 2))))) := by
  have := A.δpos; have hH := A.Hf_pos hτ; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := A.Epos; have := hτ 0; have := hg 0; have := hg 1; have := hg 2
  have hm0 := sr2GI_mass_pos hτ 0; have hm1 := sr2GI_mass_pos hτ 1
  have hm2 := sr2GI_mass_pos hτ 2
  have hGf : 0 < sr2GI_Gf T τ g := by unfold sr2GI_Gf; positivity
  have hGz : sr2GI_Gf T τ gz = κ ^ 2 * sr2GI_Gf T τ g := by
    unfold sr2GI_Gf; rw [hgz, hgz, hgz]; ring
  have hQ : g 0 ^ 2 / sr2GI_mu t τ 0 + g 1 ^ 2 / sr2GI_mu t τ 1 + g 2 ^ 2 / sr2GI_mu t τ 2 =
      sr2GI_Gf T τ g * sr2GI_Hf T τ /
        (T 0 * T 1 * T 2 * (sr2GI_mass τ 0 * sr2GI_mass τ 1 * sr2GI_mass τ 2)) := by
    rw [A.mu_eq hτ, A.mu_eq hτ, A.mu_eq hτ]; unfold sr2GI_Gf; field_simp
  have hb : srBeta t (sr2GI_mu t τ) 0 = τ 0 * δ / sr2GI_Hf T τ := by
    rw [sr2GI_beta_mu (fun k => A.t_pos k) hτ, A.msum_eq]; field_simp
  rw [A.V_mu hτ, hQ, hb, hGz, hJz, A.he, A.ht, A.ht, A.ht]
  field_simp
  ring


/-! ## The checker's axes and the contact-era `IncAxes` -/

/-- The primitive integer axes `ax` are `c` times the rational axes `a`. -/
def Sr2GIAxes (ax : Sr2Cap.Axes) (a : IncAxes) : Prop :=
  (0 : ℝ) < ax.c ∧ (a.l : ℝ) = ax.l / ax.c ∧ (a.w : ℝ) = ax.w / ax.c ∧ (a.r : ℝ) = ax.r / ax.c ∧
    (a.m : ℝ) = ax.m / ax.c ∧ (a.d : ℝ) = ax.d / ax.c ∧ (a.price : ℝ) = ax.p / ax.c

/-- `J = price − (s₀ + (w − p) s₁ + (l − q) s₂)` (the dense-pair cost gap at upper sides `s`). -/
noncomputable def sr2GI_J (a : IncAxes) (s : Fin 3 → ℝ) : ℝ :=
  (a.price : ℝ) - (s 0 + ((a.w : ℝ) - a.p) * s 1 + ((a.l : ℝ) - a.q) * s 2)

/-- The auxiliary weights `g = (a.t, a.q, a.p)` (paired with `d(O,A), d(O,C), d(O,B)`). -/
noncomputable def sr2GI_g (a : IncAxes) : Fin 3 → ℝ := ![(a.t : ℝ), (a.q : ℝ), (a.p : ℝ)]

/-- `Q = Σ g_i²/μ_i`. -/
noncomputable def sr2GI_Q (a : IncAxes) (μ : Fin 3 → ℝ) : ℝ :=
  sr2GI_g a 0 ^ 2 / μ 0 + sr2GI_g a 1 ^ 2 / μ 1 + sr2GI_g a 2 ^ 2 / μ 2

theorem sr2GI_fJ_eval (ax : Sr2Cap.Axes) (z : ℕ → ℝ) :
    (Sr2Cap.fJ ax).eval z = 2 * (ax.p : ℝ) * sr2GI_D z -
      (2 * (ax.c : ℝ) * sr2GI_S z 0 + (2 * (ax.w : ℝ) - ax.m) * sr2GI_S z 1 +
        (2 * (ax.l : ℝ) - ax.r - ax.d) * sr2GI_S z 2) := by
  simp only [Sr2Cap.fJ]; sr2GI_ev

/-- `fJ ax = 2c·δ·J`. -/
theorem Sr2GIAt.J_eq {a : IncAxes} {ax : Sr2Cap.Axes} (hax : Sr2GIAxes ax a) (z : ℕ → ℝ)
    (A : Sr2GIAt (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_S z) (sr2GI_T z) (sr2GI_E z)
      (sr2GI_D z)) :
    (Sr2Cap.fJ ax).eval z = 2 * ax.c * sr2GI_D z * sr2GI_J a (sr2GI_s z) := by
  obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
  have := A.δpos
  rw [sr2GI_fJ_eval]
  simp only [sr2GI_J, IncAxes.p, IncAxes.q, A.hs]
  push_cast
  rw [hl, hw, hr, hm, hd, hp]
  field_simp
  ring

/-- `J ≥ 0` at every positive point (from `formsOK`). -/
theorem sr2GI_J_nonneg {a : IncAxes} {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ}
    (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true) (hax : Sr2GIAxes ax a) (z : ℕ → ℝ)
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) : 0 ≤ sr2GI_J a (sr2GI_s z) := by
  have A := sr2GI_at z hz0 hz1 hz2
  simp only [Sr2Cap.formsOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hdeg⟩, hnn⟩ := hok
  have key := Sr2Cap.nonnegAt_sound (Sr2Cap.fJ ax, (Sr2Cap.fJ ax).bnd (fun _ => 1)) 3
    Sr2Cap.Cone3.root ⟨hdeg, rfl⟩ hnn (fun i => |z i|) (fun i => abs_nonneg _)
  have hpt : ∀ w : ℕ → ℝ, w 0 = z 0 → w 1 = z 1 → w 2 = z 2 →
      (Sr2Cap.fJ ax).eval w = (Sr2Cap.fJ ax).eval z := by
    intro w h0 h1 h2
    rw [sr2GI_fJ_eval, sr2GI_fJ_eval, sr2GI_D_eq, sr2GI_D_eq, sr2GI_S_eq, sr2GI_S_eq,
      sr2GI_S_eq, sr2GI_S_eq, sr2GI_S_eq, sr2GI_S_eq]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, h0, h1, h2]
  rw [hpt _ (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz0])
    (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz1])
    (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz2]),
    A.J_eq hax] at key
  have := A.δpos
  have hc : (0 : ℝ) < 2 * ax.c * sr2GI_D z := by have := hax.1; positivity
  exact (mul_nonneg_iff_of_pos_left hc).mp key

/-! ## Group 0 at `z = C.zpt u` -/

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

/-- **Group 0**: `−gRat₀ 0 = (V(μ) − J²/Q)/(G b_*²)`. -/
theorem sr2GI_g0_C (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (hg : ∀ k, 0 < sr2GI_g a k) :
    -Sr2Cap.gRat (gs.getD 0 (0, [])) C u 0 =
      (srV (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) -
        sr2GI_J a (sr2GI_s (C.zpt u)) ^ 2 /
          sr2GI_Q a (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2))) /
      (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 * sr2GI_t (C.zpt u) 2 *
        srBeta (sr2GI_t (C.zpt u)) (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) 0 ^ 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  set z := C.zpt u
  set gz : Fin 3 → ℝ := ![((ax.r + ax.m - ax.d : ℤ) : ℝ), ((ax.r + ax.d : ℤ) : ℝ), ((ax.m : ℤ) : ℝ)]
  have hc := hax.1
  have hgz : ∀ k, gz k = 2 * ax.c * sr2GI_g a k := by
    obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
    intro k; fin_cases k <;>
    · simp only [gz, sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      simp only [hr, hm, hd]
      field_simp
  unfold sr2GI_Q
  rw [A.C_eq hτ (sr2GI_J a (sr2GI_s z)) ((Sr2Cap.fJ ax).eval z) (2 * ax.c) (sr2GI_g a) gz
    (by positivity) hg (by rw [A.J_eq hax]) hgz]
  rw [sr2GI_gRat hwf hgs 0 0 (by norm_num)]
  have hsl : (sr2GI_fg ax τ0 τ1 τ2 0 1).eval z =
      (Sr2Cap.fJ ax).eval z ^ 2 * sr2GI_Hf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) *
          (sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 0 * sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 1 *
            sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 2 * (sr2GI_T z 0 * sr2GI_T z 1 * sr2GI_T z 2)) -
        sr2GI_Vf (sr2GI_S z) (sr2GI_T z) (sr2GI_E z) (sr2GI_tau τ0 τ1 τ2) *
          sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz := by
    show (Sr2Cap.fSlackDen ax τ0 τ1 τ2).2.eval z = _
    simp only [Sr2Cap.fSlackDen]
    sr2GI_ev
    simp only [sr2GI_Hf, sr2GI_Vf, sr2GI_Gf, sr2GI_mass, sr2GI_tau, gz, Fin.isValue,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  have hden : (sr2GI_fg ax τ0 τ1 τ2 0 0).eval z =
      sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz *
        (sr2GI_tau τ0 τ1 τ2 0 ^ 2 * (sr2GI_E z * (sr2GI_T z 0 * sr2GI_T z 1 * sr2GI_T z 2))) := by
    show (Sr2Cap.fSlackDen ax τ0 τ1 τ2).1.eval z = _
    simp only [Sr2Cap.fSlackDen]
    sr2GI_ev
    simp only [sr2GI_Gf, sr2GI_mass, sr2GI_tau, gz, Fin.isValue,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  rw [hsl, hden]

end AtZ

end Sr2GIC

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
# W21 box ↔ geometry identities, part 5: the real box (ModSr2CapGeomIdBox)
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIBox

/-- The fields of a box enclose the geometric quantities (`SrIval.mem`, ticks `10¹⁴`). -/
structure Sr2GIBoxReal (B : Sr2Cap.Box) (s t : Fin 3 → ℝ) (e : ℝ) (τ : Fin 3 → ℝ)
    (a : IncAxes) : Prop where
  s0 : B.s0.mem (s 0 / s 1)
  s2 : B.s2.mem (s 2 / s 1)
  eE : B.e.mem (e / s 1)
  t0 : B.t0.mem (t 0 / s 1)
  t1 : B.t1.mem (t 1 / s 1)
  t2 : B.t2.mem (t 2 / s 1)
  X : B.X.mem ((s 0 - s 2) / s 1)
  B0 : B.B0.mem (srBeta t (sr2GI_mu t τ) 0 / srBeta t (sr2GI_mu t τ) 0)
  B1 : B.B1.mem (srBeta t (sr2GI_mu t τ) 1 / srBeta t (sr2GI_mu t τ) 0)
  B2 : B.B2.mem (srBeta t (sr2GI_mu t τ) 2 / srBeta t (sr2GI_mu t τ) 0)
  hd0 : B.hd0.mem (srBeta t (sr2GI_Hst t) 0)
  hd1 : B.hd1.mem (srBeta t (sr2GI_Hst t) 1)
  hd2 : B.hd2.mem (srBeta t (sr2GI_Hst t) 2)
  pd0 : B.pd0.mem (srBeta t (sr2GI_Pst s t e) 0)
  pd1 : B.pd1.mem (srBeta t (sr2GI_Pst s t e) 1)
  pd2 : B.pd2.mem (srBeta t (sr2GI_Pst s t e) 2)
  h : B.h.mem (srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) / (e * t 0 * t 1 * t 2))
  R : B.R.mem (srUForm s t e (sr2GI_Pst s t e) (sr2GI_Pst s t e) / (e * t 0 * t 1 * t 2))
  L : B.L.mem (e * t 0 * t 1 * t 2 / s 1 ^ 2)
  C : (srV s t e (sr2GI_mu t τ) - sr2GI_J a s ^ 2 / sr2GI_Q a (sr2GI_mu t τ)) /
      (e * t 0 * t 1 * t 2 * srBeta t (sr2GI_mu t τ) 0 ^ 2) * (srTick : ℝ) ≤ B.C.lo
  hH : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0
  perp : srUForm s t e (sr2GI_Hst t) (sr2GI_Pst s t e) = 0

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}




/-- `formsOK` gives positive scales. -/
theorem sr2GI_tau_pos (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true) :
    ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
  simp only [Sr2Cap.formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h0 : (0 : ℝ) < τ0 := by exact_mod_cast hok.1.1.1.1.2
  have h1 : (0 : ℝ) < τ1 := by exact_mod_cast hok.1.1.1.2
  have h2 : (0 : ℝ) < τ2 := by exact_mod_cast hok.1.1.2
  intro k; fin_cases k
  exacts [h0, h1, h2]

/-- `formsOK` gives positive auxiliary weights `g = (a.t, a.q, a.p)`. -/
theorem sr2GI_g_pos {a : IncAxes} (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true)
    (hax : Sr2GIAxes ax a) : ∀ k, 0 < sr2GI_g a k := by
  simp only [Sr2Cap.formsOK, Sr2Cap.Axes.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hd := hok.1.1.1.1.1.1.1.1.1.1
  have hdr := hok.1.1.1.1.1.1.1.1.1.2
  obtain ⟨hc, -, -, hr, hm, hd', -⟩ := hax
  have hdr' := lt_min_iff.mp hdr
  have e1 : (0 : ℝ) < ax.d := by exact_mod_cast hd
  have e2 : (ax.d : ℝ) < ax.r := by exact_mod_cast hdr'.1
  have e3 : (ax.d : ℝ) < ax.m := by exact_mod_cast hdr'.2
  intro k; fin_cases k <;>
  · simp only [sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    simp only [hr, hm, hd']
    have k1 := div_pos (sub_pos.mpr e2) hc
    rw [sub_div] at k1
    have k2 := div_pos (by linarith : (0 : ℝ) < ax.m) hc
    have k3 := div_pos e1 hc
    linarith

/-- **The real box.** -/
theorem sr2GI_box (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
    {B : Sr2Cap.Box} (hB : Sr2Cap.BoxSem gs C u B) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (hg : ∀ k, 0 < sr2GI_g a k) :
    Sr2GIBoxReal B (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_tau τ0 τ1 τ2) a := by
  have A := sr2GI_at _ hz0 hz1 hz2
  have ht := fun k => A.t_pos k
  have hh := sr2GI_h_ne hwf hgs C u hz0 hz1 hz2 hB
  obtain ⟨p0, p1, p2⟩ := sr2GI_pd hwf hgs C u hz0 hz1 hz2
  have g20 := sr2GI_g2_s hwf hgs C u hz0 hz1 hz2 0
  have g22 := sr2GI_g2_s hwf hgs C u hz0 hz1 hz2 2
  have gt0 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 0
  have gt1 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 1
  have gt2 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 2
  have gh0 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 0
  have gh1 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 1
  have gh2 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 2
  have gb0 := sr2GI_g1_beta hwf hgs C u hτ ht 0
  have gb1 := sr2GI_g1_beta hwf hgs C u hτ ht 1
  have gb2 := sr2GI_g1_beta hwf hgs C u hτ ht 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at g20 g22 gt0 gt1 gt2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at gh0 gh1 gh2 gb0 gb1 gb2
  have hC := hB.C_ge
  rw [sr2GI_g0_C hwf hgs C u hz0 hz1 hz2 a hax hτ hg] at hC
  refine
    { s0 := g20 ▸ hB.s0, s2 := g22 ▸ hB.s2,
      eE := sr2GI_g2_e hwf hgs C u hz0 hz1 hz2 ▸ hB.e,
      t0 := gt0 ▸ hB.t0, t1 := gt1 ▸ hB.t1, t2 := gt2 ▸ hB.t2,
      X := sr2GI_g2_X hwf hgs C u hz0 hz1 hz2 ▸ hB.X,
      B0 := gb0 ▸ hB.B0, B1 := gb1 ▸ hB.B1, B2 := gb2 ▸ hB.B2,
      hd0 := gh0 ▸ hB.hd0, hd1 := gh1 ▸ hB.hd1, hd2 := gh2 ▸ hB.hd2,
      pd0 := p0 ▸ hB.pd0, pd1 := p1 ▸ hB.pd1, pd2 := p2 ▸ hB.pd2,
      h := sr2GI_g5_h hwf hgs C u hz0 hz1 hz2 ▸ hB.h,
      R := sr2GI_R hwf hgs C u hz0 hz1 hz2 hh ▸ hB.R,
      L := sr2GI_g4_L hwf hgs C u hz0 hz1 hz2 ▸ hB.L,
      C := hC, hH := hh, perp := sr2GI_perp_gen _ _ _ hh }

end Sr2GIBox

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
# W21 interval soundness, part B: `tangent` (ModSr2CapIvBTan)

With real `B_i, pd_i, hd_i` enclosed by
the box and `δ_i = a·pd_i + b₁·hd_i` (`sr2IvDel`):
* `box'` is `box` with `B` and `C` replaced; `box'.B_i` encloses `B_i + δ_i > 0`;
* `ω_i = (B_i − δ_i)/(B_i + δ_i) > 0` (`sr2IvOm`);
* `box'.C` is a point with `C + a²R + b₁²h ≤ box'.C` for every real `C ≤ box.C` (`box.C` a point),
  `R ∈ box.R`, `h ∈ box.h`;
* `pts'` encloses the vertices `x_i/ω_i` of any real vertices `x` enclosed by `pts`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBTan

/-- The displacement `δ_i = (du/1000)·pd_i + (dv/1000)·hd_i`. -/
noncomputable def sr2IvDel (du dv : ℤ) (pd hd : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (du : ℝ) / 1000 * pd i + (dv : ℝ) / 1000 * hd i

/-- The vertex scales `ω_i = (B_i − δ_i)/(B_i + δ_i)`. -/
noncomputable def sr2IvOm (B δ : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (B i - δ i) / (B i + δ i)

/-- `mapM` of a sound elementwise map. -/
theorem sr2IvB_mapM {α β γ δ : Type} (R : α → γ → Prop) (S : β → δ → Prop) (f : α → Option β)
    (g : γ → δ) (hf : ∀ x y xr, f x = some y → R x xr → S y (g xr)) :
    ∀ (l : List α) (l' : List β) (ls : List γ), List.Forall₂ R l ls → l.mapM f = some l' →
      List.Forall₂ S l' (ls.map g)
  | [], l', ls, hx, h => by
    cases hx; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact List.Forall₂.nil
  | x :: l, l', ls, hx, h => by
    cases hx with
    | cons hx1 hx2 =>
      rename_i xr ls'
      rw [List.mapM_cons] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      exact List.Forall₂.cons (hf _ _ _ hy hx1) (sr2IvB_mapM R S f g hf l ys ls' hx2 hys)

theorem sr2IvB_div3 {x : V3} {w0 w1 w2 : SrIval} {y : V3}
    (h : (do
      let a ← div x.i0 w0
      let b ← div x.i1 w1
      let c ← div x.i2 w2
      pure (⟨a, b, c⟩ : V3)) = some y)
    {xr : Fin 3 → ℝ} (hx : sr2DSmem x xr) {w : Fin 3 → ℝ} (hw0 : w0.mem (w 0)) (hw1 : w1.mem (w 1))
    (hw2 : w2.mem (w 2)) : sr2DSmem y (fun i => xr i / w i) := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨(mem_div hx.1 hw0 ha).2, (mem_div hx.2.1 hw1 hb).2, (mem_div hx.2.2 hw2 hc).2⟩

/-- **Soundness of `tangent`.** -/
theorem sr2IvB_tangent {box : Box} {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent box du dv pts = some (box', pts'))
    (B pd hd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hpd : sr2DSmem box.pd pd)
    (hhd : sr2DSmem box.hd hd) :
    (∃ B0 B1 B2 cap : SrIval, box' = { box with B0 := B0, B1 := B1, B2 := B2, C := cap }) ∧
    sr2DSmem box'.B (fun i => B i + sr2IvDel du dv pd hd i) ∧
    (∀ i, 0 < B i + sr2IvDel du dv pd hd i) ∧ (∀ i, 0 < sr2IvOm B (sr2IvDel du dv pd hd) i) ∧
    box'.C.lo = box'.C.hi ∧
    (box.C.lo = box.C.hi → ∀ C R hh : ℝ, C ≤ box.C.loVal → box.R.mem R → box.h.mem hh →
      C + ((du : ℝ) / 1000) ^ 2 * R + ((dv : ℝ) / 1000) ^ 2 * hh ≤ box'.C.loVal) ∧
    (∀ xs : List (Fin 3 → ℝ), sr2IvPts pts xs →
      sr2IvPts pts' (xs.map fun x i => x i / sr2IvOm B (sr2IvDel du dv pd hd) i)) := by
  have hu := sr2IvB_mem_ofQ (a := du) (b := 1000) (by norm_num)
  have hv := sr2IvB_mem_ofQ (a := dv) (b := 1000) (by norm_num)
  push_cast at hu hv
  have hd : ∀ (pI hI : SrIval) (pr hr : ℝ), pI.mem pr → hI.mem hr →
      (add (mul (ofQ du 1000) pI) (mul (ofQ dv 1000) hI)).mem
        ((du : ℝ) / 1000 * pr + (dv : ℝ) / 1000 * hr) :=
    fun _ _ _ _ hp hh => mem_add (mem_mul hu hp) (mem_mul hv hh)
  have hd0 := hd _ _ _ _ hpd.1 hhd.1
  have hd1 := hd _ _ _ _ hpd.2.1 hhd.2.1
  have hd2 := hd _ _ _ _ hpd.2.2 hhd.2.2
  have hB0 := mem_add hB.1 hd0
  have hB1 := mem_add hB.2.1 hd1
  have hB2 := mem_add hB.2.2 hd2
  have hn0 := mem_sub hB.1 hd0
  have hn1 := mem_sub hB.2.1 hd1
  have hn2 := mem_sub hB.2.2 hd2
  unfold tangent at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨w0, hw0, w1, hw1, w2, hw2, h⟩ := h
  split_ifs at h with hc
  simp only [decide_eq_false_iff_not, not_lt, not_or, not_le] at hc
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have pB0 := pos_of_lo_pos hB0 c0
  have pB1 := pos_of_lo_pos hB1 c1
  have pB2 := pos_of_lo_pos hB2 c2
  have mw0 := (mem_div hn0 hB0 hw0).2
  have mw1 := (mem_div hn1 hB1 hw1).2
  have mw2 := (mem_div hn2 hB2 hw2).2
  refine ⟨⟨_, _, _, _, rfl⟩, ⟨hB0, hB1, hB2⟩, ?_, ?_, rfl, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [pB0, pB1, pB2]
  · intro i; fin_cases i
    exacts [pos_of_lo_pos mw0 c3, pos_of_lo_pos mw1 c4, pos_of_lo_pos mw2 c5]
  · intro hCpt C R hh hC hR hhh
    have hcap := mem_add (mem_add (sr2IvB_mem_loVal hCpt) (mem_mul (mem_sq hu) hR))
      (mem_mul (mem_sq hv) hhh)
    have := sr2IvB_upper_ge hcap
    simp only at this ⊢
    linarith
  · intro xs hxs
    refine sr2IvB_mapM sr2DSmem sr2DSmem _ _ (fun x y xr hy hx => ?_) pts ys xs hxs hys
    exact sr2IvB_div3 hy hx mw0 mw1 mw2

end Sr2IvBTan

end Modular
end APSPResearch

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
# W21 cap composition, item 1 (part 1): masses, scales and the tangent box (ModSr2CapRealBase)

At a point `z` (`z_i > 0`) with scales `τ`:

* `sr2CR_mu z τ` — the Cauchy masses `μ` of the checker's `C` (`sr2GI_mu`), `sr2CR_bs z τ = β₀(μ)`;
* `sr2CR_m z τ du dv = μ + b_*((du/1000)·P_* + (dv/1000)·H_*)` — the first masses of `tangent`;
* `sr2CR_om z τ du dv = 2β(μ)/β(m) − 1` — the vertex scales `ω` (`sr2IvOm` of `tangent`);
* `sr2CR_Cr B du dv` — the value of `tangent`'s new `C` (a function of the box only);
* `sr2CR_Ct a z τ du dv = (V(μ) − J²/Q + 𝒰(μ−m, μ−m))/(G b_*²)` — the true `C`.

Main facts: `sr2CR_beta_m` (`β(m)/b_* = B + δ`), `sr2CR_om_eq` (`ω = sr2IvOm`), `sr2CR_Ct_le`
(`C_true ≤ Cr` for every box with `Sr2GIBoxReal` at `z`), `sr2CR_tan` (what a passing `tangent`
gives in real terms) and the scale lemmas `sr2CR_m_scale`, `sr2CR_I_scale`, `sr2CR_b_scale`.
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap

section Sr2CRBase

/-- The Cauchy masses of the checker's `C`. -/
noncomputable def sr2CR_mu (z : ℕ → ℝ) (τ : Fin 3 → ℝ) : Fin 3 → ℝ := sr2GI_mu (sr2GI_t z) τ

/-- `b_* = β₀(μ)`. -/
noncomputable def sr2CR_bs (z : ℕ → ℝ) (τ : Fin 3 → ℝ) : ℝ := srBeta (sr2GI_t z) (sr2CR_mu z τ) 0

/-- The first masses `m = μ + b_*((du/1000)·P_* + (dv/1000)·H_*)` of `tangent`. -/
noncomputable def sr2CR_m (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : Fin 3 → ℝ := fun i =>
  sr2CR_mu z τ i + sr2CR_bs z τ * ((du : ℝ) / 1000 * sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) i +
    (dv : ℝ) / 1000 * sr2GI_Hst (sr2GI_t z) i)

/-- The vertex scales `ω = 2β(μ)/β(m) − 1`. -/
noncomputable def sr2CR_om (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : Fin 3 → ℝ := fun i =>
  2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i / srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i - 1

/-- The new `C` of `tangent` (a point; its value). -/
noncomputable def sr2CR_Cr (B : Box) (du dv : ℤ) : ℝ :=
  (upper (add (add B.C (mul (sq (ofQ du 1000)) B.R)) (mul (sq (ofQ dv 1000)) B.h))).loVal

/-- The true `C = (V(μ) − J²/Q + 𝒰(μ−m, μ−m))/(G b_*²)`. -/
noncomputable def sr2CR_Ct (a : IncAxes) (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : ℝ :=
  (srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
      sr2GI_J a (sr2GI_s z) ^ 2 / sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ) +
      srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)) /
    (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2)

theorem sr2CR_bs_pos {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) : 0 < sr2CR_bs z τ :=
  sr2GI_bs_pos (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ

theorem sr2CR_mu_pos {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) (k : Fin 3) : 0 < sr2CR_mu z τ k :=
  sr2GI_mu_pos (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ k

theorem sr2CR_mu_sum {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) : sr2CR_mu z τ 0 + sr2CR_mu z τ 1 + sr2CR_mu z τ 2 = 1 :=
  sr2GI_mu_sum (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ

theorem sr2CR_Hst_sum (t : Fin 3 → ℝ) : sr2GI_Hst t 0 + sr2GI_Hst t 1 + sr2GI_Hst t 2 = 0 := by
  simp only [sr2GI_Hst]; linear_combination t 1 * srHvec_sum

theorem sr2CR_Pst_sum (s t : Fin 3 → ℝ) (e : ℝ) :
    sr2GI_Pst s t e 0 + sr2GI_Pst s t e 1 + sr2GI_Pst s t e 2 = 0 := by
  simp only [sr2GI_Pst]
  linear_combination srZ_sum - srUForm s t e (sr2GI_Hst t) srZ /
    srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) * sr2CR_Hst_sum t

theorem sr2CR_m_sum {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) (du dv : ℤ) :
    sr2CR_m z τ du dv 0 + sr2CR_m z τ du dv 1 + sr2CR_m z τ du dv 2 = 1 := by
  simp only [sr2CR_m]
  linear_combination sr2CR_mu_sum hz0 hz1 hz2 hτ +
    sr2CR_bs z τ * ((du : ℝ) / 1000) * sr2CR_Pst_sum (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) +
    sr2CR_bs z τ * ((dv : ℝ) / 1000) * sr2CR_Hst_sum (sr2GI_t z)

/-- `β(m)/b_* = β(μ)/b_* + (du/1000)β(P_*) + (dv/1000)β(H_*)` (the tangent's new `B`). -/
theorem sr2CR_beta_m (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) (hbs : sr2CR_bs z τ ≠ 0)
    (i : Fin 3) :
    srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ =
      srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ +
        ((du : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i +
          (dv : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i) := by
  simp only [sr2CR_m, srBeta]
  field_simp
  ring

/-- `ω = 2β(μ)/β(m) − 1 = (B − δ)/(B + δ)` in box units. -/
theorem sr2CR_om_eq (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) (hbs : sr2CR_bs z τ ≠ 0)
    (hm : ∀ i, srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i ≠ 0) :
    sr2CR_om z τ du dv =
      sr2IvOm (fun i => srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ)
        (sr2IvDel du dv (fun i => srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i)
          (fun i => srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i)) := by
  funext i
  have hb := sr2CR_beta_m z τ du dv hbs i
  have hmi := hm i
  simp only [sr2CR_om, sr2IvOm, sr2IvDel]
  rw [← hb]
  have e1 : srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ -
      ((du : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i +
        (dv : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i) =
      (2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i - srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i) /
        sr2CR_bs z τ := by
    rw [sub_div, mul_div_assoc, hb]; ring
  rw [e1]
  field_simp

/-- `𝒰(μ − m, μ − m) = b_*²((du/1000)²𝒰(P_*,P_*) + (dv/1000)²𝒰(H_*,H_*))` (by `𝒰(H_*,P_*) = 0`). -/
theorem sr2CR_U_dm (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ)
    (hperp : srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z))
      (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) = 0) :
    srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) =
      sr2CR_bs z τ ^ 2 * (((du : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) +
        ((dv : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z))) := by
  set s := sr2GI_s z
  set t := sr2GI_t z
  set e := sr2GI_e z
  set P := sr2GI_Pst s t e
  set H := sr2GI_Hst t
  set k1 := -(sr2CR_bs z τ * ((du : ℝ) / 1000))
  set k2 := -(sr2CR_bs z τ * ((dv : ℝ) / 1000))
  have hd : (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) =
      fun i => (fun j => k1 * P j) i + (fun j => k2 * H j) i := by
    funext i; simp only [sr2CR_m, k1, k2, P, H, s, t, e]; ring
  have hperp' : srUForm s t e P H = 0 := by rw [srUForm_symm]; exact hperp
  rw [hd, srUForm_add_left, srUForm_add_right, srUForm_add_right]
  simp only [srUForm_smul_left, srUForm_smul_right]
  rw [hperp, hperp']
  simp only [k1, k2]; ring

/-- The value of `tangent`'s new `C` bounds `C + (du/1000)²R + (dv/1000)²h`. -/
theorem sr2CR_Cr_ge (B : Box) (du dv : ℤ) (hCpt : B.C.lo = B.C.hi) (C R hh : ℝ)
    (hC : C ≤ B.C.loVal) (hR : B.R.mem R) (hhh : B.h.mem hh) :
    C + ((du : ℝ) / 1000) ^ 2 * R + ((dv : ℝ) / 1000) ^ 2 * hh ≤ sr2CR_Cr B du dv := by
  have hu := sr2IvB_mem_ofQ (a := du) (b := 1000) (by norm_num)
  have hv := sr2IvB_mem_ofQ (a := dv) (b := 1000) (by norm_num)
  push_cast at hu hv
  have hcap := mem_add (mem_add (sr2IvB_mem_loVal hCpt) (mem_mul (mem_sq hu) hR))
    (mem_mul (mem_sq hv) hhh)
  have := sr2IvB_upper_ge hcap
  unfold sr2CR_Cr
  linarith

/-- The box value `C.loVal` bounds `(V(μ) − J²/Q)/(G b_*²)`. -/
theorem sr2CR_C0_le {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a) :
    (srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
        sr2GI_J a (sr2GI_s z) ^ 2 / sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ)) /
      (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) ≤ B.C.loVal := by
  have h := hR.C
  rw [loVal, le_div_iff₀ srTick_real_pos]
  exact h

/-- **The true `C` is below the tangent's `C`** at every box enclosing `z`. -/
theorem sr2CR_Ct_le {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a) (hCpt : B.C.lo = B.C.hi)
    (du dv : ℤ) : sr2CR_Ct a z τ du dv ≤ sr2CR_Cr B du dv := by
  have A := sr2GI_at z hz0 hz1 hz2
  have hG : 0 < sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2; positivity
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  have h0 := sr2CR_C0_le hR
  have h1 := sr2CR_Cr_ge B du dv hCpt _ _ _ h0 hR.R hR.h
  refine le_trans (le_of_eq ?_) h1
  unfold sr2CR_Ct
  rw [sr2CR_U_dm z τ du dv hR.perp, add_div]
  have e : sr2CR_bs z τ ^ 2 * (((du : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) +
        ((dv : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z))) /
      (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) =
      ((du : ℝ) / 1000) ^ 2 *
          (srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) /
            (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2)) +
        ((dv : ℝ) / 1000) ^ 2 *
          (srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z)) /
            (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2)) := by
    field_simp
  rw [e]; ring

/-! ## What a passing `tangent` gives -/

theorem sr2CR_tangent_C {box : Box} {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent box du dv pts = some (box', pts')) :
    box'.C = upper (add (add box.C (mul (sq (ofQ du 1000)) box.R)) (mul (sq (ofQ dv 1000)) box.h)) := by
  unfold tangent at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨w0, -, w1, -, w2, -, h⟩ := h
  split_ifs at h
  obtain ⟨ys, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rfl

/-- The real content of a passing `tangent` at a box enclosing `z`. -/
theorem sr2CR_tan {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent B du dv pts = some (box', pts')) :
    box'.s0 = B.s0 ∧ box'.s1 = B.s1 ∧ box'.s2 = B.s2 ∧ box'.t0 = B.t0 ∧ box'.t1 = B.t1 ∧
    box'.t2 = B.t2 ∧ box'.e = B.e ∧ box'.X = B.X ∧ box'.h = B.h ∧ box'.R = B.R ∧ box'.L = B.L ∧
    box'.hd0 = B.hd0 ∧ box'.hd1 = B.hd1 ∧ box'.hd2 = B.hd2 ∧ box'.pd0 = B.pd0 ∧
    box'.pd1 = B.pd1 ∧ box'.pd2 = B.pd2 ∧
    sr2DSmem box'.B (fun i => srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ) ∧
    (∀ i, 0 < srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i) ∧
    (∀ i, srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i < 2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i) ∧
    (∀ i, 0 < sr2CR_om z τ du dv i) ∧
    box'.C.lo = box'.C.hi ∧ box'.C.loVal = sr2CR_Cr B du dv ∧
    (∀ xs : List (Fin 3 → ℝ), sr2IvPts pts xs →
      sr2IvPts pts' (xs.map fun x i => x i / sr2CR_om z τ du dv i)) := by
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  set Br : Fin 3 → ℝ := fun i => srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ with hBr
  set pd : Fin 3 → ℝ := fun i =>
    srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i with hpd
  set hd : Fin 3 → ℝ := fun i => srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i with hhd
  have hB : sr2DSmem B.B Br := by
    have e0 : sr2CR_bs z τ = srBeta (sr2GI_t z) (sr2GI_mu (sr2GI_t z) τ) 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · show B.B0.mem (Br 0); simp only [hBr, e0]; exact hR.B0
    · show B.B1.mem (Br 1); simp only [hBr, e0]; exact hR.B1
    · show B.B2.mem (Br 2); simp only [hBr, e0]; exact hR.B2
  have hP : sr2DSmem B.pd pd := ⟨hR.pd0, hR.pd1, hR.pd2⟩
  have hH : sr2DSmem B.hd hd := ⟨hR.hd0, hR.hd1, hR.hd2⟩
  obtain ⟨⟨B0, B1, B2, cap, rfl⟩, hBm, hBp, hom, -, -, hpts⟩ := sr2IvB_tangent h Br pd hd hB hP hH
  have hbm : ∀ i, Br i + sr2IvDel du dv pd hd i =
      srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ := by
    intro i; rw [sr2CR_beta_m z τ du dv hbs.ne' i]; simp only [hBr, sr2IvDel, hpd, hhd]
  have hmpos : ∀ i, 0 < srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i := by
    intro i
    have := hBp i; rw [hbm] at this
    exact (div_pos_iff_of_pos_right hbs).mp this
  have homeq : sr2CR_om z τ du dv = sr2IvOm Br (sr2IvDel du dv pd hd) :=
    sr2CR_om_eq z τ du dv hbs.ne' fun i => (hmpos i).ne'
  have hCeq := sr2CR_tangent_C h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, hmpos, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun i => srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ) =
        fun i => Br i + sr2IvDel du dv pd hd i := funext fun i => (hbm i).symm
    rw [e]; exact hBm
  · intro i
    have h1 := hom i
    rw [← homeq] at h1
    simp only [sr2CR_om] at h1
    have h2 := hmpos i
    rw [sub_pos, one_lt_div h2] at h1
    exact h1
  · intro i; rw [homeq]; exact hom i
  · simp only at hCeq; rw [hCeq]; rfl
  · simp only at hCeq; rw [hCeq]; rfl
  · intro xs hxs; rw [homeq]; exact hpts xs hxs

/-! ## Scale invariance of the angular data -/

theorem sr2CR_m_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) :
    sr2CS2_m (fun a => s a / s 1) = sr2CS2_m s / s 1 := by
  simp only [sr2CS2_m]
  rw [min_div_div_right hs1.le]
  field_simp

theorem sr2CR_I_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_I (fun a => s a / s 1) = sr2CS2_I s := by
  simp only [sr2CS2_I]
  rw [sr2CR_m_scale s hs1]
  congr 2
  field_simp


theorem sr2CR_Is_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_Is (fun a => s a / s 1) = sr2CS2_Is s := by
  have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
    have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
  have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
    have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
  have hS : 0 < s 0 + s 2 - 724 / 1000 * s 1 := by linarith
  simp only [sr2CS2_Is]
  congr 2
  field_simp

theorem sr2CR_Ip_scale (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_Ip k (fun a => s a / s 1) = sr2CS2_Ip k s := by
  cases k
  · exact sr2CR_I_scale s hs1 hm
  · exact sr2CR_Is_scale s hs1 hm

theorem sr2CR_bp_scale (k : Bool) (s : Fin 3 → ℝ) (f : ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_bp k (fun a => s a / s 1) f = sr2CS2_bp k s f := by
  simp only [sr2CS2_bp, sr2CR_Ip_scale k s hs1 hm]


end Sr2CRBase

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# W21 interval soundness, part A: helpers (ModSr2CapIvABase)

Membership lemmas for the `Sr2Cap` interval helpers of ModSr2CapForms (`ofQ`, `ofI`, `addI`,
`isub`, `divN`, `pt`, `lower`, `minLo`, `posMaxL`), used by the soundness proofs of `dual`,
`corners`, `cornerEdges` and `edgeIter` (ModSr2CapIvADual, ModSr2CapIvACorner,
ModSr2CapIvAEdges).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvABase

theorem sr2IvA_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2IvA_mem_ofQ {a b : ℤ} (hb : 0 < b) : (ofQ a b).mem ((a : ℝ) / (b : ℝ)) :=
  mem_ofDiv hb

theorem sr2IvA_mem_ofI (n : ℤ) : (ofI n).mem (n : ℝ) := mem_ofInt n

theorem sr2IvA_mem_addI {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (addI I n).mem (x + n) := by
  obtain ⟨h1, h2⟩ := h
  simp only [addI, mem]; push_cast
  constructor <;> nlinarith

theorem sr2IvA_mem_isub {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := sr2DS_mem_isub h

theorem sr2IvA_mem_divN {I : SrIval} {x : ℝ} {b : ℤ} (hb : 0 < b) (h : I.mem x) :
    (divN I b).mem (x / b) := by
  have := mem_divInt (J := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩) (b := b) h
    (by simp [divInt, hb])
  exact this.2

theorem sr2IvA_mem_pt (m : ℤ) : (pt m).mem ((m : ℝ) / srTick) := by
  simp only [pt, mem, div_mul_cancel₀ _ sr2IvA_T.ne', le_refl, and_self]


theorem sr2IvA_le_hi {I : SrIval} {x y : ℝ} (hy : I.mem y) (h : x * srTick ≤ I.lo) : x ≤ y :=
  le_of_mul_le_mul_right (h.trans hy.1) sr2IvA_T


theorem sr2IvA_pos {I : SrIval} {x : ℝ} (hx : I.mem x) (h : 0 < I.lo) : 0 < x :=
  pos_of_lo_pos hx h

theorem sr2IvA_nonneg {I : SrIval} {x : ℝ} (hx : I.mem x) (h : 0 ≤ I.lo) : 0 ≤ x :=
  nonneg_of_lo_nonneg hx h

/-- `1 ≤ x` from `srTick ≤ lo`. -/
theorem sr2IvA_one_le {I : SrIval} {x : ℝ} (hx : I.mem x) (h : srTick ≤ I.lo) : 1 ≤ x := by
  have h' : (srTick : ℝ) ≤ I.lo := by exact_mod_cast h
  have := h'.trans hx.1
  nlinarith [sr2IvA_T]

theorem sr2IvA_lt_one {I : SrIval} {x : ℝ} (hx : I.mem x) (h : I.hi < srTick) : x < 1 :=
  lt_one_of_hi_lt hx h


private theorem sr2IvA_foldl_min_le (l : List SrIval) (m : ℤ) :
    l.foldl (fun m I => min m I.lo) m ≤ m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

/-- `minLo a l` is a point at most every lower end. -/
theorem sr2IvA_minLo_le_a (a : SrIval) (l : List SrIval) : (minLo a l).hi ≤ a.lo :=
  sr2IvA_foldl_min_le l a.lo

theorem sr2IvA_minLo_le_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    (minLo a l).hi ≤ J.lo := by
  simp only [minLo, pt]
  generalize a.lo = m
  induction l generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h
      exact (sr2IvA_foldl_min_le _ _).trans (min_le_right _ _)
    · exact ih h _



private theorem sr2IvA_foldl_max_ge (Is : List SrIval) (m : ℤ) :
    m ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)


/-- `posMaxL` bounds the `foldr max 0` of enclosed reals. -/
theorem sr2IvA_posMaxL {Is : List SrIval} {xs : List ℝ}
    (h : List.Forall₂ (fun I x => SrIval.mem I x) Is xs) :
    xs.foldr max 0 * srTick ≤ ((posMaxL Is).lo : ℝ) := by
  simp only [posMaxL, pt]
  suffices ∀ (m : ℤ) (a : ℝ), a * srTick ≤ m →
      xs.foldr max a * srTick ≤ (Is.foldl (fun m I => max m I.hi) m : ℤ) from
    this 0 0 (by simp)
  induction h with
  | nil => intro m a ha; simpa using ha
  | @cons I x Is xs hIx _ ih =>
    intro m a ha
    simp only [List.foldr_cons, List.foldl_cons]
    rw [max_mul_of_nonneg _ _ sr2IvA_T.le]
    apply max_le
    · have h1 := sr2IvA_foldl_max_ge Is (max m I.hi)
      have h2 : (I.hi : ℝ) ≤ (max m I.hi : ℤ) := by exact_mod_cast le_max_right m I.hi
      have h3 : ((max m I.hi : ℤ) : ℝ) ≤ (Is.foldl (fun m I => max m I.hi) (max m I.hi) : ℤ) := by
        exact_mod_cast h1
      linarith [hIx.2]
    · exact ih (max m I.hi) a (ha.trans (by exact_mod_cast le_max_left m I.hi))


end Sr2IvABase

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
# W21 interval soundness, part A: `dual` (ModSr2CapIvADual)

Real data enclosed by the path `p`:

* `B, hd, pd` in `p.box.B, p.box.hd, p.box.pd`, `base` in `p.base`, `sl` in `p.slope`;
* `Cr` in `p.box.C` with `0 ≤ Cr`, `hr` in `p.box.h`, `cr` in `credit`;
* the vertex data `vs : List (ℝ × ℝ × ℝ)` of `(A, Z, T)` enclosed by `p.verts`;
* the subinterval ends `vlo ∈ lo`, `vhi ∈ hi`.

The weights are `N(v) = base + v (hd + sign·sl·pd)` (`sr2IvA_N`, Python `weights`), the tilt is
`θ = theta/10⁹`, `w = B + θ hd`, and the cost is `sr2Tstar Cr θ hr cr vs v` (ModSr2CapSound6).

* `sr2IvA_dual_wpos`: `w > 0`.
* `sr2IvA_dual_direct`: a direct spec excludes every `v ∈ [vlo, vhi]` and `y ≥ 0` with
  `M(N(v)) y ≥ b(N(v))` and `w·y ≤ T*(v)` (needs `N(vlo), N(vhi) > 0`).
* `sr2IvA_dual_inter`: an interchanged spec excludes `ȳ ≥ 0` with `M(w) ȳ ≥ b(w)` and
  `N(v)·ȳ ≤ T*(v)`.
* `sr2IvA_dual_sound`: either spec, given both alternatives (`y` and `ȳ`).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvADual

/-- The real weights `N(v)` of Python `AffinePath.weights`. -/
def sr2IvA_N (base hd pd : Fin 3 → ℝ) (sign : ℤ) (sl v : ℝ) : Fin 3 → ℝ :=
  fun i => base i + v * (hd i + (sign : ℝ) * sl * pd i)

/-- The real vertex data of a path: `(A, Z, T)` enclosed by `Vert`. -/
def sr2IvA_vertMem (x : Vert) (r : ℝ × ℝ × ℝ) : Prop :=
  x.A.mem r.1 ∧ x.Z.mem r.2.1 ∧ x.T.mem r.2.2

theorem sr2IvA_weights_mem {baseI hdI pdI : V3} {sign : ℤ} {slI vI : SrIval}
    {base hd pd : Fin 3 → ℝ} {sl v : ℝ} (hb : sr2DSmem baseI base) (hh : sr2DSmem hdI hd)
    (hp : sr2DSmem pdI pd) (hsl : slI.mem sl) (hv : vI.mem v) :
    sr2DSmem (weightsOf baseI hdI pdI sign slI vI) (sr2IvA_N base hd pd sign sl v) := by
  have hk := mem_mulInt (n := sign) hsl
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨h0, h1, h2⟩ := hh
  obtain ⟨p0, p1, p2⟩ := hp
  exact ⟨mem_add b0 (mem_mul hv (mem_add h0 (mem_mul hk p0))),
    mem_add b1 (mem_mul hv (mem_add h1 (mem_mul hk p1))),
    mem_add b2 (mem_mul hv (mem_add h2 (mem_mul hk p2)))⟩

/-- The cost interval bounds the real tilted cost `T*`. -/
theorem sr2IvA_cost_hi {p : Path} {credit vI thI : SrIval} {Cr hr cr v θ : ℝ}
    {vs : List (ℝ × ℝ × ℝ)} (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr)
    (hcr : credit.mem cr) (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hv : vI.mem v)
    (hth : thI.mem θ) :
    sr2Tstar Cr θ hr cr vs v * srTick ≤ ((sub (p.cost vI thI) credit).hi : ℝ) := by
  have hT := sr2IvA_T
  set Is := p.verts.map fun x => add (add x.A (mul vI x.Z)) (mul thI x.T) with hIs
  set xs := vs.map fun x => x.1 + v * x.2.1 + θ * x.2.2 with hxs
  have hF : List.Forall₂ (fun I x => SrIval.mem I x) Is xs := by
    rw [hIs, hxs, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hvs.imp ?_
    intro x r ⟨hA, hZ, hT'⟩
    exact mem_add (mem_add hA (mem_mul hv hZ)) (mem_mul hth hT')
  have hpm := sr2IvA_posMaxL hF
  set m := (posMaxL Is).lo with hm
  have hmem : (posMaxL Is).mem ((m : ℝ) / srTick) := sr2IvA_mem_pt _
  have h1 := mem_mul hC hmem
  have h2 := mem_mul (mem_mul hth hh) hv
  have h3 := mem_sub h1 h2
  have h4 := mem_sub h3 hcr
  have hxle : xs.foldr max 0 ≤ (m : ℝ) / srTick := by
    rw [le_div_iff₀ hT]; exact hpm
  have hk : Cr * xs.foldr max 0 ≤ Cr * ((m : ℝ) / srTick) := mul_le_mul_of_nonneg_left hxle hC0
  have e : sr2Tstar Cr θ hr cr vs v = Cr * xs.foldr max 0 - θ * hr * v - cr := by
    simp [sr2Tstar, hxs]
  unfold Path.cost
  rw [e]
  have := h4.2
  nlinarith

theorem sr2IvA_seg {a b v : ℝ} (h0 : a ≤ v) (h1 : v ≤ b) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ v = (1 - l) * a + l * b := by
  rcases eq_or_lt_of_le (h0.trans h1) with h | h
  · exact ⟨0, le_rfl, zero_le_one, by subst h; linarith⟩
  · refine ⟨(v - a) / (b - a), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · field_simp; ring

theorem sr2IvA_N_mix (base hd pd : Fin 3 → ℝ) (sign : ℤ) (sl a b l : ℝ) :
    sr2IvA_N base hd pd sign sl ((1 - l) * a + l * b) =
      sr2Mix l (sr2IvA_N base hd pd sign sl a) (sr2IvA_N base hd pd sign sl b) := by
  funext i; simp only [sr2IvA_N, sr2Mix]; ring

theorem sr2IvA_theta_mem (th : ℤ) : (ofQ th unitZ).mem ((th : ℝ) / unitZ) :=
  sr2IvA_mem_ofQ (by decide)

/-- `dual` checks `w = B + θ hd > 0`. -/
theorem sr2IvA_dual_wpos {p : Path} {credit lo hi : SrIval} {WI : V3} {s : Spec}
    (hd : dual p credit lo hi WI s = true) {B hdr : Fin 3 → ℝ}
    (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr) :
    ∀ i, 0 < B i + (s.theta : ℝ) / unitZ * hdr i := by
  unfold dual at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hy, -⟩ := hd
  simp only [V3.allPos, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨y0, y1⟩, y2⟩ := hy
  have ht := sr2IvA_theta_mem s.theta
  obtain ⟨B0, B1, B2⟩ := hB
  obtain ⟨h0, h1, h2⟩ := hhd
  intro i
  fin_cases i
  · exact sr2IvA_pos (mem_add B0 (mem_mul ht h0)) y0
  · exact sr2IvA_pos (mem_add B1 (mem_mul ht h1)) y1
  · exact sr2IvA_pos (mem_add B2 (mem_mul ht h2)) y2

private theorem sr2IvA_y_lo {p : Path} {θI : SrIval} {B hdr : Fin 3 → ℝ} {θ : ℝ}
    (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr) (ht : θI.mem θ) :
    sr2DSmem (⟨add p.box.B0 (mul θI p.box.hd0), add p.box.B1 (mul θI p.box.hd1),
      add p.box.B2 (mul θI p.box.hd2)⟩ : V3) (fun i => B i + θ * hdr i) := by
  obtain ⟨B0, B1, B2⟩ := hB
  obtain ⟨h0, h1, h2⟩ := hhd
  exact ⟨mem_add B0 (mem_mul ht h0), mem_add B1 (mem_mul ht h1), mem_add B2 (mem_mul ht h2)⟩

private theorem sr2IvA_lo_of_mem {I : V3} {x : Fin 3 → ℝ} (h : sr2DSmem I x) :
    (I.i0.lo : ℝ) ≤ x 0 * srTick ∧ (I.i1.lo : ℝ) ≤ x 1 * srTick ∧ (I.i2.lo : ℝ) ≤ x 2 * srTick :=
  ⟨h.1.1, h.2.1.1, h.2.2.1⟩

theorem sr2IvA_dual_direct {p : Path} {credit lo hi : SrIval} {WI : V3} {th v0 v1 v2 : ℤ}
    (hd : dual p credit lo hi WI (.direct th v0 v1 v2) = true)
    {W B hdr pdr base : Fin 3 → ℝ} {Cr hr cr sl vlo vhi : ℝ} {vs : List (ℝ × ℝ × ℝ)}
    (hW : sr2DSmem WI W) (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr)
    (hpd : sr2DSmem p.box.pd pdr) (hbase : sr2DSmem p.base base) (hsl : p.slope.mem sl)
    (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr) (hcr : credit.mem cr)
    (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hlo : lo.mem vlo) (hhi : hi.mem vhi)
    (hN0 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vlo i)
    (hN1 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vhi i)
    {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) {y : Fin 3 → ℝ} (hy : ∀ c, 0 ≤ y c)
    (hMy : ∀ r, sr2b W (sr2IvA_N base hdr pdr p.sign sl v) r ≤
      ∑ c, sr2M W (sr2IvA_N base hdr pdr p.sign sl v) r c * y c)
    (hwy : ∑ c, (B c + (th : ℝ) / unitZ * hdr c) * y c ≤
      sr2Tstar Cr ((th : ℝ) / unitZ) hr cr vs v) : False := by
  have ht := sr2IvA_theta_mem th
  unfold dual at hd
  simp only [Spec.theta, Bool.and_eq_true] at hd
  obtain ⟨-, hlo', hhi'⟩ := hd
  cases hMl : planes (p.weights lo) WI with
  | none => simp [hMl] at hlo'
  | some Ml =>
  cases hMh : planes (p.weights hi) WI with
  | none => simp [hMh] at hhi'
  | some Mh =>
  simp only [hMl, hMh] at hlo' hhi'
  have hwlo := sr2IvA_lo_of_mem (sr2IvA_y_lo hB hhd ht)
  have hNl := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hlo
  have hNh := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hhi
  have hTl := sr2IvA_cost_hi hC hC0 hh hcr hvs hlo ht
  have hTh := sr2IvA_cost_hi hC hC0 hh hcr hvs hhi ht
  obtain ⟨hu, hcol0, hval0⟩ := sr2DS_valid_sound (w := fun i => B i + (th : ℝ) / unitZ * hdr i)
    hNl hW hwlo hTl hMl hlo'
  obtain ⟨-, hcol1, hval1⟩ := sr2DS_valid_sound (w := fun i => B i + (th : ℝ) / unitZ * hdr i)
    hNh hW hwlo hTh hMh hhi'
  obtain ⟨l, hl0, hl1, hvl⟩ := sr2IvA_seg hv0 hv1
  have hconv := sr2Tstar_convex Cr ((th : ℝ) / unitZ) hr cr vs hC0 vlo vhi l hl0 hl1
  rw [← hvl] at hconv
  rw [hvl, sr2IvA_N_mix] at hMy
  exact sr2Dual_direct W _ _ (fun i => B i + (th : ℝ) / unitZ * hdr i) _ y _ _ _ l hN0 hN1
    hl0 hl1 hu hcol0 hcol1 hval0 hval1 hconv hy hMy hwy

theorem sr2IvA_dual_inter {p : Path} {credit lo hi : SrIval} {WI : V3}
    {th u0 u1 u2 w0 w1 w2 : ℤ}
    (hd : dual p credit lo hi WI (.inter th u0 u1 u2 w0 w1 w2) = true)
    {W B hdr pdr base : Fin 3 → ℝ} {Cr hr cr sl vlo vhi : ℝ} {vs : List (ℝ × ℝ × ℝ)}
    (hW : sr2DSmem WI W) (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr)
    (hpd : sr2DSmem p.box.pd pdr) (hbase : sr2DSmem p.base base) (hsl : p.slope.mem sl)
    (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr) (hcr : credit.mem cr)
    (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hlo : lo.mem vlo) (hhi : hi.mem vhi)
    {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) {y : Fin 3 → ℝ} (hy : ∀ c, 0 ≤ y c)
    (hMy : ∀ r, sr2b W (fun i => B i + (th : ℝ) / unitZ * hdr i) r ≤
      ∑ c, sr2M W (fun i => B i + (th : ℝ) / unitZ * hdr i) r c * y c)
    (hNy : ∑ c, sr2IvA_N base hdr pdr p.sign sl v c * y c ≤
      sr2Tstar Cr ((th : ℝ) / unitZ) hr cr vs v) : False := by
  have ht := sr2IvA_theta_mem th
  unfold dual at hd
  simp only [Spec.theta, Bool.and_eq_true] at hd
  obtain ⟨-, hrest⟩ := hd
  cases hM : planes (⟨add p.box.B0 (mul (ofQ th unitZ) p.box.hd0),
      add p.box.B1 (mul (ofQ th unitZ) p.box.hd1),
      add p.box.B2 (mul (ofQ th unitZ) p.box.hd2)⟩ : V3) WI with
  | none => simp [hM] at hrest
  | some M =>
  simp only [hM, Bool.and_eq_true] at hrest
  obtain ⟨hlo', hhi'⟩ := hrest
  have hwm := sr2IvA_y_lo hB hhd ht
  have hNl := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hlo
  have hNh := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hhi
  have hTl := sr2IvA_cost_hi hC hC0 hh hcr hvs hlo ht
  have hTh := sr2IvA_cost_hi hC hC0 hh hcr hvs hhi ht
  obtain ⟨hu0, hcol0, hval0⟩ := sr2DS_valid_sound hwm hW (sr2IvA_lo_of_mem hNl) hTl hM hlo'
  obtain ⟨hu1, hcol1, hval1⟩ := sr2DS_valid_sound hwm hW (sr2IvA_lo_of_mem hNh) hTh hM hhi'
  obtain ⟨l, hl0, hl1, hvl⟩ := sr2IvA_seg hv0 hv1
  have hconv := sr2Tstar_convex Cr ((th : ℝ) / unitZ) hr cr vs hC0 vlo vhi l hl0 hl1
  rw [hvl, sr2IvA_N_mix] at hNy
  exact sr2Dual_inter W _ _ _ _ _ y _ _ _ l hl0 hl1 hu0 hu1 hcol0 hcol1 hval0 hval1 hconv hy
    hMy hNy


end Sr2IvADual

end Modular
end APSPResearch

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
# W21 interval soundness, part B: `setAngles` and `mkPath` (ModSr2CapIvBPath)

* `sr2IvB_mkPath_basic`: the structure of the path (`box`, `sign`, `step`, `slope`, `aux`, the
  vertex records `sr2IvVert`, `setAngles`, the point ends `left ≤ 0 ≤ right`).
* `sr2IvB_mkPath_HP`: `H_i ∋ hd_i/B_i`, `P_i ∋ sign·pd_i/B_i`, `B_i > 0`.
* `sr2IvB_vert`: the vertex records enclose `U = P·x`, `T = H·x`, `A = Σx + u₀U` (`sr2IvA`),
  `Z = T + λU` (`sr2IvZ`).
* `sr2IvB_mkPath_vminus` / `_vplus`: the vertex tests of `sr2Perp_minus` / `sr2Perp_plus` at
  `v₋ = left`, `v₊ = right`, at every point of the hull of the vertices.
* `sr2IvB_mkPath_pos`: `u(v) = u₀ + λv > 0` and `N_i(v) = B_i + sign·u(v)·pd_i + v·hd_i > 0` on
  `[left, right]`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBPath

/-- `A(x) = Σx + u₀ P·x`. -/
noncomputable def sr2IvA (P : Fin 3 → ℝ) (u0 : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + u0 * sr2Dot P x

/-- `Z(x) = H·x + λ P·x`. -/
noncomputable def sr2IvZ (H P : Fin 3 → ℝ) (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  sr2Dot H x + lam * sr2Dot P x

/-- The vertex record of `mkPath`. -/
def sr2IvVert (H P : V3) (step slope : SrIval) (x : V3) : Vert :=
  { U := dot3 x P, T := dot3 x H, A := add (sum3 x) (mul step (dot3 x P)),
    Z := add (dot3 x H) (mul slope (dot3 x P)) }

/-! ## `setAngles` -/

theorem sr2IvB_setAngles {box : Box} {factor lowerB alpha : SrIval}
    (h : setAngles box = some (factor, lowerB, alpha))
    (s0 s2 : ℝ) (hs0 : box.s0.mem s0) (hs2 : box.s2.mem s2) (m : ℝ)
    (hm : min s0 s2 - 724 / 1000 ≤ m) :
    1 / 2 < m ∧ 0 < Real.sqrt (1 - 1 / (4 * m ^ 2)) ∧ Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ 1 ∧
    alpha.lo = alpha.hi ∧ 0 ≤ alpha.loVal ∧
    alpha.loVal ≤ Real.sqrt (1 - 1 / (4 * m ^ 2)) ^ 2 / 6 ∧
    lowerB.lo = lowerB.hi ∧ lowerB.loVal ≤ 2 * Real.sqrt (1 - 1 / (4 * m ^ 2)) / Real.pi ∧
    factor.lo = factor.hi ∧ 1 / Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ factor.loVal := by
  unfold setAngles at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨q, hq, r, hr, F, hF, LB, hLB, rfl, rfl, rfl⟩ := h
  have hT := sr2IvB_T
  set a := sub (minLo box.s0 [box.s2]) cutI with ha_def
  have hmin := sr2IvB_mem_loVal (sr2IvB_minLo_pt box.s0 [box.s2])
  have hcut : cutI.mem ((724 : ℤ) / (1000 : ℤ) : ℝ) := sr2IvB_mem_ofQ (by norm_num)
  push_cast at hcut
  have ha : a.mem ((minLo box.s0 [box.s2]).loVal - 724 / 1000) := mem_sub hmin hcut
  set ar := (minLo box.s0 [box.s2]).loVal - 724 / 1000 with har_def
  have har : 1 / 2 < ar := by
    have h1 : ((srTick : ℤ) : ℝ) < 2 * (a.lo : ℝ) := by exact_mod_cast hc
    have := ha.1; nlinarith
  have harm : ar ≤ m := by
    have h0 : (minLo box.s0 [box.s2]).loVal ≤ s0 := sr2IvB_minLo_le hs0
    have h2 : (minLo box.s0 [box.s2]).loVal ≤ s2 := sr2IvB_minLo_le' (List.mem_singleton_self _) hs2
    have := le_min h0 h2
    linarith
  have hm2 : 1 / 2 < m := lt_of_lt_of_le har harm
  -- `q ∋ 1/(4 ar²)`, `r ∋ √(1 − 1/(4 ar²))`
  have hq' := (mem_div (sr2IvB_mem_ofI 1) (mem_mulInt (n := 4) (mem_sq ha)) hq).2
  push_cast at hq'
  obtain ⟨hrad0, hr'⟩ := mem_sqrt (sr2IvB_mem_isub 1 hq') hr
  push_cast at hr' hrad0
  set Ia := Real.sqrt (1 - 1 / (4 * ar ^ 2)) with hIa
  set Im := Real.sqrt (1 - 1 / (4 * m ^ 2)) with hIm
  have hIaIm : Ia ≤ Im := by
    apply Real.sqrt_le_sqrt
    have : 1 / (4 * m ^ 2) ≤ 1 / (4 * ar ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    linarith
  have hIm0 : 0 < Im := by
    apply Real.sqrt_pos.mpr
    have : 1 / (4 * m ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hIm1 : Im ≤ 1 := by
    rw [hIm, Real.sqrt_le_one]
    have : 0 ≤ 1 / (4 * m ^ 2) := by positivity
    linarith
  -- `j = lower r`
  set jv := r.loVal with hjv
  have hj : (lower r).mem jv := sr2IvB_lower_mem r
  have hjI : jv ≤ Ia := sr2IvB_loVal_le hr'
  obtain ⟨hjpos, hF'⟩ := mem_div (sr2IvB_mem_ofI 1) hj hF
  push_cast at hF'
  have hLB' := (mem_div (mem_mulInt (n := 2) hj) mem_piHi hLB).2
  push_cast at hLB'
  have hal := sr2IvB_mem_divN (b := 6) (by norm_num) (mem_sq hj)
  push_cast at hal
  have hjIm : jv ≤ Im := hjI.trans hIaIm
  refine ⟨hm2, hIm0, hIm1, rfl, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · have hrlo : 0 < r.lo := by
      have : (0 : ℝ) < r.lo := by
        have := hj.2; simp only [lower] at this
        nlinarith
      exact_mod_cast this
    have hsq : 0 ≤ (SrIval.sq (lower r)).lo := by
      unfold SrIval.sq; rw [if_pos (by simp only [lower]; exact hrlo.le)]
      unfold SrIval.mul; rw [if_pos (by simp only [lower]; exact ⟨hrlo.le, hrlo.le⟩)]
      simp only [lower, srFloorDiv]
      exact Int.ediv_nonneg (mul_nonneg hrlo.le hrlo.le) srTick_pos.le
    have : 0 ≤ (lower (divN (SrIval.sq (lower r)) 6)).lo := by
      simp only [lower, divN, srFloorDiv]; exact Int.ediv_nonneg hsq (by norm_num)
    exact div_nonneg (by exact_mod_cast this) hT.le
  · have h1 := sr2IvB_lower_le hal
    have : jv ^ 2 ≤ Im ^ 2 := pow_le_pow_left₀ hjpos.le hjIm 2
    linarith
  · have h1 := sr2IvB_lower_le hLB'
    have h2 : 2 * jv / (22 / 7) ≤ 2 * jv / Real.pi :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos pi_lt_22_div_7.le
    have h3 : 2 * jv / Real.pi ≤ 2 * Im / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    linarith
  · have h1 := sr2IvB_upper_ge hF'
    have h2 : 1 / Im ≤ 1 / jv := one_div_le_one_div_of_le hjpos hjIm
    linarith

theorem sr2IvB_setAnglesClip {box : Box} {factor lowerB alpha : SrIval}
    (h : setAnglesClip box = some (factor, lowerB, alpha))
    (s0 s2 : ℝ) (hs0 : box.s0.mem s0) (hs2 : box.s2.mem s2) (m : ℝ)
    (hm : min s0 s2 - 724 / 1000 ≤ m) :
    1 / 2 < m ∧ 0 < Real.sqrt (1 - 1 / (4 * m ^ 2)) ∧ Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ 1 ∧
    factor.lo = factor.hi ∧ 1 / Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ factor.loVal ∧
    1 < s0 + s2 - 724 / 1000 ∧
    alpha.lo = alpha.hi ∧ 0 ≤ alpha.loVal ∧
    alpha.loVal ≤ Real.sqrt (1 - 1 / (s0 + s2 - 724 / 1000) ^ 2) ^ 2 / 6 ∧
    lowerB.lo = lowerB.hi ∧
    lowerB.loVal ≤ 2 * Real.sqrt (1 - 1 / (s0 + s2 - 724 / 1000) ^ 2) / Real.pi := by
  unfold setAnglesClip at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨F, l0', a0'⟩, hsa, h⟩ := h
  obtain ⟨hm2, hIm0, hIm1, -, -, -, -, -, hfpt, hfI⟩ := sr2IvB_setAngles hsa s0 s2 hs0 hs2 m hm
  simp only [Option.pure_def, Bool.not_eq_true', decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨q, hq, r, hr, LB, hLB, rfl, rfl, rfl⟩ := h
  have hT := sr2IvB_T
  have hcut : cutI.mem ((724 : ℤ) / (1000 : ℤ) : ℝ) := sr2IvB_mem_ofQ (by norm_num)
  push_cast at hcut
  have hsp : (sub (add box.s0 box.s2) cutI).mem (s0 + s2 - 724 / 1000) :=
    mem_sub (mem_add hs0 hs2) hcut
  set Sg := s0 + s2 - 724 / 1000 with hSgd
  have hSg1 : 1 < Sg := by
    have h1 : ((srTick : ℤ) : ℝ) < ((sub (add box.s0 box.s2) cutI).lo : ℝ) := by exact_mod_cast hc
    have h2 := hsp.1
    have h3 : (0 : ℝ) < (srTick : ℝ) := hT
    by_contra hcon; push Not at hcon
    nlinarith
  have hq' := (mem_div (sr2IvB_mem_ofI 1) (mem_sq hsp) hq).2
  push_cast at hq'
  obtain ⟨-, hr'⟩ := mem_sqrt (sr2IvB_mem_isub 1 hq') hr
  push_cast at hr'
  set Ip := Real.sqrt (1 - 1 / Sg ^ 2) with hIp
  set jv := r.loVal with hjv
  have hj : (lower r).mem jv := sr2IvB_lower_mem r
  have hjI : jv ≤ Ip := sr2IvB_loVal_le hr'
  have hrlo : 0 ≤ r.lo := by
    unfold SrIval.sqrt at hr
    split_ifs at hr
    cases hr
    positivity
  have hj0 : 0 ≤ jv := div_nonneg (by exact_mod_cast hrlo) hT.le
  have hLB' := (mem_div (mem_mulInt (n := 2) hj) mem_piHi hLB).2
  push_cast at hLB'
  have hal := sr2IvB_mem_divN (b := 6) (by norm_num) (mem_sq hj)
  push_cast at hal
  refine ⟨hm2, hIm0, hIm1, hfpt, hfI, hSg1, rfl, ?_, ?_, rfl, ?_⟩
  · have hsq : 0 ≤ (SrIval.sq (lower r)).lo := by
      unfold SrIval.sq; rw [if_pos (by simp only [lower]; exact hrlo)]
      unfold SrIval.mul; rw [if_pos (by simp only [lower]; exact ⟨hrlo, hrlo⟩)]
      simp only [lower, srFloorDiv]
      exact Int.ediv_nonneg (mul_nonneg hrlo hrlo) srTick_pos.le
    have : 0 ≤ (lower (divN (SrIval.sq (lower r)) 6)).lo := by
      simp only [lower, divN, srFloorDiv]; exact Int.ediv_nonneg hsq (by norm_num)
    exact div_nonneg (by exact_mod_cast this) hT.le
  · have h1 := sr2IvB_lower_le hal
    have : jv ^ 2 ≤ Ip ^ 2 := pow_le_pow_left₀ hj0 hjI 2
    linarith
  · have h1 := sr2IvB_lower_le hLB'
    have h2 : 2 * jv / (22 / 7) ≤ 2 * jv / Real.pi :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos pi_lt_22_div_7.le
    have h3 : 2 * jv / Real.pi ≤ 2 * Ip / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    linarith

/-! ## `mkPath` -/

theorem sr2IvB_mapM_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ x ∈ l, ∃ y ∈ l', f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨z, hz, hfz⟩ := sr2IvB_mapM_mem f l ys hys x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

/-- The raw content of `mkPath … = some p`. -/
theorem sr2IvB_mkPath_raw {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p) :
    ∃ ends : List (ℤ × ℤ),
    div box.hd0 box.B0 = some p.H.i0 ∧ div box.hd1 box.B1 = some p.H.i1 ∧
    div box.hd2 box.B2 = some p.H.i2 ∧ div (mulInt sign box.pd0) box.B0 = some p.P.i0 ∧
    div (mulInt sign box.pd1) box.B1 = some p.P.i1 ∧ div (mulInt sign box.pd2) box.B2 = some p.P.i2 ∧
    setAnglesK clip box = some (p.factor, p.lowerB, p.alpha) ∧
    p.box = box ∧ p.sign = sign ∧ p.step = step ∧ p.slope = slope ∧ p.aux = aux ∧
    p.verts = pts.map (sr2IvVert p.H p.P step slope) ∧
    p.base = ⟨add box.B0 (mul (mulInt sign step) box.pd0), add box.B1 (mul (mulInt sign step) box.pd1),
      add box.B2 (mul (mulInt sign step) box.pd2)⟩ ∧
    p.left = pt (ends.foldl (fun m e => min m e.1) 0) ∧
    p.right = pt (ends.foldl (fun m e => max m e.2) 0) ∧
    (∀ x ∈ p.verts, ∃ y ∈ ends,
      0 < (add box.h (mul (mul box.C (posMaxL [p.H.i0, p.H.i1, p.H.i2])) x.Z)).lo ∧
      0 < (sub box.h (mul (mul box.C (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2])) x.Z)).lo ∧
      ∃ lo hi : SrIval,
        div (mul box.C (sub x.T (mul (posMaxL [p.H.i0, p.H.i1, p.H.i2]) x.A)))
          (add box.h (mul (mul box.C (posMaxL [p.H.i0, p.H.i1, p.H.i2])) x.Z)) = some lo ∧
        div (mul box.C (add x.T (mul (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]) x.A)))
          (sub box.h (mul (mul box.C (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2])) x.Z)) = some hi ∧
        y = (lo.lo, hi.hi)) ∧
    (weightsOf p.base box.hd box.pd sign slope p.left).allPos = true ∧
    0 < (add step (mul p.left slope)).lo ∧
    (weightsOf p.base box.hd box.pd sign slope p.right).allPos = true ∧
    0 < (add step (mul p.right slope)).lo := by
  unfold mkPath at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Option.bind_eq_some_iff] at h
  obtain ⟨H0, hH0, H1, hH1, H2, hH2, P0, hP0, P1, hP1, P2, hP2, ends, hends, h⟩ := h
  split_ifs at h with hc
  simp only [not_or, not_not, Bool.not_eq_false] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  obtain ⟨sa, hsa, h⟩ := Option.bind_eq_some_iff.mp h
  have hp := (Option.some.inj h).symm
  subst hp
  refine ⟨ends, hH0, hH1, hH2, hP0, hP1, hP2, hsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, c1, c2, c3, c4⟩
  intro x hx
  obtain ⟨y, hy, hfy⟩ := sr2IvB_mapM_mem _ _ ends hends x hx
  refine ⟨y, hy, ?_⟩
  split_ifs at hfy with hw
  simp only [not_or, not_not] at hw
  obtain ⟨lo, hlo, hfy⟩ := Option.bind_eq_some_iff.mp hfy
  obtain ⟨hi, hhi, hfy⟩ := Option.bind_eq_some_iff.mp hfy
  exact ⟨hw.1, hw.2, lo, hi, hlo, hhi, (Option.some.inj hfy).symm⟩

/-! ## Semantics of `mkPath` -/

private theorem sr2IvB_foldl_min_le_init (l : List (ℤ × ℤ)) (m : ℤ) :
    l.foldl (fun m e => min m e.1) m ≤ m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

private theorem sr2IvB_foldl_min_le_mem (l : List (ℤ × ℤ)) (m : ℤ) {y : ℤ × ℤ} (hy : y ∈ l) :
    l.foldl (fun m e => min m e.1) m ≤ y.1 := by
  induction l generalizing m with
  | nil => simp at hy
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact (sr2IvB_foldl_min_le_init _ _).trans (min_le_right _ _)
    · exact ih _ h

private theorem sr2IvB_foldl_max_ge_init (l : List (ℤ × ℤ)) (m : ℤ) :
    m ≤ l.foldl (fun m e => max m e.2) m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem sr2IvB_foldl_max_ge_mem (l : List (ℤ × ℤ)) (m : ℤ) {y : ℤ × ℤ} (hy : y ∈ l) :
    y.2 ≤ l.foldl (fun m e => max m e.2) m := by
  induction l generalizing m with
  | nil => simp at hy
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact (le_max_right _ _).trans (sr2IvB_foldl_max_ge_init _ _)
    · exact ih _ h

theorem sr2IvB_forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {ls : List β}, List.Forall₂ R l ls → ∀ x ∈ ls, ∃ X ∈ l, R X x
  | _, _, List.Forall₂.nil, _, hx => by simp at hx
  | _, _, List.Forall₂.cons (a := a) h1 h2, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨X, hX, hR⟩ := sr2IvB_forall₂_mem_right h2 x hx
      exact ⟨X, List.mem_cons_of_mem _ hX, hR⟩

theorem sr2IvB_dot3 {X Q : V3} {x q : Fin 3 → ℝ} (hx : sr2DSmem X x) (hq : sr2DSmem Q q) :
    (dot3 X Q).mem (sr2Dot q x) := by
  have := mem_add (mem_add (mem_mul hx.1 hq.1) (mem_mul hx.2.1 hq.2.1)) (mem_mul hx.2.2 hq.2.2)
  rw [show sr2Dot q x = x 0 * q 0 + x 1 * q 1 + x 2 * q 2 by simp only [sr2Dot]; ring]
  exact this

theorem sr2IvB_sum3 {X : V3} {x : Fin 3 → ℝ} (hx : sr2DSmem X x) :
    (sum3 X).mem (x 0 + x 1 + x 2) := mem_add (mem_add hx.1 hx.2.1) hx.2.2

/-- The real vertex triple `(A, Z, T)`. -/
noncomputable def sr2IvB_vr (H P : Fin 3 → ℝ) (u0 lam : ℝ) (x : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (sr2IvA P u0 x, sr2IvZ H P lam x, sr2Dot H x)

theorem sr2IvB_vert {HI PI : V3} {step slope : SrIval} {X : V3} {H P x : Fin 3 → ℝ} {u0 lam : ℝ}
    (hH : sr2DSmem HI H) (hP : sr2DSmem PI P) (hu0 : step.mem u0) (hlam : slope.mem lam)
    (hx : sr2DSmem X x) :
    (sr2IvVert HI PI step slope X).U.mem (sr2Dot P x) ∧
    sr2IvA_vertMem (sr2IvVert HI PI step slope X) (sr2IvB_vr H P u0 lam x) := by
  have hU := sr2IvB_dot3 hx hP
  have hT := sr2IvB_dot3 hx hH
  refine ⟨hU, mem_add (sr2IvB_sum3 hx) (mem_mul hu0 hU), mem_add hT (mem_mul hlam hU), hT⟩

/-- **Structure of `mkPath`.** -/
theorem sr2IvB_mkPath_basic {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p) :
    p.box = box ∧ p.sign = sign ∧ p.step = step ∧ p.slope = slope ∧ p.aux = aux ∧
    setAnglesK clip box = some (p.factor, p.lowerB, p.alpha) ∧
    p.verts = pts.map (sr2IvVert p.H p.P step slope) ∧
    p.left.lo = p.left.hi ∧ p.right.lo = p.right.hi ∧ p.left.loVal ≤ 0 ∧ 0 ≤ p.right.loVal := by
  obtain ⟨ends, -, -, -, -, -, -, hsa, hb, hs, hst, hsl, hax, hv, -, hl, hr, -⟩ :=
    sr2IvB_mkPath_raw h
  refine ⟨hb, hs, hst, hsl, hax, hsa, hv, by rw [hl]; rfl, by rw [hr]; rfl, ?_, ?_⟩
  · have : p.left.lo ≤ 0 := by rw [hl]; exact sr2IvB_foldl_min_le_init ends 0
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) sr2IvB_T.le
  · have : 0 ≤ p.right.lo := by rw [hr]; exact sr2IvB_foldl_max_ge_init ends 0
    exact div_nonneg (by exact_mod_cast this) sr2IvB_T.le

/-- **`H`, `P` and the base masses of `mkPath`.** -/
theorem sr2IvB_mkPath_HP {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (B hd pd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hhd : sr2DSmem box.hd hd)
    (hpd : sr2DSmem box.pd pd) (u0 : ℝ) (hu0 : step.mem u0) :
    sr2DSmem p.H (fun i => hd i / B i) ∧ sr2DSmem p.P (fun i => (sign : ℝ) * pd i / B i) ∧
    (∀ i, 0 < B i) ∧ sr2DSmem p.base (fun i => B i + (sign : ℝ) * u0 * pd i) := by
  obtain ⟨ends, h0, h1, h2, q0, q1, q2, -, -, -, -, -, -, -, hbase, -⟩ := sr2IvB_mkPath_raw h
  obtain ⟨b0, b1, b2⟩ := hB
  have hk := mem_mulInt (n := sign) hu0
  refine ⟨⟨(mem_div hhd.1 b0 h0).2, (mem_div hhd.2.1 b1 h1).2, (mem_div hhd.2.2 b2 h2).2⟩,
    ⟨(mem_div (mem_mulInt hpd.1) b0 q0).2, (mem_div (mem_mulInt hpd.2.1) b1 q1).2,
      (mem_div (mem_mulInt hpd.2.2) b2 q2).2⟩, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [(mem_div hhd.1 b0 h0).1, (mem_div hhd.2.1 b1 h1).1, (mem_div hhd.2.2 b2 h2).1]
  · rw [hbase]
    exact ⟨mem_add b0 (mem_mul hk hpd.1), mem_add b1 (mem_mul hk hpd.2.1),
      mem_add b2 (mem_mul hk hpd.2.2)⟩

/-- **The vertex data of `mkPath`** in the form of `sr2IvA_vertMem`. -/
theorem sr2IvB_mkPath_verts {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    List.Forall₂ sr2IvA_vertMem p.verts (xs.map (sr2IvB_vr H P u0 lam)) := by
  rw [(sr2IvB_mkPath_basic h).2.2.2.2.2.2.1, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hxs.imp fun X x hx => (sr2IvB_vert hH hP hu0 hlam hx).2

/-- The `v₋` test functional is linear in the vertex. -/
theorem sr2IvB_vminus_lin (H P x : Fin 3 → ℝ) (u0 lam C M v hh : ℝ) :
    hh * v + C * (-sr2Dot H x + M * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) =
      hh * v + sr2Dot (fun i => C * (-H i + M * (1 + u0 * P i + v * (H i + lam * P i)))) x := by
  simp only [sr2Dot, sr2IvA, sr2IvZ]; ring

theorem sr2IvB_vplus_lin (H P x : Fin 3 → ℝ) (u0 lam C r v hh : ℝ) :
    hh * v - C * (sr2Dot H x + r * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) =
      hh * v - sr2Dot (fun i => C * (H i + r * (1 + u0 * P i + v * (H i + lam * P i)))) x := by
  simp only [sr2Dot, sr2IvA, sr2IvZ]; ring

theorem sr2IvB_mkPath_vminus {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam C hh : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (hC : box.C.mem C) (hhh : box.h.mem hh)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    0 ≤ (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal ∧
    (∀ i, H i ≤ (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal) ∧
    (∀ x, sr2IvHull xs x →
      hh * p.left.loVal + C * (-sr2Dot H x + (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal *
        (sr2IvA P u0 x + p.left.loVal * sr2IvZ H P lam x)) ≤ 0) := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, hl, -, hends, -⟩ := sr2IvB_mkPath_raw h
  set M := (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal with hMd
  have hM : (posMaxL [p.H.i0, p.H.i1, p.H.i2]).mem M := sr2IvB_mem_loVal rfl
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [sr2IvB_posMaxL_ge (by simp) hH.1, sr2IvB_posMaxL_ge (by simp) hH.2.1,
      sr2IvB_posMaxL_ge (by simp) hH.2.2]
  intro x hx
  rw [sr2IvB_vminus_lin]
  have key : ∀ y ∈ xs, sr2Dot (fun i => C * (-H i + M * (1 + u0 * P i +
      p.left.loVal * (H i + lam * P i)))) y ≤ -(hh * p.left.loVal) := by
    intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    have hvt : sr2IvVert p.H p.P step slope X ∈ p.verts := by
      rw [hv]; exact List.mem_map.mpr ⟨X, hX, rfl⟩
    obtain ⟨e, he, hw, -, lo, hi, hlo, -, rfl⟩ := hends _ hvt
    obtain ⟨-, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    obtain ⟨hden, hrat⟩ := mem_div (mem_mul hC (mem_sub hT (mem_mul hM hA)))
      (mem_add hhh (mem_mul (mem_mul hC hM) hZ)) hlo
    have hle : p.left.loVal ≤ C * (sr2Dot H y - M * sr2IvA P u0 y) /
        (hh + C * M * sr2IvZ H P lam y) := by
      have h1 : (p.left.lo : ℝ) ≤ lo.lo := by
        rw [hl]; exact_mod_cast sr2IvB_foldl_min_le_mem ends 0 he
      exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hrat.1
    have := sr2Vminus_test hden hle
    rw [sr2IvB_vminus_lin] at this
    linarith
  have := hx _ _ key
  linarith

/-- **The `v₊` vertex test** (`sr2Perp_plus`): at `v = right`, with `r = max(0, max_i(−H_i))`. -/
theorem sr2IvB_mkPath_vplus {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam C hh : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (hC : box.C.mem C) (hhh : box.h.mem hh)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    0 ≤ (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal ∧
    (∀ i, -H i ≤ (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal) ∧
    (∀ x, sr2IvHull xs x →
      0 ≤ hh * p.right.loVal - C * (sr2Dot H x + (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal *
        (sr2IvA P u0 x + p.right.loVal * sr2IvZ H P lam x))) := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, -, hr, hends, -⟩ := sr2IvB_mkPath_raw h
  set r := (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal with hrd
  have hrm : (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).mem r := sr2IvB_mem_loVal rfl
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [sr2IvB_posMaxL_ge (by simp) (mem_neg hH.1), sr2IvB_posMaxL_ge (by simp) (mem_neg hH.2.1),
      sr2IvB_posMaxL_ge (by simp) (mem_neg hH.2.2)]
  intro x hx
  rw [sr2IvB_vplus_lin]
  have key : ∀ y ∈ xs, sr2Dot (fun i => C * (H i + r * (1 + u0 * P i +
      p.right.loVal * (H i + lam * P i)))) y ≤ hh * p.right.loVal := by
    intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    have hvt : sr2IvVert p.H p.P step slope X ∈ p.verts := by
      rw [hv]; exact List.mem_map.mpr ⟨X, hX, rfl⟩
    obtain ⟨e, he, -, hw, lo, hi, -, hhi, rfl⟩ := hends _ hvt
    obtain ⟨-, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    obtain ⟨hden, hrat⟩ := mem_div (mem_mul hC (mem_add hT (mem_mul hrm hA)))
      (mem_sub hhh (mem_mul (mem_mul hC hrm) hZ)) hhi
    have hle : C * (sr2Dot H y + r * sr2IvA P u0 y) / (hh - C * r * sr2IvZ H P lam y) ≤
        p.right.loVal := by
      have h1 : (hi.hi : ℝ) ≤ p.right.lo := by
        rw [hr]; exact_mod_cast sr2IvB_foldl_max_ge_mem ends 0 he
      exact sr2IvB_le_of_tick hrat.2 (by rw [sr2IvB_loVal_mul]; exact h1)
    have := sr2Vplus_test hden hle
    rw [sr2IvB_vplus_lin] at this
    linarith
  have := hx _ _ key
  linarith

/-- An affine function positive at both ends is positive in between. -/
theorem sr2IvB_affine_pos {a b c v w : ℝ} (ha : 0 < a + b * v) (hb : 0 < a + b * w)
    (hc0 : v ≤ c) (hc1 : c ≤ w) : 0 < a + b * c := by
  rcases le_total 0 b with h | h
  · nlinarith
  · nlinarith

/-- **Positivity on `[left, right]`** (`okEnd`): `u(v) = u₀ + vλ > 0` and the scaled masses
`N(v) = sr2IvA_N base hd pd sign λ v > 0`, `base_i = B_i + sign·u₀·pd_i`. -/
theorem sr2IvB_mkPath_pos {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (B hd pd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hhd : sr2DSmem box.hd hd)
    (hpd : sr2DSmem box.pd pd) (u0 lam : ℝ) (hu0 : step.mem u0) (hlam : slope.mem lam)
    (v : ℝ) (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + v * lam ∧
    ∀ i, 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam v i := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w0, r0, w1, r1⟩ :=
    sr2IvB_mkPath_raw h
  have hbase := (sr2IvB_mkPath_HP h B hd pd hB hhd hpd u0 hu0).2.2.2
  have hb := (sr2IvB_mkPath_basic h)
  have hL : p.left.mem p.left.loVal := sr2IvB_mem_loVal hb.2.2.2.2.2.2.2.1
  have hR : p.right.mem p.right.loVal := sr2IvB_mem_loVal hb.2.2.2.2.2.2.2.2.1
  have rL := pos_of_lo_pos (mem_add hu0 (mem_mul hL hlam)) r0
  have rR := pos_of_lo_pos (mem_add hu0 (mem_mul hR hlam)) r1
  have nL := sr2IvA_weights_mem (sign := sign) hbase hhd hpd hlam hL
  have nR := sr2IvA_weights_mem (sign := sign) hbase hhd hpd hlam hR
  simp only [V3.allPos, Bool.and_eq_true, decide_eq_true_eq] at w0 w1
  refine ⟨?_, ?_⟩
  · have e : ∀ t, u0 + t * lam = u0 + lam * t := fun t => by ring
    rw [e] at rL rR ⊢
    exact sr2IvB_affine_pos rL rR hv0 hv1
  · have e : ∀ i t, sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam t i =
        (B i + (sign : ℝ) * u0 * pd i) + (hd i + (sign : ℝ) * lam * pd i) * t := by
      intro i t; simp only [sr2IvA_N]; ring
    intro i
    have pL : 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam p.left.loVal i := by
      fin_cases i
      exacts [pos_of_lo_pos nL.1 w0.1.1, pos_of_lo_pos nL.2.1 w0.1.2, pos_of_lo_pos nL.2.2 w0.2]
    have pR : 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam p.right.loVal i := by
      fin_cases i
      exacts [pos_of_lo_pos nR.1 w1.1.1, pos_of_lo_pos nR.2.1 w1.1.2, pos_of_lo_pos nR.2.2 w1.2]
    rw [e] at pL pR ⊢
    exact sr2IvB_affine_pos pL pR hv0 hv1

end Sr2IvBPath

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
# W21 interval soundness, part B: `horizontal` (ModSr2CapIvBHor)

`sr2IvB_horizontal`: for the main path (`aux = none`), `p.horizontal [lo, hi] γ = some f` gives
the bound (4) in the form consumed by `sr2Bound4_Q` / `sr2Bound4_z`: for real `w₁ ∈ lo`,
`w₂ ∈ hi`, every `v ∈ [w₁, w₂]` and every point `x` of the hull of the real vertices,
`f ≤ L·(R − (C·max(0, U − γT + b₂(A + vZ)) + γhv)/u(v))` with `u(v) = u₀ + λv > 0`,
`b₂ = max(0, max_i(γH_i − P_i))` (the point `posMaxL`), `b₂ ≥ γH_i − P_i`.
Also `sr2IvB_horizontal_aux` for the guide: `f ≤ Z²` for `Z ∈ limit`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBHor

/-- The `b₂` interval of `horizontal`. -/
def sr2IvB_hb (p : Path) (gamma : SrIval) : SrIval :=
  posMaxL [neg (sub p.P.i0 (mul gamma p.H.i0)), neg (sub p.P.i1 (mul gamma p.H.i1)),
    neg (sub p.P.i2 (mul gamma p.H.i2))]

/-- The per-end loss of `horizontal`. -/
def sr2IvB_loss (p : Path) (b gamma V : SrIval) : Option SrIval :=
  div (add (mul p.box.C (posMaxL (p.verts.map fun x =>
      add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul V x.Z))))))
    (mul (mul gamma p.box.h) V)) (p.rate V)

theorem sr2IvB_horizontal_eq (p : Path) (ends : List SrIval) (gamma : SrIval) (h : p.aux = none) :
    p.horizontal ends gamma = (ends.mapM (sr2IvB_loss p (sr2IvB_hb p gamma) gamma)).bind
      (fun ls => some (lower (mul (sub p.box.R
        (pt (ls.foldl (fun m I => max m I.hi) (ls.headD (pt 0)).hi))) p.box.L))) := by
  unfold Path.horizontal
  rw [h]
  rfl

theorem sr2IvB_hb_mem {p : Path} {gamma : SrIval} {H P : Fin 3 → ℝ} {γ : ℝ}
    (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (hγ : gamma.mem γ) :
    0 ≤ (sr2IvB_hb p gamma).loVal ∧ ∀ i, γ * H i - P i ≤ (sr2IvB_hb p gamma).loVal := by
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_⟩
  have e : ∀ a b : ℝ, -(a - γ * b) = γ * b - a := fun a b => by ring
  intro i; fin_cases i
  · have := mem_neg (mem_sub hP.1 (mem_mul hγ hH.1)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this
  · have := mem_neg (mem_sub hP.2.1 (mem_mul hγ hH.2.1)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this
  · have := mem_neg (mem_sub hP.2.2 (mem_mul hγ hH.2.2)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this

/-- The vertex functional `U − γT + b₂(A + wZ)` of (4). -/
noncomputable def sr2IvB_ell (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  sr2Dot P x - γ * sr2Dot H x + b2 * (sr2IvA P u0 x + w * sr2IvZ H P lam x)

theorem sr2IvB_ell_lin (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) :
    sr2IvB_ell H P u0 lam γ b2 w x =
      sr2Dot (fun i => P i - γ * H i + b2 * (1 + u0 * P i + w * (H i + lam * P i))) x := by
  simp only [sr2IvB_ell, sr2Dot, sr2IvA, sr2IvZ]; ring

theorem sr2IvB_ell_aff (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) :
    sr2IvB_ell H P u0 lam γ b2 w x = sr2IvB_ell H P u0 lam γ b2 0 x +
      w * (b2 * sr2IvZ H P lam x) := by
  simp only [sr2IvB_ell]; ring

/-- One end of `horizontal`. -/
theorem sr2IvB_loss_end {p : Path} {pts : List V3} {gamma V l : SrIval}
    (hverts : p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope))
    {H P : Fin 3 → ℝ} (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) {u0 lam γ hh w : ℝ}
    (hu0 : p.step.mem u0) (hlam : p.slope.mem lam) (hγ : gamma.mem γ) (hCpt : p.box.C.lo = p.box.C.hi)
    (hhh : p.box.h.mem hh) {xs : List (Fin 3 → ℝ)} (hxs : sr2IvPts pts xs)
    (hl : sr2IvB_loss p (sr2IvB_hb p gamma) gamma V = some l) (hw : V.mem w) :
    0 < u0 + lam * w ∧ ∃ S, 0 ≤ S ∧
      (∀ y ∈ xs, sr2IvB_ell H P u0 lam γ (sr2IvB_hb p gamma).loVal w y ≤ S) ∧
      p.box.C.loVal * S + γ * hh * w ≤ l.hiVal * (u0 + lam * w) := by
  set b := sr2IvB_hb p gamma
  have hb : b.mem b.loVal := sr2IvB_mem_loVal rfl
  set Sp := posMaxL (p.verts.map fun x => add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul V x.Z))))
  have hS : Sp.mem Sp.loVal := sr2IvB_mem_loVal rfl
  unfold sr2IvB_loss at hl
  obtain ⟨hu, hl'⟩ := mem_div (mem_add (mem_mul (sr2IvB_mem_loVal hCpt) hS)
    (mem_mul (mem_mul hγ hhh) hw)) (mem_add hu0 (mem_mul hw hlam)) hl
  have e : u0 + w * lam = u0 + lam * w := by ring
  rw [e] at hu hl'
  refine ⟨hu, Sp.loVal, sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    obtain ⟨hU, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    have hm := mem_add (mem_sub hU (mem_mul hγ hT)) (mem_mul hb (mem_add hA (mem_mul hw hZ)))
    refine sr2IvB_posMaxL_ge ?_ hm
    rw [hverts, List.map_map]
    exact List.mem_map.mpr ⟨X, hX, rfl⟩
  · have := sr2IvB_le_hiVal hl'
    rw [div_le_iff₀ hu] at this
    exact this

theorem sr2IvB_horizontal {p : Path} {pts : List V3} {lo hi gamma f : SrIval}
    (haux : p.aux = none) (h : p.horizontal [lo, hi] gamma = some f)
    (hverts : p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope))
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam γ C hh R L : ℝ)
    (hu0 : p.step.mem u0) (hlam : p.slope.mem lam) (hγ : gamma.mem γ)
    (hCpt : p.box.C.lo = p.box.C.hi) (hC0 : 0 ≤ C) (hC : C ≤ p.box.C.loVal)
    (hhh : p.box.h.mem hh) (hR : p.box.R.mem R) (hL : p.box.L.mem L) (hL0 : 0 ≤ L)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) (w1 w2 : ℝ) (hw1 : lo.mem w1) (hw2 : hi.mem w2)
    (v : ℝ) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) (x : Fin 3 → ℝ) (hx : sr2IvHull xs x) :
    0 ≤ (sr2IvB_hb p gamma).loVal ∧ (∀ i, γ * H i - P i ≤ (sr2IvB_hb p gamma).loVal) ∧
    0 < u0 + lam * v ∧
    f.loVal ≤ L * (R - (C * max 0 (sr2Dot P x - γ * sr2Dot H x + (sr2IvB_hb p gamma).loVal *
      (sr2IvA P u0 x + v * sr2IvZ H P lam x)) + γ * hh * v) / (u0 + lam * v)) := by
  obtain ⟨hb0, hbi⟩ := sr2IvB_hb_mem hH hP hγ
  set b2 := (sr2IvB_hb p gamma).loVal with hb2
  rw [sr2IvB_horizontal_eq _ _ _ haux] at h
  obtain ⟨ls, hls, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hls
  obtain ⟨l1, hl1, _, ⟨l2, hl2, _, rfl, rfl⟩, rfl⟩ := hls
  obtain ⟨hu1, S1, hS10, hS1, hE1⟩ :=
    sr2IvB_loss_end hverts hH hP hu0 hlam hγ hCpt hhh hxs hl1 hw1
  obtain ⟨hu2, S2, hS20, hS2, hE2⟩ :=
    sr2IvB_loss_end hverts hH hP hu0 hlam hγ hCpt hhh hxs hl2 hw2
  simp only [List.foldl_cons, List.foldl_nil, List.headD_cons] at hf
  set d := max (max l1.hi l1.hi) l2.hi with hd
  set D := (pt d).loVal with hD
  have hD1 : l1.hiVal ≤ D := by
    simp only [hD, loVal, hiVal, pt]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
      sr2IvB_T.le
  have hD2 : l2.hiVal ≤ D := by
    simp only [hD, loVal, hiVal, pt]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) sr2IvB_T.le
  have hfle : f.loVal ≤ (R - D) * L := by
    rw [← Option.some.inj hf]
    exact sr2IvB_lower_le (mem_mul (mem_sub hR (sr2IvB_mem_loVal rfl)) hL)
  have huv : 0 < u0 + lam * v := sr2IvB_affine_pos hu1 hu2 hv1 hv2
  -- the hull point at both ends
  have hx1 : sr2IvB_ell H P u0 lam γ b2 w1 x ≤ S1 := by
    rw [sr2IvB_ell_lin]; exact hx _ _ fun y hy => by rw [← sr2IvB_ell_lin]; exact hS1 y hy
  have hx2 : sr2IvB_ell H P u0 lam γ b2 w2 x ≤ S2 := by
    rw [sr2IvB_ell_lin]; exact hx _ _ fun y hy => by rw [← sr2IvB_ell_lin]; exact hS2 y hy
  have hE1' : p.box.C.loVal * S1 + γ * hh * w1 ≤ D * (u0 + lam * w1) :=
    hE1.trans (mul_le_mul_of_nonneg_right hD1 hu1.le)
  have hE2' : p.box.C.loVal * S2 + γ * hh * w2 ≤ D * (u0 + lam * w2) :=
    hE2.trans (mul_le_mul_of_nonneg_right hD2 hu2.le)
  have hCp0 : 0 ≤ p.box.C.loVal := hC0.trans hC
  -- the key bound `C·max(0, ℓ(v)) + γhv ≤ D·u(v)`
  have key : C * max 0 (sr2IvB_ell H P u0 lam γ b2 v x) + γ * hh * v ≤ D * (u0 + lam * v) := by
    set E0 := sr2IvB_ell H P u0 lam γ b2 0 x
    set E1 := b2 * sr2IvZ H P lam x
    have a1 := sr2IvB_ell_aff H P u0 lam γ b2 w1 x
    have a2 := sr2IvB_ell_aff H P u0 lam γ b2 w2 x
    have av := sr2IvB_ell_aff H P u0 lam γ b2 v x
    rcases eq_or_lt_of_le (hv1.trans hv2) with heq | hlt
    · have hv : v = w1 := le_antisymm (heq ▸ hv2) hv1
      subst hv
      have hm : max 0 (sr2IvB_ell H P u0 lam γ b2 v x) ≤ S1 := max_le hS10 hx1
      have := mul_le_mul hC hm (le_max_left _ _) hCp0
      linarith
    · set θ := (w2 - v) / (w2 - w1) with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hvθ : v = θ * w1 + (1 - θ) * w2 := by
        rw [hθ]; field_simp; ring
      have hEv : sr2IvB_ell H P u0 lam γ b2 v x =
          θ * sr2IvB_ell H P u0 lam γ b2 w1 x + (1 - θ) * sr2IvB_ell H P u0 lam γ b2 w2 x := by
        rw [av, a1, a2, hvθ]; ring
      have hm : max 0 (sr2IvB_ell H P u0 lam γ b2 v x) ≤ θ * S1 + (1 - θ) * S2 := by
        apply max_le (by positivity)
        rw [hEv]; nlinarith
      have h1 := mul_le_mul hC hm (le_max_left _ _) hCp0
      have h2 := mul_le_mul_of_nonneg_left hE1' hθ0
      have h3 := mul_le_mul_of_nonneg_left hE2' (by linarith : (0 : ℝ) ≤ 1 - θ)
      have e : D * (u0 + lam * v) =
          θ * (D * (u0 + lam * w1)) + (1 - θ) * (D * (u0 + lam * w2)) := by rw [hvθ]; ring
      have e2 : γ * hh * v = θ * (γ * hh * w1) + (1 - θ) * (γ * hh * w2) := by rw [hvθ]; ring
      nlinarith
  refine ⟨hb0, hbi, huv, ?_⟩
  have hq : (C * max 0 (sr2IvB_ell H P u0 lam γ b2 v x) + γ * hh * v) / (u0 + lam * v) ≤ D := by
    rw [div_le_iff₀ huv]; linarith
  simp only [sr2IvB_ell] at hq
  have := mul_le_mul_of_nonneg_left (by linarith : R - D ≤ R - (C * max 0 (sr2Dot P x -
    γ * sr2Dot H x + b2 * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) + γ * hh * v) /
    (u0 + lam * v)) hL0
  linarith

/-- The guide path (`Auxiliary`): `f = lower(limit²) ≤ Z²` for every `Z ∈ limit`. -/
theorem sr2IvB_horizontal_aux {g : Path} {limit : SrIval} (haux : g.aux = some limit)
    {ends : List SrIval} {gamma f : SrIval} (h : g.horizontal ends gamma = some f) (Z : ℝ)
    (hZ : limit.mem Z) : f.loVal ≤ Z ^ 2 := by
  unfold Path.horizontal at h
  rw [haux] at h
  simp only [Option.some.injEq] at h
  rw [← h]
  exact sr2IvB_lower_le (mem_sq hZ)

end Sr2IvBHor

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
# W21 interval soundness, part B: `angles` and `tangentLine` (ModSr2CapIvBAng)

* `sr2IvB_angles`: (5) data of `angles` in the shape of `sr2CS2_m/_I/_b` (box units `s 1 = 1`).
* `sr2IvB_tangentLine`: the hypotheses of `sr2Pl_plane`; `sr2IvB_tangentLine_plane`: (6) itself.
* `sr2IvB_tangentLine_c_pos`, `sr2IvB_corners_tl`, `sr2IvB_corners_c_pos`: `c > 0` from `corners`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBAng

/-- The common tail of `tangentLine` after the tangent point `h`. -/
def sr2IvB_tlTail (c U d alpha : SrIval) (plus : Bool) (h : SrIval) : Option (SrIval × SrIval) := do
  let a := lower (addI (mul (mulInt 3 alpha) (sq h)) 1)
  let b := upper (mul (mul (mulInt 2 alpha) (sq h)) h)
  let dU ← div d U
  let D := max (← div (add d b) a).hi dU.hi
  pure (lower (mul c a), if d.hi < 0 && !plus then dU else pt D)

/-- The tangent point of `tangentLine`. -/
def sr2IvB_tlPoint (c U d gap alpha : SrIval) (plus : Bool) : Option SrIval :=
  if 0 ≤ d.lo then do
      let q ← div (mulInt 3 (sub gap (mul c d))) (isub 1 c)
      let h1 := minLo (divN (add (mulInt 4 d) q) 7) [ofQ 75 100]
      pure (pt (max 0 h1.lo))
    else if plus then tlLoop alpha d U (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128]
    else pure (ofI 0)

theorem sr2IvB_tangentLine_eq (c U d gap alpha : SrIval) (plus : Bool) :
    tangentLine c U d gap alpha plus =
      (sr2IvB_tlPoint c U d gap alpha plus).bind (sr2IvB_tlTail c U d alpha plus) := by
  unfold tangentLine sr2IvB_tlPoint sr2IvB_tlTail
  split_ifs <;> simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def,
    Option.bind_some]




theorem sr2IvB_mem_loVal' {I : SrIval} (h : I.lo ≤ I.hi) : I.mem I.loVal := by
  simp only [mem, loVal, div_mul_cancel₀ _ sr2IvB_T.ne', le_refl, true_and]
  exact_mod_cast h

theorem sr2IvB_tlTail_raw {c U d alpha : SrIval} {plus : Bool} {hI C D : SrIval}
    (ht : sr2IvB_tlTail c U d alpha plus hI = some (C, D)) :
    ∃ dU X : SrIval, div d U = some dU ∧
      div (add d (upper (mul (mul (mulInt 2 alpha) (sq hI)) hI)))
        (lower (addI (mul (mulInt 3 alpha) (sq hI)) 1)) = some X ∧
      C = lower (mul c (lower (addI (mul (mulInt 3 alpha) (sq hI)) 1))) ∧
      D = (if (decide (d.hi < 0) && !plus) = true then dU else pt (max X.hi dU.hi)) := by
  unfold sr2IvB_tlTail at ht
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at ht
  obtain ⟨dU, hdU, X, hX, hC, hD⟩ := ht
  exact ⟨dU, X, hdU, hX, hC.symm, hD.symm⟩


/-- `C > 0` forces `c > 0` (the plane coefficient `C = lower(c·A)` with `A > 0`). -/
theorem sr2IvB_tangentLine_c_pos {c U d gap alpha : SrIval} {plus : Bool} {C D : SrIval}
    (h : tangentLine c U d gap alpha plus = some (C, D)) (hC : 0 < C.lo) (cr : ℝ)
    (hc : c.mem cr) : 0 < cr := by
  rw [sr2IvB_tangentLine_eq] at h
  obtain ⟨hI, -, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dU, X, -, hX, rfl, -⟩ := sr2IvB_tlTail_raw ht
  set aI := lower (addI (mul (mulInt 3 alpha) (sq hI)) 1)
  have hA : aI.mem aI.loVal := sr2IvB_lower_mem _
  have hA0 : 0 < aI.loVal := by
    by_cases hpos : 0 < aI.lo
    · exact div_pos (by exact_mod_cast hpos) sr2IvB_T
    · simp [SrIval.div, hpos] at hX
  have h1 := sr2IvB_lower_le (mem_mul hc hA)
  have h2 : 0 < (lower (mul c aI)).loVal := div_pos (by exact_mod_cast hC) sr2IvB_T
  by_contra hn; push Not at hn
  nlinarith


theorem sr2IvB_sqrt_le {I K : SrIval} (h : SrIval.sqrt I = some K) : I.lo ≤ I.hi := by
  unfold SrIval.sqrt at h
  split_ifs at h with hh
  exact hh.2

/-- The interval content of `angles` from the `set_angles` constants: `factor ≥ 1/I` and
`lowerB ≤ 2I₊/π` (`I₊ = I` without `sum_clip`). -/
theorem sr2IvB_angles_core {p : Path} {f c ratio : SrIval}
    (h : p.angles f = some (c, ratio)) (I Ip : ℝ) (hI0 : 0 < I) (hI1 : I ≤ 1) (hIp0 : 0 < Ip)
    (hIp1 : Ip ≤ 1) (hlbpt : p.lowerB.lo = p.lowerB.hi)
    (hlbI : p.lowerB.loVal ≤ 2 * Ip / Real.pi) (hfpt : p.factor.lo = p.factor.hi)
    (hfI : 1 / I ≤ p.factor.loVal) :
    0 < f.loVal ∧ f.loVal ≤ 1 ∧ c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * (2 * Ip / Real.pi * (1 + f.loVal / 6)) ∧ ratio.lo = ratio.hi ∧
    1 / (2 * Ip / Real.pi * (1 + f.loVal / 6) * I) ≤ ratio.loVal ∧ 1 ≤ ratio.loVal := by
  have hT := sr2IvB_T
  unfold Path.angles at h
  generalize (if 13 * srTick / 100 < p.box.X.lo then ofQ 210 1000 else ofQ 291 1000) = L at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [not_or, not_not] at hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rf, hrf, R, hR, rfl, rfl⟩ := h
  have hf : f.mem f.loVal := sr2IvB_mem_loVal' (sr2IvB_sqrt_le hrf)
  set fv := f.loVal with hfv
  have hfv0 : 0 < fv := pos_of_lo_pos hf hc.1
  have hfv1 : fv ≤ 1 := by
    have h1 : (f.lo : ℝ) ≤ srTick := by exact_mod_cast hc.2
    have e := sr2IvB_loVal_mul f
    rw [← hfv] at e
    by_contra hcon; push Not at hcon; nlinarith
  have hrf' := (mem_sqrt hf hrf).2
  have hlb : p.lowerB.mem p.lowerB.loVal := sr2IvB_mem_loVal hlbpt
  have hfa : (addI (divN f 6) 1).mem (fv / 6 + 1) := by
    have := sr2IvB_mem_addI 1 (sr2IvB_mem_divN (b := 6) (by norm_num) hf)
    push_cast at this; exact this
  set bI := lower (mul p.lowerB (addI (divN f 6) 1)) with hbI
  set bv := bI.loVal with hbv
  have hbvle : bv ≤ p.lowerB.loVal * (fv / 6 + 1) := sr2IvB_lower_le (mem_mul hlb hfa)
  obtain ⟨hbv0, hR'⟩ := mem_div (sr2IvB_mem_loVal hfpt) (sr2IvB_lower_mem _) hR
  have hratio : p.factor.loVal / bv ≤ (upper R).loVal := sr2IvB_upper_ge hR'
  set bR := 2 * Ip / Real.pi * (1 + fv / 6) with hbR
  have hbvR : bv ≤ bR := by
    have : p.lowerB.loVal * (fv / 6 + 1) ≤ 2 * Ip / Real.pi * (1 + fv / 6) := by
      rw [show fv / 6 + 1 = 1 + fv / 6 by ring]
      exact mul_le_mul_of_nonneg_right hlbI (by linarith)
    linarith
  have hbR0 : 0 < bR := by positivity
  have hcle : (minLo (mul rf bI) [L]).loVal ≤ Real.sqrt fv * bv := by
    have h1 := sr2IvB_minLo_le_a (mul rf bI) [L]
    have h2 := (mem_mul hrf' (sr2IvB_lower_mem (mul p.lowerB (addI (divN f 6) 1)))).1
    have h3 : ((minLo (mul rf bI) [L]).lo : ℝ) ≤ (mul rf bI).lo := by exact_mod_cast h1
    simp only [loVal]
    rw [div_le_iff₀ hT]; linarith
  have hUb : 1 / (bR * I) ≤ (upper R).loVal := by
    have h1 : 1 / (bR * I) ≤ 1 / (bv * I) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hbvR hI0.le)
    have h2 : 1 / (bv * I) ≤ p.factor.loVal / bv := by
      rw [show 1 / (bv * I) = (1 / I) / bv by field_simp]
      exact div_le_div_of_nonneg_right hfI hbv0.le
    linarith
  refine ⟨hfv0, hfv1, rfl, ?_, rfl, hUb, ?_⟩
  · exact hcle.trans (mul_le_mul_of_nonneg_left hbvR (Real.sqrt_nonneg _))
  · have hbI1 : bR * I ≤ 1 := by
      have hpi := Real.pi_gt_three
      have hI2 : Ip * I ≤ 1 := by nlinarith
      have : bR * I = 2 * (Ip * I) * (1 + fv / 6) / Real.pi := by rw [hbR]; ring
      rw [this, div_le_one Real.pi_pos]
      nlinarith
    have : 1 ≤ 1 / (bR * I) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith


/-- Positivity of `c` comes from `corners` (`sr2IvB_corners_c_pos`). -/
theorem sr2IvB_angles {p : Path} {f c ratio : SrIval}
    (hsa : setAngles p.box = some (p.factor, p.lowerB, p.alpha))
    (h : p.angles f = some (c, ratio)) (s : Fin 3 → ℝ) (hs0 : p.box.s0.mem (s 0))
    (hs2 : p.box.s2.mem (s 2)) (hs1 : s 1 = 1) :
    s 1 < 2 * (min (s 0) (s 2) - 724 / 1000 * s 1) ∧ 0 < f.loVal ∧ f.loVal ≤ 1 ∧
    c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * (2 * Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) -
      724 / 1000 * s 1) ^ 2)) / Real.pi * (1 + f.loVal / 6)) ∧
    ratio.lo = ratio.hi ∧
    1 / (2 * Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2)) /
      Real.pi * (1 + f.loVal / 6) *
      Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2))) ≤ ratio.loVal ∧
    1 ≤ ratio.loVal ∧
    p.alpha.lo = p.alpha.hi ∧ 0 ≤ p.alpha.loVal ∧
    p.alpha.loVal ≤ Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2)) ^ 2 / 6 := by
  have hT := sr2IvB_T
  set m := min (s 0) (s 2) - 724 / 1000 * s 1 with hmd
  have hm : min (s 0) (s 2) - 724 / 1000 ≤ m := by rw [hmd, hs1]; linarith
  obtain ⟨hm2, hI0, hI1, hapt, ha0, haI, hlbpt, hlbI, hfpt, hfI⟩ :=
    sr2IvB_setAngles hsa (s 0) (s 2) hs0 hs2 m hm
  have hIe : Real.sqrt (1 - s 1 ^ 2 / (4 * m ^ 2)) = Real.sqrt (1 - 1 / (4 * m ^ 2)) := by
    rw [hs1]; norm_num
  rw [hIe]
  set I := Real.sqrt (1 - 1 / (4 * m ^ 2)) with hId
  obtain ⟨hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1⟩ :=
    sr2IvB_angles_core h I I hI0 hI1 hI0 hI1 hlbpt hlbI hfpt hfI
  exact ⟨by rw [hs1]; linarith, hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1, hapt, ha0, haI⟩

/-- A passing `corners` call runs `tangentLine` with a positive `C`. -/
theorem sr2IvB_corners_tl {box : Box} {c U d alpha : SrIval} {plus : Bool} {W : V3}
    (h : corners box c U d plus alpha = some W) :
    ∃ C D, tangentLine c U (mulInt (if plus then 1 else -1) d)
      (sub box.e (mulInt (if plus then 1 else -1) box.X)) alpha plus = some (C, D) ∧ 0 < C.lo := by
  unfold corners at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨C, D⟩, hCD, h⟩ := h
  refine ⟨C, D, hCD, ?_⟩
  by_contra hC
  simp only [hC, decide_false, Bool.and_false, Bool.false_and, Bool.not_false,
    ↓reduceIte] at h
  simp at h

/-- **`c > 0`** at a leaf: a passing `corners` call forces every real `c ∈ c` to be positive. -/
theorem sr2IvB_corners_c_pos {box : Box} {c U d alpha : SrIval} {plus : Bool} {W : V3}
    (h : corners box c U d plus alpha = some W) (cr : ℝ) (hc : c.mem cr) : 0 < cr := by
  obtain ⟨C, D, hCD, hC⟩ := sr2IvB_corners_tl h
  exact sr2IvB_tangentLine_c_pos hCD hC cr hc

end Sr2IvBAng

end Modular
end APSPResearch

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
# W21 interval soundness, part A: `corners` (ModSr2CapIvACorner)

* `sr2IvA_cornerF`, `sr2IvA_cornerAxis`, `sr2IvA_cornerEdge`: the three vertex tests.
* `Sr2IvACornerOK s t W e X C D a b`: the conclusion of `sr2Corner_basic` ((7) for every point
  above both planes `Y ≥ 0`, `Y ≥ C(H − Dq)`).
* `sr2IvA_corners_plus`: `corners … true … = some W` gives `W < 1`, the two cut tests at `.724`,
  and `Sr2IvACornerOK … Xb C D 0 2` for all reals enclosed by the box, by `W` and by the
  `(C, D)` of `tangentLine`.
* `sr2IvA_corners_minus_basic`: the same in the minus case (`a = 2`, `b = 0`, `X' = −Xb`) when
  the code takes the basic route (`B₀ > 0`, or `X' ≥ 0` up to rounding). The edges route is
  in ModSr2CapIvAEdges.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvACorner

/-- `cornerF`: domain and enclosure of the unclipped `F_i(x)`. -/
theorem sr2IvA_cornerF {box : Box} {i : ℕ} {xI R : SrIval} (h : cornerF box i xI = some R)
    {s e t x : ℝ} (hs : (box.s.get i).mem s) (he : box.e.mem e) (ht : (box.t.get i).mem t)
    (hx : xI.mem x) :
    0 ≤ x ∧ x < s ∧ 0 < e * t ∧ R.mem (x * (2 * s - x) / (e * t)) := by
  simp only [cornerF, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h⟩ := h
  have hm := mem_mul hx (mem_sub (mem_mulInt (n := 2) hs) hx)
  push_cast at hm
  obtain ⟨hpos, hR⟩ := mem_div hm (mem_mul he ht) h
  exact ⟨sr2IvA_nonneg hx h0, by linarith [sr2IvA_pos (mem_sub hs hx) h1], hpos, hR⟩


/-- `cornerAxis`: `(1 − W) F(e + z) ≥ 1` for every `W` below the returned coefficient. -/
theorem sr2IvA_cornerAxis {box : Box} {i : ℕ} {zI R : SrIval} (h : cornerAxis box i zI = some R)
    {s e t z W : ℝ} (hs : (box.s.get i).mem s) (he : box.e.mem e) (ht : (box.t.get i).mem t)
    (hz : zI.mem z) (hte : t = 2 * s - e) (he0 : 0 < e) (hW : W * srTick ≤ R.lo) :
    1 ≤ (1 - W) * srF s e t (e + z) := by
  simp only [cornerAxis, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨h0, h1⟩, q, hq, R', hR', rfl⟩ := h
  have hz0 : 0 ≤ z := sr2IvA_nonneg hz h0
  have hsz : 0 < s - e - z := sr2IvA_pos (mem_sub (mem_sub hs he) hz) h1
  obtain ⟨het, hqm⟩ := mem_div (mem_mul hz (mem_sub (mem_sub ht he) hz)) (mem_mul he ht) hq
  have hq1 := sr2IvA_mem_addI 1 hqm
  push_cast at hq1
  obtain ⟨hq1p, hR'm⟩ := mem_div hqm hq1 hR'
  have hte0 : 0 < t := by
    by_contra hc; push Not at hc; nlinarith
  have hv : 0 ≤ z * (t - e - z) / (e * t) :=
    div_nonneg (mul_nonneg hz0 (by rw [hte]; linarith)) het.le
  refine sr2Corner_axis s e t z W he0 hte hte0 hz0 hv ?_
  have := sr2IvA_le_hi hR'm (by simpa [lower] using hW)
  rwa [add_comm 1]

/-- `cornerEdge`: the mixed test at `x_i = x`, `x_j = e − x`. -/
theorem sr2IvA_cornerEdge {box : Box} {i j : ℕ} {WiI xI R : SrIval}
    (h : cornerEdge box i j WiI xI = some R) {si sj e ti tj Wi x Wj : ℝ}
    (he : box.e.mem e) (hti : (box.t.get i).mem ti) (htj : (box.t.get j).mem tj)
    (hWi : WiI.mem Wi) (hx : xI.mem x) (htei : ti = 2 * si - e) (htej : tj = 2 * sj - e)
    (he0 : 0 < e) (hWi1 : Wi ≤ 1) (hWj : Wj * srTick ≤ R.lo) (hWj1 : Wj ≤ 1) :
    1 ≤ (1 - Wi) * srF si e ti x + (1 - Wj) * srF sj e tj (e - x) := by
  simp only [cornerEdge, inv, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨h0, h1⟩, a, ha, b, hb, c, hc, q, hq, R', hR', rfl⟩ := h
  have hx0 : 0 < x := sr2IvA_pos hx h0
  have hxe : 0 < e - x := sr2IvA_pos (mem_sub he hx) h1
  have h1m := sr2IvA_mem_ofI 1
  obtain ⟨hti0, ham⟩ := mem_div h1m hti ha
  obtain ⟨htj0, hbm⟩ := mem_div h1m htj hb
  obtain ⟨-, hcm⟩ := mem_div h1m (mem_sub he hx) hc
  obtain ⟨-, hqm⟩ := mem_div hx htj hq
  have hnum := mem_sub (mem_mul hx (mem_add ham hbm)) (mem_mul (mem_mul hWi hx) (mem_add hcm ham))
  have hden := sr2IvA_mem_addI 1 hqm
  obtain ⟨-, hR'm⟩ := mem_div hnum hden hR'
  have hle := sr2IvA_le_hi hR'm (by simpa [lower] using hWj)
  push_cast at hle
  refine sr2Corner_mixed si sj e ti tj x Wi Wj he0 htei htej hti0 htj0 hx0 (by linarith) hWi1
    hWj1 ?_
  rwa [add_comm 1]

/-- The conclusion of `sr2Corner_basic`: (7) at every point above the two planes. -/
def Sr2IvACornerOK (s t W : Fin 3 → ℝ) (e X C D : ℝ) (a b : Fin 3) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → e ≤ x 0 + x 1 + x 2 →
    C * (x a - x b - X - D * (1 - x 1)) ≤ x 0 + x 1 + x 2 - e → 1 ≤ sr2Phi s t W e x


theorem sr2IvA_minLo_W {a : SrIval} {l : List SrIval} {W : ℝ} (h : (minLo a l).mem W)
    {J : SrIval} (hJ : J ∈ l) : W * srTick ≤ J.lo :=
  h.2.trans (by exact_mod_cast sr2IvA_minLo_le_mem a l hJ)

theorem sr2IvA_minLo_W_a {a : SrIval} {l : List SrIval} {W : ℝ} (h : (minLo a l).mem W) :
    W * srTick ≤ a.lo :=
  h.2.trans (by exact_mod_cast sr2IvA_minLo_le_a a l)

theorem sr2IvA_W_nonpos {l : List SrIval} {W : ℝ} (h : (minLo (ofI 0) l).mem W) : W ≤ 0 := by
  have := sr2IvA_minLo_W_a h
  simp [ofI] at this
  nlinarith [sr2IvA_T]

theorem sr2IvA_cut_mem : cutI.mem (724 / 1000 : ℝ) := by
  have := sr2IvA_mem_ofQ (a := 724) (b := 1000) (by decide)
  have e : ((724 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = 724 / 1000 := by norm_num
  rw [e] at this; exact this

/-- The cut test `1 ≤ (1 − W_i) F_i(.724)`. -/
theorem sr2IvA_cut {box : Box} {i : ℕ} {WI Fc : SrIval} (hF : cornerF box i cutI = some Fc)
    (hck : srTick ≤ (mul (isub 1 WI) Fc).lo) {s e t W : ℝ} (hs : (box.s.get i).mem s)
    (he : box.e.mem e) (ht : (box.t.get i).mem t) (hW : WI.mem W) (hW1 : W < 1) :
    1 ≤ (1 - W) * srF s e t (724 / 1000) := by
  obtain ⟨-, -, hpos, hR⟩ := sr2IvA_cornerF hF hs he ht sr2IvA_cut_mem
  have hm := mem_mul (sr2IvA_mem_isub 1 hW) hR
  have h1 := sr2IvA_one_le hm hck
  push_cast at h1
  have h2 := sr2F_ge_poly s e t (724 / 1000) hpos
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - W)]


/-! ### `tangentLine` -/

theorem sr2IvA_tlStep {alpha d U hI R : SrIval} {den : ℤ} (hden : 0 < den)
    (h : tlStep alpha d U hI den = some R) {x : ℝ} (hx : hI.mem x) (hx0 : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ R.mem y := by
  simp only [tlStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨q, -, rfl⟩ := h
  split_ifs
  · have h1 := sr2IvA_mem_divN hden (sr2IvA_mem_ofI 1)
    refine ⟨x + ((1 : ℤ) : ℝ) / den, ?_, mem_add hx h1⟩
    have : (0 : ℝ) < den := by exact_mod_cast hden
    positivity
  · exact ⟨x, hx0, hx⟩

theorem sr2IvA_tlLoop {alpha d U : SrIval} :
    ∀ (l : List ℤ) {hI R : SrIval}, (∀ den ∈ l, 0 < den) → tlLoop alpha d U hI l = some R →
      ∀ {x : ℝ}, hI.mem x → 0 ≤ x → ∃ y, 0 ≤ y ∧ R.mem y
  | [], hI, R, _, h, x, hx, hx0 => by
    simp only [tlLoop, Option.some.injEq] at h; subst h; exact ⟨x, hx0, hx⟩
  | den :: l, hI, R, hl, h, x, hx, hx0 => by
    simp only [tlLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨h', hs, hrest⟩ := h
    obtain ⟨y, hy0, hy⟩ := sr2IvA_tlStep (hl den (by simp)) hs hx hx0
    exact sr2IvA_tlLoop l (fun d hd => hl d (by simp [hd])) hrest hy hy0

/-- The computation trace of `tangentLine`. -/
theorem sr2IvA_tl_trace {cI UI dI gap alphaI CI DI : SrIval} {plus : Bool}
    (h : tangentLine cI UI dI gap alphaI plus = some (CI, DI)) :
    ∃ hI : SrIval, (∃ x, 0 ≤ x ∧ hI.mem x) ∧ (¬ 0 ≤ dI.lo → plus = false → hI = ofI 0) ∧
      ∃ dU q : SrIval, div dI UI = some dU ∧
        div (add dI (upper (mul (mul (mulInt 2 alphaI) (sq hI)) hI)))
          (lower (addI (mul (mulInt 3 alphaI) (sq hI)) 1)) = some q ∧
        CI = lower (mul cI (lower (addI (mul (mulInt 3 alphaI) (sq hI)) 1))) ∧
        DI = (if (decide (dI.hi < 0) && !plus) = true then dU else pt (max q.hi dU.hi)) := by
  have h0 : ∃ x, 0 ≤ x ∧ (ofI 0).mem x := ⟨0, le_rfl, by simpa using sr2IvA_mem_ofI 0⟩
  have hpt : ∀ m : ℤ, (∃ x, 0 ≤ x ∧ (pt (max 0 m)).mem x) := fun m =>
    ⟨_, div_nonneg (by exact_mod_cast le_max_left 0 m) sr2IvA_T.le, sr2IvA_mem_pt _⟩
  have hloop : ∀ R, tlLoop alphaI dI UI (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128] = some R →
      ∃ x, 0 ≤ x ∧ R.mem x := fun R hR => by
    obtain ⟨x, hx0, hx⟩ := h0
    exact sr2IvA_tlLoop _ (by decide) hR hx hx0
  unfold tangentLine at h
  split_ifs at h with h1 h2 h3 h3
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨a, -, _, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, hpt _, fun h => absurd ‹0 ≤ dI.lo› h, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨hI, hl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨hI, hloop _ hl, fun _ h => by simp_all, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨_, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, h0, fun _ _ => rfl, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨a, -, _, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, hpt _, fun h => absurd ‹0 ≤ dI.lo› h, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨hI, hl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨hI, hloop _ hl, fun _ h => by simp_all, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨_, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, h0, fun _ _ => rfl, dU, q, hdU, hq, rfl, by simp [h1]⟩

/-- The plane property `Y ≥ 0, Y ≥ c(F(u) − d) ⇒ Y ≥ C(u − D)` of (6). -/
def Sr2IvAPlane (c U α d C D : ℝ) : Prop :=
  ∀ Y u : ℝ, 0 ≤ Y → c * (sr2PlF U α u - d) ≤ Y → C * (u - D) ≤ Y

theorem sr2IvA_tangentLine {cI UI dI gap alphaI CI DI : SrIval} {plus : Bool}
    (h : tangentLine cI UI dI gap alphaI plus = some (CI, DI)) {c U α d : ℝ}
    (hc : cI.mem c) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α)
    (hα0 : 0 ≤ α) (hd : dI.mem d) (hC0 : 0 < CI.lo) :
    CI.lo = CI.hi ∧ ∃ D, DI.mem D ∧ Sr2IvAPlane c U α d ((CI.lo : ℝ) / srTick) D ∧
      (dI.hi < 0 → plus = false → D = d / U) ∧ (0 ≤ dI.hi → 0 ≤ D) := by
  obtain ⟨hI, ⟨x, hx0, hx⟩, hz, dU, q, hdU, hq, rfl, rfl⟩ := sr2IvA_tl_trace h
  have hT := sr2IvA_T
  refine ⟨rfl, ?_⟩
  set X := addI (mul (mulInt 3 alphaI) (sq hI)) 1 with hXd
  set Y := mul (mul (mulInt 2 alphaI) (sq hI)) hI with hYd
  have hX : X.mem (3 * α * x ^ 2 + 1) := by
    have := sr2IvA_mem_addI 1 (mem_mul (mem_mulInt (n := 3) hα) (mem_sq hx))
    push_cast at this; exact this
  have hY : Y.mem (2 * α * x ^ 2 * x) := by
    have := mem_mul (mem_mul (mem_mulInt (n := 2) hα) (mem_sq hx)) hx
    push_cast at this; exact this
  set A := (X.lo : ℝ) / srTick with hA
  set B := (Y.hi : ℝ) / srTick with hB
  have hAm : (lower X).mem A := mem_lower
  have hBm : (upper Y).mem B := mem_upper
  have hAle : A ≤ 1 + 3 * α * x ^ 2 := by
    rw [hA, div_le_iff₀ hT]; linarith [hX.1]
  have hBge : 2 * α * x ^ 3 ≤ B := by
    rw [hB, le_div_iff₀ hT]; have := hY.2; nlinarith
  have hCm := mem_mul hc hAm
  set C := ((lower (mul cI (lower X))).lo : ℝ) / srTick with hC
  have hCle : C ≤ c * A := by
    rw [hC, div_le_iff₀ hT]; exact hCm.1
  have hCpos : 0 < C := div_pos (by exact_mod_cast hC0) hT
  have hApos : 0 < A := by
    by_contra hn; push Not at hn; nlinarith
  have hdUm := (mem_div hd hU hdU).2
  have hU0 : 0 < U := by linarith
  by_cases hcond : (decide (dI.hi < 0) && !plus) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hcond
    obtain ⟨hneg, hpl⟩ := hcond
    have hdneg : d < 0 := neg_of_hi_neg hd hneg
    have hlo : ¬ 0 ≤ dI.lo := by
      intro h0; have := sr2IvA_nonneg hd h0; linarith
    have hx00 : x = 0 := by
      rw [hz hlo hpl] at hx
      have h1 : x * srTick = 0 := by
        have a1 := hx.1; have a2 := hx.2; simp [ofI] at a1 a2; linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hT.ne'
    subst hx00
    refine ⟨d / U, by simpa [hpl, hneg] using hdUm, ?_, fun _ _ => rfl,
      fun h => absurd h (not_le.mpr hneg)⟩
    intro Yv u hY0 hYF
    refine sr2Pl_plane Yv u c d U α 0 A 0 C (d / U) hY0 hYF hc0 hU0 hα0 le_rfl hApos
      (by simpa using hAle) (by simp) ?_ le_rfl hCpos hCle
    have hA1 : A ≤ 1 := by simpa using hAle
    rw [add_zero, div_le_div_iff₀ hApos hU0]
    nlinarith [mul_le_mul_of_nonpos_left hA1 hdneg.le, mul_le_mul_of_nonpos_left hU1 hdneg.le]
  · have hqm := (mem_div (mem_add hd hBm) hAm hq).2
    refine ⟨((max q.hi dU.hi : ℤ) : ℝ) / srTick, by rw [if_neg hcond]; exact sr2IvA_mem_pt _, ?_, ?_, ?_⟩
    · intro Yv u hY0 hYF
      refine sr2Pl_plane Yv u c d U α x A B C _ hY0 hYF hc0 hU0 hα0 hx0 hApos hAle hBge ?_ ?_
        hCpos hCle
      · rw [le_div_iff₀ hT]
        exact hqm.2.trans (by exact_mod_cast le_max_left _ _)
      · rw [le_div_iff₀ hT]
        exact hdUm.2.trans (by exact_mod_cast le_max_right _ _)
    · intro hneg hpl; simp [hneg, hpl] at hcond
    · intro hdh
      have hdd : dI.mem ((dI.hi : ℝ) / srTick) := by
        refine ⟨?_, by rw [div_mul_cancel₀ _ hT.ne']⟩
        rw [div_mul_cancel₀ _ hT.ne']; exact_mod_cast (le_trans (by exact_mod_cast hd.1)
          (hd.2) : (dI.lo : ℝ) ≤ dI.hi)
      have h1 := (mem_div hdd hU hdU).2.2
      have h2 : 0 ≤ (dI.hi : ℝ) / srTick / U * srTick := by
        have : (0 : ℝ) ≤ dI.hi := by exact_mod_cast hdh
        positivity
      apply div_nonneg _ hT.le
      have : (dU.hi : ℝ) ≤ ((max q.hi dU.hi : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith

/-! ### Glue: from the vertex tests to (7) at every contact -/

theorem sr2IvA_mem_lo {I : SrIval} (h : I.lo = I.hi) : I.mem ((I.lo : ℝ) / srTick) := by
  obtain ⟨lo, hi⟩ := I
  simp only at h; subst h; exact sr2IvA_mem_pt lo

theorem sr2IvA_cornerAxis_pt {box : Box} {i : ℕ} {zI R : SrIval}
    (h : cornerAxis box i zI = some R) : R.lo = R.hi := by
  simp only [cornerAxis, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq] at h
  obtain ⟨-, q, -, R', -, rfl⟩ := h
  rfl

/-- The contact form of (7) behind `Sr2CornerReal` (no clipping): every `x ≥ 0` with `x₁ < 1`,
`Y = Σx − e ≥ 0` and the angular bound of the sign satisfies (7). -/
def Sr2IvACore (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
      (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e →
    1 ≤ sr2Phi s t W e x

/-- The basic two planes give the core, through the plane property of (6). -/
theorem sr2IvA_core_of_basic {s t W : Fin 3 → ℝ} {e X C D c U α dd : ℝ} {a b : Fin 3}
    (hOK : Sr2IvACornerOK s t W e X C D a b) (hpl : Sr2IvAPlane c U α dd C D) (hC0 : 0 < C)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : x 1 < 1) (hY : e ≤ x 0 + x 1 + x 2)
    (hang : c * (sr2PlF U α ((x a - x b - X) / (1 - x 1)) - dd) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  refine hOK x hx0 hY ?_
  have hq : 0 < 1 - x 1 := by linarith
  have hP := hpl _ _ (by linarith) hang
  set u := (x a - x b - X) / (1 - x 1) with hu
  have e1 : x a - x b - X - D * (1 - x 1) = (1 - x 1) * (u - D) := by
    rw [hu]; field_simp
  rw [e1]
  rcases le_total 0 (u - D) with h | h
  · have : C * ((1 - x 1) * (u - D)) ≤ C * (u - D) := by
      have := hx0 1
      nlinarith [mul_nonneg hC0.le h]
    linarith
  · nlinarith [mul_nonneg hC0.le hq.le]

theorem sr2IvA_W_one {WI : SrIval} {W : ℝ} (h : WI.mem W) (hh : WI.hi < srTick) : W < 1 :=
  sr2IvA_lt_one h hh


/-- The common tail of `corners`: the final `W < 1` checks and the cut tests. -/
theorem sr2IvA_tail {box : Box} {W0 W1 W2 : SrIval} {WI : V3}
    (h : (if (srTick ≤ W0.hi ∨ srTick ≤ W1.hi) ∨ srTick ≤ W2.hi then none
      else (cornerF box 0 cutI).bind fun Fc0 => (cornerF box 2 cutI).bind fun Fc2 =>
        if (mul (isub 1 W0) Fc0).lo < srTick ∨ (mul (isub 1 W2) Fc2).lo < srTick then none
        else some (⟨W0, W1, W2⟩ : V3)) = some WI) :
    WI = ⟨W0, W1, W2⟩ ∧ W0.hi < srTick ∧ W1.hi < srTick ∧ W2.hi < srTick ∧
      ∃ Fc0 Fc2, cornerF box 0 cutI = some Fc0 ∧ cornerF box 2 cutI = some Fc2 ∧
        srTick ≤ (mul (isub 1 W0) Fc0).lo ∧ srTick ≤ (mul (isub 1 W2) Fc2).lo := by
  rw [Option.ite_none_left_eq_some] at h
  obtain ⟨hw, h⟩ := h
  obtain ⟨Fc0, hF0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Fc2, hF2, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.ite_none_left_eq_some] at h
  obtain ⟨hc, h⟩ := h
  simp only [not_or, not_le, not_lt] at hw hc
  exact ⟨(Option.some.inj h).symm, hw.1.1, hw.1.2, hw.2, Fc0, Fc2, hF0, hF2, hc.1, hc.2⟩

/-- **`corners`, plus case** (`a = 0`, `b = 2`): coefficients `W` enclosed by the result with
`W < 1`, the two cut tests and the core of (7). -/
theorem sr2IvA_corners_plus {box : Box} {cI UI dI alphaI : SrIval} {WI : V3}
    (h : corners box cI UI dI true alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i)
    (hc : cI.mem c) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α)
    (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000) ∧
      1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000) ∧
      Sr2IvACore s t W e Xb c U α d0 true := by
  have hT := sr2IvA_T
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, ite_true,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨CI, DI⟩, htl, hck, za, hza, Wa, hWa, W2e, hW2e, h⟩ := h
  simp only at hck h hza hW2e
  obtain ⟨⟨⟨⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩, ck6⟩, ck7⟩ := hck
  have hX1 : (mulInt 1 box.X).mem Xb := by simpa using mem_mulInt (n := 1) hX
  have hd1 : (mulInt 1 dI).mem d0 := by simpa using mem_mulInt (n := 1) hd
  obtain ⟨hCpt, D, hDm, hpl, -, -⟩ := sr2IvA_tangentLine htl hc hc0 hU hU1 hα hα0 hd1 ck2
  set C := (CI.lo : ℝ) / srTick with hCdef
  have hCm : CI.mem C := sr2IvA_mem_lo hCpt
  have he0 : 0 < e := sr2IvA_pos he ck1
  have hC0 : 0 < C := sr2IvA_pos hCm ck2
  have hC1 : C < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hCm) ck3; push_cast at this; linarith
  have hD1 : D < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hDm) ck4; push_cast at this; linarith
  have hD0 : -1 < D := by
    have := sr2IvA_pos (sr2IvA_mem_addI 1 hDm) ck5; push_cast at this; linarith
  have hTm : (add (mulInt 1 box.X) DI).mem (Xb + D) := mem_add hX1 hDm
  have hT1 : Xb + D < e := by have := sr2IvA_pos (mem_sub he hTm) ck6; linarith
  have hT0 : -e < Xb + D := by have := sr2IvA_pos (mem_add he hTm) ck7; linarith
  have hzam := (mem_div (mem_mul hCm (mem_sub he hTm)) (sr2IvA_mem_isub 1 hCm) hza).2
  push_cast at hzam
  have hWapt := sr2IvA_cornerAxis_pt hWa
  set W0 := (Wa.lo : ℝ) / srTick with hW0d
  have hW0m : Wa.mem W0 := sr2IvA_mem_lo hWapt
  have haxA := sr2IvA_cornerAxis (W := W0) hWa hs.1 he ht.1 hzam (hte 0) he0
    (by rw [hW0d, div_mul_cancel₀ _ hT.ne'])
  have hxm : (divN (add box.e (mulInt 1 (add (mulInt 1 box.X) DI))) 2).mem ((e + (Xb + D)) / 2) := by
    have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add he (mem_mulInt (n := 1) hTm))
    push_cast at this; simpa using this
  have hsplit2 : ∀ {W2 : ℝ}, W2 * srTick ≤ W2e.lo → W2 ≤ 1 → W0 ≤ 1 →
      1 ≤ (1 - W0) * srF (s 0) e (t 0) ((e + (Xb + D)) / 2) +
        (1 - W2) * srF (s 2) e (t 2) ((e - (Xb + D)) / 2) := by
    intro W2 h1 h2 h3
    have := sr2IvA_cornerEdge hW2e he ht.1 ht.2.2 hW0m hxm (hte 0) (hte 2) he0 h3 h1 h2
    have e1 : e - (e + (Xb + D)) / 2 = (e - (Xb + D)) / 2 := by ring
    rwa [e1] at this
  by_cases hBT : 0 < (sub (add (mulInt 1 box.X) DI) (mul DI box.e)).lo
  · rw [if_pos hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, hw0, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    set W1 := ((minLo (ofI 0) [W1e]).lo : ℝ) / srTick with hW1d
    set W2 := ((minLo (ofI 0) [W2e]).lo : ℝ) / srTick with hW2d
    have hW1m : (minLo (ofI 0) [W1e]).mem W1 := sr2IvA_mem_lo rfl
    have hW2m : (minLo (ofI 0) [W2e]).mem W2 := sr2IvA_mem_lo rfl
    have l0 := sr2IvA_W_one hW0m hw0
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    refine ⟨![W0, W1, W2], ⟨hW0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> assumption,
      sr2IvA_cut hF0 hc0' hs.1 he ht.1 hW0m l0, sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hBm := mem_sub hTm (mem_mul hDm he)
    have hB0 : 0 < Xb + D - D * e := sr2IvA_pos hBm hBT
    have hpm := (mem_div hBm (sr2IvA_mem_isub 1 hDm) hp).2
    push_cast at hpm
    have hOK : Sr2IvACornerOK s t ![W0, W1, W2] e Xb C D 0 2 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![W0, W1, W2] e Xb C D (a := 0) (b := 2) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 haxA (sr2IvA_W_nonpos hW2m) (fun _ => sr2IvA_W_nonpos hW1m)
        (fun h => absurd h (not_le.mpr hB0)) (hsplit2 (sr2IvA_minLo_W hW2m (by simp))
          l2.le l0.le) (fun _ => ?_) (fun h => absurd h (not_le.mpr hB0)) x hx0 hY hpl'
      have := sr2IvA_cornerEdge (si := s 0) (sj := s 1) hW1e he ht.1 ht.2.1 hW0m hpm (hte 0)
        (hte 1) he0 l0.le (sr2IvA_minLo_W hW1m (by simp)) l1.le
      simpa using this
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa using hang)
  · rw [if_neg hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hp0 : p.lo ≤ 0
    · rw [if_pos hp0] at h; simp at h
    rw [if_neg hp0] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1I, hW1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, hw0, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    have hW1pt := sr2IvA_cornerAxis_pt hW1
    set W1 := (W1I.lo : ℝ) / srTick with hW1d
    set W2 := ((minLo (minLo (ofI 0) [W2e]) [W1e]).lo : ℝ) / srTick with hW2d
    have hW1m : W1I.mem W1 := sr2IvA_mem_lo hW1pt
    have hW2m : (minLo (minLo (ofI 0) [W2e]) [W1e]).mem W2 := sr2IvA_mem_lo rfl
    have l0 := sr2IvA_W_one hW0m hw0
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    refine ⟨![W0, W1, W2], ⟨hW0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> assumption,
      sr2IvA_cut hF0 hc0' hs.1 he ht.1 hW0m l0, sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hW2a := sr2IvA_minLo_W_a hW2m
    have hW2b : W2 * srTick ≤ W2e.lo :=
      hW2a.trans (by exact_mod_cast sr2IvA_minLo_le_mem (ofI 0) [W2e] (by simp))
    have hW2c : W2 ≤ 0 := by
      have h' : (minLo (ofI 0) [W2e]).lo ≤ (ofI 0).lo := sr2IvA_minLo_le_a _ _
      have h'' : ((minLo (ofI 0) [W2e]).lo : ℝ) ≤ 0 := by
        have : ((minLo (ofI 0) [W2e]).lo : ℝ) ≤ ((ofI 0).lo : ℝ) := by exact_mod_cast h'
        simpa [ofI] using this
      nlinarith
    have hBm := mem_sub (mem_mul hDm he) hTm
    have hpm := (mem_div hBm (sr2IvA_mem_addI 1 hDm) hp).2
    push_cast at hpm
    have hp0' : 0 < (D * e - (Xb + D)) / (D + 1) := sr2IvA_pos hpm (by omega)
    have hB0 : Xb + D - D * e < 0 := by
      have := (div_pos_iff_of_pos_right (by linarith : (0:ℝ) < D + 1)).mp hp0'; linarith
    have hzm := (mem_div (mem_mul hCm hBm) (sr2IvA_mem_isub 1 (mem_mul hCm hDm)) hz).2
    push_cast at hzm
    have hax1n := sr2IvA_cornerAxis (W := W1) hW1 hs.2.1 he ht.2.1 hzm (hte 1) he0
      (by rw [hW1d, div_mul_cancel₀ _ hT.ne'])
    have hmixB := sr2IvA_cornerEdge (si := s 1) (sj := s 2) hW1e he ht.2.1 ht.2.2 hW1m
      (mem_sub he hpm) (hte 1) (hte 2) he0 l1.le (sr2IvA_minLo_W hW2m (by simp)) l2.le
    have hOK : Sr2IvACornerOK s t ![W0, W1, W2] e Xb C D 0 2 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![W0, W1, W2] e Xb C D (a := 0) (b := 2) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 haxA hW2c (fun h => absurd h (not_lt.mpr hB0.le))
        (fun _ => hax1n) (hsplit2 hW2b l2.le l0.le) (fun h => absurd h (not_lt.mpr hB0.le))
        (fun _ => ?_) x hx0 hY hpl'
      have e1 : e - (e - (D * e - (Xb + D)) / (D + 1)) = (D * e - (Xb + D)) / (D + 1) := by
        ring
      rw [e1] at hmixB
      rw [add_comm 1 D]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa using hang)

end Sr2IvACorner

end Modular
end APSPResearch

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
# W21: the three-face argument for the short side (ModSr2Edges)

Orientation: the minus case `a = 2, b' = 0` with `X' = s₂ − s₀ < 0`, `H₀ = −X'`, and
`B₀ = X' + D(1 − e) < 0`. Coordinates `(y, v, x) = (x₀, x₁, x₂)`, `q = 1 − v`,
`u = (x − y + H₀)/q`, `Y = x + y + v − e`.

A *contact* (`Sr2EdFeas`) satisfies `Y ≥ 0`, `Y ≥ c(F(u) − d)` (the angular bound (5), `F` =
`sr2PlF`) and `Y ≥ C(u − D)` (the plane (6)). `sr2Ed_main` proves (7) for every contact from the
old tests (long axis, mixed on `x₁ = 0`, `y`-axis, mixed at `(p, e − p)`), the iteration guards
and the two new tests at `(0, 0, V)` and `(0, b₀, v₀)`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Edges

/-- `Φ` in the coordinates `(y, v, x) = (x₀, x₁, x₂)`. -/
noncomputable def sr2Phi3 (s t W : Fin 3 → ℝ) (e y v x : ℝ) : ℝ :=
  (1 - W 0) * srF (s 0) e (t 0) y + (1 - W 1) * srF (s 1) e (t 1) v +
    (1 - W 2) * srF (s 2) e (t 2) x

theorem sr2Phi3_eq (s t W : Fin 3 → ℝ) (e : ℝ) (z : Fin 3 → ℝ) :
    sr2Phi s t W e z = sr2Phi3 s t W e (z 0) (z 1) (z 2) := by
  simp [sr2Phi, sr2Phi3, Fin.sum_univ_three]

variable {s t W : Fin 3 → ℝ} {e : ℝ}

theorem sr2Phi3_mono (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y v x y' v' x' : ℝ} (hy : 0 ≤ y') (hv : 0 ≤ v') (hx : 0 ≤ x')
    (hyy : y' ≤ y) (hvv : v' ≤ v) (hxx : x' ≤ x) :
    sr2Phi3 s t W e y' v' x' ≤ sr2Phi3 s t W e y v x := by
  unfold sr2Phi3
  have m := fun i (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) =>
    mul_le_mul_of_nonneg_left (srF_monoOn (s := s i) he (ht i) ha (ha.trans hab) hab)
      (by linarith [hW i] : (0:ℝ) ≤ 1 - W i)
  linarith [m 0 y' y hy hyy, m 1 v' v hv hvv, m 2 x' x hx hxx]

theorem sr2Phi3_conc (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y1 v1 x1 y2 v2 x2 θ : ℝ} (hy1 : 0 ≤ y1) (hv1 : 0 ≤ v1) (hx1 : 0 ≤ x1)
    (hy2 : 0 ≤ y2) (hv2 : 0 ≤ v2) (hx2 : 0 ≤ x2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : 1 ≤ sr2Phi3 s t W e y1 v1 x1) (h2 : 1 ≤ sr2Phi3 s t W e y2 v2 x2) :
    1 ≤ sr2Phi3 s t W e (θ * y1 + (1 - θ) * y2) (θ * v1 + (1 - θ) * v2)
      (θ * x1 + (1 - θ) * x2) := by
  have c := fun i (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    (srF_concaveOn (s := s i) he (ht i)).2 (show a ∈ Set.Ici (0:ℝ) from ha)
      (show b ∈ Set.Ici (0:ℝ) from hb) hθ0 (by linarith : (0:ℝ) ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at c
  have m := fun i (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    mul_le_mul_of_nonneg_left (c i a b ha hb) (by linarith [hW i] : (0:ℝ) ≤ 1 - W i)
  unfold sr2Phi3 at h1 h2 ⊢
  nlinarith [m 0 y1 y2 hy1 hy2, m 1 v1 v2 hv1 hv2, m 2 x1 x2 hx1 hx2]

/-- A point dominating a point of the segment between two good points is good. -/
theorem sr2Phi3_seg (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y1 v1 x1 y2 v2 x2 θ y v x : ℝ} (hy1 : 0 ≤ y1) (hv1 : 0 ≤ v1) (hx1 : 0 ≤ x1)
    (hy2 : 0 ≤ y2) (hv2 : 0 ≤ v2) (hx2 : 0 ≤ x2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : 1 ≤ sr2Phi3 s t W e y1 v1 x1) (h2 : 1 ≤ sr2Phi3 s t W e y2 v2 x2)
    (hy : θ * y1 + (1 - θ) * y2 ≤ y) (hv : θ * v1 + (1 - θ) * v2 ≤ v)
    (hx : θ * x1 + (1 - θ) * x2 ≤ x) :
    1 ≤ sr2Phi3 s t W e y v x := by
  have h := sr2Phi3_conc he ht hW hy1 hv1 hx1 hy2 hv2 hx2 hθ0 hθ1 h1 h2
  have hθ' : 0 ≤ 1 - θ := by linarith
  exact h.trans (sr2Phi3_mono he ht hW (by positivity) (by positivity) (by positivity) hy hv hx)

/-- `dst` is `d_*`, `V` the iterated intercept (with the fixed-point property `hfix`, see
`sr2Ed_fix_of_iter`), `p = (H₀ − D(1 − e))/(1 + D)`. -/
structure Sr2EdHyp (s t W : Fin 3 → ℝ) (e c C D U α d H0 dst b0 V v0 : ℝ) : Prop where
  he : 0 < e
  hs : ∀ i, e < s i
  hs1 : s 1 = 1
  ht : ∀ i, t i = 2 * s i - e
  hW : ∀ i, W i ≤ 1
  hc : 0 < c
  hC0 : 0 < C
  hC1 : C < 1
  hD0 : -1 < D
  hD1 : D < 1
  hU : 0 < U
  hα : 0 ≤ α
  hH0 : 0 < H0
  hT0 : -e < -H0 + D
  hT1 : -H0 + D < e
  hB0 : -H0 + D - D * e < 0
  hsplit : (d < 0 ∧ C = c ∧ 1 ≤ U ∧ D = d / U ∧ dst = d ∧ b0 = H0 ∧
      v0 ≤ (e - H0 - c * d) / (1 - c * d)) ∨
    (dst = D ∧ b0 = (H0 - D * (1 - e)) / (1 + D) ∧ 0 ≤ D)
  hV : e < V
  hqC : C < 1 - V
  hqH : C * H0 < (1 - V) ^ 2
  hguard : C + H0 ≤ 1 - e + C * dst
  hfix : V ≤ e + C * (H0 / (1 - V) - dst)
  hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2)
  hv00 : 0 < v0
  tA : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (e + C * (e - (-H0 + D)) / (1 - C))
  tB : W 0 ≤ 0
  tM : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) ((e + (-H0 + D)) / 2) +
    (1 - W 0) * srF (s 0) e (t 0) ((e - (-H0 + D)) / 2)
  tP : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((H0 - D * (1 - e)) / (1 + D)) +
    (1 - W 1) * srF (s 1) e (t 1) (e - (H0 - D * (1 - e)) / (1 + D))
  tV : 1 ≤ (1 - W 1) * srF (s 1) e (t 1) V
  tv0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) b0 + (1 - W 1) * srF (s 1) e (t 1) v0

/-- A contact in the coordinates `(y, v, x)`. -/
def Sr2EdFeas (e c C D U α d H0 y v x : ℝ) : Prop :=
  0 ≤ y ∧ 0 ≤ v ∧ 0 ≤ x ∧ v < 1 ∧ 0 ≤ x + y + v - e ∧
    c * (sr2PlF U α ((x - y + H0) / (1 - v)) - d) ≤ x + y + v - e ∧
    C * ((x - y + H0) / (1 - v) - D) ≤ x + y + v - e

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

theorem Sr2EdHyp.ht0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) :
    0 < t i := by rw [h.ht i]; linarith [h.hs i, h.he]

theorem Sr2EdHyp.F0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) :
    srF (s i) e (t i) 0 = 0 := sr2F_zero _ _ _ (h.he.trans (h.hs i)).le

theorem Sr2EdHyp.Fnn (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ (1 - W i) * srF (s i) e (t i) u := by
  apply mul_nonneg (by linarith [h.hW i])
  rw [← h.F0 i]; exact srF_monoOn h.he (h.ht0 i) (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_refl (0:ℝ)) hu hu

theorem Sr2EdHyp.Fmono (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : srF (s i) e (t i) a ≤ srF (s i) e (t i) b :=
  srF_monoOn h.he (h.ht0 i) (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from ha.trans hab) hab

theorem Sr2EdHyp.e_lt (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : e < 1 := by
  have := h.hs 1; rwa [h.hs1] at this

theorem Sr2EdHyp.pdef_pos (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) :
    0 < (H0 - D * (1 - e)) / (1 + D) ∧ (H0 - D * (1 - e)) / (1 + D) < e := by
  have h1 := h.hB0; have h2 := h.hD0; have h3 := h.hT0
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem Sr2EdHyp.b0_pos (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : 0 < b0 := by
  rcases h.hsplit with ⟨-, -, -, -, -, hb, -⟩ | ⟨-, hb, -⟩
  · rw [hb]; exact h.hH0
  · rw [hb]; exact h.pdef_pos.1

theorem Sr2EdHyp.b0_le (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : b0 ≤ H0 := by
  rcases h.hsplit with ⟨-, -, -, -, -, hb, -⟩ | ⟨-, hb, hD⟩
  · rw [hb]
  · rw [hb, div_le_iff₀ (by linarith [h.hD0])]
    have := h.e_lt
    nlinarith [mul_nonneg hD (by linarith [h.hH0] : (0:ℝ) ≤ H0 + 1 - e)]

theorem Sr2EdHyp.V_lt (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : V < 1 := by
  linarith [h.hqC, h.hC0]

/-- `Y ≥ C(u − d_*)` for `u ≥ 0`. -/
theorem Sr2EdHyp.dstar (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {u Y : ℝ}
    (hu : 0 ≤ u) (hF : c * (sr2PlF U α u - d) ≤ Y) (hP : C * (u - D) ≤ Y) :
    C * (u - dst) ≤ Y := by
  rcases h.hsplit with ⟨-, hCc, -, -, hds, -, -⟩ | ⟨hds, -, -⟩
  · rw [hds, hCc]
    have : u ≤ sr2PlF U α u := by
      unfold sr2PlF; split_ifs with h0
      · have : u = 0 := le_antisymm h0 hu
        rw [this]; simp
      · nlinarith [h.hα, pow_nonneg hu 3]
    nlinarith [h.hc]
  · rw [hds]; exact hP

/-- `d_* ≤ D`. -/
theorem Sr2EdHyp.dst_le (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : dst ≤ D := by
  rcases h.hsplit with ⟨hd, -, hU1, hDd, hds, -, -⟩ | ⟨hds, -, -⟩
  · rw [hds, hDd, le_div_iff₀ h.hU]; nlinarith
  · rw [hds]

/-- **Face `v ≥ V`.** -/
theorem Sr2EdHyp.faceV (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hy : 0 ≤ y) (hx : 0 ≤ x) (hv : V ≤ v) : 1 ≤ sr2Phi3 s t W e y v x := by
  have hVv := mul_le_mul_of_nonneg_left (h.Fmono 1 (h.he.trans h.hV).le hv)
    (by linarith [h.hW 1] : (0:ℝ) ≤ 1 - W 1)
  unfold sr2Phi3
  linarith [h.Fnn 0 hy, h.Fnn 2 hx, h.tV]

/-- **Face `v = 0`**: the original two planes without the short intercept. -/
theorem Sr2EdHyp.face0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y 0 x) : 1 ≤ sr2Phi3 s t W e y 0 x := by
  obtain ⟨hy, -, hx, -, hY, -, hP⟩ := hf
  set W' : Fin 3 → ℝ := ![W 0, 0, W 2]
  have hW' : ∀ i, W' i ≤ 1 := fun i => by
    fin_cases i <;> simp [W'] <;> linarith [h.hW 0, h.hW 2]
  have hp := h.pdef_pos
  have key := sr2Corner_basic s t W' e (-H0) C D (a := 2) (b := 0) (by decide) (by decide)
    (by decide) h.he h.hs h.ht hW' h.hC0 h.hC1 h.hD0 h.hD1 h.hT0 h.hT1
    (by simpa [W'] using h.tA) (by simpa [W'] using h.tB)
    (fun hB => absurd hB (by linarith [h.hB0]))
    (fun _ => by
      norm_num [W']
      have hz : 0 ≤ C * (D * e - (-H0 + D)) / (1 - C * D) :=
        div_nonneg (mul_nonneg h.hC0.le (by linarith [h.hB0]))
          (by nlinarith [h.hC0, h.hC1, h.hD0, h.hD1])
      have hm := h.Fmono 1 h.he.le (by linarith :
        e ≤ e + C * (D * e - (-H0 + D)) / (1 - C * D))
      rw [sr2F_e _ _ _ h.he (h.ht 1) (h.hs 1).le] at hm
      exact hm)
    (by simpa [W'] using h.tM)
    (fun hB => absurd hB (by linarith [h.hB0]))
    (fun _ => by
      norm_num [W']
      have ep : (D * e - (-H0 + D)) / (1 + D) = (H0 - D * (1 - e)) / (1 + D) := by ring_nf
      rw [ep]
      set pp := (H0 - D * (1 - e)) / (1 + D)
      have hm := sr2Corner_mixed (s 0) (s 1) e (t 0) (t 1) pp 0 0 h.he (h.ht 0) (h.ht 1)
        (h.ht0 0) (h.ht0 1) hp.1 hp.2 (by norm_num) (by norm_num) (by
          apply div_nonneg _ (by have := h.ht0 1; have := hp.1; positivity)
          have := h.ht0 0; have := h.ht0 1; have := hp.1; simp; positivity)
      simp only [sub_zero, one_mul] at hm
      have hF0nn : 0 ≤ srF (s 0) e (t 0) pp := by
        rw [← h.F0 0]; exact h.Fmono 0 le_rfl hp.1.le
      nlinarith [h.tB])
    ![y, 0, x] (fun i => by fin_cases i <;> simp [hy, hx]) (by simp; linarith)
    (by
      simp
      have : (x - y + H0) / (1 - 0) = x - y + H0 := by simp
      rw [this] at hP; linarith)
  rw [sr2Phi3_eq] at key
  simpa [sr2Phi3, W', h.F0 1] using key

end

/-- Convexity of `1/(q − C)` along the chord, in the form used by the `y = 0` face. -/
private theorem sr2Ed_inv_convex {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    1 / ((1 - l) * a + l * b) ≤ (1 - l) / a + l / b := by
  have hr : 0 < (1 - l) * a + l * b := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [ha]
    · nlinarith
  rw [div_le_iff₀ hr]
  have e1 : ((1 - l) / a + l / b) * ((1 - l) * a + l * b) =
      (1 - l) ^ 2 + l ^ 2 + l * (1 - l) * (a / b + b / a) := by
    field_simp; ring
  have e2 : 2 ≤ a / b + b / a := by
    rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  rw [e1]
  nlinarith [mul_nonneg hl0 (by linarith : (0:ℝ) ≤ 1 - l)]

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

set_option maxHeartbeats 800000 in
theorem Sr2EdHyp.faceY (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 0 v x) (hvV : v ≤ V) : 1 ≤ sr2Phi3 s t W e 0 v x := by
  obtain ⟨-, hv, hx, hv1, hY, hF, hP⟩ := hf
  have hC0 := h.hC0; have hC1 := h.hC1; have hH0 := h.hH0; have hqC := h.hqC
  set qs := 1 - V with hqs
  set q := 1 - v with hq
  have hqq : qs ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  set A := 1 - e + C * dst with hA
  set K := C * (A - C - H0) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0.le (by linarith [h.hguard])
  -- the active lower bound `x (q − C) ≥ q² − A q + C H0`
  have hu : 0 ≤ (x - 0 + H0) / q := div_nonneg (by linarith) hq0.le
  have hds := h.dstar hu hF hP
  have hx1 : q ^ 2 - A * q + C * H0 ≤ x * (q - C) := by
    have h1 : C * ((x - 0 + H0) / q) * q = C * (x + H0) := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hds hq0.le
    have hvq : v = 1 - q := by linarith
    rw [hvq] at h2
    nlinarith [h1, h2]
  -- `φ(q) = q + C − A − K/(q − C) ≤ x`
  have hφ : q + C - A - K / (q - C) ≤ x := by
    have hqC' : 0 < q - C := by linarith
    have : q + C - A - K / (q - C) = (q ^ 2 - A * q + C * H0) / (q - C) := by
      field_simp; ring
    rw [this, div_le_iff₀ hqC']; exact hx1
  -- chord in `λ = v / V`
  have hV0 : 0 < V := h.he.trans h.hV
  set l := v / V with hl
  have hl0 : 0 ≤ l := div_nonneg hv hV0.le
  have hl1 : l ≤ 1 := by rw [div_le_one hV0]; exact hvV
  have hqlam : q - C = (1 - l) * (1 - C) + l * (qs - C) := by
    simp only [hq, hqs, hl]; field_simp; ring
  have hconv := sr2Ed_inv_convex (a := 1 - C) (b := qs - C) (l := l) (by linarith) (by linarith)
    hl0 hl1
  rw [← hqlam] at hconv
  have hKc := mul_le_mul_of_nonneg_left hconv hK0
  -- endpoint values
  set xA := e + C * (e - (-H0 + D)) / (1 - C) with hxA
  have hφ1 : xA ≤ 1 + C - A - K / (1 - C) := by
    have hds' := h.dst_le
    have h1C : 1 - C ≠ 0 := by linarith
    have : 1 + C - A - K / (1 - C) - xA = C * (D - dst) / (1 - C) := by
      simp only [hxA, hA, hK]; field_simp; ring
    have : 0 ≤ C * (D - dst) / (1 - C) := div_nonneg (by nlinarith) (by linarith)
    linarith
  have hφs : 0 ≤ qs + C - A - K / (qs - C) := by
    have hqsC : 0 < qs - C := by linarith
    have hfix := h.hfix
    rw [← hqs] at hfix
    have hqs0 : 0 < qs := by linarith
    have e1 : qs + C - A - K / (qs - C) = (qs ^ 2 - A * qs + C * H0) / (qs - C) := by
      field_simp; ring
    rw [e1]
    apply div_nonneg _ hqsC.le
    have : 1 - qs ≤ e + C * (H0 / qs - dst) := by rw [hqs]; ring_nf; ring_nf at hfix; linarith
    have h2 := mul_le_mul_of_nonneg_right this hqs0.le
    have h3 : C * (H0 / qs - dst) * qs = C * H0 - C * dst * qs := by field_simp
    nlinarith [h2, h3]
  have hxlow : (1 - l) * xA ≤ x := by
    have hqlin : q = (1 - l) * 1 + l * qs := by
      simp only [hq, hqs, hl]; field_simp; ring
    have : q + C - A - K * (1 / (q - C)) ≥
        (1 - l) * (1 + C - A - K / (1 - C)) + l * (qs + C - A - K / (qs - C)) := by
      have e4 : (1 - l) * (1 + C - A - K / (1 - C)) + l * (qs + C - A - K / (qs - C)) =
          ((1 - l) * 1 + l * qs) + C - A - K * ((1 - l) / (1 - C) + l / (qs - C)) := by ring
      rw [e4, ← hqlin]; linarith [hKc]
    have hKq : K * (1 / (q - C)) = K / (q - C) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hφ1 (by linarith : (0:ℝ) ≤ 1 - l),
      mul_nonneg hl0 hφs]
  have hxA0 : 0 ≤ xA := by
    have : 0 ≤ C * (e - (-H0 + D)) / (1 - C) := div_nonneg (by nlinarith [h.hT1]) (by linarith)
    linarith [h.he]
  have t1 : 1 ≤ sr2Phi3 s t W e 0 0 xA := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 1]; simpa using h.tA
  have t2 : 1 ≤ sr2Phi3 s t W e 0 V 0 := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 2]; simpa using h.tV
  refine sr2Phi3_seg h.he h.ht0 h.hW le_rfl le_rfl hxA0 le_rfl hV0.le le_rfl
    (by linarith : (0:ℝ) ≤ 1 - l) (by linarith) t1 t2 (by simp) ?_ (by linarith)
  have : (1 - (1 - l)) * V = v := by simp only [hl]; field_simp; ring
  linarith

end

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

set_option maxHeartbeats 1600000 in
theorem Sr2EdHyp.faceX (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v 0) (hvV : v ≤ V) : 1 ≤ sr2Phi3 s t W e y v 0 := by
  obtain ⟨hy, hv, -, hv1, hY, hF, hP⟩ := hf
  have hC0 := h.hC0; have hC1 := h.hC1; have hH0 := h.hH0; have hqC := h.hqC
  have he := h.he
  set p := (H0 - D * (1 - e)) / (1 + D) with hp
  obtain ⟨hp0, hpe⟩ := h.pdef_pos
  have hb0 := h.b0_pos
  have hb0H := h.b0_le
  -- the old tests as points
  have tP3 : 1 ≤ sr2Phi3 s t W e p (e - p) 0 := by
    unfold sr2Phi3; rw [h.F0 2]; simpa using h.tP
  have tE3 : 1 ≤ sr2Phi3 s t W e e 0 0 := by
    unfold sr2Phi3; rw [h.F0 1, h.F0 2, sr2F_e _ _ _ he (h.ht 0) (h.hs 0).le]
    linarith [h.tB]
  have tV3 : 1 ≤ sr2Phi3 s t W e 0 V 0 := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 2]; simpa using h.tV
  have tv03 : 1 ≤ sr2Phi3 s t W e b0 v0 0 := by
    unfold sr2Phi3; rw [h.F0 2]; simpa using h.tv0
  have hV0 : 0 < V := he.trans h.hV
  by_cases hyp : p ≤ y
  · -- `y ≥ p`: the mixed test at `p` and the `y`-axis test
    by_cases hye : e ≤ y
    · exact tE3.trans (sr2Phi3_mono he h.ht0 h.hW he.le le_rfl le_rfl hye hv le_rfl)
    · push Not at hye
      set θ := (e - y) / (e - p)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      refine sr2Phi3_seg he h.ht0 h.hW hp0.le (by linarith) le_rfl he.le le_rfl le_rfl hθ0 hθ1
        tP3 tE3 ?_ ?_ (by simp)
      · have : θ * (e - p) = e - y := div_mul_cancel₀ _ (by linarith)
        nlinarith
      · have : θ * (e - p) = e - y := div_mul_cancel₀ _ (by linarith)
        nlinarith
  push Not at hyp
  set qs := 1 - V with hqs
  set q := 1 - v with hq
  have hqq : qs ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hqs0 : 0 < qs := by linarith
  by_cases hyb : y ≤ b0
  · -- `0 ≤ y ≤ b₀`: `v ≥ V − y k`
    have hu : 0 ≤ (0 - y + H0) / q := div_nonneg (by linarith) hq0.le
    have hds := h.dstar hu hF hP
    set k := (1 + C / qs) / (1 - C * H0 / qs ^ 2) with hk
    have hden : 0 < 1 - C * H0 / qs ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact h.hqH
    have hvk : V - y * k ≤ v := by
      -- `H₀/q ≥ H₀/q_* + H₀ (v − V)/q_*²` and `y/q ≤ y/q_*`
      have i1 : H0 / qs + H0 * (v - V) / qs ^ 2 ≤ H0 / q := by
        rw [div_add_div _ _ hqs0.ne' (by positivity), div_le_div_iff₀ (by positivity) hq0]
        have : v - V = qs - q := by simp only [hq, hqs]; ring
        rw [this]
        nlinarith [mul_nonneg hH0.le (sq_nonneg (q - qs)), hqs0, hq0]
      have i2 : y / q ≤ y / qs := div_le_div_of_nonneg_left hy hqs0 hqq
      have hfix := h.hfix
      rw [← hqs] at hfix
      have hlin : C * (H0 / qs + H0 * (v - V) / qs ^ 2 - y / qs - dst) ≤ y + v - e := by
        have : (0 - y + H0) / q = H0 / q - y / q := by ring
        rw [this] at hds
        nlinarith [mul_le_mul_of_nonneg_left i1 hC0.le, mul_le_mul_of_nonneg_left i2 hC0.le]
      -- rearrange
      have e1 : C * (H0 / qs + H0 * (v - V) / qs ^ 2 - y / qs - dst) =
          C * (H0 / qs - dst) + (v - V) * (C * H0 / qs ^ 2) - y * (C / qs) := by ring
      rw [e1] at hlin
      have hm : (v - V) * (1 - C * H0 / qs ^ 2) ≥ -(y * (1 + C / qs)) := by nlinarith
      have : y * k * (1 - C * H0 / qs ^ 2) = y * (1 + C / qs) := by
        rw [hk, mul_assoc, div_mul_cancel₀ _ hden.ne']
      nlinarith
    set θ := 1 - y / b0
    have hθ0 : 0 ≤ θ := by
      simp only [θ]; rw [sub_nonneg, div_le_one hb0]; exact hyb
    have hθ1 : θ ≤ 1 := by simp only [θ]; linarith [div_nonneg hy hb0.le]
    refine sr2Phi3_seg he h.ht0 h.hW le_rfl hV0.le le_rfl hb0.le h.hv00.le le_rfl hθ0 hθ1
      tV3 tv03 ?_ ?_ (by simp)
    · have : (1 - θ) * b0 = y := by simp only [θ]; field_simp; ring
      linarith
    · -- `θ V + (1 − θ) v₀ ≤ V − y k ≤ v`
      have hv0 : v0 ≤ V - b0 * k := by
        have := h.hv0
        rw [← hqs] at this
        simp only [hk]; rw [← mul_div_assoc]; exact this
      have : (1 - θ) = y / b0 := by simp only [θ]; ring
      rw [this]
      have h2 : y / b0 * (V - v0) ≥ y * k := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hb0]
        nlinarith [mul_le_mul_of_nonneg_left hv0 hy]
      nlinarith
  · -- `b₀ < y < p`: only in the split case, `u ≤ 0`
    push Not at hyb
    rcases h.hsplit with ⟨hd, hCc, hU1, hDd, hds, hb, hv0s⟩ | ⟨-, hb, -⟩
    swap
    · exfalso; rw [hb] at hyb; linarith
    have hu : (0 - y + H0) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
    have hFu : sr2PlF U α ((0 - y + H0) / q) = U * ((0 - y + H0) / q) := by
      unfold sr2PlF; exact if_pos hu
    rw [hFu] at hF
    have hcd : 0 < 1 - c * d := by nlinarith [h.hc]
    -- `Y ≥ q Y ≥ c (U (H₀ − y) − d q)`
    have hlin : c * (U * (H0 - y) - d * q) ≤ y + v - e := by
      have h1 : q * (y + v - e) ≤ y + v - e := by
        have : q ≤ 1 := by linarith
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hF hq0.le
      have h3 : q * (c * (U * ((0 - y + H0) / q) - d)) = c * (U * (H0 - y) - d * q) := by
        field_simp; ring
      linarith
    -- `v ≥ ℓ(y)` with `ℓ` affine, `ℓ(b₀) ≥ v₀`, `ℓ(p) = e − p`
    set ℓ : ℝ → ℝ := fun z => (e - z + c * U * (H0 - z) - c * d) / (1 - c * d)
    have hvl : ℓ y ≤ v := by
      simp only [ℓ]; rw [div_le_iff₀ hcd]
      simp only [hq] at hlin; nlinarith
    have hlb : v0 ≤ ℓ b0 := by
      simp only [ℓ]; rw [hb]
      have : c * U * (H0 - H0) = 0 := by ring
      rw [this, add_zero]; exact hv0s
    have hlp : ℓ p = e - p := by
      simp only [ℓ]
      rw [div_eq_iff hcd.ne']
      have hUD : U * D = d := by rw [hDd]; field_simp [h.hU.ne']
      have hpD : p * (1 + D) = H0 - D * (1 - e) := by
        simp only [hp]; exact div_mul_cancel₀ _ (by linarith [h.hD0])
      have : U * (H0 - p) = d * (1 - e + p) := by
        have : H0 - p = D * (p + 1 - e) := by linarith
        rw [this, ← hUD]; ring
      nlinarith
    set θ := (p - y) / (p - b0)
    have hpb : 0 < p - b0 := by linarith
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpb.le
    have hθ1 : θ ≤ 1 := by rw [div_le_one hpb]; linarith
    have hyθ : θ * b0 + (1 - θ) * p = y := by simp only [θ]; field_simp; ring
    have hlaff : ℓ y = θ * ℓ b0 + (1 - θ) * ℓ p := by
      rw [← hyθ]; simp only [ℓ]; field_simp; ring
    refine sr2Phi3_seg he h.ht0 h.hW hb0.le h.hv00.le le_rfl hp0.le (by linarith) le_rfl hθ0 hθ1
      tv03 tP3 (le_of_eq hyθ) ?_ (by simp)
    rw [hlaff] at hvl
    nlinarith [mul_le_mul_of_nonneg_left hlb hθ0, hlp]

end

/-- Exit times of a point of a bounded interval `{v' | ∀ j, 0 ≤ a_j + b_j v'}`. -/
theorem sr2Ed_exit {m : ℕ} (a b : Fin m → ℝ) (v : ℝ) (hv : ∀ j, 0 ≤ a j + b j * v)
    (hp : ∃ j, 0 < b j) (hn : ∃ j, b j < 0) :
    ∃ lo hi : ℝ, lo ≤ v ∧ v ≤ hi ∧ (∀ j, 0 ≤ a j + b j * lo) ∧ (∀ j, 0 ≤ a j + b j * hi) ∧
      (∃ j, a j + b j * lo = 0) ∧ (∃ j, a j + b j * hi = 0) := by
  set Sn := Finset.univ.filter (fun j => b j < 0)
  set Sp := Finset.univ.filter (fun j => 0 < b j)
  have hSn : Sn.Nonempty := by obtain ⟨j, hj⟩ := hn; exact ⟨j, by simp [Sn, hj]⟩
  have hSp : Sp.Nonempty := by obtain ⟨j, hj⟩ := hp; exact ⟨j, by simp [Sp, hj]⟩
  obtain ⟨jn, hjn, hneq⟩ := Finset.exists_mem_eq_inf' hSn (fun j => (a j + b j * v) / (-b j))
  obtain ⟨jp, hjp, hpeq⟩ := Finset.exists_mem_eq_inf' hSp (fun j => (a j + b j * v) / b j)
  set δn := Sn.inf' hSn (fun j => (a j + b j * v) / (-b j))
  set δp := Sp.inf' hSp (fun j => (a j + b j * v) / b j)
  have hbn : b jn < 0 := by simpa [Sn] using hjn
  have hbp : 0 < b jp := by simpa [Sp] using hjp
  have hδn : 0 ≤ δn := by rw [hneq]; exact div_nonneg (hv jn) (by linarith)
  have hδp : 0 ≤ δp := by rw [hpeq]; exact div_nonneg (hv jp) hbp.le
  refine ⟨v - δp, v + δn, by linarith, by linarith, fun j => ?_, fun j => ?_, ⟨jp, ?_⟩, ⟨jn, ?_⟩⟩
  · rcases le_or_gt (b j) 0 with h | h
    · nlinarith [hv j]
    · have hle : δp ≤ (a j + b j * v) / b j := Finset.inf'_le _ (by simp [Sp, h])
      rw [le_div_iff₀ h] at hle; nlinarith
  · rcases le_or_gt 0 (b j) with h | h
    · nlinarith [hv j]
    · have hle : δn ≤ (a j + b j * v) / (-b j) := Finset.inf'_le _ (by simp [Sn, h])
      rw [le_div_iff₀ (by linarith)] at hle; nlinarith
  · rw [hpeq]; have := hbp.ne'; field_simp; ring
  · rw [hneq]; have := hbn.ne; field_simp; ring

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

/-- Points with the same `u` and enough excess are contacts. -/
private theorem sr2Ed_feas_of {u y v x : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) (hx : 0 ≤ x) (hv1 : v < 1)
    (hu : x - y + H0 = u * (1 - v))
    (hg : max 0 (max (c * (sr2PlF U α u - d)) (C * (u - D))) ≤ x + y + v - e) :
    Sr2EdFeas e c C D U α d H0 y v x := by
  have hq : (x - y + H0) / (1 - v) = u := by rw [hu]; field_simp [show (1 - v) ≠ 0 by linarith]
  refine ⟨hy, hv, hx, hv1, ?_, ?_, ?_⟩ <;> (try rw [hq]) <;>
    linarith [le_max_left (0:ℝ) (max (c * (sr2PlF U α u - d)) (C * (u - D))),
      le_max_right (0:ℝ) (max (c * (sr2PlF U α u - d)) (C * (u - D))),
      le_max_left (c * (sr2PlF U α u - d)) (C * (u - D)),
      le_max_right (c * (sr2PlF U α u - d)) (C * (u - D))]

/-- A contact on one of the faces `x = 0`, `y = 0`, `v = 0` (with `v ≤ V`) or with `v ≥ V`. -/
private theorem Sr2EdHyp.faces (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v x)
    (hface : x = 0 ∨ y = 0 ∨ v = 0 ∨ V ≤ v) : 1 ≤ sr2Phi3 s t W e y v x := by
  rcases le_or_gt V v with hV | hV
  · exact h.faceV hf.1 hf.2.2.1 hV
  rcases hface with h0 | h0 | h0 | h0
  · subst h0; exact h.faceX hf hV.le
  · subst h0; exact h.faceY hf hV.le
  · subst h0; exact h.face0 hf
  · exact absurd h0 (not_le.mpr hV)

set_option maxHeartbeats 1600000 in
theorem Sr2EdHyp.main (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v x) : 1 ≤ sr2Phi3 s t W e y v x := by
  rcases le_or_gt V v with hV | hV
  · exact h.faceV hf.1 hf.2.2.1 hV
  obtain ⟨hy, hv, hx, hv1, hY, hF, hP⟩ := hf
  have he := h.he
  have hVl := h.V_lt
  set q := 1 - v with hq
  have hq0 : 0 < q := by linarith
  set u := (x - y + H0) / q with hu
  have hwu : x - y = u * q - H0 := by simp only [hu]; field_simp; ring
  set g := max 0 (max (c * (sr2PlF U α u - d)) (C * (u - D))) with hg
  have hYg : g ≤ x + y + v - e := max_le hY (max_le hF hP)
  have hg0 : 0 ≤ g := le_max_left _ _
  -- reduce `σ = x + y` at fixed `v`
  set w := u * q - H0 with hw
  set σ1 := max |w| (e - v + g) with hσ1
  set x1 := (σ1 + w) / 2
  set y1 := (σ1 - w) / 2
  have hσ1a : |w| ≤ σ1 := le_max_left _ _
  have hσ1b : e - v + g ≤ σ1 := le_max_right _ _
  have hσ1le : σ1 ≤ x + y := by
    apply max_le
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have hx1 : 0 ≤ x1 := by simp only [x1]; linarith [neg_abs_le w]
  have hy1 : 0 ≤ y1 := by simp only [y1]; linarith [le_abs_self w]
  have hx1x : x1 ≤ x := by simp only [x1]; linarith
  have hy1y : y1 ≤ y := by simp only [y1]; linarith
  have hdom := sr2Phi3_mono (s := s) (t := t) (W := W) he h.ht0 h.hW hy1 hv hx1 hy1y le_rfl hx1x
  refine le_trans ?_ hdom
  have hf1 : Sr2EdFeas e c C D U α d H0 y1 v x1 :=
    sr2Ed_feas_of (u := u) hy1 hv hx1 hv1 (by simp only [x1, y1, hw, hq]; ring)
      (show g ≤ x1 + y1 + v - e by simp only [x1, y1]; linarith)
  rcases le_or_gt (e - v + g) |w| with hcase | hcase
  · -- `σ₁ = |w|`: on `x = 0` or `y = 0`
    have hσ : σ1 = |w| := max_eq_left hcase
    apply h.faces hf1
    rcases le_total 0 w with hw0 | hw0
    · right; left; simp only [y1]; rw [hσ, abs_of_nonneg hw0]; ring
    · left; simp only [x1]; rw [hσ, abs_of_nonpos hw0]; ring
  · -- slide along `σ' = e − v' + g`
    have hσ : σ1 = e - v + g := max_eq_right hcase.le
    set A4 : Fin 4 → ℝ := ![(e + g + u - H0) / 2, (e + g - u + H0) / 2, 0, V]
    set B4 : Fin 4 → ℝ := ![-(1 + u) / 2, -(1 - u) / 2, 1, -1]
    have hxv : ∀ v' : ℝ, A4 0 + B4 0 * v' = ((e - v' + g) + (u * (1 - v') - H0)) / 2 := by
      intro v'; simp [A4, B4]; ring
    have hyv : ∀ v' : ℝ, A4 1 + B4 1 * v' = ((e - v' + g) - (u * (1 - v') - H0)) / 2 := by
      intro v'; simp [A4, B4]; ring
    have hvv : ∀ v' : ℝ, A4 2 + B4 2 * v' = v' := by intro v'; simp [A4, B4]
    have hVv : ∀ v' : ℝ, A4 3 + B4 3 * v' = V - v' := by intro v'; simp [A4, B4]; ring
    have hall : ∀ j, 0 ≤ A4 j + B4 j * v := by
      intro j; fin_cases j
      · show 0 ≤ A4 0 + B4 0 * v; rw [hxv]; have : x1 = _ := rfl; simp only [x1, hσ, hw] at this
        linarith [hx1, show x1 = ((e - v + g) + (u * (1 - v) - H0)) / 2 by simp only [x1, hσ, hw, hq]]
      · show 0 ≤ A4 1 + B4 1 * v; rw [hyv]
        linarith [hy1, show y1 = ((e - v + g) - (u * (1 - v) - H0)) / 2 by simp only [y1, hσ, hw, hq]]
      · show 0 ≤ A4 2 + B4 2 * v; rw [hvv]; exact hv
      · show 0 ≤ A4 3 + B4 3 * v; rw [hVv]; linarith
    obtain ⟨lo, hi, hlo, hhi, hlo_ok, hhi_ok, ⟨jl, hjl⟩, ⟨jh, hjh⟩⟩ :=
      sr2Ed_exit A4 B4 v hall ⟨2, by simp [B4]⟩ ⟨3, by simp [B4]⟩
    -- the point at a parameter `v'` of the slide
    have endpoint : ∀ v' : ℝ, (∀ j, 0 ≤ A4 j + B4 j * v') → (∃ j, A4 j + B4 j * v' = 0) →
        1 ≤ sr2Phi3 s t W e (((e - v' + g) - (u * (1 - v') - H0)) / 2) v'
          (((e - v' + g) + (u * (1 - v') - H0)) / 2) := by
      intro v' hok htight
      have h0 := hok 0; have h1 := hok 1; have h2 := hok 2; have h3 := hok 3
      rw [hxv] at h0; rw [hyv] at h1; rw [hvv] at h2; rw [hVv] at h3
      have hfe : Sr2EdFeas e c C D U α d H0 (((e - v' + g) - (u * (1 - v') - H0)) / 2) v'
          (((e - v' + g) + (u * (1 - v') - H0)) / 2) :=
        sr2Ed_feas_of (u := u) h1 h2 h0 (by linarith) (by ring) (by linarith)
      apply h.faces hfe
      obtain ⟨j, hj⟩ := htight
      fin_cases j
      · left; have hj' : A4 0 + B4 0 * v' = 0 := hj
        rw [hxv] at hj'; exact hj'
      · right; left; have hj' : A4 1 + B4 1 * v' = 0 := hj
        rw [hyv] at hj'; exact hj'
      · right; right; left; have hj' : A4 2 + B4 2 * v' = 0 := hj
        rw [hvv] at hj'; exact hj'
      · right; right; right; have hj' : A4 3 + B4 3 * v' = 0 := hj
        rw [hVv] at hj'; linarith
    have e1 := endpoint lo hlo_ok ⟨jl, hjl⟩
    have e2 := endpoint hi hhi_ok ⟨jh, hjh⟩
    have hx1e : x1 = ((e - v + g) + (u * (1 - v) - H0)) / 2 := by simp only [x1, hσ, hw, hq]
    have hy1e : y1 = ((e - v + g) - (u * (1 - v) - H0)) / 2 := by simp only [y1, hσ, hw, hq]
    rw [hx1e, hy1e]
    rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
    · have : v = lo := le_antisymm (heq ▸ hhi) hlo
      rw [this]; exact e1
    · set θ := (hi - v) / (hi - lo)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hvθ : θ * lo + (1 - θ) * hi = v := by simp only [θ]; field_simp; ring
      have hok_lo := hlo_ok; have hok_hi := hhi_ok
      have l0 := hok_lo 0; have l1 := hok_lo 1; have l2 := hok_lo 2
      have r0 := hok_hi 0; have r1 := hok_hi 1; have r2 := hok_hi 2
      rw [hxv] at l0 r0; rw [hyv] at l1 r1; rw [hvv] at l2 r2
      refine sr2Phi3_seg he h.ht0 h.hW l1 l2 l0 r1 r2 r0 hθ0 hθ1 e1 e2 ?_ ?_ ?_
      · rw [← hvθ]; ring_nf; exact le_rfl
      · rw [hvθ]
      · rw [← hvθ]; ring_nf; exact le_rfl

end

end Sr2Edges

end Modular
end APSPResearch

end
end
